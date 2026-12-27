import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s2539998 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 136355548954736) (lf 286725) (lf 286725)) (lf 7315234853) (lf 68725987057741) (lf 3162411)) (node (lf 1215997189231337478) (lf 846776247694688404) (lf 66528037642281) (lf 3309933)) (node (lf 10134659209) (lf 34638576148511) (lf 9445818464106941382832) (lf 131951865233436)) (node (lf 12953329809) (lf 6241787981) (lf 69827243663455) (lf 12080472116))) (node (node (lf 11074084997) (lf 7449468967) (lf 69825364418591) (lf 3424567)) (node (lf 1812127763) (lf 2040001) (lf 16712016041) (lf 3375481)) (node (lf 102265185853586) (lf 140200551833759) (lf 2056371) (lf 136350046027806)) (node (lf 11611218085) (lf 53331750395921) (lf 141304358969585) (lf 12885450816))) (node (node (lf 11208302727) (lf 35737416605737) (lf 15637979301) (lf 3162443)) (node (lf 10537312389) (lf 33539064504349) (lf 16175177901) (lf 3383707)) (node (lf 8117414157133615890572) (lf 581699) (lf 2039929) (lf 786467)) (node (lf 127005338443943) (lf 14832672917) (lf 3293443) (lf 16912449603))) (node (node (lf 13490004103) (lf 3691421747) (lf 128108608413863) (lf 3211615)) (node (lf 12282159251) (lf 106115557073053) (lf 16040911023) (lf 131951059927056)) (node (lf 35736342749201) (lf 127007083520135) (lf 14020088513050675347548) (lf 109962437656616)) (node (lf 8560081976655523119240) (lf 1108007568553951382) (lf 3293467) (lf 139652339056726)))) (node (node (node (node (lf 1204357) (lf 139654620758136) (lf 1204357) (lf 1204357)) (lf 12684992677) (lf 12839366271999406604316) (lf 3326251)) (node (lf 10671497359) (lf 1396146124410372118) (lf 13282196226605859799080) (lf 3244399)) (node (lf 1319049) (lf 69823216672815) (lf 958515) (lf 10603487262)) (node (lf 319523) (lf 1827025) (lf 1720444884026638398) (lf 139650057355316))) (node (node (lf 11074183301) (lf 91277957943850287122137102) (lf 140202699579551) (lf 3359035)) (node (lf 10403111059) (lf 4228358203) (lf 136904835670185) (lf 3473785)) (node (lf 51129237069845) (lf 1581121) (lf 8389599349) (lf 11275624488)) (node (lf 12148056197) (lf 16174948553) (lf 141304224751809) (lf 126456722931776))) (node (node (lf 11208417415) (lf 62126769446953) (lf 127558517031076) (lf 3342667)) (node (lf 10537312389) (lf 68723839311925) (lf 1957999) (lf 3506559)) (node (lf 86441664369572614550798350) (lf 13490495621) (lf 2056315) (lf 16107044899)) (node (lf 6715398561535624495238) (lf 120960373522580) (lf 3416479) (lf 126457259802696))) (node (node (lf 11342585993) (lf 12148170899) (lf 8781695141208057757862) (lf 3490145)) (node (lf 14429708439) (lf 139100905971869) (lf 62129722695729) (lf 86871887822876)) (node (lf 53328528777233) (lf 1646665) (lf 14020088509751603462204) (lf 11275165736)) (node (lf 10994736881380318609442) (lf 6510272585) (lf 3211553) (lf 16643981408)))) (node (node (node (lf 1335443) (lf 15906349229) (lf 53332690034775) (lf 3375413)) (node (lf 7674566190327676371080) (lf 1581239) (lf 15638257833) (lf 3441009)) (node (lf 50029859676187) (lf 106115691405471) (lf 811059) (lf 100066161770526)) (node (lf 1368227) (lf 1958087) (lf 9445881521099734106302) (lf 117659958689846))) (node (node (lf 1105927) (lf 11745419407) (lf 6510321697) (lf 3375425)) (node (lf 1220629) (lf 12685107355) (lf 876643) (lf 3219847)) (node (lf 85837127663781805736280084) (lf 1441187619047702560) (lf 16712130791) (lf 12215148598)) (node (lf 56628003282983) (lf 1728595) (lf 1157564759124345024) (lf 138551351017536))) (node (node (lf 1122313) (lf 132503030849705) (lf 61029942616103) (lf 3178841)) (node (lf 30238650327059) (lf 33538661785629) (lf 69826438291503) (lf 9663963152)) (node (lf 8191210140627843104918) (lf 56630687899719) (lf 8523833435) (lf 16912449571)) (node (lf 26940786663461) (lf 5839052823) (lf 3178761) (lf 138551887888456))) (node (node (lf 24740957921293) (lf 1482805) (lf 1908841) (lf 3359079)) (node (lf 100615985488019) (lf 1564735) (lf 13577312605488242360368) (lf 98966515908636)) (node (lf 10805829789) (lf 128107132035271) (lf 141304224522429) (lf 139649252048936)) (node (lf 1433763) (lf 189124053745736) (lf 3309861) (lf 131956831289446)))) (node (node (node (lf 1409359877) (lf 4228259887) (lf 53332690001951) (lf 3506485)) (node (lf 7674638256168252833928) (lf 1482921) (lf 16712081641) (lf 3359091)) (node (lf 102815008792731) (lf 140200686117023) (lf 2023635) (lf 117658348077086)) (node (lf 29140078370853) (lf 1958031) (lf 9408965512754617893054) (lf 131953610063926))) (node (node (lf 4764852231) (lf 1450033) (lf 13060772241828601151522) (lf 3506497)) (node (lf 10537312403) (lf 1548349) (lf 68727060930605) (lf 3441021)) (node (lf 121508719763613) (lf 12953575601) (lf 17114783959) (lf 13422362659)) (node (lf 56628540203047) (lf 14430134419) (lf 3187075) (lf 786499))) (node (node (lf 9740205138888510980100) (lf 132503030833297) (lf 13208337187768711561254) (lf 3342681)) (node (lf 47832447049751) (lf 139101174472891) (lf 17114734831) (lf 105562780467216)) (node (lf 1318945) (lf 15503794375) (lf 17114816699) (lf 98967321215016)) (node (lf 10920940892388331929636) (lf 135804653068487) (lf 3277079) (lf 14362173526))) (node (node (lf 95118293082253) (lf 11363716796102272647188) (lf 66527500755017) (lf 3539303)) (node (lf 118208171532423) (lf 35738356211743) (lf 9445818464107210014928) (lf 109961632350236)) (node (lf 106113677910161) (lf 1044945627757707400) (lf 1153060609606779068) (lf 109963242962996)) (node (lf 1417261) (lf 1810525) (lf 3408169) (lf 16107044971))))) (node (node (node (node (node (lf 286739) (lf 138554572243056) (lf 286739) (lf 286739)) (lf 90673421238059478307602444) (lf 53332555702301) (lf 3195179)) (node (lf 87420906365063) (lf 1499191) (lf 62129453998121) (lf 3342701)) (node (lf 1237141) (lf 69823216705591) (lf 9445818463007429755056) (lf 136349911810076)) (node (lf 864779649745649808) (lf 7315529805) (lf 1720444884832075870) (lf 131953475846196))) (node (node (lf 13221568645) (lf 4228243471) (lf 12913153249393756520478) (lf 3473719)) (node (lf 5570224147) (lf 2039977) (lf 15638012073) (lf 3408249)) (node (lf 1286173) (lf 140200551768223) (lf 1859795) (lf 138549069316126)) (node (lf 11342749829) (lf 62128917192777) (lf 141304358969537) (lf 109964048269376))) (node (node (lf 13355786375) (lf 62125695672361) (lf 15906414757) (lf 3195211)) (node (lf 1286293) (lf 68723570860085) (lf 139104396091565) (lf 3408255)) (node (lf 1302559) (lf 680003) (lf 206716307144808) (lf 1335392)) (node (lf 127005875314855) (lf 14765670596) (lf 3318163) (lf 17046683715))) (node (node (lf 9731907717) (lf 3959857203) (lf 127008828350631) (lf 3318163)) (node (lf 14429642899) (lf 139101174472877) (lf 17114718383) (lf 136349106503696)) (node (lf 53328528793617) (lf 15503909063) (lf 14020088513050675347516) (lf 117659019165736)) (node (lf 385069) (lf 1108003719927611542) (lf 3490077) (lf 15435874400)))) (node (node (node (node (lf 1335429) (lf 139654889193596) (lf 1335429) (lf 1335429)) (lf 11611185293) (lf 16980353181) (lf 3457325)) (node (lf 11745239183) (lf 1396149973036613654) (lf 16175145191) (lf 3285391)) (node (lf 87970997764232) (lf 69823216672799) (lf 1007715) (lf 10940039198)) (node (lf 417827) (lf 1958097) (lf 141304358985967) (lf 105565330604086))) (node (node (lf 13221666949) (lf 11879702695) (lf 17114587295) (lf 3391803)) (node (lf 12013723795) (lf 8254873627) (lf 9150666052579047833768) (lf 3506553)) (node (lf 51129505521685) (lf 35738356162593) (lf 8121131061) (lf 12080021539)) (node (lf 6641602578041397330052) (lf 14027399313) (lf 141304224686273) (lf 12885778496))) (node (node (lf 13355901063) (lf 62125695639569) (lf 129757540286628) (lf 3359063)) (node (lf 12147990677) (lf 35738221912093) (lf 69826572574823) (lf 3539327)) (node (lf 86441664369572614550765582) (lf 13490495621) (lf 8523849851) (lf 16107462768)) (node (lf 8486322024707362447522) (lf 14765555860) (lf 3514795) (lf 13422649416))) (node (node (lf 13490069641) (lf 12282388627) (lf 9076843046387410583718) (lf 3514795)) (node (lf 12282159239) (lf 139100905906333) (lf 13577312605488510992464) (lf 10469269532)) (node (lf 53330676293661) (lf 5436416071) (lf 141304224768221) (lf 131952670539816)) (node (lf 1433773) (lf 8120967255) (lf 3178789) (lf 16912449632)))) (node (node (node (lf 89070240841860) (lf 15906218125) (lf 69825498701915) (lf 3391797)) (node (lf 7674638247921714299016) (lf 1499305) (lf 136905372803303) (lf 3457393)) (node (lf 10404369013426366930962) (lf 140200686117051) (lf 13651140117477859147826) (lf 105563719991326)) (node (lf 1466531) (lf 1630351) (lf 9445881521099733975230) (lf 12214599734))) (node (node (lf 1543577607) (lf 16040452263) (lf 6510223393) (lf 3408193)) (node (lf 29139004465171) (lf 12819325083) (lf 1007723) (lf 3375485)) (node (lf 85837127663780156267462668) (lf 11806208975238779502624) (lf 16712130775) (lf 12885426211)) (node (lf 30239321546759) (lf 5839151123) (lf 1157564758855909568) (lf 139650862661696))) (node (node (lf 40134925950983) (lf 132504104607919) (lf 61029808365607) (lf 3211609)) (node (lf 47832446984211) (lf 68723570810925) (lf 13503521126143666995246) (lf 92368640737296)) (node (lf 8191210140627843104910) (lf 56629748359175) (lf 8523833403) (lf 16912769148)) (node (lf 22542605918217) (lf 52232641372183) (lf 3244303) (lf 139651399532616))) (node (node (lf 42333143965709) (lf 11363464594523139899412) (lf 66528037642343) (lf 3408231)) (node (lf 118208171532435) (lf 35738356244535) (lf 13577312604388730732592) (lf 100066027552796)) (node (lf 106113677910173) (lf 128106595147913) (lf 139104127525053) (lf 100067638165556)) (node (lf 1532079) (lf 6376104027) (lf 3211559) (lf 136354877866086)))) (node (node (node (lf 2483101701) (lf 7449485359) (lf 69825498701855) (lf 3522869)) (node (lf 1204243) (lf 2039989) (lf 16175145161) (lf 3391859)) (node (lf 102815008776339) (lf 140200551866551) (lf 2023603) (lf 10603986974)) (node (lf 29139809902597) (lf 1712209) (lf 141304359002361) (lf 136351656640566))) (node (node (lf 2617434119) (lf 35737416622121) (lf 1892579) (lf 3522881)) (node (lf 1220755) (lf 35738222026805) (lf 13429734148749316948012) (lf 3473789)) (node (lf 6936696433977169445004) (lf 141300197744801) (lf 17114783927) (lf 13423108168)) (node (lf 56628540137479) (lf 14832787653) (lf 3227907) (lf 15435874371))) (node (node (lf 9731907719) (lf 132504104607913) (lf 13208364209916567142438) (lf 3391835)) (node (lf 47832446984199) (lf 139100906021045) (lf 140203907735727) (lf 117657408552976)) (node (lf 18144022470673) (lf 13490512007) (lf 139654890217658) (lf 100066832859176)) (node (lf 10920940888539839889416) (lf 122609976533143) (lf 3293463) (lf 131955757547606))) (node (node (lf 95118293049477) (lf 93091568025196665124454420) (lf 66527500754985) (lf 3178857)) (node (lf 118209782210711) (lf 69823350956087) (lf 9445818464107210014896) (lf 117658213859356)) (node (lf 10805813393) (lf 1044949476249747592) (lf 1139548160517701820) (lf 117659824472116)) (node (lf 3288703013) (lf 68725987057755) (lf 3424553) (lf 16643981419))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139654083887216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686309) (lf 68725987057693) (lf 3244331)) (node (lf 9731956871) (lf 1396149973036711974) (lf 66527500509225) (lf 3162479)) (node (lf 1237129) (lf 69823216705567) (lf 1007733) (lf 138548935098396)) (node (lf 1335331) (lf 7315628109) (lf 1720444884832075838) (lf 136351522422836))) (node (node (lf 11074117765) (lf 7449600047) (lf 17114587351) (lf 3506487)) (node (lf 82814444134824463330082835) (lf 1116998272919437480) (lf 136905372803273) (lf 3424633)) (node (lf 18143888236565) (lf 7084410014100092207262) (lf 1728691) (lf 139648580960286)) (node (lf 12148121765) (lf 53331750363153) (lf 141304358904001) (lf 117660629778496))) (node (node (lf 11208351879) (lf 62126769446957) (lf 129757943185604) (lf 3244363)) (node (lf 1220741) (lf 35738221977645) (lf 16980484269) (lf 3441023)) (node (lf 34636696870935) (lf 811075) (lf 17249018089) (lf 15435874339)) (node (lf 127004935774343) (lf 14765670548) (lf 3326211) (lf 117661166649416))) (node (node (lf 11342520453) (lf 3557187603) (lf 9076870068535266394310) (lf 3375457)) (node (lf 10671546503) (lf 139101174472861) (lf 1974385) (lf 138548129792016)) (node (lf 53330676293663) (lf 14430036103) (lf 14020088513050675216444) (lf 11275075624)) (node (lf 385059) (lf 1108007568553853078) (lf 3522845) (lf 876640)))) (node (node (node (lf 1204359) (lf 15906218149) (lf 16913244316) (lf 3457327)) (node (lf 10671480967) (lf 9076653868811560468630) (lf 16712016103) (lf 3375473)) (node (lf 1269787) (lf 69823216607263) (lf 1007699) (lf 92369580261406)) (node (lf 811043) (lf 1712271) (lf 141304358887647) (lf 12214362166))) (node (node (lf 13221798021) (lf 12819243183) (lf 53332690051105) (lf 3522875)) (node (lf 14161240211) (lf 94905178124558541550665754) (lf 893035) (lf 3539321)) (node (lf 51129505521677) (lf 11806208975238779502624) (lf 8389566517) (lf 12080930868)) (node (lf 1368103) (lf 16174948497) (lf 141303956250817) (lf 131954281152576))) (node (node (lf 13356032135) (lf 62126769446929) (lf 129757942939812) (lf 3490135)) (node (lf 12147925125) (lf 68723839311917) (lf 62129856897071) (lf 85771570872336)) (node (lf 7010483411371519295630) (lf 1613957) (lf 8389615707) (lf 16643981347)) (node (lf 8486285992611741450374) (lf 1761367) (lf 3547567) (lf 131954818023496))) (node (node (lf 13490266249) (lf 12550824083) (lf 9076870068535266164902) (lf 3539297)) (node (lf 14429642887) (lf 7084401006900703232156) (lf 13577312605488510992432) (lf 10940022812)) (node (lf 53330676293649) (lf 7047094345) (lf 139105067180253) (lf 136350717116456)) (node (lf 1417379) (lf 8120885321) (lf 3195173) (lf 17046683744)))) (node (node (node (lf 1089541) (lf 1433647) (lf 53332690034719) (lf 3424565)) (node (lf 7674638256168252850316) (lf 2039991) (lf 132506789404841) (lf 3482023)) (node (lf 10404369013426501148690) (lf 106115691307167) (lf 2056439) (lf 10603749406)) (node (lf 1859747) (lf 1958111) (lf 9445881521099197104318) (lf 126456051843126))) (node (node (lf 1543626759) (lf 12819226767) (lf 12986944728738600452128) (lf 3440961)) (node (lf 29139004465157) (lf 12550824091) (lf 1941613) (lf 3391869)) (node (lf 85837127663781805736230924) (lf 1441187619047604256) (lf 16712130743) (lf 12886237248)) (node (lf 56628540153895) (lf 1761491) (lf 1157563659344281792) (lf 13422362691))) (node (node (lf 40134925950981) (lf 132503030849681) (lf 13208364209916567371846) (lf 3227993)) (node (lf 30238650327047) (lf 68723570810909) (lf 140203907735783) (lf 98965710602256)) (node (lf 8191210140627843072142) (lf 12027664485213765386246) (lf 17114833147) (lf 17046683683)) (node (lf 57727112241189) (lf 12617996332616565440534) (lf 3490067) (lf 14362083414))) (node (node (lf 24740957888517) (lf 11363716799950764785700) (lf 62129454243913) (lf 3424615)) (node (lf 118209782145171) (lf 69823350956091) (lf 141303419363565) (lf 105563585773596)) (node (lf 10805829777) (lf 1044949476249747652) (lf 1153060609606910172) (lf 105565196386356)) (node (lf 1532067) (lf 8255135771) (lf 3309863) (lf 138553901154406)))) (node (node (node (lf 2483200005) (lf 4228243495) (lf 69825364451415) (lf 3359031)) (node (lf 1543675923) (lf 1581225) (lf 16175145129) (lf 3539315)) (node (lf 102265185861787) (lf 140200551866527) (lf 2056419) (lf 126454441230366)) (node (lf 10773096719422698307588) (lf 53331750395977) (lf 141304359002353) (lf 138550679928886))) (node (node (lf 4764917767) (lf 62125695688745) (lf 15906709701) (lf 3547567)) (node (lf 10537312403) (lf 35738222026781) (lf 13429788191944845393964) (lf 3539325)) (node (lf 8117288054694580748428) (lf 17248559265) (lf 16577781975) (lf 14362001443)) (node (lf 88858040197222780681601030) (lf 14832787605) (lf 3252619) (lf 16107044931))) (node (node (lf 110510650499207) (lf 132503030800529) (lf 13208364209366475784230) (lf 3539291)) (node (lf 10256777031044682629126) (lf 139100906021021) (lf 16175194287) (lf 9664462864)) (node (lf 35736342749213) (lf 127008023060679) (lf 2072701) (lf 105564391079976)) (node (lf 10920940892388331929608) (lf 1108007568553951430) (lf 3162395) (lf 136353804124246))) (node (node (lf 94567664820356) (lf 11363716799950764670996) (lf 57731273269289) (lf 3260777)) (node (lf 118209782145159) (lf 69823350956079) (lf 8892402629997261095088) (lf 10469769244)) (node (lf 12953329821) (lf 1044949476249731208) (lf 1153060608667254972) (lf 12080382004)) (node (lf 4094042157) (lf 53332555816989) (lf 3457321) (lf 16912449643))))) (node (node (node (node (node (lf 1106053) (lf 138555109113976) (lf 1106053) (lf 1106053)) (lf 12685025453) (lf 68725718491165) (lf 3309867)) (node (lf 96217938927759) (lf 1396149973036711958) (lf 13282196226605860044872) (lf 3211631)) (node (lf 1220745) (lf 34638307647519) (lf 958563) (lf 139648446742556)) (node (lf 303139) (lf 1712327) (lf 1720444884831944766) (lf 138550545711156))) (node (node (lf 13221601413) (lf 7449468943) (lf 14967038111) (lf 3522871)) (node (lf 10134659219) (lf 1531963) (lf 132506789159081) (lf 3449251)) (node (lf 51129505521691) (lf 9371810785588751548590) (lf 1126035161941164210) (lf 11274616867)) (node (lf 11611185285) (lf 62128917192721) (lf 141304224751857) (lf 12885688384))) (node (node (lf 13355835527) (lf 35737416572945) (lf 129757943185572) (lf 3293515)) (node (lf 1482901) (lf 35738221977629) (lf 138554573168812) (lf 3473791)) (node (lf 86441664369572614550798358) (lf 1646789) (lf 140754200477928) (lf 15436374118)) (node (lf 127005875298439) (lf 14094467220) (lf 3350935) (lf 13422559304))) (node (node (lf 13490004101) (lf 3691405331) (lf 9076870068535266394278) (lf 3473761)) (node (lf 12282224791) (lf 139100905971885) (lf 62129856946225) (lf 139647641436176)) (node (lf 35736342732817) (lf 127008023044231) (lf 14020088513050138345532) (lf 126455112319016)) (node (lf 483363) (lf 9076798001593970114710) (lf 3359007) (lf 16107044960)))) (node (node (node (lf 1335431) (lf 12684992653) (lf 1826911) (lf 3211569)) (node (lf 6493974569610265067656) (lf 1499317) (lf 15638257865) (lf 3408241)) (node (lf 32437673631771) (lf 96114251527134608856825886) (lf 1007667) (lf 98966650126366)) (node (lf 1351843) (lf 1827015) (lf 9445881521099734106334) (lf 109963377180726))) (node (node (lf 7231862348606289805445) (lf 12819226791) (lf 6510338081) (lf 3162431)) (node (lf 7748434236364146507923) (lf 12819341499) (lf 909419) (lf 3187075)) (node (lf 51131384569877) (lf 1441187619047702576) (lf 17114800375) (lf 12214255651)) (node (lf 30239724216359) (lf 132505178546321) (lf 1157564759124410560) (lf 136352327729216))) (node (node (lf 7305658333200028598407) (lf 91882494582086001678942224) (lf 1892455) (lf 3539287)) (node (lf 1237015) (lf 68723839311901) (lf 69826572574767) (lf 86871082516496)) (node (lf 8191075032088930599054) (lf 1630279) (lf 8389615675) (lf 16644333688)) (node (lf 1384489) (lf 6376054807) (lf 3383707) (lf 136352864600136))) (node (node (lf 7379454313395251101828) (lf 6863008549520194945170) (lf 9076870067985174806694) (lf 3309923)) (node (lf 14429905047) (lf 9298023808194401697964) (lf 13577312605488510795824) (lf 92369446043676)) (node (lf 10625612834976808796176) (lf 5436416009) (lf 141304224653533) (lf 138549740404776)) (node (lf 1532077) (lf 8120967241) (lf 3227941) (lf 15435915366)))) (node (node (node (lf 872488965) (lf 3288719399) (lf 69825498701911) (lf 3473717)) (node (lf 7674638256168252850312) (lf 1581237) (lf 136904835915977) (lf 3539313)) (node (lf 87421711769747) (lf 140200686117039) (lf 2023651) (lf 109961766567966)) (node (lf 1351717) (lf 1826959) (lf 9445881518900173848766) (lf 12214689846))) (node (node (lf 2617368583) (lf 16040583343) (lf 1859683) (lf 3473729)) (node (lf 1243008891726479364) (lf 16845856923) (lf 68727060930637) (lf 3416479)) (node (lf 121508719730843) (lf 1441187618913386528) (lf 17114783975) (lf 1335363)) (node (lf 56627600613383) (lf 1728659) (lf 3162371) (lf 14362001475))) (node (node (lf 40134926016521) (lf 132504104607917) (lf 13208364209916567371814) (lf 3277145)) (node (lf 47830836371463) (lf 68723570745373) (lf 16175194343) (lf 100065222246416)) (node (lf 8191210140077751713934) (lf 14430052551) (lf 16980598971) (lf 17046986878)) (node (lf 10920688686960707141640) (lf 118211661586583) (lf 3178773) (lf 126458199326806))) (node (node (lf 86321394720901) (lf 11363716799950764785684) (lf 62129454243881) (lf 3457383)) (node (lf 100615985488007) (lf 35738356211759) (lf 141303419347153) (lf 10469531676)) (node (lf 12953329823) (lf 936859236700815496) (lf 1153060609606910140) (lf 12080144436)) (node (lf 102266259734690) (lf 104576584825608357357961242) (lf 3375401) (lf 139653412798566)))) (node (node (node (lf 9463472261) (lf 3154436111) (lf 69825364451359) (lf 3408183)) (node (lf 1812111379) (lf 16711688361) (lf 16712016073) (lf 3252619)) (node (lf 102265051635858) (lf 140200551833775) (lf 2056403) (lf 131951999451166)) (node (lf 10773132750418740527108) (lf 62128917192781) (lf 141304359002305) (lf 139650191573046))) (node (node (lf 10134560903) (lf 62126769446959) (lf 15906709669) (lf 3227975)) (node (lf 12147925139) (lf 68723839311931) (lf 16980517101) (lf 3359103)) (node (lf 8117414157133615939732) (lf 9445602264933595480224) (lf 16577650871) (lf 14362632278)) (node (lf 88859811084653856798556166) (lf 14161584277) (lf 3260675) (lf 16643981379))) (node (node (lf 11342520455) (lf 8855301943827497320616) (lf 135805726957799) (lf 3178845)) (node (lf 10671546515) (lf 139101174472885) (lf 17114718439) (lf 126453501706256)) (node (lf 53328528793629) (lf 118210990497927) (lf 68727732019261) (lf 11274838056)) (node (lf 10920940892388331913224) (lf 999917328870719638) (lf 3244315) (lf 138552827412566))) (node (node (lf 94568470126724) (lf 103915996881045) (lf 66528037642313) (lf 3178861)) (node (lf 7896026205551422750854) (lf 69823350956063) (lf 9445818464107209818288) (lf 126454307012636)) (node (lf 106113677893777) (lf 1486246157188956226) (lf 2089087) (lf 126455917625396)) (node (lf 7315267629) (lf 68725718605853) (lf 3522857) (lf 17046683755))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20360ae82f90661 0x203e3c883eb0f25 0xb1c2bd840b0e05 0x152c2c348118572) (w 0x7da40ac30b1027 0x161a189c313062e 0x10941ee43178a1a 0x1b04325450d8a72)) (q (w 0x116428882888c97 0x2066360861c902f 0x1ad240dc41b1029 0x6bc142481d8d6e) (w 0x6740f48309103f 0x16e42de85eb0c0a 0x208600285b70b76 0x24a411c4cb0b09))) (q (q (w 0x163a042c07f010a 0x15d2412c5190a3e 0x143c1434827897e 0x147c1e248298b0e) (w 0x984143482b8aea 0x15d2417c0d9105b 0x14e41f048318aaa 0x1afa41ac0e91067)) (q (w 0x161c35988378d82 0x20e62a584210aca 0x20ee06f80e50025 0xf7e1ef851907c9) (w 0xd241e3483d86ae 0x210640e868e907f 0x1d72421c4eb0ac2 0x20c2422c7af0546)))) (q (q (q (w 0x14542ba48478b36 0xa6414b875c9093 0xc4418a81f69097 0x1afc36086a08623) (w 0x213606383c4862b 0x2112427c6b70c65 0x166c3d848518542 0x16a43d948538b46)) (q (w 0x190a429c8531016 0xa743b648558d62 0x1c6a422c84510a2 0x1b04332485182ee) (w 0x1a6428948578d7e 0xa6c3b646998b9e 0x166c2a348598532 0x1856353861490b7))) (q (q (w 0x1e241da84291065 0x13c2419c77b0e1e 0x167c3d7485d88e6 0x214e42988071012) (w 0x217e3ae84a30f45 0x21861a384bf0889 0x1e2a431c4a30889 0x1d6a432c75d0526)) (q (w 0x2194433c291053a 0x21a62e7861090cb 0x19a2435c35d08d5 0x213c30946698cd6) (w 0x1b24334843490db 0xfd4155811490df 0xaae1ae83e2822b 0x21643ac82a30f09))))) (q (q (q (q (w 0x21662aa857687eb 0x14e4214835f07c9 0x21c61af83de87cb 0x18c2439c2fb0b0d) (w 0x206431848758d82 0xcd443cc28510ef 0x1c0c15186ee90f7 0x21fe06386f090fb)) (q (w 0x87e111821f0509 0x9ca111c26104f1 0x1424139488184c2 0x14cc3f0427384fa) (w 0x12fc2be427d8a5e 0x170e2e185da9107 0x1d622e5c5cb0bc5 0x176e4258775053a))) (q (q (w 0x191a2f1c0c70f11 0x7a41bf86070cc6 0x7a42e386089097 0x184c35b86a28c13) (w 0x221e1da83c4910b 0x20d2444c2f10669 0x215c40a48358852 0x5c40854857886a)) (q (w 0x21fe061887e9117 0x1c32446c40b0789 0x1adc309488f82e2 0x224e3a780129123) (w 0x22563b482930f2d 0x225e14982a30f35 0x22663b082a30f9d 0x1afa18dc31b03ed)))) (q (q (q (w 0x21b419b487590ea 0x227629283e29137 0x1a9244fc1710e35 0x228e31a88a18d4e) (w 0x229e19a88a58a86 0x161a454c6c10ce1 0x181c0f448ab8aa2 0x1d9415187e88c0f)) (q (w 0x38c3858012915b 0x1c62457c0e901da 0x22c6457873f1076 0x22ce1b183590f89) (w 0x112245ac8770661 0x185435c48b78052 0x1ae635386b89173 0x159245dc8b90ac9))) (q (q (w 0xd1c1e348bd880a 0x1f6c2d087e0917f 0xcdc198824905f6 0xbec124887a9183) (w 0x166c2d387e10fb6 0x25c082815490f7 0x5b40b286db0e32 0x152c3f048c382b2)) (q (w 0x12d426385630b42 0x1ad413a8197088e 0x230431985c90c26 0x21ec3ef852d0592) (w 0x7ac117822b1186 0x7243d2877b04c2 0xa8414d87630f22 0xe3c2a382a3052a)))))) (q (q (q (q (q (w 0x6b40c88393070e 0xd341e3422b809a 0x230640c86b290f7 0xcc4461c4310ac9) (w 0x187436086310d66 0x23162a582fb050a 0xbec2b288c10509 0xa6c3b948c18a96)) (q (w 0xbec14248c7852a 0x118c1b1822a9193 0xa12115c53108c2 0x1ad2465c2fb116a) (w 0x2336198884f909e 0x233e30986b70bf1 0x23462fd86a70c69 0x1c5a469c38f02a9))) (q (q (w 0x15ac1e248d586b2 0x173432748d78a4e 0xa241d8862707aa 0x40c06f826f11ae) (w 0x10bc46a88d3019e 0x6b40c8834f02ca 0x1f4a327c3e908c6 0x235619a82fb06b2)) (q (w 0xbec06788d30e49 0x1874142828905f2 0x193c46a86310b9e 0x23522e7c3e9035a) (w 0x1f4c0ac82fb10f2 0xfa40d685b10b9e 0x11141a681aa8b9f 0x1394327c4c7088e)))) (q (q (q (w 0x21e42cd85ce90f3 0x8c40f9829b08c6 0x7ac11783590f1e 0x1340c882a30392) (w 0x8ac1f485470542 0x13942308531052a 0x14b446245cf8492 0x1f4c3e888798592)) (q (w 0x234e13085a10b4e 0x98446985cf0f99 0xd6444c878f035a 0x14c42a08547052a) (w 0x1e8c11583e908c2 0xa8414d83590ef2 0x1122115c22b07d2 0x22ec13a45cf868e))) (q (q (w 0x226629682d5080a 0x134c1bf88550d0d 0x234e2aa858e9177 0x188636286a70c41) (w 0x16ea46ac587050a 0x235e00286050d3e 0x1114224820d098d 0x236e17381f691b3)) (q (w 0x1a442fdc6a70bf5 0xb6e16d88da91bb 0x236e2e486b50ac9 0x9d246fc34d11b1) (w 0x98414248e184c2 0xb7417581f691c7 0x53c159832685bb 0x171c2e2432782aa))))) (q (q (q (q (w 0x171e335864c8b8b 0x238a326c54b0ac1 0x152c2b248e585f6 0x23a618588d491cf) (w 0x1592475c54b0836 0x23342b248ed8d66 0x23c6436833091df 0x15640fb48f384ee)) (q (w 0x23d625c85628ab3 0x232a47bc4e70ac5 0x16ec00248f984c2 0x19fc25d45bb8b7a) (w 0x16f61bf86410b72 0x189a2ffc5cd0bfd 0x23ee14286278b9a 0x7a22e6c5cd0c35))) (q (q (w 0x18140f4461b91ae 0x235e28882848c0b 0x23f614282f10b31 0x15a2322c64506fd) (w 0x1a5434948ff909e 0x200a480c6670d27 0x2012481c59b0b42 0x240e481880b0b4e)) (q (w 0x161a482c4c5088d 0x16dc00249078a1e 0x1a542fe45b78b72 0x17f62aa85908b73) (w 0xf12484c2610511 0x1122485c0b107f2 0xc2c38f490d869a 0xbec28488ee921f)))) (q (q (q (w 0x1662488c54b1196 0x22d447149138642 0x33c20783e0922b 0x4fe08b813e922f) (w 0x159203cc0790129 0x184c35a82770a1e 0x1abc2ee45c98b92 0x184e1a383c28bbb)) (q (w 0x9ac05e8117015d 0x18c048426b876e 0x1ad636085f68123 0xbe4471461d8c3a) (w 0x23c647882749233 0x149a48dc3b507c1 0x158a15ac2b7056a 0x198215bc4b905a6))) (q (q (w 0x242330c37f10aa 0xac4177485580ee 0x2476123833685df 0x247e19a88770515) (w 0x248629884610a8d 0x1fb2491c5310a8d 0xa6c3c449258456 0x237646e81dc924f)) (q (w 0xa6c0e781910c9d 0x64414a81c903d6 0x166c2318461009a 0x248449285a1039e) (w 0x11861da83c6809b 0x13411585411159 0x108417f8586809b 0x193e265858288c7))))))) (q (q (q (q (q (q (w 0x44608781111095 0x11aa490c6a70d89 0x2496298848d0876 0x14fc07a83b907c5) (w 0x3d607a88929253 0x1a42495c4d11095 0x1074425492d8d4e 0x12e41818309125f)) (q (w 0x13b42c285830706 0x1a9c34686c509e2 0x116c33886750d82 0x24c6265854b036a) (w 0x115240ac4211029 0x127c3e949338a16 0x1afe43486be926b 0x19da434c9210ce9))) (q (q (w 0x248622c86778d2a 0xf1a338c6b50ce1 0x1ae435246b58882 0x1f2249bc5650d73) (w 0x112a49cc48508f6 0x12fc2bb493b896a 0x24fe021846a927b 0x13ca4a0c0c7078d)) (q (w 0x11ba4a1c5611082 0xed44a0446f8a7a 0x17162e28004928b 0x4c409a80710221) (w 0x14f4235407182b6 0x116a4a3c43b0916 0xbfc41c494986a2 0xc6e18f831a9073)))) (q (q (q (w 0x162218fc4c90b21 0x132c199894b90ea 0x1a9649686a48667 0x26004800701fd) (w 0x13b207fc2490665 0x91c370492d8996 0x18f431d46e18492 0x25362ac85908c77)) (q (w 0x7da33ac6a70ce9 0x1192353c2e305b2 0x8c1e3494f8876 0x1b6412587ac92a3) (w 0x25562a5858492a7 0x165c2c984db0ab1 0xd1c21d88d892af 0x121424087cc92b3))) (q (q (w 0x15d428e844a92b7 0x165428a859692bb 0x72e0c881ca8b2b 0x722137c19304dd) (w 0x6440e641c98322 0x6ae0c781aa839b 0x12f22cbc5330a8d 0x12b425d44bd895a)) (q (w 0x6f60c481bc8977 0xd520dfc189037d 0x12bc26943558682 0x10e6258843889a7) (w 0x67a0cec1870339 0x14ac111419f830e 0xf9607c83e48447 0x24aa42ac17b10a9))))) (q (q (q (q (w 0x11dc498492b895e 0x20860c388209263 0x122e0c5c10009 0x175405240058b7e) (w 0x16fe30081e8814b 0x80a0f4c60303d1 0x183411442038c16 0x175631482ac8453)) (q (w 0xab2300c62b0559 0x19041bf42ad8c5a 0x182e321837e8c07 0xdfa306c64706fd) (w 0x196c1fb437f8c92 0xfde32e83f68c53 0x144a21cc66f0871 0x1a74289462b8d36))) (q (q (w 0x179e36085e68a27 0x18022eac6c10ba9 0x1adc31446018d6e 0x18ae35b862a8c53) (w 0x8a2101c6950405 0x19ac05242298d2a 0x179631e85e4814b 0x18ba156c63d0559)) (q (w 0x1abc342462d8d5e 0x16fe35785be8c5f 0x17b2301c6af0c05 0x1ac40f445ed8d62) (w 0x182e358860a83d3 0x18fa2f7c69f0bdd 0x1a7c32a463d8d3e 0x1906345867c8c7f)))) (q (q (q (w 0x1782002c68b0009 0x198c2e045e18cc6 0x1836331860c8b83 0x4a321c1850025) (w 0x65400946478e6e 0x10e60c684388c93 0x4a32ac7290025 0x1cd4009465b8e76)) (q (w 0x198e3a980128cbb 0x4a335c7570025 0x1cfc009466f8e96 0x1a1639880128cfb) (w 0x4a345c7470025 0x1cb400946958e86 0x1a7637680128d37 0x15a2042c0070109))) (q (q (w 0xf1c1fc85231276 0x229419b469f8796 0x20bc43b832c8d5f 0xb24382432d85f2) (w 0x98c30d46b1858e 0x9dc0cd86b784ca 0x38444946c184e6 0x36414346ed81d6)) (q (w 0x189c143473185f2 0x98418588150d96 0x8442bc473581b2 0x20be185882e902b) (w 0x9842a1888504ed 0x24ee4518330910b 0x150a4afc2c70d5d 0x258617f893b9276)))))) (q (q (q (q (q (w 0x258e05d80c50ca9 0x125624a84d509f5 0x25963c184cb0efd 0x259e17f82f90f3d) (w 0x2032453c24d114d 0xb3c37848a5914a 0xb1c19649698592 0x3ac070869a865b)) (q (w 0x1a9635284f281c3 0x119c26081c10ab1 0x14dc26a84950b22 0x15f20e0c49d0876) (w 0x23440ec45598816 0x8b411a808e92d7 0x6c40db861a846b 0x25be2aa859292db))) (q (q (w 0xdfa455c4131155 0x92419b4971873e 0x6240c381d892e7 0xee407980ae92eb) (w 0x183434084bc92ef 0x25e613382868d03 0x11624bdc53912dd 0x106c2c4497d836a)) (q (w 0xd6c1bb497f8616 0x103c06788289303 0x14324c1c3dd07c6 0x143c142498586ae) (w 0x26260d98288930f 0x20a2438c0f910e1 0x19b43328627106e 0x12cc2b187fc9053)))) (q (q (q (w 0x2c41e2498b895a 0x263e2598560931b 0x15924c8c42707bd 0x14e42cc49938a9e) (w 0x3cc07c8892932b 0x3d607e80f4932f 0x266610c821b0b09 0x26624cdc59f10b1)) (q (w 0x261e10c8217130e 0x267629e835d07b9 0x25ba4cfc59d11a5 0x16744bd49a18642) (w 0x268e288845892f7 0x263a10cc2190509 0x61c0ed498f895a 0xafc4c949a58312))) (q (q (w 0xec01e8458934f 0x26ae17882849353 0x148614085210af1 0x26b617a85530b0d) (w 0x4a4d7c35d08c9 0x740ed49b1805a 0x26d61da82aa9367 0xf7a4d8c18f1361)) (q (w 0x33c4dbc34f081e 0x26ee2a985849373 0xcfa4dec6770d51 0xc640b9895704ae) (w 0xc4c2c849bf8b4a 0x8ec12086069383 0xcd446881dc9387 0x14fc07a83e091a3))))) (q (q (q (q (w 0xd7c07e83e281eb 0xed44c249c58a7e 0x271e31d8330930b 0xcc24d6c9ad1095) (w 0x252c19a49c98c6a 0x272e2ab857a9297 0x26424e6c8690b11 0x143c43949cf932e)) (q (w 0x274640c8837050e 0x274e2d2831312ad 0x95c12983131299 0x5e419f494d8b4a) (w 0x26761da899c93ab 0x275e067834f07bd 0x233617d88cd11cd 0x15da2abc5570aed))) (q (q (w 0x27660fb82db0986 0x23ba4edc6270cf1 0x1832477c405059e 0x10a438b49dd8826) (w 0x10a438a49df8fa6 0x166c42c49e18f86 0x95c12981f693c7 0xf9c291846a84af)) (q (w 0x18c440c828693cb 0x2406480843493cf 0x106c4e849e989e6 0x23fc19b49eb85f2) (w 0x274247fc2cd0972 0x8cc0e449d185f6 0xdd20e4c46b08ca 0xcd2119c37b0046)))) (q (q (q (w 0x27b617d89d10c62 0x27be17c81b5123d 0x4a4f8c1b511a1 0x152c2c149f38772) (w 0x106c17f894a93eb 0x14bc2d0854693ef 0x27ee1e0828093f3 0x27f617b81b90509)) (q (w 0x119a4ffc1bb0511 0x15fc026c465009a 0xb242b14a018a5e 0x2a605481209407) (w 0x25404b801f00fd 0x28161d08434803f 0x210e265854b1085 0x17f2503c62b0d85))) (q (q (w 0x103c2c34a098a76 0x283626083129417 0x253629b84d51299 0x24fa507c3910b1d) (w 0xe94369493f8082 0x284e07783e09423 0x204c2a588db0d85 0x13ca46dc40505aa)) (q (w 0x1840094a15874e 0x28661c783e0942f 0x14cc1dc8a1b87c6 0x287e2658588943b) (w 0x1d9a510c2ff0836 0xf22511c76108f2 0x8ac2334a258886 0x10ec223422b88ca)))))))) (q (q (q (q (q (q (q (w 0x123421d8444944f 0x28ae1da83e29453 0x1952516c3470795 0x8aa066c0cd017e) (w 0x28be298848d0876 0x3f45154a318ece 0x6240c5828481fb 0x28d640c86a09467)) (q (w 0xf1251bc43b0a4d 0x151a015c3c30056 0xfa43da4a39893e 0xcbc47b85849477) (w 0x1a6431986c30d66 0xd0c13082c90c56 0x23de17d854b068a 0x165251ec4c9145d))) (q (q (w 0xd241e544db89b6 0xd1c3da4a3f8192 0x290e1f587b69483 0x23b2522c3b51069) (w 0xd0c13082c90d32 0xed445f48ed868a 0x29261f687b4948f 0x292e085806d0549)) (q (w 0xf8a526c3ef0f71 0x1a8c2a14a4f8a7a 0x294e10681aa94a3 0xaaa52ac3470d3d) (w 0xd044be42ab8a7a 0x10ac2ca4a57868a 0x15ea52dc4d914b3 0xb8c2bb4a5d8816)))) (q (q (q (w 0x67252fc4c50aaa 0x10ec2e74a618bde 0x299624c87bc94c7 0x27e2533c53307c1) (w 0xa843d04a69894a 0x29b6250875e94d7 0x286a537c4971245 0x10344434a718a66)) (q (w 0x29d620683c494e7 0x299a53bc3630a19 0xa6c3bb4a79884a 0x29f623e8a5694f7) (w 0xcd253fc9e70661 0x6d448c4a81848e 0xa6c3af87a10eee 0x2462541c2a30542))) (q (q (w 0x22d617c82c9116a 0x21ca542c4c908a9 0x152c5038a878a96 0x208c4348454940f) (w 0x21a61a283410996 0x2a2629884930a8d 0x1eda491c48d1245 0x1eea545c5470a66)) (q (w 0x12c1f04a8d891a 0xd941f14a8f87ba 0xd941ef4a9181da 0xcd2549c0f906cb) (w 0x2a3a54ac2f902ca 0x21a254bc533076a 0x14cc548486988ee 0x2a6e151875e9533))))) (q (q (q (q (w 0xf7a54ec39508c9 0x12454fc37b0712 0x2a741ef4aa18082 0x14cc1b3846b0092) (w 0x2a8e25f8446953b 0x23da552c4971475 0x10f42a348f78a5a 0x189c4644aa78a32)) (q (w 0x21a422e850f0cf2 0x6d41a283410996 0x21843de445d85f6 0x1e84151875f08ba) (w 0x145c29787c30542 0x105c54348618a8e 0x984296827690d3 0x2aae05882769553))) (q (q (w 0x98429682c90d3e 0x1f0414d8777068e 0x2abe1638276955b 0xed4558c0c31119) (w 0xcf619e810a9567 0xde255ac2d504ed 0x26f422a4ab786c2 0x3b41b24ab98a86)) (q (w 0x2aee130827686cb 0x184a55ec25b0a05 0xed44264abf876a 0x2b060638a2c909b) (w 0x155a561c3b70789 0x1a842a14557897e 0x2b1e0338012958b 0x150a564c213098d)))) (q (q (q (w 0xedc45f49bd937a 0x2b3617d832e9597 0x2b3e1c4838b0b29 0xdd2568c35906e9) (w 0x152c4764ad3868e 0x2b5612489ec91db 0xa1a47ac2cd11e9 0x1e8256bc26105f6)) (q (w 0x14c451b4ad988ba 0x1d7c53e8a8c95b7 0x29f633b878d0546 0x125c3af8a570f75) (w 0x19dc53e87b50952 0x2782254c4710f1a 0x299c3d08a8308ba 0xfa43db82a1076a))) (q (q (w 0x188c0da8289019e 0x1ee424f87b50952 0x1e3414d877704c2 0x1ee2254ca6d151a) (w 0x2b643dd49e19476 0x14bc29882a10f86 0x1d7c3c684a90a8e 0x92427844a98546)) (q (w 0x10cc34984ee94af 0x16244a584b50d8e 0x28bc1a384c91452 0x11743dd83e90f6a) (w 0x105c151875f0492 0x1ee415087a105f6 0xb2413a4a6d8f1a 0x1ed41a388d894fb)))))) (q (q (q (q (q (w 0x1394552843b07d2 0x29b43e1859b0f72 0x65c5564a8d8952 0x17fc2e6881d03b2) (w 0x11dc22c86790ce6 0xa8c3af8249036a 0x1e843c683450682 0x29b43e1859b0542)) (q (w 0x28ec54687bb0952 0x2a840e44a3b8f72 0xee41554a6d924a 0xd742998a6c951b) (w 0x2a8621d8a6d892e 0x206441b83631305 0xb1c0b583310c62 0x14cc3dc8ab30dee))) (q (q (w 0xbec51d87b7076a 0x16a43d0859b0f86 0x2a6a4c1c78d0952 0x1f0c4c187bb08ba) (w 0x12a42d4859b0f42 0x2064541445d8f1a 0x59417c83310c62 0x1edc3dc8a450e2a)) (q (w 0x1f04164878d1476 0x139422e83290b62 0x191a38aca6b0952 0x2a3c51b80ab11be) (w 0x28bc2c6858b14ce 0xa842d885450876 0xed422e87150f76 0x14cc25484e50f72)))) (q (q (q (w 0x2ae53d8a3b0f6e 0x16843d088ed0f85 0x2aac443445d8b5a 0x117428983f90b9a) (w 0x1f042a582c90a5a 0x16b42d387c30f42 0x1ddc130859713f2 0x1e341a283430536)) (q (w 0x12a605587bd094a 0xd141a18417140d 0x14b43c682610f72 0xd0c53487c28687) (w 0x12a43db80ab0f7a 0x14c43dd434394f6 0x12943c6854710c2 0x1f0405587bd0b4e))) (q (q (w 0x29921a1ca6b0686 0x30c44344a98156 0xfe420286f70a27 0xa6c3bb852d08ba) (w 0x169c3e087b90f1a 0x1eda055c0ab0f7a 0x1ed43dc80ab07d2 0xd0c4f040ab8686)) (q (w 0x2ae25480ab1516 0x2b4a1a1c3a90a01 0x11761ab83a90936 0x1eda254c16b0661) (w 0xe241bb4501948e 0x3b41ef80610b17 0x2ec1e080130def 0x1edc2808357018a))))) (q (q (q (q (w 0x1cdc1f783eb0f6a 0xf0605587bf0f72 0x1efa280c0c510f5 0x1e360558715949a) (w 0x1e343da83c1157d 0x2ac3df87b91486 0xf0606782888157 0xd5c4948a1706f1)) (q (w 0xde23c6c0ab0e6e 0x21861be87c1870e 0x246a3c6c78d00ce 0x1c52476c53f01de) (w 0x1e343da80ab052a 0x1e3629184448e2b 0x148c2248a530889 0x260e1f587b89253))) (q (q (w 0x1edc05582950f7e 0x2ec56547158e2a 0x281e1da8a1a93c3 0x28ee0778a378a7e) (w 0x22242cc4a438156 0xf1c085851f02b2 0x14ec32380c5071e 0x1e841b9835b0156)) (q (w 0x1324356863b0522 0x150c35088a908aa 0x1efc14787770a56 0xd0423880ab052a) (w 0xdda1b9c3450f76 0x2936030804f071a 0x14940ac88890519 0x19c06283c70216)))) (q (q (q (w 0x14ec1b98a4d0c8e 0x11540d684cb0f86 0x1a8431d88a908b2 0x1eec12485430d5a) (w 0x126c24789e10f7a 0x1c5423883450682 0xa4c3af82910f42 0x1efc14787770a56)) (q (w 0xcba1a0c0ab052a 0xd04524437385e2 0xa543df8a430f6e 0x260c3db43418156) (w 0xa543df834101de 0x14fc14643418156 0x1ee41f78a408c8f 0xa543df43418682))) (q (q (w 0x246a1a0c0ab0682 0x82c0d547158a7e 0x1dde29d89128ebf 0xf7c1f0836713e5) (w 0x27430d47a18a7a 0xa144fe828905e6 0xe141f9837e8c37 0x1ef629e89b48f77)) (q (w 0x8243e1c02d0355 0x244e2238889888a 0x115422c82210379 0x5b40b286ce837b) (w 0x26d628482869307 0xb760fb82dd1395 0x1fc2159c2b3023d 0x28224e5c47908fe))))))) (q (q (q (q (q (q (w 0xabc0fb49f38636 0x28262bc85750422 0x158c00e85c50f75 0x1eee13a856504ee) (w 0x222a35bc6b704ed 0xacc0a7488b81ca 0x152c16a88bc8567 0x29061698564917b)) (q (w 0x17bc06d89890339 0x17be30386050b82 0xb4c13a82010ad1 0x25d2521c81d1122) (w 0xd4412484590ce2 0x123424c87450e92 0x19c60c6818908e2 0x29260c3818b14f9))) (q (q (w 0x246a526c2950e5d 0x105c39e8a538a66 0x1cbc17d88d5081e 0x1ccc0c58189052a) (w 0x5640854a658a96 0x18c40eb833500a2 0xbec31188190b72 0x1c9c39782491192)) (q (w 0x62c0c482a3052a 0x1a43934a67830e 0x29ae12682490da2 0x1d2439980b114cd) (w 0xa8453287510b4e 0xb2444d8a4894cb 0x75c4678a489137 0xa8c39587270a5a)))) (q (q (q (w 0x299e0c381890536 0xa84399805114d6 0x166c3a885a10e92 0x226a535ca650eaa) (w 0x56414d872b0a5a 0x226e15087330216 0x226c12482a30e4d 0x166c3a4875114d6)) (q (w 0x1ccc53287550b42 0x226e3a080b10542 0x1d12532c631065d 0x1d241bc84cb092e) (w 0x1ce42d3834f0692 0x16241f4875107aa 0xbec20b8813062e 0x29262968a4894d7))) (q (q (w 0x292453dc29b0e55 0x29ac3aa859b0ea2 0x187c44882a10e66 0x189c36586250b8e) (w 0x1d040c581890512 0x394397873d0c86 0x33c07380e901be 0x59456a4105820a)) (q (w 0x1d543a087490836 0x29243a8859b0b4e 0xbe4145861f1122 0xa8c14a87270e5e) (w 0x33c08287090312 0x226c53d82a10e66 0x6241a88458820b 0x126c39c45c7831a))))) (q (q (q (q (w 0x29ae26584569137 0x29ee167815d1275 0x29f62dc86a90a85 0x2a0e1e383470e71) (w 0x1ce2545c15d0661 0x152c3aa4a9b948e 0x2aae1248974954b 0x1cf2556c8191589)) (q (w 0x171c39c4ac58b2e 0x171e24984a50e8a 0x132c17885fd0ea9 0x2b4e22b8a330992) (w 0x1cf439c83471289 0x2b563a083eb07de 0x2b6626a85370bf9 0x2b5614d8ad50e99))) (q (q (w 0x1c9a56ec3b90c85 0x10ec4d74aab9556 0x27364e68456935f 0x289a56fc6210b09) (w 0x6245354ae1896a 0xfb43a64a6b831a 0x2b961f7874095c7 0x6240288a7d03b5)) (q (w 0xb543754a7d830e 0x62c05880c304f6 0x2b54395852d030e 0x2b8a13dc8911506) (w 0x9ec52487330542 0x14b431583b11122 0x62c0c68ad50e56 0x2b54524872a84f7)))) (q (q (q (w 0x2b8e1a383c89507 0x7060e08a0d0929 0x96c2d284d90685 0xd84235434388e2) (w 0x173c0d18643038a 0xd0c3a484730e8a 0x11c428c8523076e 0x22fc05882788687)) (q (w 0x62c54187330686 0x2b54395852d030e 0x1cca1a1c54b0eaa 0xd0c3a6829f1506) (w 0xd0e2d18546853f 0x16944e044958a5e 0xd1c21d84450982 0x1d143a4853709aa))) (q (q (w 0x12543a6847b0902 0xa7c3938a830e66 0x152c3aa8549030a 0x16940e0429f88e2) (w 0x1c9c3a48733129a 0x121423f8a830e8a 0xd0a0c2c18508f2 0x1cca0e0c52f08e2)) (q (w 0x6143a681c11492 0x2b54395829f0e72 0x2a0a0c2c54b0eaa 0xa8439941c19122) (w 0xc3a1a1c1c1053f 0x18b4519828901b2 0x2dc14885d70e5e 0xb542a186ad0c4e)))))) (q (q (q (q (q (w 0x62c0c4827904ea 0x7940c380030002 0x2b54395852d03ce 0x2a0c39981850a96) (w 0x224413d83430e9a 0x27e423885c68003 0x1d040b586ea8007 0x564028810b0186)) (q (w 0x1d24124833714ce 0xb2415187270006 0x1d02001cad50e56 0xc0c2c74d07d6) (w 0x1cac39988e50eaa 0x33c339863315aa 0x430f872f0512 0x150a001c18b0312))) (q (q (w 0x14b42a141e58902 0x42a0f3cad50e56 0x13040d580c50042 0x10ec1a385cf088a) (w 0x121423d87390e8a 0x7943a481e708e2 0xa840bb87270e9a 0x33c3848003053a)) (q (w 0x624397828901b2 0x2b54395852d0316 0x600086a30c3e 0x600082950309) (w 0x1ce2001c4d51401 0x102c37541e78ce2 0x9d415c82c70af2 0x187c46a88910a0a)))) (q (q (q (w 0x1d5420b88c905f6 0x145429a852f0e5e 0x1cac0c3818b0312 0x1d04000875115aa) (w 0x9ee2a382a10e66 0x2354448850504f1 0x62446482fb0c3e 0x2b5439581870316)) (q (w 0x1d5420b8105149a 0x43a8827b0b36 0x615087330e82 0x127c0f3427b8942) (w 0x9ec393829f0002 0x79e4488a508003 0x190a13dc39512dd 0x612187c0c50176))) (q (q (w 0x124c00140018002 0x152c35e85648007 0xd0e1fc8512830b 0x226435e86eb11ce) (w 0xb24524854b0b9a 0x1d443a087550a5a 0x61c0c585a70b42 0x2b5439580010e7a)) (q (w 0x125424c8596892b 0x2b1224ac0010e7a 0x125439985ad0002 0x2b4c39744958932) (w 0x9cc14a8745020a 0x20644548617091a 0xb1c4ba85f70b72 0x1c9c15087330492))))) (q (q (q (q (w 0x62455886eb0942 0x2b54395818d030e 0xed424a87490a66 0x130623880010e7a) (w 0x7042fc84a11555 0x1d4423884950e92 0x1baa0e0c29f0982 0x9cc3a882c71562)) (q (w 0x2b5439581871506 0xa7e000873d076a 0x11dc39c8aa10e89 0x185c2dc89750906) (w 0x4143938249053e 0xa8415182950e66 0x439e81c10b2e 0xde2082c4950e92))) (q (q (w 0xa7e1a581c180ce 0xf7a24ac0e31519 0x190c07684c1872a 0xd74232829f092a) (w 0x439e853d0876 0xd7c0308a9e8a6b 0x168e000873d01da 0x1cac29589bd14d5)) (q (w 0x4143a6847315aa 0x1d3429589bc8b5b 0x171e56a872b020a 0xd3c14f8add07c5) (w 0x6340c485c708b2 0x168c082874d08e6 0x1d142d687550a72 0x171e000873d0a6a)))) (q (q (q (w 0xa7c311834f1241 0x38c39786430512 0x168c2e380cf01de 0x62429a874508e6) (w 0x439e818d0316 0x1cba14fc1050e9a 0x62406780ef0512 0x168e000873d0316)) (q (w 0x171e08283ef0e99 0x1d32316c52b0a85 0x1ce4338c10515ca 0x140a14fc749053e) (w 0x1ce2490c4fb0716 0x4143a684850a6a 0x1d342958aac8a6b 0x253656a872b020a))) (q (q (w 0x1c240bb8a7d0215 0x2b643aa896f8616 0x14ac4a68a3305e2 0x4143a68ad50e56) (w 0x79e0f38278929b 0x62c29a894d0162 0x2b54395852b030e 0x1d34148872f053e)) (q (w 0xa74393494d820a 0x62c0f3494d929a 0x2b54395852b030e 0x17f20f3c1050e9a) (w 0x14ac4b7497589b2 0x1d3423d8ad50e56 0x14e44ba496f820a 0x1cf4178896f0eaa))))))))) (q (q (q (q (q (q (q (q (w 0x11ec0f380b10002 0x238a0f3c1050e9a 0x11ec0f3896f955a 0x25343a2829d0e4e) (w 0x14ac0c482910e5e 0x2b5439581050e9a 0x2acc37541e7853e 0x62c13a82c7129b)) (q (w 0x14ac000873d030e 0x2b5439581050e9a 0x1bac16384a892eb 0x2b5439583b51562) (w 0x18cc3a080010e7a 0x79c39989751122 0x4212873c92eb 0xbfc2138708937b))) (q (q (w 0x439e89bd0eaa 0x1c260f3873312ea 0x1d5417d87150e5d 0x25d4178870912f6) (w 0x439e81e70e66 0xed441f41e7853e 0x1cf43a083ef0e72 0x224413c80b10002)) (q (w 0x62c082874d0a56 0x187c0c38ad50e56 0x3b407185a30c86 0x79e000873d03ce) (w 0x79c338848f0e71 0x1324212858e853f 0x62435088a908ae 0x14e40f38471031a)))) (q (q (q (w 0x150c2aa80010e7a 0x11c456a872b0a56 0x1d54082874d03ce 0x1d2414f87450b5a) (w 0x79c2e3889a831b 0x6363a08751031a 0xed40f3c0c3117d 0x1cf41f78739053f)) (q (w 0x16b6082874d0002 0x29d22e3c9850e71 0x16b43754643818a 0x1cac0c3818b1132) (w 0x171c39e45ad95aa 0x4143a683ef0002 0x1d040c685ad154a 0x4523873c831b))) (q (q (w 0xb1c4a687508b5b 0x62c30882751506 0x14ac000873d030e 0x4143a68ad50e56) (w 0x1cba2e3c29d0e66 0x171c40c88c90526 0xa74399818b0312 0x16b41af830e8b8f)) (q (w 0x33c1f783e30e72 0x62430888190512 0x171c3aa85390316 0x4143a682930e5e) (w 0x626000873d076a 0x61c13c80b10b59 0x2b54395818b0a56 0x626082874d0312))))) (q (q (q (q (w 0x1d040c483ef0e71 0x1d120c4c1050e9a 0x1d34238847b0a6a 0xc3e0c48727020a) (w 0x1ccc0bd82c70dd5 0x1b442d1833d0216 0x14413a862700ae 0x9e405885ff134a)) (q (w 0x6342a186ad0b9a 0x1d3429581890e4e 0x2b54395818b020a 0x9e40588a9b030e) (w 0x62c2a186ad0b9a 0x14ac000873d030e 0x2b5439581050e9a 0xd1421c4001861e))) (q (q (w 0x61e2cf8a5e820b 0x8aa0c4c59d15b1 0xed453c418b8a62 0x3f629f80fc831b) (w 0x22f2115c15d0659 0x12b434042798a5a 0xcb60b588ee861f 0x257a1a2c16513ed)) (q (w 0x91447f44398a56 0x11a428b846c8a6b 0x11b6295888488d3 0x28922d1c52d11b5) (w 0x15e42be85210a3e 0x32e06582e90816 0x140a174c9391445 0x268212cc4c304b2)))) (q (q (q (w 0x235c22b45218a76 0x171e1a884548b5b 0x19c607680e30cd5 0x5540ab8171023d) (w 0x34c13382888d03 0xfac1f787c48da3 0x1c2613088788dd7 0x13c238ac59b11a5)) (q (w 0xcba393c2170442 0xbec130872b93ce 0xa1401d80dc8e5f 0x10c1ef4733850e) (w 0xc542a14739807e 0x154420e8582862b 0x1546000892e883b 0xf222c1c63b065d))) (q (q (w 0x169c2a3473d8a46 0x408847418a66 0x1c600080708223 0x24aa3a2c0011261) (w 0x436047498002 0x1d36000896c8d83 0x122dbc0010b6d 0x42e240058002)) (q (w 0x16ee00085ba8b8b 0x181a2e0c0010b81 0x430446078002 0x181600086048c13) (w 0x7a22dfc0010b7d 0x44d641e98002 0x1d56000884a8ea3 0x186a425c0011385)))))) (q (q (q (q (q (w 0x435b461b8002 0x1eee00087ba8d6f 0x1952000c0010bdd 0x100c21a45ef817a) (w 0x221655986fe90f3 0xcce19984910fe5 0xcce199849d1001 0x1414483816511e5)) (q (w 0x226e17f841b0b0e 0xfa41fc88870fb9 0x1b8c3e783a5086a 0xb7245ec06900da) (w 0x42c21a818307f2 0x1b8c22383a1032a 0xdfc12e8251097e 0xccc26581e11002))) (q (q (w 0x17d40fc81fb037e 0x16ec2e085c50c0a 0x27406a81ad0442 0x225c4e888e5019e) (w 0x50c1948807117a 0x22ac4098589095e 0x2c420d85870aa6 0x206400e8197039e)) (q (w 0xcc431c86690c62 0xd040b282ff1136 0x17042fa81be8307 0x354110845103c3) (w 0x106c4e888e5013a 0x291c3c742519032 0xfbc149825d901e 0xd040c1854304a2)))) (q (q (q (w 0x106c2c385050b12 0x18c400e81cf0162 0x226c19886351142 0x17120c1c16505fe) (w 0x2cc0a38149006a 0x9d216ec0b50252 0x161c28281830c2a 0x272417f841b120e)) (q (w 0x1d6a0c1c2ff02ca 0xfac12887631476 0x9461a0876d0a86 0xcce29f83b51431) (w 0x18563e28a630fad 0xcce1da833307c5 0x18540778a370c29 0xfbc12e847107de))) (q (q (w 0xfac23d81d511c6 0x26ba0eac1970a86 0x132c400425d891e 0x173c247849b0fe6) (w 0xfa43e788bf0a46 0x27406a88208c2b 0x1f7451d879b13a2 0x9440cc81d50c2a)) (q (w 0x162425789070682 0x106c2c385530a0a 0x18c440c80b105fe 0x740cb86351142) (w 0xcc4319889104ea 0x141448381650306 0x226c17f841b0b0e 0x7562e086068307))))) (q (q (q (q (w 0x21e2128c49f0e81 0x20408983f1074a 0x174c2ef86450cb2 0x195a1d2c5bb0b8a) (w 0x177e1f884890c82 0xe7c1f8863f0c89 0xa8c518439f8746 0xa8c14a875a8c2b)) (q (w 0x27404f81468cb3 0x44c2ee85d6813f 0x66432c4113816e 0x161c2a984af0b7e) (w 0x16240b2814b044e 0x18522dfc41b05fe 0xdc08884590332 0xe941b6839d06d6))) (q (q (w 0x150425784c907e2 0xe840404037844e 0xe42dd85d30c8a 0x16fc328803707aa) (w 0x89c0898129086a 0xc5c4f581470296 0x192c00e850b095e 0x179c0b2809f1152)) (q (w 0x161c2a985891156 0x6f201bc2ff0836 0x181426981990912 0x77201cc689095e) (w 0x17ac040c19d090e 0x134410d82210cf6 0xe8402c803903c6 0x174425789710c8a)))) (q (q (q (w 0x100c32240398cf6 0x17142fa8039086a 0xf4406b85bb0b82 0x12bc483873107d2) (w 0x154c28588ab0b12 0x27c2eb80b70b0e 0x7417f841b02ca 0x100c16e837e8073)) (q (w 0x234430a4111895e 0x26a401d84d30436 0x191430585bb0d0e 0xe7c1b6839d06de) (w 0xe41f88111086a 0x13242eb8651016e 0x742a0850b095e 0x27c2c488ab0b0e))) (q (q (w 0xe617f841b02ca 0x78c268821b0101 0x6642ef89a88103 0x1904040860509a6) (w 0x194c32b863f0bda 0xe7c301839d07e2 0x5240898129086a 0x35c01d8033006a)) (q (w 0xdc01c862f0b6e 0x742a0850b095e 0x20640b2809f1152 0x154c2c488ab0bce) (w 0xd0417f841b0b0e 0x18d431c85fb0cd2 0xbfc0b283310c62 0x59447881831136))))))) (q (q (q (q (q (q (w 0x106c2c38505120e 0xd4c22c403585fe 0xe60778332806f 0xbfc01a89c70d95) (w 0x16dc2e8403582ca 0x6742e085f08103 0x35e2978714813f 0x1622088c3a309e1)) (q (w 0x14c43fb4113882e 0x8440a041478a5e 0x2b408f41498426 0x3b439c810a815b) (w 0x9dc00e809e823f 0x7cc176409f84ea 0xc6c2cc414b83d6 0xa1c43b880c8307))) (q (q (w 0x3141e5419d85f2 0x122c23341bd8692 0x8860da88e28423 0x150a113c54b1045) (w 0x1d5216ec54b126e 0x14dc2c843178972 0x111c3e184448637 0x3640b289ec8667)) (q (w 0x2e40094353882e 0x2e60bd810b0182 0xdb641b89070509 0xe7635686a10c4e) (w 0x216a1cfc3d30515 0xb1430443a58a5e 0x21b419743d38576 0x121e035837a87e3)))) (q (q (q (w 0x122613182650e99 0x189c0da89a31191 0x134e35088a90d5a 0x112a02cc08100b1) (w 0x141446a4081869a 0x16fe1ce85430a12 0x189c1cf45d1881e 0xbec35684d3073a)) (q (w 0xd1c1bb439f836a 0x177626687548ba7 0x177e40c824914c9 0x27a2f3c54b0ac5) (w 0x88413b8287013a 0x239447a81bb04c2 0x189c2a5852d0592 0x1b0c40e86cb0b9a))) (q (q (w 0x9ca2f5c2fb044e 0xbec4f845ed832e 0x89c43a832e8beb 0x18560cb844a8c17) (w 0x9d2317c0290355 0xbd44dd463f84c6 0x18140d985ba8c83 0x97629e825c8ca3)) (q (w 0x1582329c249065d 0x1d5232bc54d07e6 0x152c327465983fa 0x14a418a88128cf7) (w 0x17ce0f485f28d0f 0x12dc2b0838109d5 0x1aa434986a3103a 0x6fe2f981be8703))))) (q (q (q (q (w 0xcc22b0c9331045 0x142c22b45f382ce 0x1b0e265864f0d13 0x16ea38ac3fb0ea9) (w 0x298430247c381b6 0x8741128456901f 0x216e0e88274844b 0x189c2e6832f11c6)) (q (w 0x142ec486d8c76 0x5b454047338e66 0x225e27587f890f3 0x255a44dc24903b9) (w 0x26ca45ec9bf05c2 0x740ef48d78032 0x19343fe40198032 0xb1413947fd895a))) (q (q (w 0x66441048db8332 0x1314225482184c2 0x23d6041804e91df 0x1812082c1050d31) (w 0x12f234cc243047a 0x126c22648ff870a 0xb0c31f492b897e 0x24be2b9844a8c7f)) (q (w 0x2572498c59d0fcd 0x12fc44182b90bda 0x5541cc85988bdb 0x25362d587a6926f) (w 0x115a012c0250ebd 0x167c3d3475f8e9a 0x9ca4afc7ed12af 0x2924b6c19905a2)))) (q (q (q (w 0x135410840a581a6 0x116a108c5370876 0x132c0824537836a 0x34c4bc41058b02) (w 0x25c626281aa8b03 0xcc24bac24909e5 0x67a097c12f0256 0x8e40ec419f8402)) (q (w 0x1a642784979832e 0x25ee14787928d33 0x1f9a4d0c2f70c0d 0xc8c26d49a38b4a) (w 0x269619181f689b7 0x39404682b302a9 0x26b616485688567 0xcba4d7c50f04e9))) (q (q (w 0x27e13a809f03f6 0x26ce15d82c50c0d 0x5524d7c9af0ac9 0xc8c2ca49bd8732) (w 0x270644f86fc937f 0x1b360b881750d99 0x1b34374817b0d9d 0x1b3e44786ee8d9b)) (q (w 0x238a447c38f141d 0x8242be49c385e2 0x1f9c4988826938f 0x133427849318aaa) (w 0x274617881549393 0x3c607880f70d29 0xcba07bc20104e9 0xe4423349e79332)))))) (q (q (q (q (q (w 0x37c072889293d7 0x27c626e84fe93db 0x552499c4cb1265 0x131c223422d845a) (w 0x283631d869693ef 0x115a50cc4c908cd 0xc5a511c4cd0372 0x283419a4317896e)) (q (w 0x28c62718598944b 0x27a4f3c2fd13cd 0x19aa04fc63b0b9a 0xdda06fc0e501be) (w 0x9843984a338726 0x5b41268334946f 0xbcc17b81d49493 0x268617989a0949b))) (q (q (w 0x28ba528c2ff143d 0x66c4104a5f8722 0xe541cc83269043 0x61c18944e189c2) (w 0x155413d8590830f 0xc4e1c881c884f7 0x9ca2c8c1ad1249 0x25b43604a618572)) (q (w 0x299610481aa94c7 0x25c622289710891 0x140a024c04908d5 0x95a533c2570752) (w 0x155c5334a6b8aae 0x12043f84a67897e 0x20dc3614a798ece 0x1cc0384a7d9152)))) (q (q (q (w 0x27ac2354071826a 0x1f1c24d8a6680e7 0x21d448341358fce 0x11ae17d88cb0662) (w 0x145428b89131279 0x241e24c85a7097e 0x21ca489c31d1349 0x122c51349a5906e)) (q (w 0x14862158520944f 0x299e2ba851d0665 0x2a0e1108621143d 0xbb2546c82104e9) (w 0x271c4824a9b855e 0x26f43bb49c7898a 0x9d2190c32101ce 0x22dc08549bd8332))) (q (q (w 0x160a45bc0670696 0xfc413b458385e2 0x224a1f8c26105f6 0x14a43264a9f80b6) (w 0x2a962958aba8c9b 0x792520c52d1481 0x11cc49641e58a52 0x60e29d8182925b)) (q (w 0x1624f2c53d13c9 0x14b415b40598682 0x29613380a4856f 0x26b2133c52d1405) (w 0x14b452149ad8a5a 0xace00682b29407 0xc5a270c4df09c1 0x12bc2ee4317895a))))) (q (q (q (q (w 0x22f618c88bc8bbb 0x2923ddc52d0f75 0x169445e40a58766 0x16962fd81d88767) (w 0x23ea18ec31d13b1 0x287c4e686cb0a22 0x11f43f848bd8996 0x166c51c48fb8906)) (q (w 0x27661788220939b 0x19cc14483d10a6d 0x14da521c1b50c3e 0x276c22c4aab93b6) (w 0xc8c3404abb850a 0x2b4e1788878958b 0x76256ac47703b1 0x151a30ec2890c3a))) (q (q (w 0x20641b64ad9920e 0x10ac1918a3086db 0x62411782108647 0x846031810a8313) (w 0x10ec24684df1401 0x9ec1578324845f 0x8b419342af8296 0x28c63498622845b)) (q (w 0x2a2256ec6891045 0x11ec3f14a898b4e 0x11ec3b54ae58eca 0x12043f34ae788e6) (w 0x22245134ae98eca 0xd8400948898876 0x1e0c239877e944f 0x2bb60678ad695d7)))) (q (q (q (w 0x2bbe3e684730f91 0x25c42b780291459 0xd1c2e78547088a 0x155440a883095e3) (w 0x2bce2ce87ec902b 0x173a57ac08902a9 0x243257bc43b091e 0x181a57cc43b0346)) (q (w 0x181a57dc2bd0596 0x4fa168c2c105a2 0x664000413f817a 0xce403c831095fb) (w 0xbd4425407982fe 0x2bf20bfc3370662 0xce614180ab04c2 0x2da425c0b115c5))) (q (q (w 0x2de1a085b70bae 0x175e18481af11c5 0x2b8e124824d0da5 0x2bf605d80c50d29) (w 0x2a9257fc05703b9 0x2a96342869d058e 0x170206dc0db1311 0xb4616880b3016a)) (q (w 0x27e24c4c0611301 0x1e3445f4b018932 0x1e3625f83470936 0x19ba581c18704f5) (w 0xe2427f4b058176 0x2c2614e8728960f 0x222625f848b1111 0x13fa4fdc9fb0895)))))))) (q (q (q (q (q (q (q (w 0x2c2e1c484c3040e 0x151a21ec43d0795 0xc3a34b0d894a 0xa443c94b0f832a) (w 0x2c4e13a82611623 0xea458ac3ed0f8d 0x4d226ec4dd09fe 0x95c26e413587da)) (q (w 0x12fc3a182d90d4e 0x13943a187e9026a 0xf2405885ec826b 0x112c31783c889bb) (w 0x1a9c12b89f08bdb 0x2c2c469425785b2 0x14ee26c853b13e6 0x13fc38d82390455))) (q (q (w 0x18be26c8acf14b6 0x1b7226dc42b09b5 0x8e412384ff075a 0x22fc4c48afc93e3) (w 0x14641f687c7068e 0x1d0c0c3827b159e 0x2bba4c4c7a70fda 0x92411549cb9396)) (q (w 0x1f3423b87c88457 0x11d43b348fb91f6 0x2bbe47d876b0ec2 0x7a585c3eb1629) (w 0xcd20f5c1eb04aa 0xedc50b42558476 0x20ec0de83c50216 0x136c18e483b837a)))) (q (q (q (w 0x20ea18ec55514b6 0x95226dc0c30816 0x83c00f425585fa 0xac40a6401f812a) (w 0xf2204ac2ed1536 0x4d20a6c95d04fe 0x67209ac3eb0a82 0x2b9406c88a50a12)) (q (w 0xb6c18e81890e36 0x1d0c29d87930572 0xbc451a82208313 0x18bc3f18ae50a86) (w 0x6243be88890a56 0x102c37e853b0f26 0x12fc272893110b2 0x4d43d387650e86))) (q (q (w 0xd1c585418987d6 0x1ab42e684dd041f 0x14ac4448ae50a86 0x209c28f83eb04e2) (w 0x1df4107814c84ff 0x12fc413851f04fe 0x126c585414d87d6 0x27c41c58503041f)) (q (w 0x9fe37e84390472 0x39c00f82070129 0x1b7438d83ad0112 0x9fc0ac816702ba) (w 0x2b942a1839f0f26 0x1df4444852b0fc6 0x1bf43d38765097e 0x2c2c063878c812b))))) (q (q (q (q (w 0x13e41d487c684ff 0x252158c471090a 0x4d40a6840b04fe 0x2561f581890fda) (w 0x171c22d851110b5 0x140c24d87c706a2 0x132426b838b0fc6 0x8e44f885cd1152)) (q (w 0x150c35786ad0d42 0x135c158414d8a56 0x9620c4c76515ca 0x2240f581f7041e) (w 0x57436e871b075a 0xb1c0a6815902ce 0x53637e8743097e 0xbec3c980f10519))) (q (q (w 0x9fc3be40f185e2 0x220c2058189029a 0x4d43d380950aae 0x25625f83eb0eca) (w 0x36c0da86d1016d 0x6d423688d704c2 0x536103825e826b 0x26fa0c4c1b514f9)) (q (w 0x26d20f5c2db09c6 0xbc438d879301b2 0x138c13d832313e6 0x2c2c1a389410a32) (w 0x20643be82e705b6 0xcdc35786310a56 0x81e2aa82b90e86 0xcbc13a82f70671)))) (q (q (q (w 0x1ab431d86270b9a 0xa9c2a180b3016a 0xbb4295826108da 0xca415c87e50efa) (w 0x2b04585420f8246 0x14843c9820f04b3 0x924103815d0e36 0x2ba44c487650fce)) (q (w 0xfac3f68815012a 0x1f8c09a8792841f 0xbc4264831b13e6 0x17fc349832f09da) (w 0x1ab4354863b0c4e 0x32c3be852b0a86 0x205425a820f0dfa 0xae457487431062))) (q (q (w 0x1fb44c482490aaa 0xfac3b280950fce 0x1ab42c18ace826b 0x14ac0a68543003e) (w 0xae4574877d0296 0x1d943f382490652 0x1c6c044842b03d6 0x1bf40b3815d0dba)) (q (w 0x81c0ac81350816 0x1d0c3f689890492 0xfac3f38ae90eca 0xd1c2f64135812a) (w 0x299c28e851f0956 0x113c49684b50aea 0x6ac57b414b8a82 0x2c420a6cb0b037a)))))) (q (q (q (q (q (w 0x2b442541eb905e 0xd440a982770f8e 0x115c22d840f0a22 0x5e458981d114fa) (w 0x7ac38d8311010e 0x132c0a5824b0dba 0x189c16c814d0fc6 0x1a8435486931152)) (q (w 0x14ac2a186ad0b9a 0x1a9c17282df0efa 0xae409a82e30e86 0x1d9404a8ae90fce) (w 0x6dc2e2408787d6 0x25b40ec80b3016a 0xe0c1bf830f0332 0x132c496841d09e2))) (q (q (w 0x20dc35685cd0bfe 0x150c35486930d42 0x123c58540ad8a56 0x81e21d833302a7) (w 0xeac0e889490f8d 0x1c6c0bc801f1626 0x92c36e81eb0116 0x1f8c26580ad0472)) (q (w 0x22a40438573040e 0x1ab435086270b9a 0x1bf43be852b0a86 0xb9417182df0d4e) (w 0x1d0c3f287b90aba 0xfac3f38ae90eca 0x7e09a82b9012a 0x271a043c55d0159)))) (q (q (q (w 0x1f8c21d814d02a6 0x1f943dc877d010e 0x7c3d387650492 0x25457487e7026a) (w 0x1f8a043c25907d6 0x1aa4349814d0296 0xbac3be852b0a86 0x2ba404386fd0196)) (q (w 0x7c3d38249026a 0xfac3b280950fce 0x2c2c1048af6810f 0x1df405687e3040e) (w 0x2ba43f287b90aba 0x1d943f387a70492 0x21c20586fd0ae6 0x2541f58135003e))) (q (q (w 0x54e566897a8117 0x1f8c0d680f11045 0x65c0d4848f03b2 0x1494291892f088a) (w 0x118c4a0871b0a32 0x150c5858505068e 0x18d441b88a10bf6 0x15cc04581530c62)) (q (w 0x7c3d38249010e 0x2ba43b282b9026a 0x7e04a83eb0fce 0x13241788a590e35) (w 0x10e4276832f02ba 0x1a4c4c48249058e 0x150c35686a90c76 0x1f9c57487650a56))))) (q (q (q (q (w 0x1bf442c84b5012a 0x1fb42aa85790816 0xde2043c3eb003e 0x6a434a806106b6) (w 0x25042928281087e 0x2c2c1a389e1018e 0x1fb442c80870efa 0x1c6a043c3eb003e)) (q (w 0x108417886dd13aa 0x193c2c282390496 0x5343f184cb0296 0x15f42bc84c50a92) (w 0x2541f587e70eca 0x25c2045c087003e 0xd1c24783590382 0x1e4a078c43b1616))) (q (q (w 0x604148833f13b2 0x2b411c824b0dba 0x1ab431380f10fc6 0x1574138852b0a86) (w 0x2ba43b287e50f72 0x7c04a83eb0fce 0xa5c3be4135810e 0xfac3d381350f4e)) (q (w 0x20dc349808a826b 0x14ac2a186a10d52 0x1bf420580cb0efa 0xfac57487a7026a) (w 0x3c43f1408b812a 0x92404384b5125a 0x9c43b287e70116 0x14ac2a186a90d26)))) (q (q (q (w 0x4d604a83eb15d2 0x9c407880ad0fc5 0x2ba43f287b90aba 0x1f9c0458249010e) (w 0x3c61f58765012a 0x2c2c1a3848f15a1 0x25d4496839b0fc6 0xf3c439414b8492)) (q (w 0x22842a18505136a 0x1a343488627106e 0x12d417d814b0d2e 0x22fc585414b92f6) (w 0x52c2bb851f018e 0x7c57480f10efa 0x2543f3808b010e 0x1df2043c3eb0eca))) (q (q (w 0x102c065857d026a 0x7c1f580870dfa 0xb2c1208336803f 0x2b040de8970810f) (w 0x30c1e5408b868e 0x32e0e3804e812b 0x1622078c17109b5 0x3145824135861a)) (q (w 0x5362d58abc8297 0xd1c03684a306f9 0x34e06987c282a7 0x5e625684af112d) (w 0x173a041c0830cd5 0x289c1bc41c18946 0x2be403689e1068e 0x1e6423f878e838f))))))) (q (q (q (q (q (q (w 0x2bdc0c781c683a3 0x1b43e08152838f 0x11e43e941eb868e 0x11e43bc42078fee) (w 0x2c4530420f8efe 0x96628e873d0af6 0x150c13f852b0ef9 0x1e4c4a68af3073e)) (q (w 0x1f8c00f876515ca 0x2c43c6425f87d6 0x102c37e82c704e6 0x24ac222819704b2) (w 0x12fc58583470936 0x14ac2a186ad0b9a 0xfac00f894d0efa 0x97c1f58ae5051e))) (q (q (w 0x97e062892884b3 0x193a13fc3eb0ec9 0xe6c04242a78a16 0x15ec25a84c509d6) (w 0x8f436e8a630572 0x132c05682390496 0x1bf43f287b90aba 0x1a4c35685cd0062)) (q (w 0x21629585430d52 0xcbc53185110449 0x257c12482c704ee 0x18ec2e688a9010a) (w 0x14ac2a186ad0d42 0x147c37e803100c2 0x25434a877d0162 0x6f45608a2d0c26)))) (q (q (q (w 0x27841f587e50f72 0xe4c04b4085868e 0x1ac0c083ab06ee 0x2b411c824b0dba) (w 0x1e9c4af82970efa 0xfac3f287b90aba 0x10ac19082a4815b 0x10e40ac815d0e36)) (q (w 0x89619485410efa 0xe241c5850911f9 0x206435483770a86 0x17dc2dc806106b6) (w 0x65c0d481d90d2a 0x1464292852313f6 0x8944bd8941036a 0x2b419482490b66))) (q (q (w 0x15bc2b8856b0dfa 0xd1c4f080850816 0x9fc5738b0b0a82 0xfac12c87e7003e) (w 0x2a2a042c3eb0fc6 0x34c4ff40ad858e 0xbcc4d086050b82 0x7ae25181ea844b)) (q (w 0x24b2042c0851616 0x3de12282c501ee 0x20212cc09d016d 0xa443c740818352) (w 0x22c2b7801e84ff 0x71c21d8347088a 0x7e5858085091e 0x2162d385ab0f5d))))) (q (q (q (q (w 0x71e3f483e90f9d 0xac6163816b11e1 0x5e2155c0ef0555 0x21ea16dc7f90746) (w 0xfbc3f242df876a 0xaae1da82ab0f96 0x1fbc15582950ff5 0x2ae2155c7d90f2e)) (q (w 0x22543c0847b0a56 0x1e5c25884af051e 0x1fec1da83e3069e 0x1f6429f80ef052a) (w 0x150a155c2ab0f2e 0xed41ee42e38d72 0x1e0413387aa85db 0xc7624c87408637))) (q (q (w 0xf2a190c4d7129d 0xcce1a38323881a 0x240c39186b10069 0x8ac391433f8f62) (w 0x1ec438289030fbe 0x1d6a115c79d0ede 0xcc419b82f90492 0x6bc18b439f82ca)) (q (w 0x269c287854d050a 0x206417c832d0ad2 0x2034319881d0c62 0x28ba1e4c405059e) (w 0x6d4529877f0b1a 0x1cc414280cf0ef6 0x1e0c1e48509136a 0x1df440d87890b42)))) (q (q (q (w 0x20343188819106e 0x20ca1e4c2cf05f2 0xd1c2c2877907d2 0x1dfc5178a290992) (w 0x159c06781b5096a 0x20dc40e89b5050a 0xcc431886331032 0x1de220ec5050a12)) (q (w 0x28a41a3843f87d2 0x762231c1b50efe 0xd1c0cb87790906 0x12c621d8a29088e) (w 0x11dc0ee801b03b1 0x1b442e084b10efe 0x12d425c89a108c6 0x20742fd80db0ace))) (q (q (w 0x18c431986351032 0x1e0c3bd8249066e 0xbec3c485a1148a 0xd042848505083a) (w 0xa843ba87810a8a 0x1c3c46382a30eb2 0xd0418b441d8536 0x118c17b881e88c7)) (q (w 0x15a44d3850f0a9a 0x18cc40c881d0aca 0x1e0c12483370c62 0x107446687890b42) (w 0xf24167816b080a 0x1dd41518759118e 0xf2614d83410542 0xa6c37887870efa)))))) (q (q (q (q (w 0x118e0d78650883b 0x159409485d5050a 0x207431888190682 0x2cc13a819b0332) (w 0x2244130852d04ee 0x12c6124832f0c66 0x13162a7846311c5 0x20641a080b30962)) (q (w 0x66c0cc82770c62 0x2244130852d04ea 0x1bf4124832f0c66 0x18cc40e852d1316) (w 0x12c63588249065e 0x1faa26dc9eb1249 0x2da258c41d0962 0xd042dd864507fe))) (q (q (w 0x43e087860089bb 0x118c2db80d50515 0x4a425d85d50cfe 0x13141338565070a) (w 0x18c440c80b3016a 0x5744788199015a 0x23cc4c582610a5a 0x20740ae82610a5a)) (q (w 0x118a056c0ad0c66 0x23c446585d50332 0x4a4097812b0c62 0x4a605a80b304c2) (w 0x189c2e682ad1519 0x230435e81250366 0x2cc09488e7119a 0x4962a5852d04c2)))) (q (q (q (w 0xe1409385d50ea9 0x2a1c473826707e6 0x8ec12088370d7a 0x9dc1f886110b9a) (w 0x1fb42a5812511e6 0x14b43f287e70b42 0xd0425886fd0fd6 0x1d9420e82610d62)) (q (w 0xce413a41258546 0x4a613086270b9a 0x12e4043812b0ad1 0x170444889a10c66) (w 0x98419c80db04ea 0x2cc05a81290d7a 0x21e17b82f30a5a 0x15a42a684b70ea9))) (q (q (w 0xcdc0cc812b0aca 0x2064448863104ea 0x4a435e80870c3e 0x2cc05a8a450faa) (w 0xbcc17b82610682 0x14b417c871b0fca 0xe4c0aa40878492 0x3a4097c3df0253)) (w 0x43ea823b8852 0x1f9413083410332 0x3 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,231992834678294473438139998103082429300503291558510596),(1,1148554810352263394),(2,1805979735667294212),(4,963870386419851397),(12,10920940892388331790341),(15,16979533911),(18,98967322140813),(21,14765670533),(26,4685909879624235917343),(27,108202698242201285311119367),(28,16510542007),(36,74357498236005667501695111),(38,75264709141079201391853694),(44,2656412220204165152772),(56,386578382959275354386433417491922557239313),(57,1108013067185963174),(60,515041394060900506934109675662),(64,129757540163717),(65,76772656267749662018011262),(66,1157564208629350464),(67,2843515172773407632512670934808737749550735381),(69,9335097460670162608296),(72,7674566190327676371077),(74,14765555869),(79,589388334651804284785403324724320158236678),(82,15827698258648691277843),(84,102265185853591),(85,1491011),(86,2810064054808849726038841091719167249924481053),(91,126112335646474244),(92,5977452227496495874182),(101,69822771817639228533178503),(102,815243901531111464),(105,14647106643980540108804),(107,1148557009912447198),(109,11437373169107428777991),(111,1144001726661034110),(112,824257697989820468),(120,1139521217516265629),(122,74961592138865116760277112),(123,500946821961624773695481621470613831303213),(126,118210789040263),(127,2576145825245948775514051426197536),(130,8377635460247557398709697350615090),(135,1032478867289171909012273487901),(136,111225344864159682557190192),(137,14093884489946423287870),(138,1270082716897075218),(143,999917325514866823),(146,636377351706502345966303559735),(148,8191250689517231005846),(151,8191322747111268933782),(154,14093884489946221633567),(159,8117414157133750182035),(163,136905774579814),(164,8744747577974843482260),(165,131951395651696),(166,76473450484245892672528553),(169,13960290473),(188,1657456611449176144),(191,1000352270494106844473351020576),(193,77078245444448234050519202),(194,15938558905564990767164),(195,1148557006153965730),(196,1022576860013929463193736241193),(197,9187550532977523703905),(198,140204444410006),(206,19647258425752038611853334),(207,1315111018065862660),(213,810742502202318980),(222,14765596805),(223,262474118076930293647676858374),(224,124258304204964),(227,136352864600151),(228,609136625549358428175966994566),(229,1035927981531660455),(230,1035923583082487942),(232,8855337975369738035254),(234,262463237744553761983627837444),(240,252559716987521837668862312452),(242,1693422187489140777),(243,14094508189),(244,1769972931565568044),(245,1646761),(257,128452353101016640017170444),(259,9371981927318366920809),(263,8486403092796035375156),(264,720658413684662405),(268,11437229051170506792998),(271,1396146124410445839),(272,11437445230550093045801),(273,11363739315200122454036),(274,28317776302992558027903688022702974432708674076676),(275,14093884498193834369086),(276,128452426897000134244352014),(277,2865988804013603659543186290437479605486977077),(278,5152281742740121750094793346826382),(279,17114800359),(281,1044949476249747589),(282,7047444454062500708488),(285,1148536115231457439),(296,1139547611097391305),(298,11806488200064071442464),(299,633901773564598933445877932194),(300,126113435359428612),(302,130857387614409),(303,8560239617486827618453),(307,14020088513050138124341),(309,824246153520529555),(311,837769598330101906),(313,1387141674136010772),(316,14020097521897922011165),(317,1153061709319946430),(318,136905774579798),(319,109964115378230),(335,14430052509),(339,14093884491596093481054),(341,7181353014),(343,42540468506038255009589655972930109596),(344,287231407963689860433635999773),(345,999887088878059655),(346,1108009767241474203),(347,14020088513050473570349),(360,262463237855265752723526688774),(365,13577884560991651110985),(366,38388007003782237251141692),(367,14429618309),(369,209465086214248),(372,1035937876733272169),(374,135254830145734),(375,9298023808193998979227),(391,4575283472122476249132),(392,869299742987010207),(393,609138741206458775315741474950),(394,210564597842024),(395,37783101318059661904527406),(397,114855037223830736656498795),(398,139104932995287),(399,9445881521099733713007),(400,1108018015055438022),(401,138551619715220),(403,5152281742740121736583994464714894),(406,37783433390982034291671069),(409,138551955259540),(412,421967749017621098016838501415330152333316),(414,1157531217173840008),(415,42706561148362716471316272630305923125),(416,67),(417,14429691997),(418,4685968444011913281567),(425,38386973832963681350451231),(426,1468220762355195910),(434,14899929223),(438,15237582613717973393446),(441,1441256888481579056),(447,1837526928123854914),(448,933444573054567718107344601165),(462,13909417040410885677094),(463,792336637466050810417867358239),(466,140204713124072),(473,631423777865780788651822932125),(480,1396198901304148006),(484,9482747918919911505949),(489,15089914069593136472110),(495,122060220711062),(498,1148536115969646727),(506,8053489704),(507,130568489947322884614144026),(526,1157563659410702388),(540,36573843258872980180303901),(542,130307766059156),(543,900818888030871604),(558,16174997705),(560,14430011540),(561,2150098843603716459575852614696964),(564,1071984270166769830),(565,38386863053417298511839264),(566,4464580473187998277652),(567,8781690634858913120422),(579,1044949476249747601),(580,2150190453584401461496005454520324),(586,127008023060627),(596,11806353092076257116189),(606,1639378441399271468),(608,131406069547158),(617,933445176853336168330711982121),(621,9187586561774542667942),(622,309517049787001539225647628292),(624,72241840982527341753524374),(640,1720453),(646,140202162667718),(649,14765711517),(666,37783212016539602115731488),(667,108202919607636518030991401),(680,2576128491667288936085707345477676),(684,1153060608666992797),(688,7748766872050630666602952947974206),(704,1396163717401862163),(709,1004413231111372936),(712,136904701427751),(714,1153061708313116862),(715,140754200363223),(721,38388006895683748747452445),(722,15532626910815719833636),(726,886458763938104537795170590758),(732,3481897),(734,33853944816848729199362092),(735,38387859353256356462649382),(736,1823994134176776196),(737,3318039),(740,126035128903311657187844116),(741,3514653),(742,3547445),(743,127558517072036),(744,67402300461503032393654310),(745,114362699792520),(747,11437553313092724973609),(749,4295393320),(750,279808000370424893023302664236),(751,11474383756343523115049),(752,3318043),(753,139647976980532),(754,3547421),(755,14020097521899197530172),(757,314474553079777614694311190581),(759,6198813155830516449320),(761,11806208975238779346961),(762,2576123542324171682469133957726216),(765,3449129),(766,9445881522749001547966),(767,3547433),(769,1751958535203815490),(771,1819512527466643500),(772,1842030525603495980),(773,314474553079777614144354091056),(774,1824016129241743426),(777,14765670601),(778,129757540286501),(781,3456759802610970310560007358970267057571020804),(782,257508152746269401025777795094),(784,3137847),(787,3547447),(788,126035018123768025208995866),(789,15385134060406556999730),(790,206716307046453),(797,3547457),(798,3252551),(799,11363757363134139375652),(800,1720444884026400827),(801,138552559239301),(802,1783483732595408962),(803,7932955736241568268438),(804,124804368744580),(805,3383639),(806,14020097521899533074524),(807,14093884496544566927454),(809,11806425149670295044137),(810,756685010740740136),(811,14020088509751603486811),(812,262470491963644317753300885550),(813,900800198816596040),(814,864771401797632064),(816,1580821749363736642),(817,1134987379439861884),(820,3514721),(821,1143994578694602878),(823,1080944183911415920),(824,1144032512986611838),(826,3449191),(827,3481959),(829,14093884498193834369118),(830,963850593599782998),(832,67102393589116880758653070),(834,819735405523927094),(835,4686036011203080994878),(836,13208422760010325221414),(837,1035908187637710950),(841,3481969),(842,80273342496864),(844,8032745361071188693013668026597417),(845,810728206269186100),(846,702641815212294172),(847,114855184725738376880095292),(850,13909353997715502661680),(851,1139516821281816738),(856,1134992872366907445),(858,128107198849172),(859,419247152002633912475140212974032112369668),(863,3137845),(864,419247152002633912475140212974033521770502),(865,945894393560867997995703713830),(870,88512699531280),(871,756693250768879644),(872,1396163716931960851),(880,1080943079768596521),(885,117661166936161),(886,1116993323036344440),(891,968384434092408967),(900,38388006895667805359087654),(906,2535563673064669865974011944878124),(915,13577312602188096593959),(917,19647332235249081641205782),(919,38385793119740276307787798),(920,11437373174605322534943),(921,51509329287318229683920250671667920900),(922,4686035992508094652447),(924,122060220211335),(928,1139547611097530583),(930,172884213875445638383925584918761343156265),(932,314470321470415540720478142508),(934,2150190453584585897409895756611588),(936,63473212927221098099318433621165326380),(938,32039854976030800305569836),(943,3991983132392807325053001755931206494487461892),(955,9408965508355497320607),(976,8523395679379461947524),(989,4237560836368527143661732119190180075340447750),(990,127008023060630),(992,1044950026005545096),(1022,14020660472952130461788),(1030,11806208974138932191261),(1031,32038674249289998237212676),(1032,626473226892776309469433274421),(1033,1720444885033271358),(1035,886458763716739087168616841238),(1036,3383607),(1037,14093884498192760234015),(1038,3416445),(1040,421971238626495623837783361260723659489286),(1041,14093884496544566927422),(1042,1153061708313116883),(1043,1153060609606951132),(1044,13023973324872827199510),(1045,1153060608667254932),(1046,1396149973036736534),(1050,140202162667679),(1051,3383679),(1052,314474553190408551085539557407),(1054,122060220735638),(1055,115462211010693),(1056,3121521),(1057,2576175539736601708340871393149008),(1058,8053588008),(1059,1148557009912430812),(1060,1153060609405583580),(1062,14765711541),(1063,3121473),(1064,106113677393950),(1065,1157494381789249600),(1066,936835043887792261),(1067,2576175533993503016825790451154975),(1068,1153061709319864508),(1070,111225640025578959729721392),(1071,1049444271125954600),(1072,127556839309448),(1073,1062973770363863209),(1074,4295409704),(1075,12952453160),(1076,115457101809195093984813111),(1077,74357498236005668642955430),(1078,8782570580117619737042018246213673),(1079,14130642861308592652320),(1080,999917328266420359),(1082,3137857),(1083,2629943),(1084,11806353092076256960529),(1085,14094073989),(1086,85769960357916),(1087,9999646748),(1088,11363464595622852853780),(1090,1139537163991171100),(1091,14765711508),(1093,716158662347915399),(1094,139102315061396),(1095,1153061709118619847),(1096,3416373),(1097,1116972980930379896),(1100,37783433305389451108974621),(1101,89464680084053315413131272),(1102,1108003719122149526),(1103,88521222914078),(1104,3449209),(1105,3088705),(1106,299616552193046385068060434461),(1107,299616552525263421529548652561),(1108,3383655),(1109,1720444883154198590),(1110,8053850152),(1111,118207634505758),(1112,83021986971678),(1113,127006948376648),(1114,37781330187413863065190431),(1115,8560307174228674920581),(1116,3121461),(1117,277332120402588647808542720046),(1118,314470925970277392872976605222),(1119,14094508180),(1120,2576175539735826751410799137669158),(1121,114852565098911131708653601),(1122,2576175539736011218851536233185318),(1123,16710549556),(1124,11437553318590417354790),(1125,38385793119740276106379296),(1126,314474553190408538990576066592),(1127,2531625),(1128,257511175503540295367743766536),(1129,9445881522749001547998),(1130,38387896201690914952200230),(1131,10920940888539839766533),(1132,1135039063063806148),(1133,11363487112520941248532),(1134,13614165527149926465544),(1135,1135039063063806085),(1136,11363716799950899028004),(1137,1396149973036736550),(1138,11437553318590417379366),(1139,14020097521899197399100),(1140,38387896201687066325860383),(1141,38388006895662307465281567),(1142,14899929271),(1143,1139534963693428900),(1144,287221736446443471758726299680),(1145,287221736446443471758726266900),(1146,59847953106111429574983815),(1147,38388006967726499579748405),(1148,38385793119740276307705888),(1149,1080990367828746281),(1151,1639378441399410732),(1152,13614134027244725207072),(1153,1157562001888608368),(1154,1139538264241578148),(1155,9335174033410109112488),(1156,1396146124611698710),(1157,14093623317),(1158,127558516768901),(1159,8855148793948214386743),(1160,314474552304843223513463832608),(1161,1148522919883980959),(1162,19647332235249081842450464),(1163,1108003719926767639),(1164,11437274089915827929119),(1165,135254830145686),(1166,11806208974137992675345),(1167,19647332212727234408218646),(1168,1153054011597586608),(1169,17181909223),(1170,136904701427878),(1171,139654687866932),(1172,8560239617486827618436),(1173,1139543210366369956),(1174,111225861422538290866479152),(1177,108203546882508916916019270),(1178,1144051210187161672),(1179,631424986976067842368691495062),(1180,1035937873579024425),(1181,36574286156377732686512160),(1182,1153060609606951100),(1183,9076843046387410083975),(1184,14094467253),(1185,2535603292889062655211326757535792),(1186,14430011573),(1187,1085494518219325606),(1189,38387453479834795660148768),(1192,115458654150789),(1193,8855301925678172479529),(1194,1720444885033402430),(1195,1157565308946088000),(1196,1135039063063847113),(1197,1080973869852729385),(1200,314473344264642967556929617951),(1201,92368977051688),(1202,8855473082259450224692),(1203,1144014365272825887),(1204,810733703222796349),(1205,11843278096073809510436),(1206,11363433064927097757716),(1207,36574286156376082949251110),(1209,11806425149670160670752),(1210,111225344855152482161532969),(1211,7932901679850289528979),(1212,10921269719486788083750),(1214,108202698242201285109932073),(1215,14093884489946423025695),(1216,936859236566106247),(1217,711647912471830561),(1218,17114521801),(1219,14094708658021262041135),(1221,1711506404651393084),(1222,14765670421),(1223,1711436585663029340),(1224,118210788843670),(1225,14020088509750529458235),(1226,9408965508355497582782),(1227,9150553421901131186296),(1228,1720444884831576111),(1229,1148557009039663292),(1230,127008492937417),(1231,9408979023553701462238),(1232,14905446628856175190060),(1233,1157565304919687264),(1234,15237582629113283747895),(1235,14020088509750529499195),(1236,13208337187768711176199),(1237,1396220891536703526),(1238,14020088505352482988085),(1239,940927521757207821935511511076),(1240,108312969494662),(1241,14905446628856040955950),(1243,118207567093831),(1244,118203875909655),(1245,1720444884026376251),(1246,93091568025196665124528169),(1248,88517128732700),(1249,1396220891536728102),(1250,968389382095954055),(1252,111225344837137533896097839),(1253,1080990367828877417),(1254,1148557009912512713),(1255,9150553443342144798840),(1256,8191075032088662097983),(1257,77078097884006443927306402),(1259,122060219670551),(1261,2941239),(1262,122408425186410819356295234),(1263,8228216240753963761694),(1264,1646739),(1265,1148557009912430780),(1266,70126220933327874010955926),(1267,115464222261428487545389103),(1268,2292179711696774801765023678332960),(1270,1116980128896811128),(1271,255035295166715117785609134102),(1274,1720444885033402462),(1275,9298240004618699767972),(1276,140204444623080),(1277,71334962280983321915048100),(1278,11437445232199360462895),(1279,11437445226701466550279),(1280,9408961004756541432034),(1281,15385147558008279416877),(1282,106389051217826614702506001),(1283,16510541974),(1284,77380587633858430155210914),(1285,1720497661725851710),(1286,3023169),(1287,9445881521099733975239),(1288,6198754580444501057576),(1289,1108007568553951415),(1290,111225344855152483302244369),(1291,905312595342336132),(1292,9076843046387410321519),(1293,135254360342678),(1294,136903627292819),(1295,14093884491596093440062),(1296,115457101755155197662339103),(1297,108203030288100962167349295),(1298,1661864000788758560),(1300,136905037242564),(1301,135254360244374),(1302,14765596820),(1303,136905171460193),(1304,3023159),(1305,936859236566163592),(1307,11437373174605322559519),(1308,140754200477897),(1309,1761463),(1310,136904700715105),(1311,120959769223301),(1312,14020088513049064284205),(1313,1029999361982862476944028876841),(1314,17114521759),(1315,14430052500),(1316,11806425167262682431505),(1317,614079015092353729869428998292),(1318,2150098845719631841347876782391300),(1319,1040449725517054102),(1320,115457101755155197461012511),(1321,136904097587350),(1322,114855369193179113975611452),(1323,111225344864159681416273961),(1326,1139548160517439645),(1327,136904701436001),(1330,851279296895164548),(1332,140204444623049),(1333,77380587593311189900599458),(1334,75264155684704446714396840),(1335,140754200355017),(1336,136903627784342),(1337,138552894783636),(1338,138552559239316),(1339,140203236450514),(1340,8855473075661977755750),(1341,309521584107501446457467330589),(1342,124826276857169123925016614),(1343,19647332235249081641074710),(1344,11806208975237504303121),(1345,314470925933343354736255344681),(1346,13208945174268498165830),(1347,14093884498192558989367),(1348,139104932995303),(1351,1108007568553951367),(1352,135254360342663),(1353,122060220391559),(1354,11806353092075787255839),(1355,136904097587335),(1356,136903627784327),(1358,9187523510829668032647),(1359,9150242665829321703544),(1360,9187518998432269648040),(1361,1139543212446990500),(1362,51178969622548548704590263383719583764),(1363,1153058409711034565),(1364,11363757332347545362452),(1365,93998041227164625228193833),(1366,170982179242088),(1367,93091568047714663261249556),(1368,16980263069),(1369,16980304029),(1370,93091900318791571029073940),(1371,8560329692229227577479),(1373,257522661627091298389806432294),(1375,14765711561),(1376,14765596853),(1377,14765162643),(1378,631416522281509564893734518926),(1379,905312595342336134),(1380,138554573168781),(1381,13490094227),(1382,11806488200064943972400),(1385,11806776448033617158161),(1386,89464680079540369936924708),(1387,11437553318590417379350),(1388,77380587629366378151444648),(1389,1126036811544150194),(1390,7748766872050630666602952947908646),(1391,1400689311288770622),(1392,127558852313197),(1393,756683909819277361),(1395,1080956277666685031),(1397,8855473082259047522356),(1398,11437661439067005837365),(1399,1080990367829262441),(1400,626472924587516473402035962024),(1402,8191210140627843072145),(1403,15503794340),(1405,14905446628856040898589),(1406,10000318560),(1407,89464347903039054343880721),(1408,17114800369),(1409,9445881522749001179298),(1411,9445818464107209941168),(1412,12953346088),(1413,13422764119),(1414,1153058410315260105),(1415,1148554810351706214),(1416,12952797238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539998,get4 s2539998 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539998 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e4101812d0ad1 0xd0400085c11342 0x1f9417982f705e2 0x206430b82f90e36) (w 0x5642e686bd0c22 0x9dc4488633066e 0x9242968261010e 0x12e403a82028003)) (q (w 0x101c1ff875480eb 0x28a2096c7e50682 0x120c3f187c7068e 0x5c0eb81df036a) (w 0x15a408a84b50266 0x26842f0812d0aca 0xbdc000819b00ea 0x16e417c87e505e6))) (q (q (w 0x1af430c85cb0c2e 0x98404382770b9a 0x542000c2490a5a 0x111c2c689b101ca) (w 0x12d421d8a291402 0x49c0da85690fc6 0x26c05286d1021a 0x8ec3ea80db0002)) (q (w 0x18cc35e833702b2 0x186444885cd1032 0x92404382770c22 0x1fac38d87e70a5a) (w 0x107413086b10b42 0x1d9437e82f905e2 0x61518545024a 0xf0a00bc54d062d)))) (q (q (q (w 0x1fb203ac3cb04be 0x1e4c09282fb0002 0x17743af4001852a 0x10ec1a3879511f6) (w 0x66c0598447089a 0x153413a8277032e 0x12d425b850f0a16 0x20742b48565134e)) (q (w 0x18c431988a91122 0x16843cc839f0a6a 0x101429680350f3e 0x1bcc3ce871102d6) (w 0x21e358875b0f2e 0x12d4223852314e9 0x9dc2b481970162 0x18cc448881d04ea))) (q (q (w 0x984358816b066e 0x2b8437f40a58a5a 0x206440e82210ad2 0x23c43188633032e) (w 0x21f417c8165073e 0xa8c2a080a50dd2 0x14b413086b1052a 0x221c39886fa814b)) (q (w 0x23cc31880b11032 0x1ba417c8165073e 0x14b413083f9080a 0x153c00e880e822b) (w 0xbe419682b111e6 0x1da4377870d02d6 0x2941248245047e 0x1ac414a82a3022a))))) (q (q (q (q (w 0x2b2052c52d04c2 0x1c7c38080ad85f2 0xa8c1a080a50ed6 0x120c08840a58d62) (w 0x2a8426487d1022b 0x1a4c11087f5145e 0x203431886371032 0x1c8c115824905f2)) (q (w 0x2943b787051206 0xa5420e80870d62 0x15fc1a082a30a8a 0x29615080010b62) (w 0x233439280ad0ee1 0x2b6296816b080a 0x2b437480350e0d 0x29427285a1067e))) (q (q (w 0xa8c1508341010e 0x107435882950a8a 0x3bc14640878002 0x2b621383e0814b) (w 0x13ba092c54b04cd 0xb1c4b04127941a 0x4ce5068974825b 0x75e0c981950a4d)) (q (w 0x25ba0efc39109fd 0x1a4c42e4203836a 0x906125822b8d52 0x97e2b385050ad1) (w 0x1de2156c9a10e55 0x26f2158c6d500d6 0x282c1f0433f85a6 0xe7e28a851f0a92)))) (q (q (q (w 0xfc61f783470cb5 0xffe30486830979 0x112220ec2c70069 0xb2401a44b1891a) (w 0x5e2a780168977 0x9ca25ec2c9065d 0x184c05885230c2a 0x158c1fc84b5145a)) (q (w 0x1dea262c3470aca 0x64423744e3803e 0x1c243a1446f832a 0x1a6c3a982950d0a) (w 0x19bc252829b0e82 0x3c00580110996 0x7b41d289f689df 0x29a424f8195031e))) (q (q (w 0x1a2c0da84ee89ff 0xa5432a8a6d0d0a 0x3c00580110546 0x197427f8757032a) (w 0x13be007800b0022 0x1a2c17d8adf0441 0x1954536869b0d0a 0x152c151829b052a)) (q (w 0x2c008865d032a 0x1a22281c4ef001e 0x1d043a5882308ee 0x189c33b86cb093e) (w 0x1a2c0da82210c46 0x1a6c3428a6d05f6 0x19540ca829b052a 0x44007800b0546)))))) (q (q (q (q (q (w 0x19743ab85030ea6 0x13bc007800b0022 0x12344fb44ef89fe 0x6540c781ed0aba) (w 0x1d4c24683a48a07 0x14863a38b0f0a06 0x35c293c39107bd 0x9ea29dc42901d2)) (q (w 0x7c42cd853b064a 0x7c614a853303ea 0x18c424c86530e95 0xb2417c89191032) (w 0xc96293858e83eb 0x22c441a84290a3e 0xf342a281f50e16 0x1a6c15186550a66))) (q (q (w 0x2c14a86850536 0x131a0fac011001e 0x1d4c0fa844713f2 0x1a1429081b503e2) (w 0x7b415182950caa 0x4432e8195031e 0x1a120f6c00f0016 0x3c0058011052a)) (q (w 0x644039874683e3 0x1ca20fac533032a 0x1d0c38481b50546 0xa6c34d81f103ea) (w 0x3c00580110cba 0x19ba0fac1ed0eae 0x2c00885eb0932 0x140a290c737001e)))) (q (q (q (w 0x140e29087470926 0x7d4281829b0e59 0x3c00580110cba 0x7d60f881ed0eae) (w 0x140e0c88a5f1249 0x132c1108a3114ad 0x441d185030d16 0x1d5c17d800f0016)) (q (w 0x1a6c3a1874b0906 0xa8c32a81f10536 0xc74008800f0016 0x196c0f681f50ea6) (w 0x2c008865d09de 0x135c23341ed801e 0x65424c81910a62 0x6d4462874283eb))) (q (q (w 0x1a1432a875704c2 0x4414a82a313f2 0xb24296800f0016 0x126422384bf0ea6) (w 0x1d0a277c195031e 0x13bc345450387d2 0xa6c34d865d03ea 0x44005800f0e9e)) (q (w 0x13be151874e83eb 0x189c33b86cb15b9 0x6d411084770c46 0x7c417d84ef0caa) (w 0xa6c34d865d0996 0x1d2c008800b001e 0x9ea0f8c74f03ea 0x196a0fac52f0b36))))) (q (q (q (q (w 0x7b439f84ff0a06 0x443a781f10cd6 0x136a0f6c00f0016 0x7b43a38531091a) (w 0x7b60ca81910e9e 0x1ca0f8c3b503ad 0x15540f8427b8a7a 0x152c18a858483e3)) (q (w 0x64413d44db8a52 0x1cfa13dc747032a 0x196c13d84ef87da 0x9ee008800f0016) (w 0xb3c396887f0501 0x63c0c982b90592 0x2c277865a89ff 0x108a281c011001e))) (q (q (w 0xd8c23744238cc2 0xbb2237c7470a06 0x11bc22f8391072a 0x196c277874704f6) (w 0x9ee007800b0022 0x9ec3a3818f15ed 0x9dc28784c484f7 0x4405880c70d36)) (q (w 0x207452a800f0016 0x13fc35686a30b9a 0x14a40c784710a86 0x4432e801f0ea6) (w 0x173a22fc00f0016 0x117e22f8195031e 0x7b422f83ed0cb5 0x117e007800b0022)))) (q (q (q (w 0x1cea0f8c53903e1 0x63c23884790b9e 0x2634552446f832a 0x99c3a98ab30ada) (w 0x3c00580110a92 0x27a262c4b5076a 0x1a7455282c70166 0x9842e6852b0e6e)) (q (w 0x44007800b0d0a 0x2acc0928752813f 0xbec01d81b5013e 0x14e43ab8ad71192) (w 0xed425a84c503ae 0x207435685cd0c4e 0x14ac23785430d46 0x3c005868504c2))) (q (q (w 0xfbc3a1409f8022 0x3c008800b0cb6 0x2941638372824b 0x27c34e82490a7e) (w 0x195422580c30e96 0x173c1a38a470936 0x1ab431d81250382 0x64c295846f0a86)) (q (w 0x9ec0ca8191031e 0x2c008865d0cfa 0xfc43a1409f801e 0xed404f872d1282) (w 0x3c00580110cfa 0x53a04fc1ed08be 0x4a2052c3df0726 0xed4056812587b2))))))) (q (q (q (q (q (q (w 0x88417881299322 0x5dc14e86550323 0x3c008800b013e 0x30c55a869c8327) (w 0x3c00580110162 0x654523873a832b 0xe740da8b08832b 0x75e04f830b0836)) (q (w 0x75c38588b10325 0x1d5c2a186ad0c4e 0x19f43a1846f03e2 0x3c0058011003e) (w 0x17340ca41938a56 0xfbc23785430d5a 0x64c3a9852b04c2 0xfac3a141938e86))) (q (q (w 0x1d3a0c9c1930e7e 0x27c0c981958542 0x64c14886848327 0x27c007800b0022) (w 0x2c14b872c8017 0x2894088400b813e 0x4618189ba801f 0x64e1f78195013d)) (q (w 0x63c0058af70e8d 0x63e0c9873b0017 0x2a0a0c9c4cb0689 0x63c3a141958616) (w 0x11cc26584da831f 0x9841648a7e83af 0x7c624f88d883db 0x1b0a0c4c4770311)))) (q (q (q (w 0x188c31386770d96 0xdce263844a84f7 0xe7629884970391 0x89c1c0821d0aa1) (w 0x63c009421d88b6 0xc5c16b8562844f 0x3141e342d78c12 0x38c280864887b3)) (q (w 0x148c28b83e1151e 0x117e0b6891c87e3 0x11be448881d135d 0x20aa262c0e914a5) (w 0x13be1e283cb154e 0x1f4a190c3630641 0x83449044ff88fa 0x249c4044503840a))) (q (q (w 0x149e0da89088a43 0x140a29dc3471251 0xe3404745038932 0xfa449a40998132) (w 0x24d429d88be8aa3 0xfa43f0453b8fa6 0x26a41a880dc8aaf 0x238404e850708b2)) (q (w 0x1564383456784e6 0x15a616482c71016 0x145428f86b50a8d 0x2c4296880b0aee) (w 0x15a40cb827311c2 0x9c40d5820d0412 0x2b522b4c2a10f66 0x140c402856b8492))))) (q (q (q (q (w 0x6d42b486170b72 0x1dc40cb89230fee 0x9c40d582a10f66 0x159c058853a8a07) (w 0x1dc40da827104e6 0x30c0b881408a77 0x14ec16387070816 0x24644d087250b86)) (q (w 0x206445488e30512 0x7642fc85f71122 0x20142d8824908ee 0x6d413087b30ffe) (w 0x2ec041453b8ee2 0x20e0ba810b011e 0x14403584ff03b5 0x33c39286e70106))) (q (q (w 0x18cc144891908be 0x185c44888190b72 0x14b416488e10c22 0x6d429d84e51206) (w 0x23e13087b30ee2 0x1382084c10909c1 0x14b448144ff852a 0x224434988e1022a)) (q (w 0xb1c22f86330c6e 0x91c27f81710e0e 0x1dc408480830dce 0x132414a879f0f66) (w 0x20e1a387d3145e 0x42629682c911e1 0x240c1248483001d 0x9840b289670212)))) (q (q (q (w 0x37c04144ff8f3e 0xd1c3e984ff0e4a 0x1fdc5178a290992 0x8241058503011e) (w 0x6ac0fc8205041a 0x1ecc3b88271032e 0x20e14a879f0542 0x15141f488610fa5)) (q (w 0x3141e383b50fc2 0x23c2a88546811f 0xf1c1da87e10a32 0x20c010802d018a) (w 0x20e12484bc8043 0x8640480210fd9 0x148401082a31011 0xde423885428043))) (q (q (w 0x2784335806106be 0x23e5238029068e 0x178a06fc3ef0fd9 0x1f4c523808f0a56) (w 0x1e7a047c02101be 0x2784111866b138a 0xed401081970bc6 0x173452380290162)) (q (w 0x1f4a014c08f0d5a 0x1fb4010802907de 0x11941ca83dc8053 0xe44260408f8a7a) (w 0x12602481c881bf 0xa43f083eb0fd9 0xbbc0a040218042 0xf040854029827a)))))) (q (q (q (q (q (w 0xcda09ec05103a6 0x12c20e9c2cf02ce 0xd241ec41f98876 0x41c27b837c840b) (w 0x1f841f588090a8e 0x148c1e3844d08ba 0x126c2e783470a2e 0x30c38341078042)) (q (w 0x1c1c558880a8413 0x286a177c2c9058e 0x9f428083b50ce2 0xfbc3f08809076a) (w 0x41e08387d307d2 0xf0624c85a715b1 0x13621d81470099 0x74059803b09b9))) (q (q (w 0x4244798a7f080e 0xbec13088cb119a 0x2a020a3c2cf0a5a 0x38c1f143d982c2) (w 0x101443f83c4889b 0xe1c1ef44b187f2 0x2a741b181c88983 0xa5421d82a30a62)) (q (w 0x30408544f7891a 0x3b4071869a89ff 0x10ec1c880488a03 0x1df40708a2f091a) (w 0x38643d82a30a62 0x148c02483910315 0x14c43be829501c2 0x20a421a40e18546)))) (q (q (q (w 0x38624680e08a07 0x19c1d58a3310a9 0x1df424f843e8a43 0x1e1a29dc787074a) (w 0x12d4099455183ea 0xe8c0b28859066a 0x2acc3be870f055e 0x1dd41248295148a)) (q (w 0x1de42a882f1030e 0x128424f87830eb2 0x11c4297872d0932 0x4ce3c3859b0b2e) (w 0x4ce099853b0ef5 0x6b41a7889d0519 0x2c320c3c45708aa 0x13143bd42af8b4e))) (q (q (w 0xd1420784170e1e 0x25941248477117a 0x6d43be82fb0f06 0x1e243c383c10efe) (w 0x231c3ba87590266 0x5ac51e894a8783 0xd4c38780f10de2 0x231c17d872d082e)) (q (w 0x1de409987890efa 0x1e1c54487830492 0x1ef408180e08267 0x1dd41e081330ef6) (w 0xa8c15087590ef2 0x3cc00940e187d2 0xb7a07cc7a101f2 0xf062808133818a))))) (q (q (q (q (w 0xed450d80e10ef6 0x386070877b0a66 0x131631386750b59 0xeca070c0e10ef9) (w 0x131436243b38852 0x1e12262c5850d96 0x1a9c535453b8542 0x14f4190425384a6)) (q (w 0x83c23f87830643 0xdd2107c4710ef2 0x15464ce835d0712 0xd1c2a8845d15d5) (w 0x1de2107c471041e 0x122c190455187de 0x122e1f7877c8643 0xf9a2b3c2e30c99))) (q (q (w 0x81207dc0fb0a7e 0xe241ef8501076a 0x1de22b4c38709c6 0x15a62b4848b8916) (w 0x10322b6c53f1425 0x106c42b4571853e 0x1de42b485708aeb 0x1df41f583ef0ef6)) (q (w 0xe1c412850c8ad3 0xbec2c245718716 0xbb629982ec8af3 0x22fc1a3852303e1) (w 0x1394070855d0186 0x1e14070855d081a 0x7c63be843f0ad2 0x10fe3be83a9087d)))) (q (q (q (w 0x7c621f81f10f05 0x1dec21fc38705d9 0xe242b4878503e2 0x22a441b856083e3) (w 0x14a416e45618996 0x15f60f88abe85bb 0x94a2c1c9a913fd 0x14e458142538b56)) (q (w 0xd3c22a45a18b3e 0x89c03083768b5b 0x27842b480c506ae 0x138c55f8a47068e) (w 0x138e2ae80e10f0a 0x267a2b4c067142d 0x16de26c84250a72 0x174a1b3c367149d))) (q (q (w 0x1de41af80610afa 0x16ee0be840c8afb 0x11822e2c0c512a1 0x8e28081010046) (w 0x1a6a080c4e30aa1 0x1de42be806713c2 0x1e12280c77d07de 0xed4280855194e2)) (q (w 0x14e450d40238046 0x1e1a280c3c1076a 0x138c24541018202 0x138e294848b8f0e) (w 0x1a8441b88130201 0x14043c487730616 0x109c38741018efa 0x138c2a1840f0202)))))))) (q (q (q (q (q (q (q (w 0x11c4e8457d841e 0x2ec288869b050a 0x6d40858459018a 0xd3c3ba85db02ee) (w 0x1166196877c808f 0x1164378887f1115 0xf1408b840c88b3 0x171e28d80bb015e)) (q (w 0x5640b889691199 0x314015810b07f2 0x152c22c85c70d36 0x11c24582fb0aba) (w 0x1ab431387730046 0x138c2a186a11152 0xf7c10785010f12 0x15f41f0853d0efe))) (q (q (w 0x1df2011c3c1076a 0x8c38781010836 0x14043c4820f0a86 0x14fc50d402389c6) (w 0xf041da8023008f 0x8e1da83c10aa2 0x2a5c52980a70025 0x40608d8976814f)) (q (w 0x234a08dc5290bcd 0x15542c98a09046e 0xac0538886841f 0x167410740a7876a) (w 0x8de17d8878841f 0x24c04b817b00fd 0x1841b080ca80ff 0x2fe05f82808197)))) (q (q (q (w 0xb9e0d282e70501 0xd863b1889b0fb5 0x254a1e0c1a511dd 0x58438d44598dc2) (w 0xfb43e8448b8dba 0x139c1f988ba89c7 0xcbc2c385850436 0x1a8441b86ad0c76)) (q (w 0x99c1c2855d1316 0x14a416488e70a96 0xc8a10dc6a3103a 0x31400943238246) (w 0x9ac56344e78176 0x1c3436786ef0216 0x7c273832309ce 0xa543b687bd0ec6))) (q (q (w 0x234065426b868e 0xca404f870d04d6 0x22dc0b88332811b 0x111410681ab018a) (w 0x10ec2478af7068e 0xa3c073855d039e 0x32c149808c8197 0x2322046c0e70286)) (q (w 0x32e2878505155a 0x1662026c48d0099 0x9ae2a4850b150a 0xb3419781ff0ac5) (w 0xc8e13088e8859b 0x71a199cae714f1 0x113c02641c79616 0x4061368100809b))))) (q (q (q (q (w 0x15c2136c3b90899 0x23dc2f5444d884a 0xffe25683fe8a03 0x23a19fc52d067d) (w 0xe2421f408f86c6 0x95e2d58256887f 0x1c2237c52d08dd 0x14fc0c3407182b6)) (q (w 0x1e3c23c879482b7 0x2b240a48028830f 0xc6e256831a8053 0x154637c84790dfd) (w 0xb4c08d820111c1 0x207435685cd0a52 0x102432642018d46 0x152c294831705ae))) (q (q (w 0xb5e301865f06fe 0xdfe2a683f30ac9 0x62c1ac838b06e9 0x8640ec4359892e) (w 0x38c07686948433 0x10ec247886a86eb 0x2f456144098a7a 0x16ac1c584fa8ae3)) (q (w 0x96c23884bf029a 0x1dba0a6c9cb05d2 0xa6c070425b803e 0x15f62b0863085d3) (w 0x13fa2c9c26111e5 0x148c22344ff80ce 0x189c45488168b3b 0x21e22e3c6ad0d42)))) (q (q (q (w 0x1622e7c5431146 0x1660ed81d90496 0x1faa0edc9fd0449 0xb44111422587d6) (w 0xdf2168c52b11c2 0x38c33145d38752 0x141c55d45d581da 0x6d426985430a12)) (q (w 0x1fac1f787d08a0f 0x177614d88070bb7 0x17741f58a470fbd 0x1fac063829b100e) (w 0x150c45183d88bbb 0x8c3bd45e185f2 0x6c422b45e787d6 0x151450741b1899a))) (q (q (w 0xd7c03580b888af 0x1b2c31d82368173 0x7c415180748bd7 0x7c624f834706fa) (w 0x1a6a2f5c5eb10d1 0x7c403080671596 0x1df41f4877910fe 0x12a22f6c0230ef6)) (q (w 0x17ac3c444a985f6 0x7c42a382b10a5e 0x1dd41f48779093e 0xfd4011877b0a76) (w 0x17b41e488c70a82 0x1df2011c0e10efa 0x8e01187850bce 0x2562060c0c10421)))))) (q (q (q (q (q (w 0x275c14540e1891e 0xbec0da847b09a6 0x229a0f8c6ad0c4e 0x8620b0c2f902c2) (w 0x6be0d786270bfe 0x8a108c2570aed 0x32c2624219852e 0x2da065c2fb036a)) (q (w 0x29fc00e80d101aa 0x95e1478022816f 0xd9a145c9330c9d 0xfbc3d3428f81da) (w 0xac6064883e852f 0x29021e4c4d50099 0x25da269c33f1172 0x2f408b891b0a36))) (q (q (w 0xac411340bd81e6 0x2f61da8871017a 0x13440dc89870451 0x2b9a079c309043e) (w 0x291c058846d053a 0x87e07487bd0fe2 0x106c2d1829f0e01 0x1f6c10f871f0616)) (q (w 0x291a10fc80307d6 0xa7e07682298296 0xa7c1f1835f0451 0x1f6a114c3b50a72) (w 0x201411482b187d6 0xa8440087cd043e 0x30c52382b0843f 0x1c0415088010f9a)))) (q (q (q (w 0x87e401821f05aa 0x13fc0858061044d 0xf7c1a3858a8453 0x291c0a5806106be) (w 0x87c00f87db053e 0x52e3e682a11002 0x1f9a10fc0e10665 0x1e620a5c2190296)) (q (w 0x46a0a5c14b0522 0x7c3eb429f85c6 0xb8e00f87d48563 0x23a1afc22f0b61) (w 0x213c13343e3876a 0xd1c1ac44d1897a 0x1e3a1acc7930876 0x13dc3c8835907d2))) (q (q (w 0x49c19b43598f26 0x9544d9817e824f 0xe8c124812682ff 0x123421d88de824f) (w 0xd6614a835884ab 0x24226ac4b513c5 0x48409d40918302 0x135c1b184688243)) (q (w 0x1041c5837a88d3 0xd641418925073a 0xa6c011439d8876 0x2fe13480be89ef) (w 0x9a6291893f0025 0x178a29dc02115ed 0x49c402457784e2 0x111c26484b509ea))))) (q (q (q (q (w 0x10ec246804d1246 0xbbc061870702d6 0x1f4c01085770046 0x49e3d987ed0a76) (w 0xefc09382a30ee1 0x49c4438556824f 0x49e29d87d30fda 0x42c060805b0025)) (q (w 0x49e15081268183 0x724006829b04dd 0xa8c1ac82830a62 0x7bc1c8855b15b6) (w 0x134223856f098e 0xeec010843b091a 0x1fb2006c923024e 0x840fc800d020e))) (q (q (w 0x1361648aa8801b 0x239406781ad13c9 0x3b4113412795ae 0x22ec0f185bc83f3) (w 0x3417d87a683c7 0x9be150822f06b2 0x1394177c5b11245 0xeee11782a10aba)) (q (w 0x78a1dfc26110d9 0x2a1c2c283f3070a 0x1b2c473856303c7 0x8c29683bf0d7a) (w 0xa0c055844f0536 0xa8c3b287e504de 0xa843d3854b06b2 0xeee1dd822f001a)))) (q (q (q (w 0x1e9c1dd82c909ed 0x9a408543bb8542 0x102c09f8ab1002a 0x118c067871b0186) (w 0x2b5c4728a370dfa 0x8c16382bb058a 0x2ac29885810536 0xae41ac87e50506)) (q (w 0x9a655986fc827f 0x270229dc023058e 0xb1c1ac813f146e 0x12209fc29b0046) (w 0x1f400980c10096 0x5640a08149004e 0x4fc40c8631066a 0xf2c28f852314ba))) (q (q (w 0x30c20585711562 0xa6c01182c70dfa 0x1d941418531091a 0x14ea013c2b906b2) (w 0x3401387d50536 0x1e9c54487e70492 0x2b5c27b40278eca 0x8c1b1812680fb)) (q (w 0x12341ac87a70536 0x6b450c8588824f 0x1cbc47283cf027f 0xd64298829b0046) (w 0x506246843b001a 0x8c207813f11c9 0x5043ea829b024e 0x34298843b091a))))))) (q (q (q (q (q (q (w 0xcbc31888371032 0x9c54487e70492 0x1fac1ac87650f4e 0x27c151822f0776) (w 0x99a013c26f0542 0x1b2c473898b03c6 0x2ac2a583bf0d7a 0x49e29682c90506)) (q (w 0x118a09fc1f90f41 0x153c4718287013a 0x27613082830156 0x1c4c0af830b0a05) (w 0x3406780e9081e 0xd8c53b8a1b05da 0x9c1ac853107f2 0xa3c0094141876a))) (q (q (w 0xed4443802b0176 0x78e1f487a28293 0x2acc3d2840b0116 0x1ec4013843b0546) (w 0x2bc40f1408b891a 0x10ec15185310f4a 0x5220fcc027091a 0x2a843d183a30282)) (q (w 0xa6c04586f503f2 0xa8c1ac82830f62 0x22e3d6809f004e 0x22c2ae857f05dd) (w 0x22c117800c8117 0x4fc07187a08117 0x5062c68255027f 0x124c21d84d70315)))) (q (q (q (w 0x2642045c0270116 0xa84045414981d2 0x62e0678a1a8117 0x49a0fcc52d09ed) (w 0x137c2d8412785f6 0x14c4223854709ea 0x123421d808b0652 0x21a212ac027145e)) (q (w 0x9d40068611106e 0x8c26f82610592 0x28bc0458359034a 0x6aa0d2c197004e) (w 0xa8c12a81a50536 0x1c18941a58aba 0x10ec2468a2f034a 0xa8c1ac82830a62))) (q (q (w 0x29320d2c1f9004e 0x2ac31383bf01b6 0x29ba0fcc2610506 0x564270425586be) (w 0x39434b863b12e6 0x14c43e28313022a 0x10ec1ac83290506 0x9c51784c9091a)) (q (w 0x92414d80230592 0x6943b1808b0fb6 0x157419482550546 0x3960d287190116) (w 0x139400181270019 0xe2ae8359089e 0x111c04e84b509a1 0x65c0cd81991032))))) (q (q (q (q (w 0x20c08488f30c62 0x39412482f902ca 0xb2429680030fb6 0x123414d802304c2) (w 0x6943b187d90876 0x22c01382a306b2 0x2762ae81268007 0x28bc49181410b61)) (q (w 0x22c2ae8329013e 0x11a2072c003004e 0xa6c0118709035a 0xc045802706b2) (w 0x32001c0e50926 0xe07280030792 0x161428785910509 0x1a5c3468627106e))) (q (q (w 0xe4417d84830222 0x8bc00680270492 0x39626483590116 0x252c20b80f90f89) (w 0x724270800702b2 0x1c5c21d848d0092 0x14c4124834501ca 0xa8c194809f0506)) (q (w 0x8bc006835905f6 0xe5426480270116 0xf7c3b1409f8722 0x10ec246804907d2) (w 0xa0c298809f0ec2 0xe5401383590546 0x82c482409f8722 0x8e4370809300fe)))) (q (q (q (w 0x105c0a487da80ff 0x1c7c27081591296 0x104003807f068a 0x123449280490392) (w 0x27c401876b0876 0x135c1cc83910716 0xca414185310992 0xd6417d80030546)) (q (w 0x9c045822f001a 0xe72001c027145e 0x9c1518a2f0722 0x1bea001c003092e) (w 0x33c41440078816 0x1e9416786fa801b 0x1263108578804f 0x1ca03fc2bb037d))) (q (q (w 0x12456b4073835a 0xbe40f640498a96 0x239c09582768117 0xb3c2968261028e) (w 0x27e17d81ec8127 0x39613082fb11e5 0x2182088c1b50ad5 0x27841a3849f0ad2)) (q (w 0x28fa095c729024f 0x150442241418816 0x189c03e41a58652 0x1d6c386897f0d96) (w 0x1d9426580ef01d2 0x169c3ae87710ed6 0x1d9c3b785a90b36 0x1bba03ec0cf0006)))))) (q (q (q (q (q (w 0x115a0dfc41d111a 0x1d920e4c5330aaa 0xba4081870d037e 0xf5c2a0884501d2) (w 0x14cc2a381c90ee2 0x1f61ed855d00fa 0x1094286839111a5 0x258c52341038a72)) (q (w 0x2a3c4b18460837f 0x1d820e4c539076a 0x38c32a834907de 0x14e41da83e1151e) (w 0x7260d2876d0392 0x722105c3eb0ec5 0x1db41058771084a 0x10ac49b41c9834a))) (q (q (w 0x95628f83c6845f 0x82a0e4c1c90ec9 0x6943b6876508ba 0xa6e1ab814884df) (w 0x1a1a105c70d0416 0x6943b6830b043e 0x21942ae826f0392 0x82c0e483290836)) (q (w 0x219a0e4c1a50eda 0x7243b2420b8506 0x96c0df87628393 0x6fe0e481a50eda) (w 0xd1c10fc3570ded 0x72412d8763037e 0x17ba0dfc1a50eda 0xd1c03a40c98192)))) (q (q (q (w 0x38c1a6865480eb 0x4ae09587608393 0x4aa137c52d0b91 0x2a444b1412b87d2) (w 0x4ac3b18533076a 0x3a450e80c08257 0x5b438686ef0da6 0x1ca40ac816502d6)) (q (w 0x722060c1a50eba 0xed40c6850d0096 0xfd2025c12b08c2 0x15b4067875b013e) (w 0x6943ae854114a6 0x28442ba409f876a 0x1c3432a875b10aa 0xe5c07180ed01de))) (q (q (w 0x29d450d843f084e 0x304299876f013e 0x4ac44383f9076a 0x291c3b0804b0ee2) (w 0x31c011404b8256 0x3061408022813f 0x8a063c2990045 0x9c4152412b8352)) (q (w 0x6a613881aa831b 0x8a0d5c9410045 0x33401141c9928a 0xa065608022819b) (w 0x241a14cc84d0045 0x27ec01142a584e2 0x206040802285d3 0x2992177c2711495))))) (q (q (q (q (w 0x9c4012431384e2 0xc6e138831a804b 0x8a173c2e70045 0x9c4014432f8782) (w 0xd262ee80228053 0x1d2011c0bf0045 0x364045407584e2 0x2fe24d837a8117)) (q (w 0x37418083070c0d 0x1600285c10bb2 0x1962138ca390f89 0x13b432b82a91332) (w 0x1a4c351881d053e 0x20dc4fa84db0d52 0x14a42a183810d42 0xc3416b42a98a96))) (q (q (w 0xb5e20f8423060a 0x18ca096c52b0259 0x25f2180c97304de 0x105c53e43599152) (w 0xe5e0c4866486bf 0x112a1cec1b51221 0xf2c29180c50626 0x52c3d643138786)) (q (w 0xc5618a8a1e8777 0x22a4142851112f9 0xf0635686a10c4e 0xb4c0ec81ff0235) (w 0x6d41e041ff8332 0x7bc17081208783 0x5160a288e28243 0x6ce0d980d50511)))) (q (q (q (w 0x51613081450511 0xad41f380e90151 0x9841638a7e8153 0xad639f812683df) (w 0xb2416380070fbd 0xb8614a8790800f 0xb841e4c1b50e11 0x1f843ef87d5079f)) (q (w 0xc3eb89f90b4e 0x1d8c15087a50a8e 0xf3e1e7876287af 0x6dc00c826509b9) (w 0xcac0ff88db067e 0x5fc21688130ea2 0x207441b89e70c1a 0xfec31d85ff0b9a))) (q (q (w 0x1ab435186a1070a 0x11ec2a1829f05ba 0x1edc3ec83cf0fba 0x152c164852d0ec6) (w 0x1e4404686ea8033 0x12ec38c8763013a 0x643eb80030fba 0xbd41fd8316811b)) (q (w 0x86c14f82dd05fa 0xb2429681e50902 0x1f5c00187dd011a 0x663b187b70032) (w 0x174a046c2190f49 0xa843d2417f8936 0x86e15087dc83ff 0x188c26286770d11))))))))) (q (q (q (q (q (q (q (q (w 0xbec47284cb05eb 0x203443b89188657 0x6d417d84c4879f 0xf9e15187dc87b7) (w 0x936126816d001d 0x1e9411b836d0c61 0x1d8c0da87d50436 0x1f7400187d707ce)) (q (w 0x1bec20e84f686db 0x1b6c0c0817b0f4a 0x106c3ee830b06da 0x6063ee82e10faa) (w 0x25d21b6c2950fb9 0x17c41108111033e 0x170440c85fb0d26 0x34431886350c6e))) (q (q (w 0x247c19a805500a6 0x11dc0da82f911a2 0x1edc17083a30492 0x1f543ee80030fae) (w 0x1f6c1f387630f4a 0x9f40ac821b04e2 0x1f7c0c087e10b36 0x29a43e240558fba)) (q (w 0x2c043ee419f8fba 0x1560c087e100aa 0x13dc0c0c2c91229 0xc3eb81b505f2) (w 0xb843ee83e70ec6 0x5643ee821b0f4a 0x11f44d4405580aa 0xad430d850b0f8a)))) (q (q (q (w 0x66c2b28a030512 0x14b4130826f08de 0x2064454881d09ee 0x6d40e986310c66) (w 0x9c202836d0f22 0xc3eb87b70fb2 0x5c437d87d50fba 0x1d8c0ba86db048e)) (q (w 0x1c640bb87a507ce 0x2bfc3e2402780aa 0x166c1d28a3908e2 0x18d43f0827d0bf6) (w 0x984123845f1196 0xc3eb81b5058e 0x1f7414a84f70f22 0x5c437d81590faa))) (q (q (w 0xf9c3b181750db6 0x15438c81770f4a 0x295a013c0270fbe 0x9c43ee40558996) (w 0x1c64067822e83a7 0x238c48c828905e2 0x74c08a86970c4e 0x1f5c0da80270faa)) (q (w 0xdb43c882610006 0x1f842cd855504fa 0x1d8c3ed82490fba 0x1354279421b87ce) (w 0x74c32983a30572 0x188c40c86930c62 0x13242fe82f10442 0x1f5c3ed82490436))))) (q (q (q (q (w 0xf9c3b187d50006 0x166c13e836d0f22 0xe920e9c7dd0fc2 0x1f743f081d30932) (w 0x126415283d683a7 0x6d40e9832b0fb6 0xc3eb836d0f22 0x74e1f387630fba)) (q (w 0xbc42a4831f0d11 0x22a435e88e30aca 0x14b430885cd1032 0x12641eb421b8592) (w 0x74c3ef801904fa 0x8be3ee83e70faa 0x17e41b0813d0221 0x1d8c0da80270c3e))) (q (q (w 0x1f7400187d707ce 0x5c2b242718fb6 0x25cc17b8431135a 0x206440e86310106) (w 0x9f6164852d0c3e 0x160c4b9850b1185 0x17dc2dc88a90c6e 0x7409e861b06c2)) (q (w 0x2aa4470833f0162 0x9c3ec8891103a 0x9840da82c90a5a 0x1f7c11787db04fa) (w 0x1f541f3876303a6 0x1edc3ee80030fae 0x183400b83f6804f 0x173425b80a30142)))) (q (q (q (w 0x2aa427980051342 0x10cc00d80330332 0x4440588431085e 0x1a3c138897306c2) (w 0xa2401386330bf2 0x92413e88e313fa 0x6d4130822f0fb6 0xc3eb87b70fb2)) (q (w 0x1f541f387630fba 0xb840e987df0592 0x643ef401b8fba 0x67c1eb87e1054a) (w 0x11c423b847d0fb6 0x1f7400187d70036 0x13dc1f387630faa 0xbd411040198fba))) (q (q (w 0x640ff401b836a 0x15cc26340198fba 0x18f41cd8698804f 0xd3c01e835506ee) (w 0x6d4008845b1212 0xda441b88a90996 0x123c45983788023 0x1f642b480110fae)) (q (w 0x1ab431387630e7e 0x150c35486930d42 0x27841a383690a56 0xce19e818c8023) (w 0xcc00483190319 0x112c109802e8067 0x60c019402f834e 0xf644780338b32)))))) (q (q (q (q (q (w 0x171a050c3110319 0x92c3a240a3836a 0x1fcc3cd86e3100e 0x8720cfc7fb0fba) (w 0x132c2a5863f1482 0x1e443ca879d07aa 0x1a8c40e86ad0b9a 0x1a8441b88a90c96)) (q (w 0x1f5c1f587e2834f 0x1ff40d38909036a 0x1ab43518627103a 0xec41a0852b0a86) (w 0x16ec08541a7876a 0x2440cf81a7019e 0x112c0cb80250042 0xbc1fc8341098e))) (q (q (w 0x1f82048c3b50a46 0x4600f87910022 0x1b4406d833900b1 0x9ec18483030bee) (w 0x98420b801b06be 0x20243f484cb036a 0x1fec3ee87f30f36 0x6fc0a580910022)) (q (w 0x541a7847106d2 0x146428f83b5007a 0x4c5168523005e 0xe3c1c9835b09ce) (w 0x126c24783770722 0x15a40a9837d093e 0x46005834713c2 0x63202cc1b511f1)))) (q (q (q (w 0xd1c1be849f0022 0x2c4f0856902a6 0x96c16482dc8023 0x2463b1875d0ee2) (w 0x112c0cb846f0fd5 0x1a8c00f83eb098e 0xffa0a5c52b0a86 0x24b417e838301ee)) (q (w 0xb7452b86410a22 0x132c22a82490ca6 0x52c3eb87db0f4a 0x22a435685cd0c76) (w 0x1aa434986a1106e 0x1e9207bc52b0a86 0xb243f54007800e 0x7c1f587a70297))) (q (q (w 0x3de1fc80f7000e 0x1f84010801f06e5 0x2461fc809101ee 0x1a040ab81190819) (w 0x182c39082f101ce 0x201c29682c91072 0x6b41af40f787f2 0xbc40738631051a)) (q (w 0xb1c4a5872112e6 0x1c0c20b841d02d6 0x92407b840b0fd2 0x20043d788090996) (w 0x2443ee87f30eda 0xd3c24d84710a4a 0xbc01e8a2d0726 0xe3c27380130a46))))) (q (q (q (q (w 0x127c247839106b6 0x54c1a3837706fa 0x147c1da89e10ad2 0xa44008800b0a32) (w 0x9c06040118022 0xbc008812b0102 0xd6c2738013145a 0x126c1bb85230a4a)) (q (w 0x2784005856906fa 0x2aa43cd4011868e 0x90c36040278522 0x1a4c27584f3099a) (w 0x97c35e86bb0b9a 0xf629687fb0682 0x5a040c16b0601 0x2264339850b1446))) (q (q (w 0xb543cd826104de 0xb540404017880a 0xa4400b4081880a 0x1ebc25a844b032e) (w 0x20424787f3007a 0x1c0c40082d5080a 0x126c3b688070fd2 0xd041a38075093e)) (q (w 0x28b4058839b0a46 0x10340de80130062 0x5e00589e10022 0x218c0d083a9098d) (w 0x4429183470382 0x117c2378632807b 0x1e6c30f85268103 0x8a4067829108de)))) (q (q (q (w 0x1db404087af02fa 0x9840da861c8103 0x8a406782910f36 0x20416487af02fa) (w 0x2063b688010496 0x2462da833b0241 0x4c2c785991116 0x84c421802f1012)) (q (w 0x65c22584b5098e 0x1b8c07087f30102 0xeac1c488010a5a 0xea440387e90716) (w 0x30c04a812707f2 0x147c28c8347002e 0x441cd85690a46 0x5e01e89e10016))) (q (q (w 0xd1c00b84710f81 0x444f0800b0ad2 0x104c2cc87e0802f 0x2431480a10822) (w 0x434393855f062e 0x4ec0ec84f30522 0x6fc0be824b0452 0xb241dd82b90682)) (q (w 0x82004c36908de 0x116442e84cb0b1e 0x150442f87a90b6a 0x149c36b403d8776) (w 0x8a436f80cf0522 0xf40df817d0012 0x11bc349863f0592 0x1aa431385ff0b9a))))))) (q (q (q (q (q (q (w 0xda42a186ad0d46 0x65c238852b0a82 0x157c3154009804a 0x13cc278848908a6) (w 0x11bc34981d905a6 0x1ab435186a90bfe 0x1f9436e824b03ca 0x243b287e30fce)) (q (w 0x54238852b0682 0x8943ef4009832e 0x131c2258009007b 0xec428f8519005e) (w 0xef41fc839b0ad2 0xeac1c5800b081a 0xd1c29188d90712 0x444f083a901c2))) (q (q (w 0x18fa004c017076a 0x10542258755032e 0x12d425c84b7099a 0x58c27984f1086a) (w 0x1d8c3eb87190496 0x1ab42e6834107d6 0x1aa434986ab0cd2 0x150c351881d131e)) (q (w 0xb2422f40818a56 0x18ec04083bb0ed6 0x20629585430d5a 0x20604083eb0db5) (w 0x6a42c780910b31 0x132c2258021004a 0x1a4c27984f1096a 0x1b7412581e50d52)))) (q (q (q (w 0x2043b287e30fce 0x24009888b007a 0xe2446c80e108e2 0x10341d4838b0756) (w 0xd1c1b483f9077a 0xed4291851f0a32 0x2c008839b0ad2 0x2600b854113c2)) (q (w 0x9dc36085110361 0x1a842e688a912da 0x1f940f282d50d5a 0x1d943f187e70dfa) (w 0x6c435b40258a56 0x9dc0cc819b0a22 0x8f44e4408184e6 0xb541f586fa8123))) (q (q (w 0x22a435685cd0102 0x28629585430d42 0x38616a840504dd 0x1bfc37780a10e01) (w 0x1aa4349817901c2 0xe6c01285430d46 0x123c018803d0a56 0x4c05884710936)) (q (w 0x6f45168075012a 0xed41a083470012 0x5c4f0800b0022 0xd1c25187c08013) (w 0x444f0800b0ad2 0x96189857a802f 0x13c42cf84cb0041 0x1aa421c86930f4a))))) (q (q (q (q (w 0x1b6c2a181690496 0xb8c3b187db0df6 0xf6295801f0562 0x1c843cd830b0035) (w 0x214c4f686ed0996 0x13a03ac329067a 0x7643cd81ad01d6 0xbc440c85fb0442)) (q (w 0x117c2cc86310c6a 0x1d43d785b31022 0x4c400824b0aba 0x13c2009c51f0a32) (w 0x1d626584171202 0xbc03a80331011 0x1c0c0b4824b0026 0x1fa440087f30dc6))) (q (q (w 0x146401e80190eda 0x148c2258197076a 0x9420583bd07f2 0x92c03a40138a3e) (w 0x1fcc371870302d2 0x643b687e91002 0x132c1208542805f 0xac43b187db0db6)) (q (w 0x84017852b003e 0xfe4205801311a6 0x147c28c844b004a 0x1a92009c3b50a46) (w 0x1f6c36d85430496 0x86295801f0ec6 0x39c3d78a210e41 0xbc43cd828d0522)))) (q (q (q (w 0xd7c08981ad036a 0x20dc29285190996 0x16645698852804b 0x18ec012880911a6) (w 0x92c27986970d1a 0x1fa440087f30dc6 0x12d401080190eda 0xe341d583890026)) (q (w 0x126c24783710716 0x15743e08471093e 0x147c28c83470012 0x441cd8569076a) (w 0x2600b89e10016 0x1c840da80d9123d 0x214c17889130f36 0x202446985990306))) (q (q (w 0x102c381802f02d2 0x641fc855d065e 0x1b8c12587f30fd2 0x2022009c76d1002) (w 0x16d40b6858f00ea 0xe6c00982190f5e 0x1fcc3f4801907f2 0x1db440086e30496)) (q (w 0x150c265822a8027 0x1f8c3f387ed08b2 0x14a410c83eb0eca 0x961cd801f0692) (w 0x95c26580cb0f21 0x1d8c3eb87db0fc2 0x1692012c025011a 0x116431a8197036a)))))) (q (q (q (q (q (w 0x1b6c43c844b0f22 0xb8c2b781830ec6 0x16d4197801f0562 0x8642da40338652) (w 0xbc4019808d003e 0x4c012858f0b32 0xe241bc8471091e 0xea41c583ab070e)) (q (w 0x5c0048281024e 0x148c1da85690022 0xd1c00585190a3e 0x132c3f0400993c2) (w 0xae400384f11336 0x1b6c25a80810496 0xac401087630fb6 0xe6c0bc840d003e))) (q (q (w 0x1a8445486ad0b9a 0x14ac2a186a90d26 0x2602003c0311302 0xd0400380118756) (w 0x2ada003c0610162 0xccc0034013891e 0x22fc0d581eb043e 0x278411380610026)) (q (w 0x240f38613040a 0x7cc5624007868e 0x1eba00bc7770396 0x1c415c82c71336) (w 0x12d42f286930122 0x10d44f4866d0cce 0x5a412587fb0832 0x27b400b804e8043)))) (q (q (q (w 0x20242aa80210e42 0xe2c1c686e3005e 0x1db41d58389081a 0x1fa440087f30e06) (w 0xe1c1bc8471093e 0x2c40d583410736 0x18400983f9117e 0x89c10f80070032)) (q (w 0x79c309820513c2 0x26040f583470012 0xd1c4f0822700c2 0xdf2003c009040a) (w 0x81424d83a9142e 0x2c1a389e10012 0x1740084007800e 0x2e16483008013))) (q (q (w 0x1d82008c4270179 0x4e3b283ef000e 0xbb200bc52b155d 0x86009876d084e) (w 0x84213807d07c1 0x4c3b68533076a 0x4c18e876c8043 0x33420e86ee804b)) (q (w 0x1db40d2875d0192 0x21bc528402f8026 0xfe43b583a30067 0x106c0178887004a) (w 0x1d74001876702ca 0x1c34009876d034a 0x40a012c7610042 0x1d9401287710b36))))) (q (q (q (q (w 0x96009876d076a 0x4c3b685331399 0x1dc401788be807b 0xed40128765007a) (w 0x22012c0210e1a 0x132c1a28ae3068e 0xf43b587650ee2 0x1d740018767055e)) (q (w 0x94010870d034a 0x26009876d0a66 0x221c34183d3013d 0x10d427583f911fe) (w 0xe8c198823f048a 0x15743b48165001e 0x2457782ff0ec2 0x1a4c365863b0996))) (q (q (w 0x294436486690d8e 0x103c00187670ed6 0xed42998025151e 0x4c3b681a50eba) (w 0xc743b280210e1a 0x1dc2004c0130eda 0x945478009084a 0x4c3b68533076a)) (q (w 0x2402587648013 0x1d92004c0130eda 0x1d8c003876107d2 0x7ec47040098012) (w 0x238c01d882c801f 0x2bc16c811c8027 0x9614e80088043 0xbe31885051349)))) (q (q (q (w 0x132c454883715b9 0x12e4858564807b 0xda027c52914f5 0x9940cd80810e9a) (w 0x9dc139851104c6 0x45c4bb403788fa 0x1c612b879a80bb 0x1baa03ac5410031)) (q (w 0x2063ea807d800e 0x1a1a046c17515e9 0x251c49c40958616 0x206c1f787168143) (w 0x3264ed897c817b 0x224a066c0070f9d 0x1a3206cc0e301da 0xbec0da8a57007a))) (q (q (w 0x1c0e340e18996 0x1f4a075c54101cf 0x17c00440f7800e 0x172c0a2813080bf) (w 0x44e0718a1c821b 0xfa408cc0070fa1 0x49e1f487c8823b 0x224440e804b1551)) (q (w 0x1c3c7404b8a5a 0x4c61f480188257 0x43209dc4a10011 0x43630886191032) (w 0x1f8c0a2c3ef0f91 0x55e24a822682a7 0x5a6428830b0fd9 0x11fc3f184090f8d)))))))) (q (q (q (q (q (q (w 0x210a0bcc7e708e6 0x9620c1c4b70802 0x11fc3f9419f803a 0x260c24541a188ea) (w 0x59e0b386fc834b 0x2a4a0d3c4a70011 0x12cc18d41ab884e 0x4fe0c7813e8363)) (q (w 0x2420bfc34b02fd 0x2844ad409188ee 0x6f625685bc8143 0xc5a096c15d0259) (w 0x11ec06541bf899e 0x7062d582108197 0xce2013c2a1004d 0xd0400241cb8336))) (q (q (w 0x74e13082ac800b 0x220f3c2a30011 0x124400441eb893a 0x1a6034800883e7) (w 0x22036c06d0011 0xa4c004406580ca 0x7160e2800883f7 0x220e1c1c30011)) (q (w 0x31c00441a38346 0x31e0e781cc8013 0x12aa0d4c1cf0351 0x73c03741cd839e) (w 0x6360e7818c80df 0x1114224820d0351 0x7fe00387a2839f 0x1f3a102c30b1059)))) (q (q (q (w 0xe4c054420d907a 0x5540a8851d0a3e 0x5c411d40a9926e 0x88443b8a9482a3) (w 0xdea108c2f90492 0x138a0d3c06d034e 0xa443d142138e6a 0x1a1c10fc2ff043b)) (q (w 0x84c3c7842112b6 0x7ec272801f0fa2 0x1c5c00f82130f1e 0x118c0f0421387da) (w 0x4fc3dd80150586 0x20b4471801301a2 0x133c31385cd103a 0x103c35686a30402))) (q (q (w 0x14ac04a854309b6 0x9842a587cb0f6a 0x5618581d70f92 0x14f4264836308c9) (w 0x238a0f0c43b08e2 0x2554365862700e6 0x54238843b03c2 0xc2c0eb87c90a7a)) (q (w 0x82c3d140158fa2 0x46c27484bd00e7 0x1ca08dc4e512b6 0x46a0f0c7d10592) (w 0x1ca08dc95510ea 0x256c08d807385fe 0x1cc4aa411b89ca 0x78408d86b3106e))))) (q (q (q (q (w 0x70c21d84670992 0x1f44272847112b6 0x1ce00a878f0a7e 0x18341d882630209) (w 0x103c20f83e1037e 0x3bc10f89550d0e 0x1f2c3da829f096e 0x150c35088370a7e)) (q (w 0xb2410e41058a56 0x1e3c3e88073020a 0x107c18b4015802a 0xc3418288370cf6) (w 0x132c0eb86a10552 0x544e587c90a86 0x1f2c3da84e50a56 0x25200ac7c50fa2))) (q (q (w 0x1fac185882d122e 0x14f41f783b50f26 0x11fc2a186ad0c4e 0x1ce2958213002a) (w 0xe6039853d0071 0xe0418582ab05ad 0x207426581d70cf6 0x150c35088370d46)) (q (w 0xd041f787e30a96 0xf7a039c52b08fe 0x33c207850b0b5a 0xc2c41683150b0a) (w 0x20dc45486ad0c4e 0x132c29585430d42 0x103c1a7828a812b 0x3bc4768a2b020b)))) (q (q (q (w 0x1fd404a879d0a7e 0x1a84454883700e6 0x5423f852b0a86 0xfbc3ea82130072) (w 0x1f5200ac213002a 0x1e8a01cc2130dd6 0x2acc3794073852e 0x139451d81d1025a)) (q (w 0x1cc09682688237 0x6740678a068387 0x14f455986f9058e 0x13940e189cb08fe) (w 0xe4039811b04c2 0x33c416411b802a 0x14f43138a1b0616 0x2542a187e30d5a))) (q (q (w 0x11fc29583b51622 0x46e01c811b0f8e 0x14f4313818b1059 0x2542a187c90d5a) (w 0x70e1da852b0616 0x23a0e8c3ef04fd 0x70c238814d0876 0x1be420e87a303a2)) (q (w 0x46c1f783b51566 0x8ca00ac039002a 0x7140ab835d0716 0x11cc0bc87e304ba) (w 0xe627284710902 0x33c07782050f25 0x3be2958aad011f 0x227a08dc0250f4d)))))) (q (q (q (q (w 0x482045c1590116 0x7b4004407b80f6 0x17840a6c1a50243 0x16544d187a705f2) (w 0x13942948a450e36 0x1b741da856d0f26 0x5360a6811a82af 0xbc40a683c10a85)) (q (w 0x1e4c42a847902ae 0xe4c06783750fc6 0x29dc2b6834f070e 0x10942868a1b09b2) (w 0x291429c83b50f8e 0x1f5455987eb0a52 0x55e1da8a76829b 0x215436e81610235))) (q (q (w 0xe1c1c983750f26 0x10942868a1b0ada 0x14a4522871b076a 0x1f9c23f8ab30fd6) (w 0x1f5429c87c7029a 0x79208dc0071616 0xd3c06787930146 0x10942868a1b0ada)) (q (w 0x1f5429c83b50fc6 0x46c53b87c708fe 0x2acc3f5814d0fce 0x1c58587d5076a) (w 0x1fac0f684f68147 0x215406b82f9034a 0xe4406783750f26 0x286c2b683870726)))) (w 0x1e9c29784250a1a 0x35e41a871b0542 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9482761497892474323009),(1,2040039),(2,2150148362716445149295238034014212),(3,201),(4,426024),(5,309519165370242854677112946708),(6,13024081429407973490743),(7,93091568025197764837515309),(8,118210990170269),(9,1396149973036736519),(10,60452120723882431666888735),(11,93091752515155400356765716),(12,14362280022),(13,314470019275912664308439752745),(15,16979533911),(16,42041095150616714808258049297402200211),(17,103365100068916),(18,1581096),(19,93094409116554826485243924),(20,5111761502976050173704969630416949),(21,14765670533),(23,11843381716801947181111),(25,21103786600415720133422095515993243679),(26,4685909879624235917343),(27,32704533607949322257717609316852706240407930216468),(28,7933005241748246306912),(30,124826276857169123924754470),(35,118211594346646),(36,38388006954214600514904086),(37,126038264890353077132386357),(38,11363757335096324431892),(39,37783396443433098956496925),(42,911162256478245238451875618857),(44,314467902216688642325637046304),(46,7932901679850490855571),(47,9195020328),(50,9195003944),(52,9731907624),(54,13490004008),(55,7379346223155702169641),(56,136347495350324),(57,109964048670784),(58,16711860310),(60,515041394060900506934109675662),(61,477897147109524877472645136517),(62,14362288225),(63,17614339910880350967769306588158156806),(64,14362288214),(65,96718677764131257546350633),(66,1157564208629350464),(67,9482761497892609032257),(69,398664147600430734537359024181),(70,999903581552427153),(71,93699683800198825311117343),(72,13577312601638340780073),(73,7708078258839841491549495354630173),(74,4361032538129263103672664084357151),(76,792721505079361672),(78,314474553042879622396837797929),(79,1220660),(80,64987142393719795766599721),(81,140198269624416),(82,8191322730618527367318),(83,1121518367771648162),(84,631423777164772987004066717846),(85,1491011),(86,1108003719927292054),(91,10801235123717297160016109384839168021),(92,64987179291709346206105745),(94,945846642134754414654158282807),(95,1085481872896082056),(96,846774597487591476),(99,1035923583015108649),(100,93997819861729392307134505),(101,38387859380282902230523945),(102,16643981384),(105,14647106643980540108804),(107,9408960992110680711264),(108,1117010915222388856),(109,11437373169107428777991),(111,16040779926),(112,314470925970277385176596537385),(114,314471831225602389870454767636),(115,2031703),(117,991319),(119,532359858528421957916154044447),(120,1139521217516265629),(121,1052364497245899770231578312751),(122,74961592138865116760277112),(123,17046683720),(124,8523395679379462021252),(125,8191322758108935544991),(126,118210789040263),(127,2576145825245948775514051426197536),(128,968376734893375635),(129,1153061709319692498),(130,945894397103030182360946376807),(131,139654150996065),(132,37781330218939061262123040),(134,51343297467445340944379911182812946452),(135,1032478867289171909012273487901),(136,89464680079549716725309476),(137,16711868563),(138,111225344864155832655675433),(140,16912449608),(142,138546787393623),(143,999917325514866823),(144,37781330218940160102629398),(146,74659102357475836835389590),(147,1035937872303890519),(148,968378384228016278),(149,12214403126),(150,38387859353240412939870237),(151,8191322747111268933782),(152,117655798030409),(153,1761413),(154,14093884489946221633567),(157,16712015912),(158,767571186850204326892520382473),(159,127008492937348),(160,139101711081605),(162,1035937873578999905),(163,314474552821352054828417941533),(164,14430027935),(165,1134959887018074165),(168,1148536115231449245),(169,126457259958374),(171,17114652887),(173,7261635009754919340917610303512674),(179,702614322790277137),(180,9371815272689663729719),(191,132504641142917),(192,37781330218940160975093792),(193,2576175539736601690325922725101645),(194,15938558905564990767164),(195,8486403093895547002934),(196,124826276857168573564903465),(197,135254360342551),(198,1116998272918396969),(199,163),(200,6288079339711810069739033793568809),(201,38387564200849226951163935),(202,314470925933343350887830331423),(206,19647258425752038611853334),(207,166648580919173126),(208,1117019159009239113),(209,11074052136),(210,86871082803233),(211,1085481872896081960),(212,774709854475821097),(213,14429708423),(215,130870057143776410199203876),(216,1711473419906539573),(217,11437229051169969790983),(222,4132561614353447010348),(223,314474553079813667132507963450),(224,76473782548159416604565666),(227,16644636759),(228,14430011444),(229,51509734987502575441508606129801043986),(230,9150666052579047833641),(231,8560307171478016008233),(233,8194355942810861777646657154154518),(234,262463237744553761983627837444),(237,3456759802611396243640586916833859183545827332),(239,9445818463005819068592),(241,900825485100638272),(243,2039848),(244,1769972931565568044),(245,16175145000),(247,19647332212729982784610326),(248,7647018130938571280943393435738153),(249,15638257704),(250,140204713124030),(252,4828269244114166900325524046922763820886802436),(253,1499176),(255,12885491776),(257,299616552193217522953412321321),(259,9371981927318366920809),(260,139647976980508),(262,9150584977884781150280),(263,77078356160951921304895650),(264,279805582297312133344009723935),(268,1581108),(269,3445813624690840464276992421554018224603308070),(272,11437445230550093045801),(273,11363739315200122454036),(275,9798992004),(278,5152281742740121750094793346826382),(282,7047444454062500708488),(283,96718751479049957876768785),(294,279807698175895001061485166609),(296,1139547611097391305),(297,1139543209829343394),(298,16845930644),(299,1499188),(303,1711436585126035516),(307,14020088513050138124341),(308,139102650105884),(309,7261734061884462672133291944763462),(310,135254360244371),(313,1387141674136010772),(316,14020097521897922011165),(327,127008023134343),(332,14765711412),(333,14430052511),(339,14093884491596093481054),(341,7181353014),(344,1139537163924217958),(345,999887088878059655),(347,14020088513050473570349),(358,940931148534693700615275003949),(360,51177732271744540592822693277680771078),(365,13577884560991651110985),(366,4686036011203080978492),(367,14429618309),(371,1139508573870653492),(372,71334962280983321713606708),(375,614079015092353718873641615413),(391,4575283472122476249132),(392,869299742987010207),(395,37783101318059661904527406),(398,139104932995287),(400,16175128791),(401,38387896201687066527186975),(402,77380661420849020725289110),(403,5152281742740121736583994464714894),(405,314470925970277376929588224038),(406,37783433390982034291671069),(415,11363757328498919055401),(416,67),(417,14429691997),(420,16912449588),(425,38386973832963681350451231),(428,124825428261902436262141993),(434,14899929223),(435,1040449725516660871),(442,118207634505824),(447,14020088509750731038780),(459,106692389562949135944310825),(462,2576175535806817837663254319800352),(463,14094442994028134785086),(466,140204713124072),(473,631423777865749263454431338653),(479,1072091135268264128056886992937),(484,314474552710815711071929016361),(487,19647258425753688349073437),(492,11806208975237504294929),(493,314473646274736963220765335593),(495,122060220711062),(497,127558852821207),(498,1148536115969646727),(504,15235530967),(526,4685909879623765975069),(542,130307766059156),(550,140754602877137),(565,38386863053417298511839264),(566,4464580473187998277652),(567,15385147558008749203492),(579,1044949476249747601),(596,96718751479049958212427805),(600,945824647734861876),(605,4686035998006323879967),(608,122060220801174),(610,314473646274736963220564008998),(617,37783433282871452972195881),(621,4686036011203483729982),(622,309517049787001539225647628292),(627,10872856710),(631,1153060609539670164),(635,2039860),(639,905311496569012357),(640,38388006967746290789048373),(643,2576165632589140860415081416417321),(649,14765711517),(656,905331287778271365),(659,11437445226701668032534),(666,37783212016539602115731488),(667,108202919607636518030991401),(680,8486403079601895841820),(684,1153060608666992797),(688,124826276857169123924820030),(691,38388007003782237519675484),(694,122060220809399),(696,14765236371),(700,14093884496544365289527),(702,97020983006032652906577982),(713,287221736446443472858439221268),(715,140754200363223),(718,129757943062692),(720,1148557007630377122),(731,140204713058519),(732,3481897),(734,33853944816848729199362092),(735,38387859353256356462649382),(737,3318039),(738,14093983877),(742,3547445),(743,299616552193190503005385203729),(744,67402300461503032393654310),(746,1135025313731870844),(747,11437553313092724973609),(749,138551887888505),(751,11474383756343523115049),(761,11806208975238779346961),(762,2576123542324171682469133957726216),(767,3547433),(771,1819512527466643500),(774,1824016129241743426),(781,3456759802610970310560007358970267057571020804),(787,3547447),(790,206716307046453),(797,3547457),(801,138552559239301),(802,1783483732595408962),(803,7932955736241568268438),(809,11806425149670295044137),(820,3514721),(835,4686036011203080994878),(841,3481969),(842,80273342496864),(847,114855184725738376880095292),(856,1134992872366907445),(858,128107198849172),(863,3137845),(870,88512699531280),(872,1396163716931960851),(885,117661166936161),(900,38388006895667805359087654),(906,2535563673064669865974011944878124),(921,51509329287318229683920250671667920900),(924,122060220211335),(928,1139547611097530583),(932,314470321470415540720478142508),(938,32039854976030800305569836),(976,8523395679379461947524),(1030,11806208974138932191261),(1036,3383607),(1037,14093884498192760234015),(1038,3416445),(1040,421971238626495623837783361260723659489286),(1042,1153061708313116883),(1043,1153060609606951132),(1050,140202162667679),(1051,3383679),(1056,3121521),(1058,8053588008),(1059,1148557009912430812),(1060,1153060609405583580),(1063,3121473),(1064,106113677393950),(1066,936835043887792261),(1083,2629943),(1088,11363464595622852853780),(1090,1139537163991171100),(1091,14765711508),(1096,3416373),(1097,1116972980930379896),(1103,88521222914078),(1104,3449209),(1106,299616552193046385068060434461),(1108,3383655),(1109,1720444883154198590),(1110,8053850152),(1111,118207634505758),(1114,37781330187413863065190431),(1120,2576175539735826751410799137669158),(1124,11437553318590417354790),(1125,38385793119740276106379296),(1127,2531625),(1130,38387896201690914952200230),(1131,10920940888539839766533),(1134,13614165527149926465544),(1136,11363716799950899028004),(1138,11437553318590417379366),(1139,14020097521899197399100),(1141,38388006895662307465281567),(1142,14899929271),(1146,59847953106111429574983815),(1149,1080990367828746281),(1158,127558516768901),(1159,8855148793948214386743),(1164,11437274089915827929119),(1167,19647332212727234408218646),(1173,1139543210366369956),(1179,631424986976067842368691495062),(1180,1035937873579024425),(1181,36574286156377732686512160),(1182,1153060609606951100),(1185,2535603292889062655211326757535792),(1194,1720444885033402430),(1195,1157565308946088000),(1197,1080973869852729385),(1205,11843278096073809510436),(1206,11363433064927097757716),(1209,11806425149670160670752),(1212,10921269719486788083750),(1214,108202698242201285109932073),(1215,14093884489946423025695),(1218,17114521801),(1225,14020088509750529458235),(1226,9408965508355497582782),(1227,9150553421901131186296),(1237,1396220891536703526),(1243,118207567093831),(1244,118203875909655),(1248,88517128732700),(1249,1396220891536728102),(1255,9150553443342144798840),(1257,77078097884006443927306402),(1262,122408425186410819356295234),(1263,8228216240753963761694),(1271,255035295166715117785609134102),(1276,140204444623080),(1278,11437445232199360462895),(1281,15385147558008279416877),(1282,106389051217826614702506001),(1283,16510541974),(1290,111225344855152483302244369),(1293,135254360342678),(1294,136903627292819),(1295,14093884491596093440062),(1301,135254360244374),(1304,3023159),(1308,140754200477897),(1309,1761463),(1311,120959769223301),(1313,1029999361982862476944028876841),(1314,17114521759),(1315,14430052500),(1316,11806425167262682431505),(1321,136904097587350),(1337,138552894783636),(1338,138552559239316),(1339,140203236450514),(1351,1108007568553951367),(1354,11806353092075787255839),(1355,136904097587335),(1356,136903627784327),(1359,9150242665829321703544),(1361,1139543212446990500),(1364,11363757332347545362452),(1365,93998041227164625228193833),(1366,170982179242088),(1368,16980263069),(1369,16980304029),(1382,11806488200064943972400),(1387,11437553318590417379350),(1398,11437661439067005837365),(1405,14905446628856040898589),(1406,10000318560),(1408,17114800369),(1411,9445818464107209941168),(1413,13422764119)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539998 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20a08dc2f90b25 0xbe448c814d90ee 0xbe4318808282c3 0x3a4144871b1032) (w 0x8820bcc261019e 0x1c6c0a882f1029a 0x1e9c0da84f702c2 0x1e4c58087e70542)) (q (w 0x1fac00187e3052a 0xc920a6c7e90b36 0x546297842901d2 0x15c1cc88550db9) (w 0xd940ee858f044e 0x188c2dc8425089a 0x13dc0a8871b1232 0x79c12481b5029a))) (q (q (w 0x1f9c23a82950f26 0x44c06b851f1602 0xc3f1852f0f8e 0x28c3f482a10f4e) (w 0x13fc1dc822681af 0x1c6c44f883507ca 0x1fac0da817902c2 0x2c042cd87930fce)) (q (w 0x14bc51c84f7052a 0xa843d380030fc6 0x1fa406b81e70fd2 0xf444be40d78146) (w 0x6d440c88a90512 0x9d44678110829b 0x102c21e884682f3 0x70e06187eb074a)))) (q (q (q (w 0x132434f881d1485 0x10ac470858f032e 0xf2c12a83f90436 0x6d413082c90a5a) (w 0x183406981d2838b 0x97c2a684b70c8a 0x34e164852d0aca 0xc42648aab0c35)) (q (w 0x15c41e28227104a 0x238400e80d307f2 0x224440e833f1552 0x984164852d0492) (w 0xbcc0e5401d836a 0x1b444fe81d90063 0x18cc30f85f90106 0x7141a6842b003a))) (q (q (w 0x9840da81610e36 0x1ee427b82950f26 0x11c4061852f0fca 0x35c3ea83510386) (w 0x1c3e380030fc6 0x1e9c58087e70492 0x28c3f4813b0542 0x7605187e90a8a)) (q (w 0xa61e280290b39 0x189c237813d03b9 0x53433c86730bee 0x4f60da826112fa) (w 0x17fc4a1836f03b9 0x159422386bd096a 0xfe409e850b086e 0x157406183510052))))) (q (q (q (q (w 0xa60da847d0a5a 0x924014819702f1 0x1e4c3f382610116 0x27e429682c903ce) (w 0x70c00e84f7052a 0xa843d380070f8e 0xc3f180d70faa 0x1e9a00ec0a30fd2)) (q (w 0xa841d285470002 0xa629588a48003 0x22e3d387430b41 0x29d406283751435) (w 0x1c6c014808b0147 0x71c3ea83b5148a 0x7437e80010fd2 0x14e40e387d48053))) (q (q (w 0xda4014808b8a5e 0x28ec3c9402988fa 0x40e387d50052 0xa61b4801d0116) (w 0xb1c3f589570205 0x1f8a062c3b505aa 0xed4062802914ee 0x22c00081c70faa)) (q (w 0xa600e86fd06d2 0x1f1a000c52f0001 0xa601480c5800e 0x741da85390145) (w 0x26142db81cc8147 0x150401480a302ae 0x35e07587d48147 0x2cc26e40a38146)))) (q (q (q (w 0x101c01b81b7016a 0x13242b282b708b6 0x22a4296859904d6 0x18cc40e88910c62) (w 0xa543c9403786a2 0x29d2081c7e901d7 0xda09ec227076e 0x5644b9818105e2)) (q (w 0x4f453a851f0566 0x6d4163852f08e2 0xc408840378aba 0x16e414286d113fa) (w 0x98430886171032 0xd3401b4031836a 0x7e435e869f0856 0x2c405a80b3032e))) (q (q (w 0xc455488e1067e 0x58438d8a450faa 0x1c24c87c70fce 0x1bf416387e50f72) (w 0x6d413082a10f4e 0x1fa400187e30206 0x28c00e80290a5a 0xbc42ef82208053)) (q (w 0x1f8c16387e703ea 0x1fac58087a70006 0x1fa415081030052 0xa600e86fd0146) (w 0x1e4a01bc0d70fd1 0x23b4067824913de 0x16dc2128a1b0fce 0x5740ab87e314e6)))))) (q (q (q (q (q (w 0x14e41da8a450e36 0x8643d3809f0dfa 0xa427b87e901ae 0x26ac4ca4029803a) (w 0x14dc4be84c90a22 0x28e0da88191152 0xde38d8a45006d 0xdc000c13b0001)) (q (w 0x1fa201bc029003a 0x5740f740018002 0x40e17c801d0dfa 0x40a088c34d0391) (w 0x7ec3c980090316 0x458587d5076a 0xdc01480070116 0xa40124001803a))) (q (q (w 0x2432000c0010f4e 0x760f9843b0346 0x1712014c2910f4d 0x18b410c4037876a) (w 0x1fa43e38025090a 0x1c6a045c7a70542 0xd8c50d8149011e 0x86400087ed0a7a)) (q (w 0x109c046408f8f4e 0x42c38d806f0207 0xbc40b4830b06ea 0x23c3f18221069a) (w 0x86400087ed078e 0x2bf41da80290f26 0x1ab431387a7004a 0x3a4056408b8116)))) (q (q (q (w 0xa40c88792811f 0xa3c3f180ed0432 0x214438d83b50116 0x14ac0128aad0f4e) (w 0xa3c3f184790432 0x1fa43e383b50116 0x2c1a076c7a70542 0x94c1b2813b872a)) (q (w 0x80c012413d897e 0x1f8c23c80ed0616 0x1f1c1da808b051e 0x1e4c00087ed0a56) (w 0xa843f482190052 0x882014c0070f4e 0xa406b408b8192 0xa63d382a10fd2))) (q (q (w 0x5ec17f83d90db9 0x43f686fd1382 0x28ec06b40c98052 0x11e419087e281db) (w 0x53600387c701ae 0x1fac1fc814b11cd 0x30c558881d078a 0x4b42a186fd0d46)) (q (w 0x14ac00a87e7029a 0xed400087ed0052 0x5638d800701ae 0x146c27e844105d1) (w 0x286c06f83ad0a2e 0x9243f587e7097e 0x1b7402782b90472 0xf640648331066a))))) (q (q (q (q (w 0xa640e483b50052 0x1f1c242815901ae 0x1e843f1404f800e 0x23242c381b5081e) (w 0x22842a185090a0a 0x18c431a8819106e 0xd340048485009e 0x5404f81c90216)) (q (w 0x1e4c17d87430e36 0xa400087ed01da 0x13e00387c701ae 0x91c02b85f50fc5) (w 0x5d421386dd0f42 0x42c1a6800902b2 0xa43a1809f0392 0x3b43c980010fda))) (q (q (w 0x13c00387c701ae 0x2704163893a8193 0x1bf20a5c52b02b2 0x42c05880c3002e) (w 0x150c35685cd0296 0xbec064852b04c2 0x43f680ed0f26 0x32602781430052)) (q (w 0x1f8c00e842701f1 0x13c064848508f2 0x35c3a180070f8e 0x287c4db8560809f) (w 0x3bc08840c9906e 0x1c6c1ba80010fda 0x1faa077c0d701d2 0x11ec0d1892b0242)))) (q (q (q (w 0xd741d787e3034a 0xe41bc837d0fce 0x43f682fb0696 0x3a41ba80cf0052) (w 0x13c077847101ae 0x1f8a01cc0ed0f26 0x1f1c2428479003a 0x13c1ba80ef0072)) (q (w 0x11f40f3401d81ae 0x1fa406280030fc6 0x25e427d4039803a 0x126425f85b91546) (w 0x22c2648623086e 0xd4427b801b0442 0x1fb417d87c70faa 0x1e4c0da80290002))) (q (q (w 0xc3f185a7052a 0x17dc0ee404f863a 0x6d4070803d06de 0x3ac01ec24905f6) (w 0x1f1c027c04f0fce 0xc3f18029000e 0x1fac01c80010fda 0x74456801d0fd2)) (q (w 0x38600e88ac818b 0x3b600e82950fd1 0x3be00e84f70fd1 0x99c16683850b79) (w 0x206435e837f0c62 0x8841df88d51182 0x3bc164852d04c2 0xbec0da83db0996))))))) (q (q (q (q (q (q (w 0x152c07080ed0f26 0x1f943dc8039018a 0x1fa400187e30052 0x7600087ed003a) (w 0x73a01cc0c90c61 0x10c51540c58a46 0x14cc1da80ac81c3 0x38601f80e0815b)) (q (w 0x38434a83751439 0x38600e8533006e 0x23b412b84270029 0xd3c2e883de81db) (w 0x14f43f18507036a 0x121401b83751436 0xbec3e383b5003a 0x1fa400380ed0f26))) (q (q (w 0xa400087ed01c2 0x18ec16385f2806f 0x150c08b86ad0dfa 0x1f8c28d8479015e) (w 0x5421387a107c2 0x1e4c17d83b50e86 0xa400087ed01da 0x14ac03486dd06ea)) (q (w 0x7403286950012 0x1c3e38afd006e 0x59a00ac0e10fd2 0x91c3f585f51562) (w 0x16c05086dd0d0e 0x104028806100be 0xfc1da83670fc6 0x3843f48739081e)))) (q (q (q (w 0x10c07e879305f6 0x43f68015003a 0xe140de40158052 0xfcc3188267059a) (w 0x230446a88190d7a 0xb241308221077e 0x6d401e84f70a5a 0x152c01487b905f6)) (q (w 0x1f1c23e80010fda 0x35c3f480030fc6 0x1fa40758015000e 0x13a00ec01501ae) (w 0x1fac00387c708fa 0x1fa400187e3003a 0xa400087ed01ae 0x35c4564001802a))) (q (q (w 0xcaa000c001002a 0xf0a00ac477036a 0x7624f8347018a 0xeca014c38703bd) (w 0xb40d440378a72 0xf61858220805b 0x202c3fa879d0e46 0x17c0328226807f)) (q (w 0x10e16d87ca8083 0x1fa027c18f0b41 0x85c198801303fa 0x24640b282f9152a) (w 0x147c1a780a280a3 0x16e29c83e107be 0xc6429c80e90151 0x31a02fc1730852))))) (q (q (q (q (w 0xbc449b40618462 0x1964b9865302b2 0x173413081af05a1 0x1fe29585430d5a) (w 0x140cd88d70445 0x88429381b501a2 0x9840d985cd0bfe 0x11403040058c4e)) (q (w 0x186130833e808b 0xefa050c2c31325 0xb1c45240a38592 0x2a6295871f0e02) (w 0x89a062c3ef0f45 0x2a3c063c0e30266 0x35e1da853907c2 0x57c3d88ab30de9))) (q (q (w 0x9a43f540e182ca 0x35a076c2c9058e 0x15e415540d7884a 0x152077c4b3095e) (w 0x4d43aa40558746 0x8f408a40f98e92 0x109410740fd899e 0x2a8a090c18f0a72)) (q (w 0x224444081eb032e 0x145c3cd84a90c66 0x89c2138a8f01ea 0x1c841da82c70176) (w 0xac1e280b1083a 0x1c0c0908809076a 0x4d606c8a1a81eb 0xed4015814b8a72)))) (q (q (q (w 0xbec2be414d9012 0xf7c3cd834f0952 0x1fcc21382c711da 0xed405d8227051e) (w 0xf1420e8721132e 0x3d4400814d0056 0x3320a6c3b50e06 0xa3c11340cd8342)) (q (w 0x3340acc3b50176 0x3d4400802b078a 0x2acc1fc83b5029a 0x12a401780e4819b) (w 0x79c066402f858e 0xbe405b8108819b 0x14b416482610236 0x3d62898702816f))) (q (q (w 0xfe44038109880a 0x1bfa066c1e7019a 0x30c374414d8186 0x109410484bb084e) (w 0x5860c780a7110e 0x3d205bc165016d 0x3d61fc840502c2 0x1a4c4b6830f09e5)) (q (w 0x25cc31986371122 0x5ac16382490746 0x6d4465416188fa 0x15b402c879a82cf) (w 0x202420e8721084e 0x1efc0b088010242 0x1c3e7816b076a 0x201c5598703058e)))))) (q (q (q (q (q (w 0x56420183fd0fe6 0xf1401587030162 0x3341fc83b51566 0x111202cc0f5100e) (w 0x209c28e8aa3005a 0x89a016c499097e 0xac44380bb1532 0x164066c3f9076a)) (q (w 0x21e043859680b3 0x322016c5a70059 0x3d617d881915da 0x21a0b0c01501d5) (w 0x3fc3f384990e82 0x1c6c3f6815d05fe 0xc3f18427084a 0x79c20780ed0dfa))) (q (q (w 0xfe41a1818f014e 0x16602c87e900b2 0x164043c0250f5d 0x3b620d8194814f) (w 0x1c8407685a11011 0x1fcc148879b0356 0xac05d8159044e 0x1ebc1fc83b5078a)) (q (w 0x63c400880700b2 0x4d2053c7e9014e 0x209c424851f0056 0x29c04283f9097e) (w 0x1fa40848059100e 0x482015c0cd07f2 0x4ec1ee40598816 0x24f428a851f0052)))) (q (q (q (w 0x63c17284bf04a6 0x14940228646814f 0x7da022c39301f6 0x63c18840bb831e) (w 0x3ee0c789d2819b 0x3c203cc18f00f1 0x63c12940f1831e 0x4260c784e681ff)) (q (w 0x70205cc18f0171 0x63c01b4121831e 0x4d60c7813c806f 0x132c0da88dd0229) (w 0x4940a441158906 0x1fcc265801b05e2 0x3a40bb8a070a7a 0x4963e788010906))) (q (q (w 0x10d209dc53d140d 0x1fcc09d815f001a 0x1c8420d830b01da 0x1f3c1d1802b024a) (w 0x1e6a006c8010fd2 0x3600681258522 0x3f62eb8a3101f9 0x2022022c04502a9)) (q (w 0x1c0c422800d009e 0x190c06c400d8f5e 0x4f629c83b5140e 0x9c0aac0b114e9) (w 0x9e435e85cd05aa 0xed43f488070e06 0x56409e880882b3 0x10d2006c7af001a))))) (q (q (q (q (w 0x1c006413d872e 0x3d431884a8801b 0x1fcc16381fb0f36 0x62c0ce40f58342) (w 0xb1c1da8a450e42 0x1e6a0acc2610a72 0x20240ac815d9476 0x20043f487cf01ea)) (q (w 0x1e6a07ac00d0e06 0x291447687210422 0x15421a8809081e 0x18dc31c86930cd2) (w 0x68407a8249066e 0xb1c0b5802b0fe6 0x1f3c1d1800d0e06 0x281a07ac7e91002))) (q (q (w 0x14f420e872101d2 0x5640ab880882b3 0x3d43f4800d0e06 0x3d6212820c801b) (w 0x10d2006c0070019 0xc8c285808b06d6 0x19a420d847d036a 0x22e18582210c4a)) (q (w 0xa406f8b0707bd 0x4cc07f84bf01b2 0xa63d7800d010a 0x1af42e681551551) (w 0xa440382d504f2 0x1e6c3f48703076a 0x2c408680268053 0xb541da802b14ea)))) (q (q (q (w 0x57c00685b7100e 0x1c0c3f48a450e42 0x1fcc3d78087036a 0x9e01488090f36) (w 0x9c014c3210019 0x2a8a013c7af0522 0x9cc207819707e2 0x18cc448816b005e)) (q (w 0x1cca017c2c70952 0x21613080b3016a 0x206404281eb005d 0x12a446586310376) (w 0x16dc404841d05f6 0xb1c00687bf079a 0xbe381816b04c2 0x2d42a78a0303a9))) (q (q (w 0x35406881b90c66 0xf3c406811b065a 0x291439082f9033a 0xac29681471012) (w 0x98416387bf0ff6 0x59c404408782d6 0x21c40385b7005e 0x5ac13082c7001a)) (q (w 0x1fcc3f480270e06 0x452006c02902ba 0x32013c0570496 0x5bc09e40299566) (w 0x7a430385e913ba 0x14b42a5818309a6 0x9c1818029100e 0x1e6c130801b01fa)))))))) (q (q (q (q (q (q (q (w 0x1efc01581430522 0x11d400681230ff6 0x132c3f487cf0746 0x1ebc3f988011012) (w 0x3b40924029908a 0x1ebc42280290e42 0x202440087e90fe6 0xe1c47a88928053)) (q (w 0x45c11a809700ee 0x2340a78327045a 0x3a40b884270112 0x9340d686e300d2) (w 0x7ec3cd82fb0656 0x1fa43e78475001a 0x1fcc40088090996 0xca017c0290652))) (q (q (w 0xa9a019c1650836 0xbc4022815b081e 0x1a3445488370192 0xbc00a80550f36) (w 0xcc390817101d2 0xac40484cb0052 0xe8c3f98475001a 0xa63e787e91002)) (q (w 0xbe3d7804f100d 0xed450d82df01b1 0xa400685390186 0x1e6c21288ec8053) (w 0x29144038721016e 0x340918ab3008b 0xe1c03c808c809f 0x5240d5806f0726)))) (q (q (q (w 0x3a408584270b8a 0xed440388eb0e42 0x6d40be8ab30186 0x9843f982910f36) (w 0x34148879b108a 0x16ac05340578f5e 0x1ec07d4069900e 0x286c21280e301b2)) (q (w 0x14e40be80c3076a 0x1ebc02b8809006e 0x45c0524037801a 0x3a40858041084e) (w 0x201c25d872102e2 0x15e0068ab30186 0x1c843cd80e9008d 0xed440384bb0792))) (q (q (w 0x15c3f9800d1566 0x112023c0371012 0xdc006812300b2 0xa63f48029008e) (w 0x211407680110e41 0x343d782910f36 0x201a008c8011012 0x7ec3cd85011566)) (q (w 0xa6c3904037801a 0xdc1248193008b 0x20043f488090022 0xde1b480f48023) (w 0x1b8c0bd80770131 0x18c454a8a490472 0x33c06c82871032 0xa6c39082f9006e))))) (q (q (q (q (w 0x7ec422879b04c2 0x11e400800d00da 0x1fcc01480370021 0x10d420a831680af) (w 0x92c1d38a150122 0x1b8a02cc47702c6 0x19a405080590a42 0x188c312881d0d26)) (q (w 0x364293834b0c3e 0x1efc0158057019e 0x14b402f87211002 0x1ebc148879b005e) (w 0x443f48047001a 0x4402787f30052 0x4601487e90fe6 0xbe00680690f5d))) (q (q (w 0x202401788eb0089 0x6d413080110fd2 0x21143d782910f36 0xa401b87f30052) (w 0x364033817e805f 0xbe0088029005e 0xde1d48357034d 0x2fa022c29b0051)) (q (w 0x3e2023c3a906ae 0x20dc33488ab140a 0x5941ec86310c72 0x11a027c2ff0836) (w 0xaec02786e300d6 0x1143908035058a 0x1fec3df802b1012 0xa400880370fd2)))) (q (q (q (w 0x22d2008c02f0fe6 0x2614008402f836a 0x14f404740118052 0x29dc4044029876a) (w 0x189c0c58286806b 0xed440d830b0d96 0xa44038721006a 0x1e6c1308ab3076a)) (q (w 0x14f400687af0522 0x4201bc7e90022 0x12ec01a40298052 0x1c8455983b5100e) (w 0x4400680370052 0x460f3800d8fd2 0xbc436c80e90205 0x3b400d80270e26))) (q (q (w 0x132c47d82950f16 0x1ecc15080030f52 0x62c0f7401b8542 0xc55886ff02d6) (w 0x18ca013c3b50a66 0x20c164854b0096 0x1fdc17d80270fea 0x1c92013c3b50006)) (q (w 0x9c00a8211011e 0x294a013c3b50a66 0x22a441b8a2b020a 0x154388868d01d2) (w 0xc3cf87950066 0x9c14a83a30a66 0x6e00d800311f6 0x1f8c3d381610fd9)))))) (q (q (q (q (q (w 0x6e00182a10036 0x612013c2950f15 0xa617d82c90146 0x42019c0390669) (w 0x6e015800d0036 0x1c0201ac2c70951 0x206431880351566 0xf240da88031192)) (q (w 0x1eb400187f104c2 0xa543cc40378542 0xde40287e7006e 0xda01cc52d0051) (w 0x6e008800d0036 0x4cc1138425152d 0x59401740378226 0x3401b801a805f))) (q (q (w 0xde14a878e8037 0xc3e487d3002a 0x1163e682a10f46 0x1942cd82c90fa1) (w 0x16c28f863102a2 0x1c5c4ef80e9106a 0x1f2447d85330422 0xa843d187cd0006)) (q (w 0x1f1c14a878f0afe 0x34008801b008a 0x3a40564011800e 0x23ac18e87b08037) (w 0xc3d48261036a 0x6c3898027008b 0x9e15087b303ce 0x1e54023c09d0fe9)))) (q (q (q (w 0x1f440b2808a8097 0x1e7202ac3c90e46 0x12c02a87110976 0x1e7c01787248097) (w 0xa5402587f71016 0x9c2728003063a 0x1e9a00dc01b03ce 0xa407540278542)) (q (w 0x9c18e87eb0a5a 0x6c3f681e70036 0xa6c389401b9602 0xa843d981e7008a) (w 0xa54150878b0036 0x2e41a585d4808b 0x1ac1d7848706fa 0x8dc01a86e50e0a))) (q (q (w 0x6d447288190c62 0x1c92025c7f51016 0xa43fb802f0536 0x944001804b0a5a) (w 0x79c022801b094a 0x12ec14d87108053 0x114014879f0f3a 0xa600d8251052a)) (q (w 0x9443f580390fd9 0x79c00d8029004e 0x2c0401482950f26 0x36015800d0022) (w 0x1c00681c70fb9 0x6e0318a9e8023 0xb2419b884f01a5 0xa60068130804f))))) (q (q (q (q (w 0xdc008801503cd 0xa43e487cd0fa6 0x3400c82a103c6 0xae00080110006) (w 0x18c40fa88191385 0x5ac0f38973036a 0x1f3437c87a3058e 0xa54014878f0f92)) (q (w 0x4401580030542 0x20640ed402b8002 0x60431880b3016a 0x79c0da89730016) (w 0xa843d1816b0a6a 0x1f243e587b504c2 0x343e280110006 0x1be420282d50a5a))) (q (q (w 0xa43e6802b0fa2 0xae0f380108017 0x44014800b006d 0x42005c0070002) (w 0xa840ff40298542 0xa840f187a6805f 0xe6006801100ea 0xe400881410039)) (q (w 0x2c3d8840b108a 0x28fc00e40298052 0x1c741a98794803b 0x49c00180f1052a) (w 0x534277859b0fee 0x92409180110006 0x116005840b0002 0x102c00a801d006d)))) (q (q (q (w 0xac02280110016 0x3400880750052 0x30c2cd84ee802b 0x5400e840b0fa6) (w 0x44015800b0816 0x4008807507d2 0x1d4000811d001a 0x1f32005c00d0022)) (q (w 0x1c3e6401587d2 0x1d400587e707d2 0x10a005c00d0022 0x49a00ec1b11082) (w 0x36c30d40298006 0x11606986bd0c4e 0xbcc17b84010e29 0x112013c181004e))) (q (q (w 0x23840cd80270862 0x6d40188061009a 0x924164852d04c2 0x7401483e9006e) (w 0xc47d80390652 0x2c00c83410022 0x2e015800d0002 0x2a00ec02f0021)) (q (w 0x5400c400b800e 0x1c005800d0002 0x1564175802c8017 0x12fc00885a70816) (w 0x1f2200ac6f90016 0x9e0088003000e 0x4400180470fed 0x3da001c00b09ca))))))) (q (q (q (q (q (q (w 0x157400e80030792 0xa614a812a8007 0x3400c83e90039 0x543e8401d8002) (w 0x20643188035000e 0xfa401580270442 0x7417d800d0032 0xfa4014800b020e)) (q (w 0x56008800d0032 0xfa400a80030051 0xac00680190022 0x440058b010002) (w 0x2e1f780008007 0x1f7a006c2b10fe9 0x1c92008c80b01ae 0x1fb200ac71901ae))) (q (q (w 0x2b3200ec7d501ae 0xb14001852b001e 0x2384009819e801f 0xbec56b8093009a) (w 0x9e16480030a56 0x363e48a470019 0xa63e280d70fa5 0xae38380d70df5)) (q (w 0x62429389b90a6d 0x4b40428016805b 0x4c13085cd0682 0x150c356862705f6) (w 0x11b200bc0030a56 0xc05880c30d62 0xc63758002805f 0x1c21d81f307c6)))) (q (q (q (w 0x14400040378002 0xa61f780288073 0x14ac13a819f04ed 0x206404240458006) (w 0x232c07286310076 0xb1c20e803503de 0x9841a0852b02d6 0x201ac2fb0006)) (q (w 0x3da018c0070062 0xc06b803b87de 0xc4023c3cd003a 0x10428d805c8097) (w 0x1c140b8810b1436 0x5c1da802f0e46 0x189c56b80cf079a 0xc429585430d5a))) (q (q (w 0x7fa017c04b0006 0x136001804187de 0x173431380270255 0xfbc351881d0d5a) (w 0x1a8441b804d01de 0xf34025852b0a86 0x1be2013c0030062 0xbc55986e90536)) (q (w 0xf3400b802707de 0xc4001804b009a 0x15ec25f80a8805f 0x10d41fc81191566) (w 0x7a4307824f0742 0x106c4bf80f30e92 0x38401c8095152a 0xae415d802f0286))))) (q (q (q (q (w 0x22ac0678045073e 0x5c0078ad70026 0x1aa41a0826105f6 0x1ab42e686270c76) (w 0x3bc1f786ab0cd2 0x150c3508837009a 0xc41e6804b0a56 0xfbc09580270006)) (q (w 0x1f42007c0010006 0xdc00185511566 0xc23c80070062 0x5e44287f48027) (w 0xc41e680350025 0xf3401b8035002e 0x4e000800f0062 0x3c00bc007030d))) (q (q (w 0x4e00980370006 0x9e3d4847903fd 0x3c0098003006e 0x255435f80448027) (w 0xb240dd84510092 0xbba017c2fb04c2 0x5c40a280030a82 0x1c7437f814d01d2)) (q (w 0x1c2425d8035005e 0xc01b8031079a 0x5c0008013001e 0x9c0078003006e) (w 0x4e00780370006 0x3c0098007040d 0xc01880d7006e 0x632007c1fb004a)))) (q (q (q (w 0x28ec001800f0a82 0x154c160810e8027 0xa1c03f80d11042 0xd04130830b0366) (w 0x150c35686270d46 0x5e001800f0a56 0x964ad83211271 0xf438d4027800e)) (q (w 0x3c00e87e30f26 0x5e00b86fe805f 0x22a435686270059 0x3c29585430d42) (w 0x24f2016c4cb0006 0x89c28a851b0042 0x4d40998109140e 0x189c0078527019e))) (q (q (w 0x16ac1da8ab10d5a 0x1fbc00b40218026 0xed455880210e3a 0xfc001852b0a86) (w 0x35c2a186ad0c4e 0x86001800f0a56 0xc600385db0005 0x145406684c30241)) (q (w 0x109c50d8387025e 0x3a41da80310292 0x84018c01302ee 0xc1c0cc82d08043) (w 0xc400a81b3000a 0x441108ab30056 0xd0401087ff0fee 0x1ab42e68627079a)))))) (q (q (q (q (q (w 0x3c29580d70a86 0x2f2008c2610006 0x150c3508837000e 0xf3401780030a56) (w 0x14ac2a186ad0c4e 0xae00880218006 0x1ab43138191001d 0x54c009817701d2)) (q (w 0x150c0158003000e 0x4a2015c0030a56 0x33c178801302ee 0x142938221002a) (w 0x18401587ff0fee 0x173431383cd0022 0x14ac06b85430d5a 0x243a002c003001e))) (q (q (w 0x1ab43138221005a 0xc007852b0a86 0x4400b871c8023 0xfc01780431566) (w 0x1ab43138007079a 0x35c2a186a90d26 0x14001800f0a56 0x1ab43138190800b)) (q (w 0xc007852b0a86 0x46009817701d2 0xc003800502a6 0x2c00140058042) (w 0x4400387c9002b 0x1e3a002c047000a 0x160028007002a 0xed414780c70276)))) (q (q (q (w 0x940098291000a 0x1f4003800f0006 0x7c04040038006 0x3e0038716800b) (w 0x24001c0030001 0x3c20d85be8013 0x6d4283834f0292 0x27c095800d05f6)) (q (w 0x3649c83ef0006 0x2406280d7020e 0xc00382190642 0x9b4113400f8002) (w 0x4629e828f06c6 0x1cc06b800d0075 0x32a006c0030432 0x1fb43f387e30996))) (q (q (w 0x3c00687a70f26 0x4400480070432 0xc06b83b50222 0x2a52006c00304ae) (w 0xeb427e823912d6 0x13c0cb86b50dc6 0xae416582bd0182 0x6d43fd841b08d6)) (q (w 0xc0b587cf08fa 0x17d402980dc801f 0x1ad427e8239123e 0xae457d80c10b86) (w 0xc17d847d036a 0x14441ac86308027 0x85400988cb0952 0x224c04d81010176))))) (q (q (q (q (w 0x273c0d5834f070e 0xd040b5800f0e42 0x6d43fd83b5079a 0x1ebc3f987cf08fa) (w 0x286c06f851b05ce 0x1c0c40480d90f36 0x27c25f85b7063a 0xfe455980070432)) (q (w 0x44414c80110012 0x13da007c003076a 0xbec01940138006 0x1e6c00788010492) (w 0x1ebc559870302d6 0x1f3c23e87e90432 0x443f98009000e 0x36450d85391012))) (q (q (w 0xc00983b50222 0x4c06c8a1b0a7e 0xd241da8111001a 0x141a4400d8006) (w 0x62002c003001a 0x1400184f701ce 0x1c4ad4005801a 0x47c0118226801b)) (q (w 0x103c20d82b90d9a 0x27c34382dd0b9e 0x14a419683b50962 0x13e2007c0030a96) (w 0x12d435a88af0982 0x3c207841b0992 0x9c34384db0ace 0x12c4088809f0a52)))) (q (q (q (w 0x3e0018005076a 0x2bc0b6801b0dc5 0x4e409b839d0216 0x286c28d80c10572) (w 0xed42588299013e 0x5ac1ce40158006 0xe242604017859e 0x5435a844309f2)) (q (w 0x131426480170e06 0xc843f981b508fa 0x27c2a587cf01b2 0x4440e482fb000e) (w 0xc00283b50962 0x1fc2007c2fb001e 0xafc09f81f1037e 0x159c16e840f0826))) (q (q (w 0x342a1868709b6 0xbec14180ab0a52 0x141da84b10222 0x132c1ed400d8006) (w 0x5400887f2802b 0x343e788010906 0x152c1da8111001e 0x360018005000e)) (q (w 0x2400686eb0031 0x15742bf85af000e 0x1043d7400d800a 0x7c43f1400d801a) (w 0x24e43438543081e 0x42007c52905f6 0x460018111076a 0x1c008800f0fd1))))))))) (q (q (w 0x3400487d5000a 0x864073800d0f4e 0x1c01440058006 0x400283eb003a) (w 0xed4088814a8003 0x202407380030032 0x4aa000c0050002 0x4005800304ae)) (w 0x140008070800b 0x130006 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h59 h64 h76 h92 h103 h106 h112 h114
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u39 := (R u103 Z1958 103)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2539998 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4162,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1083 21),Z2343,Z3517⟩,⟨(R (R Z323 u5 5) u39 39),(R Z1339 u122 122),Z2665,Z3816⟩,⟨(R u76 Z593 76),Z1565,Z2910,Z3957⟩,⟨(R u76 Z820 76),(R u37 Z1907 37),Z3225,Z4044⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1142 21),Z2401,Z3575⟩,⟨(R u1 Z417 1),(R u92 (R u76 Z1439 76) 92),(R u114 Z2688 114),Z3858⟩,⟨(R (R Z670 u69 69) u109 109),Z1598,(R u121 Z2941 121),Z3978⟩,⟨(R u114 Z922 114),Z2026,Z3295,Z4065⟩⟩,⟨⟨(R u65 Z117 65),Z1193,(R u114 Z2583 114),Z3661⟩,⟨(R u76 Z496 76),Z1506,(R u114 Z2792 114),Z3881⟩,⟨Z723,(R u37 (R u1 Z1672 1) 37),Z3052,(R Z3999 u112 112)⟩,⟨Z969,(R u106 Z2161 106),Z3325,Z4099⟩⟩,⟨⟨(R u76 Z176 76),(R u57 Z1239 57),Z2630,Z3752⟩,⟨(R u76 Z541 76),Z1540,(R u103 Z2851 103),Z3914⟩,⟨Z785,Z1801,(R Z3179 u64 64),Z4022⟩,⟨Z1038,(R Z2219 u108 108),Z3447,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4166,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1107 85),(R Z2351 u42 42),Z3525⟩,⟨(R u103 Z335 103),(R (R Z1365 u28 28) u59 59),(R Z2673 u50 50),Z3821⟩,⟨(R u92 (R u76 Z608 76) 92),Z1571,(R u57 Z2918 57),Z3961⟩,⟨(R u21 (R u1 Z842 1) 21),(R u103 (R u101 Z1986 101) 103),(R (R Z3236 u59 59) u64 64),Z4049⟩⟩,⟨⟨(R u65 Z69 65),Z1154,Z2427,Z3589⟩,⟨(R u65 Z443 65),(R u21 Z1449 21),Z2693,Z3862⟩,⟨Z678,Z1606,(R u57 Z2947 57),Z3982⟩,⟨(R u114 Z929 114),(R u103 Z2043 103),Z3303,Z4072⟩⟩,⟨⟨(R u65 Z128 65),Z1200,(R (R u114 Z2591 114) u122 122),Z3670⟩,⟨(R u106 Z503 106),Z1513,Z2806,Z3885⟩,⟨Z748,(R u106 Z1753 106),Z3105,Z4009⟩,⟨Z983,(R (R u106 Z2168 106) u122 122),Z3331,Z4107⟩⟩,⟨⟨(R u76 Z184 76),(R u121 Z1271 121),Z2643,Z3762⟩,⟨(R u76 Z545 76),Z1545,Z2872,Z3940⟩,⟨Z792,Z1818,(R Z3184 u64 64),Z4028⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u44 Z2228 44),Z3470,(R Z4138 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1111 85),Z2383,Z3563⟩,⟨Z401,(R u92 (R u76 Z1426 76) 92),(R u114 Z2677 114),Z3828⟩,⟨Z622,Z1582,(R u57 Z2927 57),Z3965⟩,⟨(R u85 (R u65 Z868 65) 85),(R u103 (R u101 Z1996 101) 103),Z3259,Z4055⟩⟩,⟨⟨Z88,(R u85 Z1167 85),(R u44 Z2448 44),Z3614⟩,⟨Z459,(R u85 Z1481 85),(R u37 (R u21 Z2719 21) 37),Z3868⟩,⟨Z694,(R (R Z1629 u28 28) u64 64),(R u121 Z3027 121),Z3986⟩,⟨Z943,Z2064,(R Z3314 u112 112),Z4077⟩⟩,⟨⟨Z141,Z1215,Z2601,Z3725⟩,⟨Z524,Z1517,Z2824,Z3898⟩,⟨Z773,Z1773,(R u57 Z3117 57),Z4013⟩,⟨Z990,(R u44 Z2179 44),Z3351,Z4112⟩⟩,⟨⟨Z261,Z1288,Z2647,Z3784⟩,⟨Z550,Z1553,(R Z2884 u64 64),Z3944⟩,⟨(R u76 Z804 76),Z1850,Z3200,Z4033⟩,⟨(R u85 Z1065 85),(R u44 (R (R Z2247 u12 12) u42 42) 44),Z3495,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1131 21),Z2389,Z3569⟩,⟨Z405,(R u92 (R u76 Z1434 76) 92),(R u114 Z2684 114),Z3833⟩,⟨Z647,Z1589,(R u121 Z2937 121),Z3971⟩,⟨Z894,(R u103 (R u101 Z2000 101) 103),Z3263,Z4061⟩⟩,⟨⟨(R u1 Z101 1),Z1182,(R Z2511 u50 50),Z3618⟩,⟨(R u76 Z486 76),Z1500,Z2768,Z3876⟩,⟨Z713,(R u92 Z1637 92),(R u121 Z3037 121),Z3993⟩,⟨Z954,(R u121 Z2106 121),Z3318,(R Z4085 u112 112)⟩⟩,⟨⟨(R Z163 u12 12),Z1224,(R Z2618 u59 59),Z3732⟩,⟨Z531,Z1530,(R u103 Z2840 103),Z3903⟩,⟨Z777,(R u103 Z1797 103),(R u121 Z3144 121),Z4017⟩,⟨(R Z1011 u28 28),Z2213,Z3427,Z4127⟩⟩,⟨⟨Z287,(R Z1312 u28 28),Z2655,Z3792⟩,⟨Z556,Z1559,Z2906,Z3949⟩,⟨Z811,(R Z1868 u108 108),(R Z3207 u122 122),Z4038⟩,⟨Z1076,Z2329,Z3509,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4163,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1102,Z2344,Z3519⟩,⟨Z331,Z1341,Z2666,Z3817⟩,⟨(R u92 (R u76 Z594 76) 92),Z1566,Z2911,Z3958⟩,⟨(R Z827 u112 112),(R u37 Z1908 37),(R (R Z3232 u59 59) u64 64),Z4046⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1143 21),(R Z2404 u39 39),Z3577⟩,⟨(R u1 Z421 1),(R u92 (R u76 Z1440 76) 92),(R u114 Z2689 114),Z3859⟩,⟨Z671,Z1599,(R u121 Z2942 121),Z3979⟩,⟨(R u114 Z925 114),Z2028,Z3297,Z4067⟩⟩,⟨⟨(R u65 Z118 65),Z1195,(R u114 Z2586 114),Z3663⟩,⟨(R u106 (R u76 Z498 76) 106),Z1507,Z2794,Z3882⟩,⟨Z724,(R u37 (R u1 Z1677 1) 37),(R (R (R Z3074 u28 28) u59 59) u64 64),(R Z4000 u112 112)⟩,⟨Z971,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3326,Z4101⟩⟩,⟨⟨(R u76 Z178 76),(R u57 Z1242 57),Z2636,Z3756⟩,⟨(R u76 Z542 76),Z1541,(R u103 Z2852 103),Z3915⟩,⟨Z786,(R u103 Z1808 103),(R Z3180 u64 64),Z4024⟩,⟨(R u21 Z1044 21),(R Z2220 u108 108),Z3456,(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4167,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1108 85),(R u106 Z2374 106),Z3531⟩,⟨(R u103 Z336 103),(R (R Z1366 u28 28) u59 59),(R u114 Z2674 114),Z3823⟩,⟨(R (R u76 Z613 76) u108 108),Z1572,(R u57 Z2923 57),Z3962⟩,⟨(R u21 (R u1 Z847 1) 21),(R u103 (R u101 Z1987 101) 103),Z3239,Z4050⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1156 85),(R u103 Z2428 103),Z3591⟩,⟨(R u65 Z446 65),(R u21 Z1467 21),Z2698,Z3863⟩,⟨Z684,Z1614,(R u57 Z2950 57),Z3983⟩,⟨Z930,(R u103 Z2044 103),Z3305,Z4073⟩⟩,⟨⟨(R u65 Z129 65),Z1201,(R (R u114 Z2592 114) u122 122),Z3716⟩,⟨(R u106 Z504 106),Z1514,Z2811,Z3886⟩,⟨Z749,(R u114 Z1754 114),(R u57 Z3106 57),Z4010⟩,⟨Z984,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3337,Z4108⟩⟩,⟨⟨(R u76 Z185 76),(R u121 Z1277 121),Z2644,Z3763⟩,⟨(R u76 Z546 76),Z1546,(R Z2880 u64 64),Z3941⟩,⟨Z793,(R u44 Z1823 44),Z3187,Z4030⟩,⟨(R u85 Z1060 85),(R u44 Z2229 44),Z3488,(R Z4139 u112 112)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R u85 Z1112 85),Z2385,Z3564⟩,⟨Z402,(R u92 (R u76 Z1428 76) 92),Z2678,Z3829⟩,⟨(R Z643 u5 5),Z1583,(R (R u57 Z2929 57) u59 59),Z3966⟩,⟨(R u85 (R u65 Z873 65) 85),(R u103 (R u101 Z1997 101) 103),Z3260,(R Z4056 u112 112)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1168 85),(R u44 Z2453 44),Z3615⟩,⟨Z465,(R u85 Z1487 85),(R u37 (R u21 Z2720 21) 37),Z3873⟩,⟨Z696,(R Z1630 u64 64),(R u121 Z3028 121),Z3987⟩,⟨Z944,(R u57 Z2080 57),(R Z3315 u112 112),Z4078⟩⟩,⟨⟨Z151,Z1217,Z2607,Z3726⟩,⟨Z528,Z1518,(R Z2829 u39 39),Z3900⟩,⟨Z774,Z1775,(R u57 Z3118 57),Z4014⟩,⟨Z992,Z2188,Z3385,Z4113⟩⟩,⟨⟨Z262,(R Z1309 u28 28),Z2652,Z3786⟩,⟨Z551,Z1554,(R Z2885 u64 64),Z3945⟩,⟨Z806,Z1854,Z3204,Z4034⟩,⟨(R u85 Z1066 85),(R u37 Z2278 37),Z3500,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1133 21),Z2392,Z3570⟩,⟨Z406,(R u92 (R u76 Z1436 76) 92),(R u114 Z2685 114),Z3835⟩,⟨Z656,Z1592,(R u121 Z2938 121),(R Z3972 u112 112)⟩,⟨Z897,Z2011,Z3291,Z4062⟩⟩,⟨⟨(R u1 Z102 1),Z1187,(R u121 (R u114 Z2516 114) 121),Z3619⟩,⟨(R u106 (R u76 Z489 76) 106),Z1501,(R Z2776 u50 50),Z3877⟩,⟨Z718,Z1642,(R u121 Z3038 121),Z3994⟩,⟨Z956,(R u106 Z2148 106),Z3321,Z4089⟩⟩,⟨⟨(R u76 Z172 76),Z1226,(R Z2619 u59 59),Z3735⟩,⟨Z532,Z1533,Z2841,Z3908⟩,⟨Z779,(R u103 Z1798 103),(R (R Z3155 u109 109) u117 117),Z4018⟩,⟨(R Z1013 u28 28),Z2214,Z3428,Z4129⟩⟩,⟨⟨Z290,Z1313,Z2656,Z3793⟩,⟨Z557,Z1560,Z2907,Z3951⟩,⟨(R u76 Z814 76),(R Z1869 u108 108),(R Z3209 u122 122),Z4040⟩,⟨(R u21 Z1077 21),Z2332,Z3510,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4164,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1103 85),Z2345,Z3521⟩,⟨(R u103 Z333 103),(R (R Z1363 u28 28) u59 59),Z2667,Z3818⟩,⟨(R u92 (R u76 Z599 76) 92),Z1569,(R u57 Z2915 57),Z3959⟩,⟨Z830,(R u37 Z1913 37),(R (R Z3233 u59 59) u64 64),Z4047⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1144 21),(R u103 Z2425 103),Z3578⟩,⟨Z429,(R u92 Z1442 92),Z2690,Z3860⟩,⟨Z672,Z1600,(R u121 Z2944 121),Z3980⟩,⟨(R u114 Z927 114),Z2029,Z3299,Z4069⟩⟩,⟨⟨(R u65 Z126 65),Z1197,(R (R u114 Z2588 114) u122 122),Z3665⟩,⟨(R u106 (R u76 Z500 76) 106),Z1511,(R u114 Z2797 114),Z3883⟩,⟨Z736,(R u37 (R u1 Z1678 1) 37),(R u92 Z3096 92),Z4003⟩,⟨Z972,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3327,Z4104⟩⟩,⟨⟨(R u76 Z181 76),(R u57 Z1245 57),Z2641,Z3758⟩,⟨(R u76 Z543 76),Z1542,Z2859,Z3916⟩,⟨Z787,(R u103 Z1809 103),(R Z3181 u64 64),(R Z4025 u112 112)⟩,⟨(R u21 Z1049 21),(R Z2221 u108 108),Z3458,(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1109 85),(R (R (R Z2379 u102 102) u109 109) u112 112),Z3540⟩,⟨(R u103 Z344 103),Z1393,(R u114 Z2675 114),Z3826⟩,⟨Z618,Z1573,(R u57 Z2924 57),Z3963⟩,⟨(R u21 (R u1 Z849 1) 21),(R u103 (R u101 Z1988 101) 103),Z3245,Z4051⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1157 85),Z2439,Z3596⟩,⟨(R u65 Z450 65),Z1470,(R u37 (R u21 Z2710 21) 37),Z3864⟩,⟨Z686,(R Z1627 u28 28),(R u57 Z2953 57),Z3984⟩,⟨Z936,(R u103 Z2047 103),Z3308,Z4075⟩⟩,⟨⟨(R u65 Z130 65),Z1202,(R (R u114 Z2593 114) u122 122),Z3722⟩,⟨(R u106 Z505 106),Z1515,Z2813,Z3896⟩,⟨Z771,(R u114 (R u106 Z1758 106) 114),(R u57 Z3111 57),Z4011⟩,⟨Z985,Z2170,Z3339,Z4110⟩⟩,⟨⟨(R u76 Z187 76),(R u121 Z1280 121),Z2645,Z3764⟩,⟨(R u76 Z547 76),Z1547,(R Z2881 u64 64),Z3942⟩,⟨Z797,(R u44 Z1835 44),Z3192,Z4031⟩,⟨(R u85 Z1061 85),(R u44 Z2231 44),Z3489,(R Z4140 u112 112)⟩⟩⟩,⟨⟨⟨Z35,Z1129,Z2386,Z3566⟩,⟨Z403,(R u92 (R u76 Z1430 76) 92),Z2680,Z3830⟩,⟨(R Z644 u5 5),Z1587,(R u121 Z2935 121),Z3967⟩,⟨(R u85 (R u65 Z875 65) 85),(R u103 (R u101 Z1998 101) 103),Z3261,Z4058⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1169 85),(R Z2459 u64 64),Z3616⟩,⟨Z476,(R u85 Z1490 85),Z2753,Z3874⟩,⟨Z697,(R (R Z1631 u28 28) u64 64),(R u121 Z3029 121),Z3988⟩,⟨Z945,(R u121 (R u106 Z2093 106) 121),(R Z3316 u112 112),Z4079⟩⟩,⟨⟨Z157,Z1218,(R Z2615 u59 59),Z3727⟩,⟨Z529,Z1519,Z2837,Z3901⟩,⟨Z775,(R Z1787 u39 39),(R u121 Z3132 121),Z4015⟩,⟨Z993,(R Z2196 u59 59),Z3408,(R Z4124 u112 112)⟩⟩,⟨⟨Z264,(R Z1310 u28 28),Z2653,Z3787⟩,⟨Z554,Z1557,Z2887,Z3946⟩,⟨(R u76 Z808 76),(R Z1865 u108 108),(R Z3205 u122 122),Z4035⟩,⟨(R u85 Z1069 85),(R u37 Z2296 37),Z3505,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1140 21),Z2394,Z3572⟩,⟨(R u1 Z408 1),(R u92 (R u76 Z1437 76) 92),(R u114 Z2686 114),Z3841⟩,⟨(R (R Z668 u69 69) u109 109),Z1595,(R u121 Z2939 121),Z3974⟩,⟨(R Z906 u50 50),Z2022,Z3292,Z4063⟩⟩,⟨⟨(R u1 Z103 1),Z1189,(R u114 Z2579 114),Z3620⟩,⟨(R u106 Z492 106),Z1503,(R Z2778 u50 50),Z3879⟩,⟨Z719,(R u92 Z1651 92),(R u121 Z3039 121),Z3997⟩,⟨Z957,(R u106 Z2150 106),Z3322,Z4095⟩⟩,⟨⟨Z174,Z1227,(R Z2620 u59 59),Z3741⟩,⟨(R Z534 u12 12),Z1536,(R u103 Z2842 103),(R Z3909 u112 112)⟩,⟨Z780,Z1799,Z3158,Z4019⟩,⟨(R Z1014 u28 28),(R Z2217 u108 108),Z3441,Z4130⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z1314 u28 28),Z2657,Z3797⟩,⟨Z558,Z1562,Z2908,(R Z3952 u112 112)⟩,⟨(R u76 Z815 76),(R Z1870 u108 108),(R Z3210 u122 122),(R Z4041 u112 112)⟩,⟨(R u21 Z1078 21),Z2333,Z3512,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4165,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1104 85),Z2349,Z3524⟩,⟨Z334,(R (R Z1364 u28 28) u59 59),(R Z2668 u50 50),Z3820⟩,⟨(R u92 (R u76 Z605 76) 92),Z1570,(R u57 Z2916 57),Z3960⟩,⟨(R u21 (R u1 Z836 1) 21),(R u103 (R u101 Z1985 101) 103),(R (R Z3234 u59 59) u64 64),Z4048⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1145 21),(R u103 Z2426 103),Z3579⟩,⟨(R u65 Z434 65),Z1447,Z2692,Z3861⟩,⟨Z675,Z1601,(R (R u121 Z2945 121) u122 122),Z3981⟩,⟨(R u114 Z928 114),Z2031,Z3301,(R Z4070 u112 112)⟩⟩,⟨⟨(R u65 Z127 65),Z1199,(R (R u114 Z2589 114) u122 122),Z3668⟩,⟨(R u106 (R u76 Z501 76) 106),Z1512,(R (R Z2803 u102 102) u117 117),Z3884⟩,⟨Z747,(R u114 (R u106 Z1752 106) 114),(R (R Z3099 u108 108) u122 122),Z4004⟩,⟨Z982,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3328,(R Z4105 u112 112)⟩⟩,⟨⟨(R u76 Z182 76),(R u57 Z1251 57),Z2642,Z3761⟩,⟨(R u76 Z544 76),Z1544,Z2863,Z3917⟩,⟨Z791,Z1811,(R Z3182 u64 64),Z4027⟩,⟨(R u21 Z1053 21),Z2222,Z3460,(R Z4137 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1110 85),Z2382,Z3546⟩,⟨Z400,(R u92 (R u76 Z1423 76) 92),(R u114 Z2676 114),Z3827⟩,⟨Z621,Z1577,(R u57 Z2925 57),Z3964⟩,⟨(R u85 (R u65 Z862 65) 85),(R u103 (R u101 Z1995 101) 103),Z3258,Z4053⟩⟩,⟨⟨Z87,(R u85 Z1166 85),(R u44 Z2442 44),Z3606⟩,⟨Z455,(R u85 Z1475 85),(R u37 (R u21 Z2716 21) 37),Z3866⟩,⟨Z690,(R (R Z1628 u28 28) u64 64),(R u121 Z3026 121),Z3985⟩,⟨Z941,Z2056,(R Z3313 u112 112),Z4076⟩⟩,⟨⟨Z139,Z1205,Z2594,Z3724⟩,⟨Z512,Z1516,Z2815,Z3897⟩,⟨Z772,Z1765,(R u57 Z3112 57),Z4012⟩,⟨Z989,(R u44 Z2177 44),Z3341,Z4111⟩⟩,⟨⟨Z190,Z1282,Z2646,Z3773⟩,⟨(R u76 Z548 76),Z1548,(R Z2883 u64 64),Z3943⟩,⟨(R Z798 u12 12),(R u44 Z1836 44),Z3198,Z4032⟩,⟨(R u85 Z1062 85),(R u44 Z2240 44),Z3491,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u21 Z1130 21),Z2388,Z3568⟩,⟨Z404,(R u92 (R u76 Z1432 76) 92),Z2681,Z3832⟩,⟨Z645,Z1588,(R u121 Z2936 121),Z3969⟩,⟨Z883,(R u103 (R u101 Z1999 101) 103),Z3262,Z4059⟩⟩,⟨⟨(R u1 Z100 1),(R u85 Z1170 85),Z2488,Z3617⟩,⟨(R (R Z481 u12 12) u42 42),(R u85 Z1493 85),Z2767,Z3875⟩,⟨Z707,(R (R Z1632 u28 28) u64 64),(R u121 Z3036 121),Z3991⟩,⟨Z946,(R u121 (R u106 Z2100 106) 121),Z3317,Z4083⟩⟩,⟨⟨Z160,Z1223,(R Z2616 u59 59),Z3729⟩,⟨Z530,Z1520,(R u103 Z2838 103),Z3902⟩,⟨Z776,(R u103 Z1796 103),(R u121 Z3138 121),Z4016⟩,⟨(R Z1010 u28 28),Z2211,Z3412,Z4126⟩⟩,⟨⟨Z284,(R Z1311 u28 28),Z2654,Z3789⟩,⟨Z555,Z1558,Z2899,Z3947⟩,⟨(R u76 Z809 76),(R Z1866 u108 108),(R Z3206 u122 122),Z4036⟩,⟨(R (R u85 (R Z1075 u69 69) 85) u117 117),Z2299,Z3508,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1141 21),Z2398,Z3574⟩,⟨(R u1 Z411 1),(R u92 Z1438 92),(R u114 Z2687 114),Z3854⟩,⟨(R (R Z669 u69 69) u109 109),Z1597,(R u121 Z2940 121),Z3977⟩,⟨(R Z908 u50 50),Z2025,Z3294,Z4064⟩⟩,⟨⟨(R u65 Z116 65),Z1191,(R u114 Z2580 114),Z3645⟩,⟨(R u106 Z495 106),Z1504,(R u114 Z2790 114),Z3880⟩,⟨Z720,Z1656,(R u121 Z3041 121),Z3998⟩,⟨Z959,(R u106 Z2152 106),Z3323,Z4097⟩⟩,⟨⟨(R u76 Z175 76),Z1230,Z2625,Z3742⟩,⟨(R u76 Z539 76),Z1539,(R u103 Z2849 103),Z3911⟩,⟨Z781,Z1800,Z3167,Z4020⟩,⟨(R Z1015 u28 28),(R Z2218 u108 108),Z3445,Z4131⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z1331,Z2664,Z3810⟩,⟨Z564,Z1563,Z2909,Z3954⟩,⟨Z817,(R (R u37 (R Z1888 u5 5) 37) u39 39),Z3211,Z4043⟩,⟨(R u21 Z1080 21),Z2339,Z3515,Z4160⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
