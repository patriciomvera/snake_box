import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2570154 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342701) (lf 57349) (lf 57349)) (lf 8486322024707295297670) (lf 1679555) (lf 66527500754985)) (node (node (lf 9887797121271134789636) (lf 92369580261406) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040452239) (lf 114912724066449) (lf 69826572574767)) (node (node (lf 47830836371463) (lf 14227767363) (lf 47830836371463) (lf 47830836371463)) (lf 33539064504349) (lf 136903762026697) (lf 16443416757)) (node (lf 8191210140627843104910) (lf 97926090784102505085681668) (lf 140202833862815) (lf 3227907))) (node (node (node (lf 4630814725) (lf 12214992912) (lf 4630814725) (lf 4630814725)) (lf 385069) (lf 15906513101) (lf 132506789404873)) (node (node (lf 113810124955783) (lf 1597603) (lf 113810124955783) (lf 113810124955783)) (lf 16174686353) (lf 14430150867) (lf 8855513644349823500462)) (node (node (lf 6715326495144419672198) (lf 136352864600136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1564735) (lf 16980386011) (lf 114248139091603012690067514)) (node (lf 10805829777) (lf 47834058006599) (lf 436900846807679008) (lf 3244321))) (node (node (node (lf 4764917767) (lf 1491096) (lf 4764917767) (lf 4764917767)) (lf 4094009381) (lf 4058707078566841466894) (lf 1941739)) (node (node (lf 7674638256168252850316) (lf 126455112319016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819292327) (lf 52232641372183) (lf 8892402629997261095088)) (node (node (lf 120409073885339) (lf 138553498501216) (lf 120409073885339) (lf 120409073885339)) (lf 140200551866527) (lf 1008926177527169180) (lf 17249050861)) (node (lf 1466531) (lf 127007083520135) (lf 9003074085041039229092) (lf 3277117))) (node (node (node (lf 40134925950981) (lf 10940022812) (lf 40134925950981) (lf 40134925950981)) (lf 4228259887) (lf 53331750395977) (lf 132507057823949)) (node (node (lf 10182836931262867980292) (lf 139650057355316) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 2039961) (lf 66526426882133) (lf 2056439)) (node (node (lf 18144022454295) (lf 17047576702) (lf 18144022454295) (lf 18144022454295)) (lf 565315) (lf 52232909938719) (lf 9408965512754617893054)) (node (lf 8412526037914533249156) (lf 3837319128084159954952) (lf 131407143297191) (lf 3195211)))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (lf 26940786663433) (lf 1794255) (lf 62129454227497)) (node (node (lf 112710479126669) (lf 117658348077086) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688745) (lf 132505178546321) (lf 110621361578709332567638062)) (node (node (lf 87421443301511) (lf 15302418532) (lf 87421443301511) (lf 87421443301511)) (lf 68723570810925) (lf 136903761928345) (lf 16577781975)) (node (lf 18144022470673) (lf 125907840344261) (lf 140202699579599) (lf 3326211))) (node (node (node (lf 13221568645) (lf 125353990062096) (lf 13221568645) (lf 13221568645)) (lf 10994736881380318609442) (lf 13758931085) (lf 132506789388457)) (node (node (lf 1187857) (lf 15436374118) (lf 1187857) (lf 1187857)) (lf 12550856883) (lf 14430134419) (lf 62129856946257)) (node (node (lf 14563877015) (lf 136353669906516) (lf 14563877015) (lf 14563877015)) (lf 1432213954964701230) (lf 16980336797) (lf 17114816731)) (node (lf 10805813401) (lf 47833655336967) (lf 1859683) (lf 3227943))) (node (node (node (lf 11208302727) (lf 14228324436) (lf 11208302727) (lf 11208302727)) (lf 11879686309) (lf 14027448463) (lf 68727060930661)) (node (node (lf 3422724115) (lf 139649252048936) (lf 3422724115) (lf 3422724115)) (lf 16577388711) (lf 423386749323493398) (lf 1007715)) (node (node (lf 981886983818403986) (lf 15772450916) (lf 981886983818403986) (lf 981886983818403986)) (lf 140200551768223) (lf 1135030265628426396) (lf 69827176546398)) (node (lf 29139809902597) (lf 7896134315035445444742) (lf 9003074085041038983332) (lf 3309887))) (node (node (node (lf 110510650499207) (lf 13087506460) (lf 110510650499207) (lf 110510650499207)) (lf 3154436111) (lf 53331750363153) (lf 132507057627309)) (node (node (lf 117108525670547) (lf 14228570196) (lf 117108525670547) (lf 117108525670547)) (lf 4094124059) (lf 53332287332425) (lf 2056419)) (node (node (lf 34636831121431) (lf 138555109113976) (lf 34636831121431) (lf 34636831121431)) (lf 1614019) (lf 69825364418591) (lf 141304358904033)) (node (lf 56627600613383) (lf 8560262142083443769540) (lf 9076843046387410583718) (lf 3178833)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (lf 468396903785332744) (lf 1053962173398220994) (lf 66528037642313)) (node (node (lf 918828892453707908) (lf 131951999451166) (lf 918828892453707908) (lf 918828892453707908)) (lf 11216124826914795126800) (lf 8855446076609906966672) (lf 132507192058031)) (node (node (lf 118209782161559) (lf 16644595832) (lf 118209782161559) (lf 118209782161559)) (lf 12685107357) (lf 8255168603) (lf 9445854497302812360920)) (node (lf 1297054836638056464) (lf 125907571875973) (lf 9371954918371161194702) (lf 3244303))) (node (node (node (lf 11074183301) (lf 138548129792016) (lf 11074183301) (lf 11074183301)) (lf 1925293) (lf 5436465223) (lf 9150666052579048063144)) (node (node (lf 44532435656713) (lf 17046986878) (lf 44532435656713) (lf 44532435656713)) (lf 29140480991253) (lf 48384216547348) (lf 508967238281003056)) (node (node (lf 7969714099905612644488) (lf 138552827412566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819292335) (lf 16980385997) (lf 68727732019261)) (node (lf 10805780625) (lf 98530627489893313900199942) (lf 1876069) (lf 3195179))) (node (node (node (lf 13355835527) (lf 15436284006) (lf 13355835527) (lf 13355835527)) (lf 11611185293) (lf 16040845519) (lf 68727060930605)) (node (node (lf 10403111059) (lf 109963242962996) (lf 10403111059) (lf 10403111059)) (lf 12282405017) (lf 9076798002144061571270) (lf 811059)) (node (node (lf 33537319477269) (lf 15435915366) (lf 33537319477269) (lf 33537319477269)) (lf 2105535) (lf 53332690034719) (lf 141304358887647)) (node (lf 55528894275589) (lf 1646665) (lf 61029808365639) (lf 3195205))) (node (node (node (lf 110510650499205) (lf 125354795368476) (lf 110510650499205) (lf 110510650499205)) (lf 11879702695) (lf 101553901350691461298487312) (lf 8855504637150434525356)) (node (node (lf 117108257235077) (lf 15436529766) (lf 117108257235077) (lf 117108257235077)) (lf 8254873627) (lf 123709622509781) (lf 1859763)) (node (lf 34636696870935) (lf 1613893) (lf 105785658223678075989245982) (lf 17249050865)) (node (lf 127005875314855) (lf 8560262142083443769480) (lf 62129454243941) (lf 3342687)))) (node (node (node (node (lf 1089541) (lf 86871082516496) (lf 1089541) (lf 1089541)) (lf 97318121824393) (lf 7315497029) (lf 108807456308923179341512744)) (node (node (lf 113809185431687) (lf 11275624488) (lf 113809185431687) (lf 113809185431687)) (lf 132503030833321) (lf 5704933395) (lf 140203773452495)) (node (node (lf 100615985488007) (lf 123158724870216) (lf 100615985488007) (lf 100615985488007)) (lf 12684992669) (lf 2056411) (lf 8389615675)) (node (lf 10805829789) (lf 7822338331541218279556) (lf 53332622901328) (lf 3326231))) (node (node (node (lf 1543577607) (lf 1245219) (lf 1543577607) (lf 1543577607)) (lf 1417261) (lf 7449731143) (lf 893035)) (node (node (lf 2951695242168969052172) (lf 109962437656616) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 29140413874196) (lf 14295916693) (lf 132507192107185)) (node (node (lf 10404369013426366930962) (lf 15033262176) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 17114325167) (lf 14295867549) (lf 68727664902204)) (node (lf 319523) (lf 127007486189767) (lf 486445941139456036) (lf 3326251))) (node (node (node (lf 7305658333200028598407) (lf 16644243576) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218125) (lf 53331750412361) (lf 110016382146554406048989228)) (node (node (lf 46732801122323) (lf 126455917625396) (lf 46732801122323) (lf 46732801122323)) (lf 12282306713) (lf 9076798002144061472918) (lf 2056437)) (node (node (lf 10805813389) (lf 139653412798566) (lf 10805813389) (lf 10805813389)) (lf 1450145) (lf 69825498701903) (lf 9445881521099734106302)) (node (lf 125905692565637) (lf 44535120437257) (lf 495453140528414790) (lf 3211591))) (node (node (node (lf 110512261243017) (lf 136349911810076) (lf 110512261243017) (lf 110512261243017)) (lf 11745419407) (lf 132506252353743) (lf 69826572574823)) (node (node (lf 117110136283269) (lf 16644489336) (lf 117110136283269) (lf 117110136283269)) (lf 12550824091) (lf 123709622509721) (lf 16980549845)) (node (lf 88521357582479) (lf 46734143692805) (lf 140202833862871) (lf 9482770506747171700960)) (node (lf 6715398561535624495238) (lf 745551) (lf 66528037642343) (lf 3342691))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3162479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 1794253) (lf 57731273269289)) (node (node (lf 86321394720901) (lf 98966650126366) (lf 86321394720901) (lf 86321394720901)) (lf 8781505959783715618958) (lf 132506252353741) (lf 69826438291535)) (node (node (lf 1252017190627065862) (lf 15033172035) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 68723570860085) (lf 119311307448473) (lf 17114783975)) (node (lf 8191210140627843072142) (lf 97926681079912863791333380) (lf 140202699612375) (lf 3252619))) (node (node (node (lf 9463472261) (lf 13087408144) (lf 9463472261) (lf 9463472261)) (lf 483373) (lf 14027432077) (lf 132506789404841)) (node (node (lf 927828394321764486) (lf 13423108168) (lf 927828394321764486) (lf 927828394321764486)) (lf 1466419) (lf 14698586323) (lf 9372026984762365821102)) (node (node (lf 7895918115861830975622) (lf 138551887888456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 69823216705567) (lf 15101288605) (lf 17114833147)) (node (lf 123705863954577) (lf 56630151028807) (lf 53332220182560) (lf 3293473))) (node (node (node (lf 4765048839) (lf 1245251) (lf 4765048839) (lf 4765048839)) (lf 7315234853) (lf 14027448519) (lf 1958123)) (node (node (lf 7674638256168252850312) (lf 131952670539816) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819292311) (lf 423386749323591750) (lf 9445818464107209818288)) (node (node (lf 120407194820755) (lf 139653010145376) (lf 120407194820755) (lf 120407194820755)) (lf 105015642808479) (lf 1135030266031145116) (lf 16980484285)) (node (lf 1859747) (lf 127008023109831) (lf 8707908163813707907236) (lf 3211583))) (node (node (node (lf 40134926016521) (lf 92369446043676) (lf 40134926016521) (lf 40134926016521)) (lf 3288719375) (lf 62127843418185) (lf 132507057823917)) (node (node (lf 10182981046450943836164) (lf 1491011) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1116992775226982552) (lf 53332287348809) (lf 2023651)) (node (node (lf 34636831121435) (lf 136355548954736) (lf 34636831121435) (lf 34636831121435)) (lf 581699) (lf 69825364451359) (lf 141304359002353)) (node (lf 1368103) (lf 114912455614661) (lf 9076870068535266394310) (lf 3244363)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (lf 26940786647049) (lf 1925327) (lf 66527500738633)) (node (node (lf 112711552966797) (lf 123155906297886) (lf 112711552966797) (lf 112711552966797)) (lf 26941055115281) (lf 132506252353681) (lf 110621361574202983892762670)) (node (node (lf 100615985504407) (lf 15436636262) (lf 100615985504407) (lf 100615985504407)) (lf 68723570810909) (lf 9150593986187843141784) (lf 16577781943)) (node (lf 53328528793629) (lf 112713432342661) (lf 122609976598687) (lf 3350935))) (node (node (node (lf 10000375941) (lf 126453501706256) (lf 10000375941) (lf 10000375941)) (lf 1433773) (lf 1941709) (lf 136904835899593)) (node (node (lf 26939175854089) (lf 1925283) (lf 26939175854089) (lf 26939175854089)) (lf 12282388627) (lf 1744981) (lf 62129722695729)) (node (node (lf 10268876937) (lf 123159664394326) (lf 10268876937) (lf 10268876937)) (lf 12819325111) (lf 15101239501) (lf 17114816699)) (node (lf 123705863938201) (lf 56629748359175) (lf 6913040483) (lf 3309863))) (node (node (node (lf 13355786375) (lf 14362542166) (lf 13355786375) (lf 13355786375)) (lf 11879686285) (lf 14966972615) (lf 62129722662989)) (node (node (lf 3422740499) (lf 12215287860) (lf 3422740499) (lf 3422740499)) (lf 105015642742935) (lf 423386199232135190) (lf 1007699)) (node (node (lf 981886983952621714) (lf 131956697071716) (lf 981886983952621714) (lf 981886983952621714)) (lf 1564861) (lf 1826911) (lf 69827176546366)) (node (lf 55528894308389) (lf 8486430125394151096454) (lf 1892455) (lf 3326271))) (node (node (node (lf 110511187370119) (lf 109961632350236) (lf 110511187370119) (lf 110511187370119)) (lf 7449468967) (lf 62127843385361) (lf 139104127590605)) (node (node (lf 117110136283283) (lf 14362787926) (lf 117110136283283) (lf 117110136283283)) (lf 8254890043) (lf 66526963769429) (lf 2056403)) (node (node (lf 52229017165847) (lf 139654620758136) (lf 52229017165847) (lf 52229017165847)) (lf 1630403) (lf 69825364353055) (lf 17249067249)) (node (lf 10846892702916925472774) (lf 7969930299079227113608) (lf 9076870068535266164902) (lf 3293521)))) (node (node (node (node (lf 1335443) (lf 3342715) (lf 1335443) (lf 1335443)) (lf 468400752277372936) (lf 1679437) (lf 66528037642281)) (node (node (lf 25840603766799) (lf 136350046027806) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849705) (lf 1728595) (lf 140203907735759)) (node (node (lf 100615985488019) (lf 17046683715) (lf 100615985488019) (lf 100615985488019)) (lf 16980091067) (lf 8255135771) (lf 2056315)) (node (lf 1297089471455658000) (lf 125908377247941) (lf 8265145767599913156766) (lf 3178773))) (node (node (node (lf 13221798021) (lf 139647641436176) (lf 13221798021) (lf 13221798021)) (lf 1532079) (lf 6376005711) (lf 9150634525732254580904)) (node (node (lf 44533509398537) (lf 98967321215016) (lf 44533509398537) (lf 44533509398537)) (lf 33538661720085) (lf 396363501956268052) (lf 508967238012370992)) (node (node (lf 1269787) (lf 139652339056726) (lf 1269787) (lf 1269787)) (lf 12819292319) (lf 15101173917) (lf 8389607532)) (node (lf 15100813465) (lf 98531217785703672605851654) (lf 59930162520133) (lf 3244331))) (node (node (node (lf 11208417415) (lf 1245291) (lf 11208417415) (lf 11208417415)) (lf 15906218149) (lf 14966972559) (lf 62129722466349)) (node (node (lf 7748434236364146507923) (lf 116560312827956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1499305) (lf 8191327264458147414166) (lf 679987)) (node (node (lf 270233571774644244) (lf 131956831289446) (lf 270233571774644244) (lf 270233571774644244)) (lf 17248542881) (lf 53332690001999) (lf 141304358756543)) (node (lf 125905692598437) (lf 44535120453701) (lf 61029808365607) (lf 3227973))) (node (node (node (lf 110511187370117) (lf 126454307012636) (lf 110511187370117) (lf 110511187370117)) (lf 11879702671) (lf 123709085573321) (lf 9298240007368015970476)) (node (node (lf 117110136316053) (lf 1491051) (lf 117110136316053) (lf 117110136316053)) (lf 4501284810151336230938) (lf 119311441764553) (lf 1728691)) (node (lf 34636696838159) (lf 46734412161093) (lf 123710025195735) (lf 17249050849)) (node (lf 127004935774343) (lf 8560262142083443753096) (lf 66527500755045) (lf 3162467)))) (node (node (node (node (lf 1409359877) (lf 10939924496) (lf 1409359877) (lf 1409359877)) (lf 11342766217) (lf 5167947789) (lf 132506789404901)) (node (node (lf 96217938927759) (lf 12080930868) (lf 96217938927759) (lf 96217938927759)) (lf 11879686289) (lf 6107619411) (lf 140203773452463)) (node (node (lf 118208171532423) (lf 125357748158536) (lf 118208171532423) (lf 118208171532423)) (lf 16980091053) (lf 1794203) (lf 8523833435)) (node (lf 88521357598865) (lf 8412634141899923931268) (lf 436900846807679008) (lf 3244315))) (node (node (node (lf 2617319431) (lf 1335448) (lf 2617319431) (lf 2617319431)) (lf 3288703013) (lf 5302181903) (lf 909419)) (node (node (lf 2951695242168969035784) (lf 117659019165736) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 32988905898004) (lf 14295802005) (lf 141303419347153)) (node (node (lf 87421711769747) (lf 15772418144) (lf 87421711769747) (lf 87421711769747)) (lf 17114325151) (lf 16980287645) (lf 8389492796)) (node (lf 811043) (lf 113812943986823) (lf 468429893160960036) (lf 3178801))) (node (node (node (lf 1122313) (lf 16912679036) (lf 1122313) (lf 1122313)) (lf 8707709976289488437388) (lf 62127843434569) (lf 110016824881924623630434348)) (node (node (lf 29139004465157) (lf 12080472116) (lf 29139004465157) (lf 29139004465157)) (lf 1482921) (lf 9076798001593970114710) (lf 2007267)) (node (node (lf 10537312397) (lf 16108052592) (lf 10537312397) (lf 10537312397)) (lf 2105521) (lf 53332689936415) (lf 9445881521099733975230)) (node (lf 125906229436549) (lf 3837319128084159971396) (lf 495453140528414758) (lf 3227975))) (node (node (node (lf 6198790635083801870468) (lf 138548935098396) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040452263) (lf 123709085573265) (lf 62129856897103)) (node (node (lf 6641530511650192507012) (lf 16912924796) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16845856923) (lf 119311441666201) (lf 16980549813)) (node (lf 7010483411371519295630) (lf 55530236715013) (lf 123710025162911) (lf 3162371)) (node (lf 8486322024707362447522) (lf 876635) (lf 62129454243913) (lf 3211625))))) (node (node (node (node (node (lf 1106053) (lf 3244399) (lf 1106053) (lf 1106053)) (lf 26940786663461) (lf 1925325) (lf 66528037642341)) (node (node (lf 95117487743109) (lf 12215107614) (lf 95117487743109) (lf 95117487743109)) (lf 1450033) (lf 123709085556881) (lf 69826438291503)) (node (node (lf 87421443301523) (lf 15033983072) (lf 87421443301523) (lf 87421443301523)) (lf 68723570860061) (lf 136903762026649) (lf 17114783959)) (node (lf 8191210140077751713934) (lf 97926681115943859833552900) (lf 122610245099679) (lf 3260675))) (node (node (node (lf 10000343173) (lf 117657408552976) (lf 10000343173) (lf 10000343173)) (lf 483375) (lf 1679557) (lf 128108608430249)) (node (node (lf 927837190414786694) (lf 15033720928) (lf 927837190414786694) (lf 927837190414786694)) (lf 3959857203) (lf 14295916691) (lf 9372022478413690945710)) (node (node (lf 7896026205551422750854) (lf 139651399532616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 69823216607263) (lf 16980336853) (lf 16980599003)) (node (lf 15100813471) (lf 43435608825863) (lf 15101321425) (lf 3326241))) (node (node (node (lf 9597689991) (lf 1597592) (lf 9597689991) (lf 9597689991)) (lf 7315365933) (lf 14966989007) (lf 2056427)) (node (node (lf 7674638256168252833928) (lf 136350717116456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16577454263) (lf 423386749323591702) (lf 9445818464106941382832)) (node (node (lf 120409073901723) (lf 126459138850916) (lf 120409073901723) (lf 120409073901723)) (lf 140200551833775) (lf 1135030266031079580) (lf 9445872513900345131196)) (node (lf 1351717) (lf 118211393151111) (lf 9003056068993060733092) (lf 3244351))) (node (node (node (lf 9740205138888510980100) (lf 98966515908636) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7449485359) (lf 62128917192781) (lf 139104396091597)) (node (node (lf 86321931657363) (lf 1597622) (lf 86321931657363) (lf 86321931657363)) (lf 1531963) (lf 66526963769431) (lf 2023635)) (node (node (lf 52229017165851) (lf 138554572243056) (lf 52229017165851) (lf 52229017165851)) (lf 680003) (lf 69825364418639) (lf 141304359002337)) (node (lf 25841275035655) (lf 119311039013063) (lf 9076870068535266394278) (lf 3293515)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 216195324652584968) (lf 1794243) (lf 66527500738601)) (node (node (lf 918820095555379332) (lf 125354929586206) (lf 918820095555379332) (lf 918820095555379332)) (lf 62125695672361) (lf 8855446076609906966728) (lf 140203907735783)) (node (node (lf 118208171548823) (lf 16107044931) (lf 118208171548823) (lf 118208171548823)) (lf 68723570745373) (lf 9150593986187708924056) (lf 16577650871)) (node (lf 53328528793617) (lf 125908377215173) (lf 140202699579551) (lf 3178761))) (node (node (node (lf 11074117765) (lf 15771762704) (lf 11074117765) (lf 11074117765)) (lf 1417379) (lf 1679501) (lf 128108474212521)) (node (node (lf 44531361898505) (lf 16107462768) (lf 44531361898505) (lf 44531361898505)) (lf 1482805) (lf 46734814781461) (lf 62129722499121)) (node (node (lf 14563942553) (lf 126458199326806) (lf 14563942553) (lf 14563942553)) (lf 12819325087) (lf 16980386005) (lf 16846119099)) (node (lf 10805813393) (lf 56630687948871) (lf 106993846205060452603936802) (lf 3326247))) (node (node (node (lf 10134610055) (lf 15033630816) (lf 10134610055) (lf 10134610055)) (lf 15906250925) (lf 16040714439) (lf 62129722662957)) (node (node (lf 10134659219) (lf 12080144436) (lf 10134659219) (lf 10134659219)) (lf 9076653868811560468630) (lf 122610110881943) (lf 1007667)) (node (node (lf 1286173) (lf 138553766936676) (lf 1286173) (lf 1286173)) (lf 1564849) (lf 53332690034775) (lf 69827176415294)) (node (lf 55528088969221) (lf 8486466154191170060422) (lf 61029942616135) (lf 3350935))) (node (node (node (lf 110512261111943) (lf 117658213859356) (lf 110512261111943) (lf 110512261111943)) (lf 7449600047) (lf 62128917192721) (lf 139104127590573)) (node (node (lf 86321931657349) (lf 15033876576) (lf 86321931657349) (lf 86321931657349)) (lf 4228341787) (lf 66526426865737) (lf 2056371)) (node (node (lf 52231030448159) (lf 139654889193596) (lf 52231030448159) (lf 52231030448159)) (lf 1728707) (lf 105784551419033653416149022) (lf 17249067233)) (node (lf 10847144907794593103878) (lf 8560226109437932765320) (lf 9076870067985174806694) (lf 3211615)))) (node (node (node (node (lf 1597587) (lf 10201726992) (lf 1597587) (lf 1597587)) (lf 468400752277356552) (lf 5436448837) (lf 62129453998121)) (node (node (lf 9961593105863934074886) (lf 138549069316126) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879702673) (lf 5839167571) (lf 140203907735727)) (node (node (lf 118208171532435) (lf 17047249022) (lf 118208171532435) (lf 118208171532435)) (lf 139100906021021) (lf 549490837693284378) (lf 8523849851)) (node (lf 88521357631641) (lf 125907840311429) (lf 9371954918371161129118) (lf 3211543))) (node (node (node (lf 7231862348606289805445) (lf 10470227996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532067) (lf 7449747535) (lf 9150666052579047833768)) (node (node (lf 2951623176328392572936) (lf 12215189544) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 32988906012708) (lf 48384216432660) (lf 508966138500743216)) (node (node (lf 32437673631771) (lf 125359358771296) (lf 32437673631771) (lf 32437673631771)) (lf 17114325175) (lf 16980385949) (lf 68727664902204)) (node (lf 15100813457) (lf 98531217821735768159698950) (lf 59930430971973) (lf 3260715))) (node (node (node (lf 13355901063) (lf 1925272) (lf 13355901063) (lf 13355901063)) (lf 12684992653) (lf 16040714383) (lf 68726792429645)) (node (node (lf 1220629) (lf 123157382692916) (lf 1220629) (lf 1220629)) (lf 1499289) (lf 9076798002144061571222) (lf 67076786634802)) (node (node (lf 270233571774595084) (lf 136354877866086) (lf 270233571774595084) (lf 270233571774595084)) (lf 1548449) (lf 69825498701911) (lf 140203773386943)) (node (lf 125906229469349) (lf 40136939708425) (lf 56631493189671) (lf 3293509))) (node (node (node (lf 110512261111941) (lf 10469859356) (lf 110512261111941) (lf 110512261111941)) (lf 16040468655) (lf 132505178595529) (lf 9298226494919463764140)) (node (node (lf 117108525670533) (lf 1925302) (lf 117108525670533) (lf 117108525670533)) (lf 12819341499) (lf 119311441764505) (lf 9224480056518695862450)) (node (lf 3468267126628559306766) (lf 55530505183301) (lf 140202833862875) (lf 17249018081)) (node (lf 127005875364007) (lf 647245) (lf 57731273498697) (lf 3228003)))) (node (node (node (node (lf 4630585349) (lf 92368640737296) (lf 4630585349) (lf 4630585349)) (lf 11879653541) (lf 14027432133) (lf 128108608659657)) (node (node (lf 113810124972175) (lf 1490979) (lf 113810124972175) (lf 113810124972175)) (lf 16174686381) (lf 5839151123) (lf 140203773255855)) (node (node (lf 118209782210711) (lf 126457259802696) (lf 118209782210711) (lf 118209782210711)) (lf 16980091037) (lf 14967070931) (lf 8523833403)) (node (lf 10805829785) (lf 8412670172895966150788) (lf 53332622901280) (lf 3178785))) (node (node (node (lf 4764803079) (lf 11275534376) (lf 4764803079) (lf 4764803079)) (lf 4094042157) (lf 7449862223) (lf 876643)) (node (node (lf 6493974569610265067656) (lf 123156577386536) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12148056213) (lf 9002984002601856041108) (lf 9445818464107210014928)) (node (node (lf 102815008792731) (lf 131956428636256) (lf 102815008792731) (lf 102815008792731)) (lf 105015911309471) (lf 16980222109) (lf 17249050875)) (node (lf 1351843) (lf 127008023060679) (lf 486445941139210276) (lf 3244337))) (node (node (node (lf 22541129293831) (lf 17046896766) (lf 22541129293831) (lf 22541129293831)) (lf 1433647) (lf 62128917192783) (lf 110016824868412175078228012)) (node (node (lf 46732801187861) (lf 131953475846196) (lf 46732801187861) (lf 46732801187861)) (lf 1482905) (lf 1777753) (lf 2007251)) (node (node (lf 6936696433977169445004) (lf 16912449643) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 2105505) (lf 69825498701855) (lf 9445881521099197104318)) (node (lf 6641602578041397330052) (lf 3837319124235667931144) (lf 468430992672604198) (lf 3342663))) (node (node (node (lf 24740957921293) (lf 139648446742556) (lf 24740957921293) (lf 24740957921293)) (lf 12819226767) (lf 123709085556937) (lf 62129856897071)) (node (node (lf 1237015) (lf 17047142526) (lf 1237015) (lf 1237015)) (lf 9224227824150620029082) (lf 123709622493385) (lf 16443547861)) (node (lf 8191075032088930599054) (lf 55531042086981) (lf 140202833862863) (lf 3187075)) (node (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 62129454243881) (lf 3178861))))) (node (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (lf 22542605918217) (lf 1695939) (lf 62129454227529)) (node (node (lf 95118293082253) (lf 109961766567966) (lf 95118293082253) (lf 95118293082253)) (lf 26941189333009) (lf 132506252353737) (lf 110620845065368920025317422)) (node (node (lf 118207768879251) (lf 15301640259) (lf 118207768879251) (lf 118207768879251)) (lf 33538661785629) (lf 123709622395033) (lf 17114783927)) (node (lf 1318945) (lf 117111747322053) (lf 140202699612319) (lf 3293443))) (node (node (node (lf 11074084997) (lf 123154966773776) (lf 11074084997) (lf 11074084997)) (lf 876591) (lf 15906480325) (lf 132506789388489)) (node (node (lf 927837191354310790) (lf 15302156388) (lf 927837191354310790) (lf 927837191354310790)) (lf 3557187603) (lf 14698602707) (lf 1974385)) (node (node (lf 10268893333) (lf 123159530176596) (lf 10268893333) (lf 10268893333)) (lf 1432179320012783646) (lf 14698586269) (lf 16980598971)) (node (lf 88521223381137) (lf 56630687899719) (lf 9445746397715736690848) (lf 3211559))) (node (node (node (lf 10134560903) (lf 13423018056) (lf 10134560903) (lf 10134560903)) (lf 3984766962290204639244) (lf 16040730831) (lf 1941613)) (node (node (lf 1543675923) (lf 138549740404776) (lf 1543675923) (lf 1543675923)) (lf 12282290327) (lf 396364601467912214) (lf 9445818463007429755056)) (node (node (lf 981871590655615122) (lf 15301697636) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200551833759) (lf 1135026967093543068) (lf 2089087)) (node (lf 29140078370853) (lf 127008023044231) (lf 9003074083391570215076) (lf 3277119))) (node (node (node (lf 84122371432583) (lf 12215091228) (lf 84122371432583) (lf 84122371432583)) (lf 4228243495) (lf 62128917192777) (lf 139104396091565)) (node (node (lf 117108257235091) (lf 13423263816) (lf 117108257235091) (lf 117108257235091)) (lf 4228358203) (lf 66526426882121) (lf 2023603)) (node (node (lf 18144022421519) (lf 139654083887216) (lf 18144022421519) (lf 18144022421519)) (lf 811075) (lf 52232641437727) (lf 17249067261)) (node (lf 56628003282983) (lf 119310502125705) (lf 8781695141208057757862) (lf 3342667)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (lf 468400752277372964) (lf 1925339) (lf 57731139051561)) (node (node (lf 918828891648401540) (lf 126454441230366) (lf 918828891648401540) (lf 918828891648401540)) (lf 62125695639569) (lf 8855378520966094717072) (lf 132507192058063)) (node (node (lf 118207768879239) (lf 16107724912) (lf 118207768879239) (lf 118207768879239)) (lf 11658900734477227884572) (lf 1794139) (lf 2039929)) (node (lf 53328528777233) (lf 117111478853765) (lf 140202699514015) (lf 3244301))) (node (node (node (lf 13221601413) (lf 136349106503696) (lf 13221601413) (lf 13221601413)) (lf 1532077) (lf 1695823) (lf 132506789159081)) (node (node (lf 26940249612297) (lf 16644333688) (lf 26940249612297) (lf 26940249612297)) (lf 33538661834773) (lf 48384216547396) (lf 508967238281003088)) (node (node (lf 14563877001) (lf 136353804124246) (lf 14563877001) (lf 14563877001)) (lf 17114325179) (lf 15101239453) (lf 2072701)) (node (lf 15100813469) (lf 56630687883271) (lf 15504023779) (lf 3162411))) (node (node (node (lf 11208351879) (lf 15302066276) (lf 11208351879) (lf 11208351879)) (lf 12684992677) (lf 13893165199) (lf 68727060930637)) (node (node (lf 12013707411) (lf 13087703092) (lf 12013707411) (lf 12013707411)) (lf 1499317) (lf 122609976533143) (lf 811091)) (node (node (lf 33537319477275) (lf 139653278580836) (lf 33537319477275) (lf 33537319477275)) (lf 1564833) (lf 69825498701915) (lf 69826371108926)) (node (lf 55528894341157) (lf 8486466157489704943750) (lf 57731273252903) (lf 3178821))) (node (node (node (lf 84122371432581) (lf 123155772080156) (lf 84122371432581) (lf 84122371432581)) (lf 4058562945784431820814) (lf 101553901283135817486237712) (lf 130307497500845)) (node (node (lf 117108525703317) (lf 15302312036) (lf 117108525703317) (lf 117108525703317)) (lf 8254906427) (lf 66526963769417) (lf 1859795)) (node (lf 17044242358287) (lf 1859779) (lf 105785658228184424664121374) (lf 141304224686305)) (node (lf 127005338443943) (lf 8560262138234951729288) (lf 1908841) (lf 3318163)))) (node (node (node (node (lf 873787397950718084) (lf 85771570872336) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121824421) (lf 7315529805) (lf 66527500509225)) (node (node (lf 87420906365063) (lf 139648580960286) (lf 87420906365063) (lf 87420906365063)) (lf 16174686383) (lf 6107603027) (lf 132507191861423)) (node (node (lf 118209782145171) (lf 116561655005256) (lf 118209782145171) (lf 118209782145171)) (lf 16980091061) (lf 1827035) (lf 8389615707)) (node (lf 88521357631633) (lf 125908377182341) (lf 1843297) (lf 3277079))) (node (node (node (lf 1105927) (lf 10604445726) (lf 1105927) (lf 1105927)) (lf 1053944579064430754) (lf 6375989319) (lf 9150666052578913616040)) (node (node (lf 2951695233922430500872) (lf 13087604776) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 32988906012692) (lf 14564368595) (lf 132507192107241)) (node (node (lf 50029859676187) (lf 126458870415456) (lf 50029859676187) (lf 50029859676187)) (lf 12819226783) (lf 16980287693) (lf 8389607484)) (node (lf 8264866511433774596240) (lf 118211393167559) (lf 486445941139456068) (lf 3309867))) (node (node (node (lf 13356032135) (lf 16107372656) (lf 13356032135) (lf 13356032135)) (lf 15906349229) (lf 1712209) (lf 68726792429613)) (node (node (lf 29139004465171) (lf 125356405981236) (lf 29139004465171) (lf 29139004465171)) (lf 2039991) (lf 9076770979996205891734) (lf 2023669)) (node (node (lf 10805813403) (lf 138553901154406) (lf 10805813403) (lf 10805813403)) (lf 2105533) (lf 53332690001951) (lf 9445881521099734106334)) (node (lf 125905424130181) (lf 44535120453641) (lf 61029808136231) (lf 3342661))) (node (node (node (lf 110511187435657) (lf 131951865233436) (lf 110511187435657) (lf 110511187435657)) (lf 12819226791) (lf 114912858284177) (lf 1957999)) (node (node (lf 117110136348821) (lf 16107618416) (lf 117110136348821) (lf 117110136348821)) (lf 12819325083) (lf 123709622509769) (lf 16980549861)) (node (lf 122606352326811) (lf 55531042054213) (lf 123710025162959) (lf 17248952545)) (node (lf 127005875298439) (lf 745549) (lf 57731273498665) (lf 3309923)))) (node (node (node (node (lf 4630683653) (lf 98965710602256) (lf 4630683653) (lf 4630683653)) (lf 8560081976655523119240) (lf 1712333) (lf 128108608659625)) (node (node (lf 113811198713999) (lf 1491107) (lf 113811198713999) (lf 113811198713999)) (lf 16174686377) (lf 6107586579) (lf 9372026984762366017742)) (node (node (lf 118209782145159) (lf 131954818023496) (lf 118209782145159) (lf 118209782145159)) (lf 139100905906333) (lf 15101288661) (lf 8255135803)) (node (lf 123705863954585) (lf 1630279) (lf 53332622835744) (lf 3211553))) (node (node (node (lf 2617434119) (lf 12080840756) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 7449731087) (lf 1007723)) (node (node (lf 7674566190327676371080) (lf 125355600674856) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 9002857884217955877012) (lf 1761367) (lf 9445818464107210014896)) (node (node (lf 120407194837147) (lf 136354475212896) (lf 120407194837147) (lf 120407194837147)) (lf 140200551866551) (lf 1135030266031145164) (lf 16980599021)) (node (lf 1368227) (lf 118210990497927) (lf 9003074085041039229124) (lf 3244349))) (node (node (node (lf 40134925950983) (lf 86871887822876) (lf 40134925950983) (lf 40134925950983)) (lf 3288719399) (lf 53331750412305) (lf 139104396091621)) (node (node (lf 46732801122309) (lf 138550545711156) (lf 46732801122309) (lf 46732801122309)) (lf 1384601) (lf 53332287348821) (lf 2007219)) (node (node (lf 1302559) (lf 17046683755) (lf 1302559) (lf 1302559)) (lf 1153025970829394080) (lf 69825364451415) (lf 9445881518900173848766)) (node (lf 8412526040113757855906) (lf 3837319128084159971336) (lf 495453140528185382) (lf 3162443))) (node (node (node (lf 42333143965709) (lf 10940039198) (lf 42333143965709) (lf 42333143965709)) (lf 16040583343) (lf 132505178579145) (lf 69826572574799)) (node (node (lf 47830836371475) (lf 13423370312) (lf 47830836371475) (lf 47830836371475)) (lf 1548349) (lf 123709622493337) (lf 16443547829)) (node (lf 8191210140627843104918) (lf 55531042021381) (lf 123710025097375) (lf 3195139)) (node (lf 8486322021408760414342) (lf 1695949) (lf 66527500755017) (lf 3309933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x245a390c63f0e41 0x130a4b7c4ef09d6 0x23b24b8c3a709c6 0x130a4b9c8eb09ca) (w 0x23da4bac3ad0aa6 0x1d324bbc8f10bf2 0x125426249798e2a 0x1ccc36584ae92f7)) (q (w 0xcbc19c823692fb 0x25fe365874c865f 0x2606382858909a1 0x170e2e186db0b91) (w 0x17922e4c2810149 0x1d2a373c6e70de2 0x1bac3ab49838cf2 0x1b4c26249858dca))) (q (q (w 0x262638284d4930f 0x1b9426c498b821a 0x15dc1db84d389a6 0x26361c784bc89b3) (w 0xaa40a4498f81f2 0xb0410049918556 0xcdc11b42c184ee 0x16ac2ec432d865a)) (q (w 0x141428489169327 0x248428189288a0b 0x140442445058a0a 0x14062828859108e) (w 0x1416468850311a5 0x222a284c8110fc1 0x1aca469c1b3033a 0x1b3c2dd49298bf2)))) (q (q (q (w 0x265e31685be932b 0x266616a82df1169 0x266442082d31079 0x26761de85e89337) (w 0x1d224cfc3bd09ad 0x268e26189a18d96 0xb6e16e82db1079 0x134a4d2c7230e89)) (q (w 0x140c47449a7877e 0x15e44d349a991ce 0x1e563ca81029357 0x26b616e82df1165) (w 0xff43db87ef0fc9 0x1a5411b49af8452 0x10ec21f89a29363 0x10fe1df80168877))) (q (q (w 0x1ee24d1c6950d7d 0x16ea3dcc2290f16 0x16344c549b38da2 0x26d60ca81309317) (w 0x26de1f7841d07e1 0x5a3ccc78b0f31 0x17aa457c8af1222 0x8da488c1f10e16)) (q (w 0x1924427433f867e 0x10fe1b5843e9373 0x26ee27084950965 0x1d324dec57b09a5) (w 0x1b4c25949bf8e36 0x1ede3db82288967 0x112c28b84250821 0x139426449c18b4e))))) (q (q (q (q (w 0x271604180bc9387 0x21024e3c2e11095 0x272e17089c985ae 0xada4e6c38d0b89) (w 0x1c8c3ab49cf8da6 0x274e031881493a3 0x1ecc4eac80d0f01 0x94c33949d78006)) (q (w 0x1f8a4ecc5bf0b8a 0x27561fe800313aa 0x1f8a4edc39713b1 0x1b242dc49dd901a) (w 0x27862aa84c293bf 0x8da4f1c66b0b7d 0x1e2218ac315063e 0x1b3c2db431f8f16))) (q (q (w 0xaa437a4789895e 0x279635487488f17 0x83a4f3c7130e99 0x37425849e98396) (w 0x72c30785ba93d7 0x27be17f835e93db 0x192447b49f1830e 0x19a420849f391de)) (q (w 0xdac36286bf0886 0x1b1412686bc93eb 0x27e635e867513ef 0x16824fdc72b046d) (w 0xddc25749fd88da 0x1e0c3c0800293ff 0xae436984b08f03 0x1b1421086748f07)))) (q (q (q (w 0x4f40bf46758d7e 0x280e17f87369403 0x2816477837711cd 0x8da503c4190e65) (w 0x18541ef41ef83de 0x275c1144a0988ce 0x282e323873293af 0x1cca3d9c7b30451)) (q (w 0x16da506c4b10d96 0x1f8c1fe4a0f8d92 0x284636587368fc7 0x12cc15c4a13895e) (w 0x285e366874c942b 0x1dee3be877b0005 0x13223bec13b02fd 0x19144fd4a1981fa))) (q (q (w 0x27ee1b884ae8c8b 0x1d6250dc2a905f9 0x12544f04a1d8e46 0x28861a38760943f) (w 0xadc511c6cd0e6d 0x22ec2aa88c8944b 0x129415586f4944f 0x3a409d80d29453)) (q (w 0x28ae03780be81a7 0x1352516c6490e65 0xbe437a4a2f8942 0xc2439a42f985f6) (w 0x14243f642fb8ca2 0x15c62b8850987fa 0x292515c0831455 0x4140a44a3184f2)))))) (q (q (q (q (q (w 0xfca519c1830302 0x128425e4a35804e 0x28e636885b8946f 0x108435f4a3b8572) (w 0x9e40534a3d8d8a 0x4c0078122947f 0x290e36785d89483 0x19e43a44a45898e)) (q (w 0x4d409b89ae948f 0xa7435b825a826b 0x1ade2d785e8826f 0x1aca524c57709a1) (w 0x15cc2684a4b8cf2 0x12a426b4a4d894e 0x29463868117149f 0x1c3419a85790eb5))) (q (q (w 0xc4418c823694a7 0x1f4640887d094ab 0x26ba52bc44d0d45 0x177252cc6830d0a) (w 0x1b242ec4a5b8d9e 0x297e32b873894bb 0x169a530c6470e89 0x15ec2d34a6388f2)) (q (w 0xc361868a5e94cb 0x297e23c85770b4d 0xf82533c39f0bd9 0x1c5439b4a6988d6) (w 0x139c1d384c894d7 0x29be1cf85dc94db 0xbf24bdc4e112f5 0x13c451742fd827a)))) (q (q (q (w 0x29ce33b85e294e3 0x2472529c76d14a5 0x7e253ac6170c02 0xb2e13b82cb00a6) (w 0x17a253bc65f0e89 0x3cc25e4a798096 0x29f62f6863494f7 0x1b1253fc37107c1)) (q (w 0xa540c627090e 0x1f409a431f863e 0x1f60c4815302aa 0xf820a9c7030bc9) (w 0x18344a5418980c6 0xe9c2ef4a838c26 0x2a1e04d8182950b 0xcfa544c0970185))) (q (q (w 0x16ac2ed433f868a 0x2a2e1e083f0868b 0x492546c5791311 0x1d82003c007000a) (w 0x16ac2ee41258cee 0x215a548c3a7151f 0x1d62549c815051e 0x18841f84a958c8a)) (q (w 0xc4c11b4a97890e 0xe7c5394a998636 0x2a6e2d785e294e7 0x2a5a54ec3a70985) (w 0x1a543224a978782 0x1f4a54fc75f0eb6 0xe0c4eec3fd13ba 0x185c309891e9543))))) (q (q (q (q (w 0x2a9637485c69547 0x1d763ae86e10ebd 0x28fa2e4c4550b91 0x13c518475f809e) (w 0xb2e0df82ca9463 0x7ea0ffc1bf03fd 0x190c35241fb837e 0x1a7e321869e8d4b)) (q (w 0x1a821e7c36b079d 0xdac1e546a18c86 0xf261b583c88797 0xe621cec3690739) (w 0xda41cd439986d2 0x136627b84d88737 0x8020fcc1bf03f1 0x6fc0fe4201837e))) (q (q (w 0xf361b583cc83fb 0x19c2351c6430d45 0x190433946718c82 0x7760de81dc8c83) (w 0x77a0f0c1bd03c1 0x6fc16041df837a 0x190e3218a568583 0x196a32ec6390cb9)) (q (w 0x18e432c465b8c72 0x7ae0dc81ea8cb3 0xe120dcc1b903d9 0xd841c141ed86c2) (w 0xe161b183b08707 0xeca1d8c3630769 0x18ec34443b386c6 0xe061b08380876b)))) (q (q (q (w 0x1a1a339c63b0d15 0x18f42d646878c76 0x1a2627b89aa8b5b 0x28aa345c6fd1399) (w 0x1c0453d49ab834e 0x28ae2fa8a90939b 0x27d24e0c3691381 0x159421d42318462)) (q (w 0x276e37e89da8877 0x29624fac4df143d 0x1e1c0014a1f8c76 0x1dfe3bf80028f0f) (w 0x8a2001c7850005 0x1ec411447858f5e 0x8a63da82288f5f 0xff23d8c7df07f9))) (q (q (w 0x1f941fe47b58fc2 0xff63f383fc8fbf 0x16b23f0c7f50b59 0x1fdc2d647e58ff2) (w 0x16b63f985ac8fcf 0x200a390c8130e41 0x203c3c247f3901e 0x1ec640787b08f0b)) (q (w 0x1dfa2d6c80f0b59 0x20443d7477f9022 0x1ed640887b48f5f 0x1f4a3d4c80d0f51) (w 0x20343ed47d3901a 0x1f8640687e08fb7 0x8a2001c8070005 0x1fbc3d14229900e))))))) (q (q (q (q (q (q (w 0x1f563f787d48f47 0x1e1a3f5c7ef0fd5 0x1fbc3ef47878fde 0x1f2e3e687ca8fbf) (w 0x1e923d6c7cd0f59 0x101c00b47a58f9a 0xdb61b68016880f 0x5a1b4c369002d)) (q (w 0xdbc00b436b86d6 0x1006200801686df 0x5a206c40d002d 0x242400b47cd916e) (w 0x1fd647f80168fdf 0x5a3fbc915002d 0x239400b47f9921e 0x201e48580169007))) (q (q (w 0x5a406c845002d 0x233c00b480f920a 0x204e41180169023 0x104200bc869002d) (w 0x22842084015802a 0x2e00584109047 0x208a008c0110821 0x70c1b744119156)) (q (w 0x1f960dd87e486df 0x16b23f3c1bb0fcd 0x6ec3f045ad8376 0x1f3644c87cc8377) (w 0x1fd23f0c8a70fdd 0x22c43fb47ef9146 0x1fde45687f88feb 0x201a3fcc89f1005)))) (q (q (q (w 0x20ec40648039152 0x2036452880e900f 0x204a407c89b1021 0x218400b48119036) (w 0x204e0e58a3a802f 0x206e39d86470b8d 0x208e37e84bd0dde 0xad2422c1cb0b79)) (q (w 0x2a5a434c1cb1366 0x183448d48a180d6 0xa944eb48a58c2e 0xaec15b81c9054e) (w 0x189c1c683f29157 0x1c2c2f448b7890e 0x15f400848cf83e2 0xdc425e48e58aea))) (q (q (w 0x18bc1f848ff8926 0xea43c04905890e 0x242626284c9093a 0x242e30286111235) (w 0x243e477860b11cd 0x2456308846b0d69 0x1cca4d9c1cb0569 0x275251dc5b90d92)) (q (w 0xf824eac499092e 0x12cc15b4a3f88ce 0x79c0f489d694af 0x2966391875a93af) (w 0xa5614d8295046d 0xff253dc54f137d 0x135a548c45d08ca 0x15442ce4a978dd6))))) (q (q (q (q (w 0x23d444f8294954f 0x219a555c8211553 0x1972556c821035a 0x12c2557c7df0ffe) (w 0x153c2ce4ab1892e 0x1c142c68a589567 0x2ade3828a58956b 0x244c2db86471349)) (q (w 0x241e1b08367120e 0x2ae647e833b1109 0x2ae41998335112d 0x1d1421586709573) (w 0x2af604e80c09577 0x1d9c2c6833b156d 0x2b061dd83ea957f 0x312561c3b71301))) (q (q (w 0xf9c41588030106 0x2b161de83bf07ca 0x258400580110fe9 0x20c03880c4958f) (w 0x2b2e3b38a589593 0xd7a544c0691511 0x1c741934acd8676 0x19e42ec4acf8f96)) (q (w 0x168a569c5ab15a3 0xc8c3a64ad588ca 0x2b6633c86ae95af 0x16da08dc11b134d) (w 0x1cd44ae49a78c92 0x28ea56dc6390c7e 0x12045644add8c92 0x2b8638b8a9095bf)))) (q (q (q (w 0x134a571c63f0e65 0x1c6439b4ae58b16 0x263a182c30515cf 0x9943a5498f8e02) (w 0xd842574ae984c2 0x1d9c4d24aeb86ca 0x2bbe33b86c295db 0x2bb4333832f156d)) (q (w 0x1ff432d4af18ee2 0x2b32579c6390f62 0x1e143dd4acd8ed6 0x7c2de4af58522) (w 0x1fa63d887e88b7b 0xef42684af788de 0x8fc32d4af98e12 0xe0418f87d695f7))) (q (q (w 0x135257ec361003e 0x274257fc4a109e6 0xd1c52c4b018ec6 0x2c1634689d09607) (w 0x23d444f8af111ed 0x18f42dc4af191fa 0x2c263b18ab6960f 0x1cea571c63915c5)) (q (w 0xdf43c44b0b847a 0x6645664b0d8caa 0x2c3e02085dc959b 0x2c46132825f0689) (w 0x1762589c5ab0b71 0x2c5e21b8b15887a 0xe02587c03f161d 0x105c57d4b19882a)))))) (q (q (q (q (q (w 0x2c7634686c49637 0x1fe22dec1cd0b79 0x16240058011002a 0x269457885170856) (w 0x23f447a86fb062e 0x1dc447b4af191f6 0x2002590c8fb163f 0x2c8e31c8afb0f72)) (q (w 0x2c9631f863b0e91 0x2c9e3b3877112cd 0x2c9c4b2876b12d9 0x2ca6346875c964f) (w 0x1884595c3bd0bc5 0x16344424b2d8d1a 0x2cc621a8748965f 0x1cd2583c639160d))) (q (q (w 0x23f2599c657047a 0x11641ef4b2f965e 0x2cde0198368966b 0x2cca59cc5ab0da9) (w 0x1f824efc65713be 0x1f8600580150022 0x267a585c23f1615 0xd7a599c4a109e6)) (q (w 0x6f459b4b3b8ed6 0x2cf608e82cc966f 0x2cfe20a84170f11 0x2d0647b82a11041) (w 0x1d325a1c8050d0d 0x1c743a54b458ab2 0x12f42128544968f 0x2d2e33389a49693)))) (q (q (q (w 0x20c25a6c3690979 0xb325a7c8170a76 0x541b54b5183c6 0x105420b897c96a7) (w 0x2a7c14e835e96ab 0x2d5e3b5833b0332 0x2d663ef87ff0cb1 0x202c3434b5b848a)) (q (w 0x1d8416584da96bb 0x2d8638b873696bf 0x2d8e34881f50bc9 0x135a5b2c6e90ec1) (w 0x2d9e38683bf023e 0x12ba5b4c4a109b5 0xcbc54f4b6b892e 0xcbc54a4b6d8ed6))) (q (q (w 0x2a563b5829d052e 0x2dbe15081a106bd 0x2a54310868d1479 0x2be251ec76b0d1a) (w 0xfc257cc4f30942 0x1d125b8c621077a 0x199c3a24b738e4e 0x2cde0088b3696eb)) (q (w 0x12f4212800b0735 0x29be53784da96ef 0x2de62ac854f0fbd 0x2dee2ac854f0fc5) (w 0x25864b08015158d 0x2b1e492858d110d 0x8da5bec6490d69 0x136a5bfc29d052e))))) (q (q (q (q (w 0x19243c44b81873e 0xedc1df8b529707 0x5400887f696a7 0x12844c747f792b6) (w 0x2e1e38b8732970b 0x2e261db858b09a1 0x17a42f1827b03f1 0xfc401483e89717)) (q (w 0x2e3e1ce83e8971b 0x1a825c8c0eb0979 0x2adc4e8827f84fe 0x2e5602383ea9727) (w 0x1c41c5848107d5 0xefc08f84d2972f 0x2e6e254836c9733 0x280a5cec7150e91))) (q (q (w 0x16d42574a038e26 0x2c561d18b14973f 0x1682480caeb1201 0x10c1c24b17962e) (w 0xe0c3ea87fe9743 0x91400f8ba38cb2 0xdf44be4ba58962 0x10c42ec4ba78caa)) (q (w 0x2c5e58b8ba9886a 0x2eae06180230181 0x13425d6c55b0b41 0x1c145964baf8b06) (w 0x1d8433b85da965b 0x2ec639b87130d92 0xf225d9c44d0795 0x2ed602a844b099e)))) (q (q (q (w 0x150a5dbc0d10295 0x2422a1c5490806 0x8e06080c30046 0x169a2a4c4eb0b39) (w 0x2eee2bf8bb988e6 0x5fc0be827d0149 0x10b40ad809084fb 0x2fc061824b0056)) (q (w 0x24622583ce8057 0x2a520adc7071439 0xf2a125c7030d1a 0x12453c4bbd8096) (w 0x2efe33086c694f3 0x230a5e0c11109a9 0x7f25e1c8bf0c0a 0x2f1602b827b0bc2))) (q (q (w 0x1ad25e3c7671439 0x1ac1b64bc988da 0x19ec1d185d89797 0x2f3e33c874e979b) (w 0x2f4645c85ff1181 0x2f4e3bd87cf0705 0x10e4340871d135d 0x2f56261874f0e9a)) (q (w 0x230a52dca5b12e1 0x16bc2e04bd78c22 0x2f6e25084d697b3 0x1ac25eec4570d85) (w 0x2f8633b8bdf850a 0x11025f1c67f0e91 0x19fc1d0843b8876 0x269e2d589a68883)))))))) (q (q (q (q (q (q (q (w 0x1b1a5f2c27103f9 0xddc25a4be7890e 0x17c42dc4be989d2 0x1c543a54beb8b56) (w 0x2fbe24385a697db 0x16bc37a4bf189ee 0x2fd634a875c97e7 0x178a4fec18d13f9)) (q (w 0x1c0c34c8bf78772 0x2fee30685ba97f3 0x2ff6381868d0ead 0x2ffe25084f51315) (w 0x1d72600c7091655 0x30163498c038afa 0x2fea603c70909ad 0x2fee1b383610396))) (q (q (w 0x267a604c25303b9 0xe3425e499f8e12 0x30362c0875c9817 0x303e349858f0eb9) (w 0x1d125c7cb8d171d 0x19b437b87230636 0x135422584d69823 0x305621284bc9827)) (q (w 0x176260bc3c31301 0x68c2d34c198cee 0x134402a84d49837 0xf161e284d2983b) (w 0x1d6a60fc65f0b81 0x208a13fc75704fe 0xad415b81c501aa 0x302e37e8c0a9047)))) (q (q (q (w 0x16621aec35d0261 0xf041f74c2188ae 0x2dce32f8b729847 0x302a1e2c10f0789) (w 0x16bc2e24c25894a 0x29de37b8a76984f 0x30a622284470eb9 0x169a615c07307d5)) (q (w 0x160460d4c2d8366 0x30be2538c1c9837 0xfa2618c4a9133d 0xedc23a8627071a) (w 0x18ce10186329867 0x1ac61ac44507d5 0x134261bc10f09a6 0x30a43614c398796))) (q (q (w 0x30ee19082cc9853 0x135261ec2d511c5 0x1bbc2df4c3f894e 0x310e3918a529883) (w 0x16fa622c6eb14a5 0x1b7437785c51812 0x311e24383f29813 0xb32612c0e71849)) (q (w 0x100c2ca4c498e1a 0x28be3868a2e8807 0x2b461b3836315a1 0x2882128c25103b9) (w 0x30f44214a218e0e 0x30f603883ea9087 0x134c26a83c71735 0x12542634b9b8e12))))) (q (q (q (q (w 0x113402583ce9897 0x178a626c3e907e6 0x1c245994c4f8e06 0x1e2e385878a9667) (w 0x233a628c03303b9 0x17ec5e64c538b5e 0x36406f831e979b 0x4400a880698ab)) (q (w 0x52242ac8550016 0x11f400842f785ee 0x18444a94c5788e6 0xcfc0ad4c598bfe) (w 0x256c00587f682b7 0x1c142538bae8fef 0x26d608489b492b7 0x1cda17bc2f702f9))) (q (q (w 0x316e38a8baf8616 0x168262ec3090e6d 0x1ada62fc469031a 0x2a0c3008953077a) (w 0x314a35bc5ef1546 0xc743a24c538c3e 0x1cea630c6db0dd2 0x11543504c638486)) (q (w 0x318c15a42818502 0x10c41d94c638612 0x319e32485b898cb 0x2e12634c11109ad) (w 0x26842624b8589e6 0x12842798c0a98d7 0x1a343818a1c98db 0x1e663cc8a9098df)))) (q (q (q (w 0xf6a595c5af1655 0x152c3ae4c718832 0x109c1cc4c738cee 0x1d8437584da884f) (w 0x31de2a58a4698eb 0x31e638a85550e91 0xf2263dc3d30b31 0x227263ec5e5089a)) (q (w 0x19dc357489d85aa 0x233e63e88ce98ff 0x2a6241cc89d1071 0xaa417e489d8d2a) (w 0x1c1c19a8bc698fb 0x30c60838c309903 0x1afc36384470d49 0x321601983989907))) (q (q (w 0x1672643c4fb133d 0xd9c3f34c8982a2 0x6ee1b381ba8fcf 0x16b23f2c3670fc9) (w 0x1ab458d436786ce 0x2c6e3b38c108b5b 0x3092608c76318dd 0x13ec6184c258a06)) (q (w 0x22de27e88b69863 0x2a3a450c5071141 0x1bdc5b94a8f8be6 0x30ce2798c3296e7) (w 0x2c4a569c5f115a5 0x184c35b4c6f8be6 0x2abe31c8aae8d6f 0x28f2578cb2115e1)))))) (q (q (q (q (q (w 0x1c145c94a3d8e06 0x277e11d89de9727 0x11025afc70516bd 0x1b8c2f544418aca) (w 0x101451e45e78bce 0x28f62708c4a8bd7 0x2512220c45b0881 0x293a625c6010c1a)) (q (w 0x72c2dd4a4f819a 0x5459b4c8b8b56 0x2f4653a8bd0966f 0x322a4e9c9d3108d) (w 0x19341da4c8d8be6 0x20e4402863b0f66 0x7460e882b8991f 0x27425e9c83917a5))) (q (q (w 0x10946424c918eca 0x2c0e3838b02990b 0x16ac649c3a70bb1 0x1f864a487e0992b) (w 0x1bd639187070de9 0x15ba4a4c60d1191 0xe9c26347ed8fda 0x1c1425384da992f)) (q (w 0x6140ca81489933 0x19e435841498306 0x32765e984ae9937 0x38264fca07095d) (w 0x38641c877b0f26 0x32862ae85571265 0x32844448555112d 0x252c305891e9943)))) (q (q (q (w 0x62c2ce490b9216 0x152c3ad8ca09947 0x217a652c6eb0dca 0x205a653c819031e) (w 0x329e653818b031a 0x4400580151021 0x15e426d482d905a 0x9ac3594ca98e0a)) (q (w 0x1b2c5f14cab84be 0x11c02584d297c7 0x106432689ae808f 0x32b641c85bb0b72) (w 0x293638483bd1499 0x1d2261ec38f1879 0xeca657c71b0abe 0x15944d74cb18fba))) (q (q (w 0x2a659c8390abe 0x2c0a65ac48508f6 0x20e409a4cb78eca 0x1f641c807c826b) (w 0x22aa50fc839143d 0x20e44eb48ab9072 0x1dee41c877a93af 0x1dfa001c8390005)) (q (w 0x20e44ea477f9072 0xc7e41c831e93ab 0x1e1a3c0c8390f01 0x20e43db47879072) (w 0x1ee641c87b88f6f 0x1e123d9c8390f65 0x20e43d747859072 0x8a641c82288f5f))))) (q (q (q (q (w 0x26ba484c8391211 0x20e457a49af9072 0x2bf641c8afc95eb 0x2f52591c8391645) (w 0x20e462a4bd59072 0x315628b85929073 0x32e642d82d911f5 0x2caa65dc5170b29)) (q (w 0x2540ba4b2b8c3a 0x7c430f85e4997b 0x106432d4cbf8b5e 0x72c2d58c8b0b72) (w 0x94c12486c09983 0x33163bd878c9987 0x7ae3d987a903d5 0x2032663c4670d65))) (q (q (w 0x24ec00a800b0022 0x24ee18f83fc901b 0x332629e852910a9 0x2152665c4e513c1) (w 0x2102666c51708a2 0x333452c4ccf8e0e 0x2bb42158767178e 0xd7a37dc3170df6)) (q (w 0x333c37d4ccd835a 0x334629d88348df7 0x1bec669c3351081 0x1c3408b84d48df7) (w 0x72c15c4cd58952 0x27264e4885899af 0x130a44ec89d178d 0x6fc0f74cd989ce)))) (q (q (q (w 0x28be0888a2e83df 0x1bc14a80850179 0x95c126835e99b7 0x1d2421986ae84af) (w 0xe8466c4cdd8cfe 0x20e43f24cdf8aca 0x1e52670c3a70752 0x15343f147958efe)) (q (w 0x3745124ce38aa6 0xcfe19f876099cb 0x299a673c3731275 0x7e42f64a6783c6) (w 0x33ae3858cbe99d3 0xeca676c61b0bc9 0x260a677c7e30fb6 0x63c2d149838e2a))) (q (q (w 0x33ce16a885499e3 0x1014207840b11ea 0x102e32889ae880b 0xf6a207c3030f6d) (w 0x1c0c3ac48f5874e 0x32c618f8cb099eb 0x286267bc7150e65 0x16fa50cc2cd073e)) (q (w 0x2f1a67cc5c118a2 0x3941b54bc78e06 0x3960d3813101da 0x69e12082450b71) (w 0x33ee15282a713ad 0x322a67ec31f0fb9 0x1da435e4cff86ee 0x296e1d38a5a9a03))))))) (q (q (q (q (q (q (w 0x134a662ccc500c9 0x2ef40984d03821a 0x8640fe4bbd89ae 0x1c5439a42198092) (w 0x1eae3c387aa9a0b 0x138c683c5550b31 0x192c4d74d0988ce 0x1441e5464b8c9a)) (q (w 0x16ac0e58c669a17 0x343615282b498cf 0x343e2ac86830e91 0x11c2688c7850ff9) (w 0x44c06944718fd2 0x2a3a069c4a50556 0x84a089c1e9075e 0xc0c39a47e984ce))) (q (q (w 0x1a043d94d138e32 0x345e11e89ae9a2b 0x1aba68cc715148d 0x2a4468dc6b3047e) (w 0x347e15282f29a3b 0x327a690c64f0e65 0x138464f4d23892a 0x78c2ef4d25892a)) (q (w 0x122e24586c29a4f 0x291c694c6c90bb5 0x9b42ed4d2b8cf2 0xa8c5a84d2d84ce) (w 0x16625a8c2b5041e 0xddc4ca4d2f88ce 0x34c6028817c932b 0x1e02699c3bf07d5)))) (q (q (q (w 0x10cc3594d3581be 0x160465b4d37887a 0x34e61be84ae996f 0xd1454784390769) (w 0x202c57d8c6f040a 0x2e72547cb111002 0x15942618afb8872 0x1a3438189d09a77)) (q (w 0x2c163858b049a7b 0x23f269fcc650985 0x97c0dc4d41859e 0x8426a1c211042a) (w 0x1eb46a14d458086 0x741ea8bd28f5b 0x35265238cb09a8f 0x1f0618782290f81))) (q (q (w 0x2d5e5ab8319153d 0x159438a8d2307f9 0xc3a691c4e10abe 0x121c1f44d4b8442) (w 0xb3c4204d4d8c42 0xb543fc4d4f907e 0x354e2ba88549aa3 0x8442ea87ad0fc9)) (q (w 0xde41d0893a8f5b 0x355e16a88ca9aab 0x356e6a78d5985ba 0x20fc42d86fb10b9) (w 0x17a26afc2dd1abb 0x18f436a4d6183ee 0xb74420463f8c7e 0xa1c3d94d63859e))))) (q (q (q (q (w 0x18e467b895c9acb 0x2b5e38e8ad69acf 0x1d3421c871b07f9 0x8fc10a4d698e9e) (w 0x338438d86d49ad7 0x12541bb83731aaa 0x16b410a4d6d81b2 0x35be6ab883e8b5b)) (q (w 0x141c243862707d1 0x125427084b09ae3 0x35d629a88349ae7 0x23ca6bbcd7301ba) (w 0xb544774d7985aa 0x35f616a88f69af7 0x4c416a85071409 0x32bc1fe4d7f8366))) (q (q (w 0x350c10883ad0bae 0x16c41be8d7f00b6 0x138424a81cb095e 0x21ac6b888768baf) (w 0x2b646c0cd7b0a6a 0xfd420a84191962 0xe7c1b88d6d0706 0x1f5c06c80df01ba)) (q (w 0xb544334ad99072 0xac456c84ae9adb 0x1dfc3d38d790bae 0x35441c80d901be) (w 0x125427084c30082 0x350a6c1c97b01fa 0x35226c2c3d5074e 0x36141c18d8107ea)))) (q (q (q (w 0xe7c1b88ad90d9a 0x35e42eb87d701ba 0x36406f877f0f4e 0x130c02080d51072) (w 0x25ec07e849509c2 0x12542708d83095e 0x33122ebc8431ae6 0xa841af4ad98172)) (q (w 0x356c2eb8d769a93 0x35de16a88ec8baf 0x175e2eb8d81909a 0x216c6c1c2d511f5) (w 0x18ec5ce895c9b0f 0x10e428a87e29b13 0x25e45ce8c9f02e2 0x1e043ca8d870e2a))) (q (q (w 0x210c6b980df01b2 0x125427084c30082 0x1620b8cd8912f6 0x5c46ad4d89812e) (w 0xb9c3a641718bae 0x125425845d78e3a 0x5a420a8d689b17 0x1e54257859d0b32)) (q (w 0x35cc06f80d91072 0x130c0208b251086 0x356c4bd849509c2 0x16bc627417182e2) (w 0x22326b4c61b0d1a 0x23bc49a894f196e 0x35e66bc8852996f 0x1f9a6c6c2d510b5)))))) (q (q (q (q (q (w 0xb5447e4d8f8fbe 0xb326c9c85d1b23 0xc744334d958e0e 0xa3414487b29b2f) (w 0x366e19a8d949b33 0x23bc6cec2d5109d 0x2d4619a8b509b3f 0x21c2145c28b1ac9)) (q (w 0x21ca6b2c9350a6a 0x171c0e185af062a 0x101437b865f14ee 0x246429a886a862b) (w 0x197c31385c29b43 0x369616a88e69b47 0x35f442b4da7908e 0x36ae16a884c9b53))) (q (q (w 0x23b26d6c1931979 0x2d426bfc8411afe 0x2d46383897b01fa 0xa2c12f8cc50421) (w 0x36be42187810f66 0x6e2686c3031a19 0x2ce611282eb1672 0x36c616782d5107d)) (q (w 0x36ce133826902e9 0x83c131826102e9 0xca465e4db59b66 0x64c0ba4cbd9b6a) (w 0x986145826304c2 0x24c13781690171 0x9844218213198a 0x1ecc09c86d50ba2)))) (q (q (q (w 0x1e843cd872113ae 0x24e42180410f02 0x5bc0b08ad90425 0x210c36a82f30baa) (w 0x59c05b42638082 0x2ec04a40b78326 0x176c10380b702ea 0x1e4413186c905e2)) (q (w 0x10465887810f42 0x84a04ac2251086 0x2e436a8cc50baa 0x2540b4817305de) (w 0x10465886b5076a 0x36b204ac2251086 0xbc417783b5051e 0x2ee11286d50bb6))) (q (q (w 0x59e0b4816105e5 0x2d40b9816f05e5 0x1744357829102ce 0x81410580bb0d92) (w 0x24e0498225012a 0x210c4eb8daf041d 0xa2c0c98cbc812b 0xabc09c8095048e)) (q (w 0x1e6c3c887c5054a 0x35e442187810f42 0x1b542ea820e816b 0x2ee1878721047a) (w 0x2ae05780ab02e9 0x1eb42ea8cc5041e 0xbac17382e90daa 0x84c05b8db2815f))))) (q (q (q (q (w 0x144c38f87b304c2 0x71c15880810daa 0x33841b98d851aaa 0x37424a83d507a6) (w 0x1e043d0878f0f2a 0x10406f877f0f4e 0x24a040c843018e 0x71c15882b30e76)) (q (w 0x1ef43d087911016 0x210c0208cb10f02 0xc2405d4093818e 0x210c3c087bf012a) (w 0x2d415a80af016f 0x106420d8cb10126 0x2f4c1fa83f7082a 0x1e5441c84af0102))) (q (q (w 0x210c063804101be 0x125427084c31af2 0x27fa040c0dd12f6 0x352c0dc4093892a) (w 0x35fc145820f16a2 0x1efc6a1805b198a 0x3f46c981cb0b62 0x35e404984af01aa)) (q (w 0x37c3c0877f0f4e 0x1040b8808101ba 0x35cc4bd80c70986 0x2be27084951086) (w 0x8545a8805b1afd 0x31bc04a8245047e 0x3f46c981cb0b62 0x35e404984af01aa)))) (q (q (q (w 0x1040b8808101be 0x35cc4bd80c70986 0x1b5205ac4e1092a 0x2d4415780bb8e62) (w 0x28ec6bf828b0b66 0x350c057805b198a 0x364c0e585b1016a 0x24c25780d501fa)) (q (w 0x1e043bf87a71af2 0x1040b8808101be 0x35cc4bd80c70986 0x2be27084951086) (w 0x27a410880ab1989 0xad459c82e705d2 0x72c04980af054a 0x1e543bf87a70102))) (q (q (w 0x31c0b8884301be 0x138426180411ae6 0x2066ad897b092a 0x24e37b87430b8d) (w 0x12bc055c4190e75 0x31ec25740af993a 0x2d624a84e10986 0x37c5e984150b31)) (q (w 0x210c25884af018e 0x125427084c30082 0x356c04080b512f6 0x4e66a088e0816b) (w 0x59e10a8a8f1a85 0x2c19786930eb1 0x1d1404786d70012 0x365c0d4815d0a7a))))))))) (q (q (q (q (q (q (q (q (w 0x366c420886711ee 0x366c47d84050e46 0x5d415181331b26 0x9140f18329056a) (w 0x191c11c82230442 0x31bc66089e90a1e 0x319405980ad07fa 0x2a40c6859b0862)) (q (w 0x3f43ca8167198a 0x20043ee81cb160e 0x1dfc3d387810f8a 0x5c459388430082) (w 0x210c41c80d513d6 0x10425880df01b2 0xdf44ff84c312f6 0x138424a8081095e))) (q (q (w 0x16b4637408f816a 0x16642368c65198a 0x37c0e589ff011e 0x20e440087dd01b2) (w 0x210c04080b50962 0x125427084c30082 0xc0c5b0408f92f6 0x10c4632809507fa)) (q (w 0x28ec4ff85990cae 0x3643ee808f174e 0x10425880df1072 0x72c4bd8b070986) (w 0x20442184e1092a 0x24f2040cd5b016a 0x2c0a047c7650ec6 0x23bc4a5888d0ec6)))) (q (q (q (w 0x365402781fc815b 0x1d7437686950d1a 0x21d2059c7070eb6 0x355205ac9390a6a) (w 0x26c20b3c3730752 0x1b8c54f89d105ea 0x368c2df81bd049e 0x29dc32f86f70c4e)) (q (w 0xc520b7c4050e46 0x16a433b86950bb2 0x71422b85c70d86 0x84c10883df050a) (w 0x13043ca803f0072 0x197c37b87231086 0x221c58188e682e3 0x59c6b4895082e7))) (q (q (w 0x5c42638c97073e 0x12543b1816f02e6 0x5c61b8854b1086 0xff426381011071) (w 0x36424a837302ce 0x64e2838bee82eb 0x5d62b3856102e9 0x42c1a380b30305)) (q (w 0x22540ba84ae8167 0x6ac0c989230166 0x25742a584950ed2 0x222a102c0dd10f6) (w 0x217a103c8ed1606 0x64c29a819f833e 0x35120b9c173040e 0x4042638207807a))))) (q (q (q (q (w 0x159c2b083fd1072 0x2c0c41b4225892a 0xdf411281731082 0x72c2a5884306ee) (w 0x2c0c448417381ba 0x5cc112824791ee 0x125404784af06fa 0x72c583854b1086)) (q (w 0x2214582888e811f 0x34f447841738ec6 0x1e0408981731606 0x1d8c257837d19c6) (w 0x2c1c2a584e1092a 0x1fda0b9c5570396 0x1d8409f84550a7a 0xd1c0ca817f0306))) (q (q (w 0x21dc44887070216 0x155c0b9885711ee 0x210c2708723011e 0x36406f80dd0a96) (w 0xfc01c8210811f 0x3682085c207098e 0x67a0b9c76f0326 0xfa20b9c1730356)) (q (w 0x203423a83ed025e 0x1e54263839f0a52 0x189c6d181c50216 0x5cc49a886f1232) (w 0x35d442641739086 0x104c1b98173033f 0xff20b9c371092a 0x1c1c6cb41ab9a72)))) (q (q (q (w 0x1bdc32f8a59134a 0x81e65b8ab91b26 0x35946d0816f1b25 0x152c421820702ea) (w 0x81e1b880dd1af2 0x216c47d82051281 0x2c9c421820712da 0x81e24a8da9095e)) (q (w 0x2b42578171048d 0x2ca056c54b092a 0x259443d88950352 0x1534056885b11f6) (w 0x3646c982070aae 0x2c9c6c580dd01be 0x2c3c43940ad8a96 0x171c2d485af18c2))) (q (q (w 0x20e4263810b038a 0x197c1fe8aa102ce 0x12546b280b50dee 0x36406f80dd1086) (w 0x1dc4257817306e2 0x36406f80dd092a 0x24f429a8876816b 0x12c46c380dd016a)) (q (w 0x15542b4855f0aca 0x2b62a58495015a 0x250405985571129 0x259443d82050352) (w 0x364c047885b11f6 0x12c406e854b164e 0x13844218081015a 0x15940d5408f892a)))))) (q (q (q (q (q (w 0x12c441c808f0abe 0x2b40e58b070216 0x20442184e1092a 0xb60168250811f) (w 0x2b638383351595 0x1dcc4a140b391de 0xcd452c40b58ece 0x14d447641718e0e)) (q (w 0x364c0b8817390ce 0x362c06e8d87016a 0x191c5ef40b58a96 0x365c0ce8aed06be) (w 0x1c1c33b8841110a 0x1d9c55c8acb0eba 0x84a0b8c0b30dee 0x5c46c941ab80b6))) (q (q (w 0x155c4f58d870a96 0x2042708495016a 0xc1c15d40b5811e 0xb540b94171838e) (w 0x3740cf80dd0aaa 0x2d404085551ae6 0xa9c18f40b59b0e 0x67e152809482e7)) (q (w 0x31bc28886d50c9a 0x10dc65883fd0b56 0xdf41128795098e 0x36406f8b0706ee) (w 0x42c4218d8b1072 0x12bc24a84e10396 0x138424a808f016a 0x1a3467a408f8102)))) (q (q (q (w 0x1e546c284c6816b 0x18e420c822517a6 0x1e9c15786cd0e72 0x1254158810b0efe) (w 0x12bc42180d901be 0x8166b9849509c2 0x59c67085110da9 0x210c0ba8795098e)) (q (w 0x125431f80d901be 0x16bc3468cec82cf 0xb5447842078e06 0xcd43ad424790a2) (w 0xacc39d42518e0e 0x9a40b580b884c3 0xecc1078065098e 0x1edc04a8daf1a86))) (q (q (w 0x98415a83030612 0x1dec3c687870ade 0x196421877f0f4e 0xacc18180b71961) (w 0x155c3ca80af098e 0x105420c841b00ca 0x59c1c183f507ee 0x1f5c3ee87f11a46)) (q (w 0x13844f588431072 0x81431f80d901be 0x1fb2032cd73092a 0x37c55087b502ea) (w 0x366432c873a815f 0xd9c3ff86d50e32 0xe0c3e787d50fa6 0xfc1ef82130bbe))))) (q (q (q (q (w 0x10cc21e84c70072 0x37c42180af086e 0x42c15981c70c7e 0x29ac5b080ab092a) (w 0x194270810b0566 0x23c6b98495040a 0x282432c40af8102 0x1f7c1d4805f0ffe)) (q (w 0x153439d84191542 0x71c15980af0aa6 0x210c27080650216 0x81431f8d7301be) (w 0x19624a8081011e 0x10dc2b38103098d 0x20e400183fd0f2e 0x36406f8843092a))) (q (q (w 0xea402f83dc8007 0x138403284ae815f 0x195c0cf4065892a 0x32c42d58c6f0daa) (w 0x27fc1fc8511098e 0x36411280030f2a 0x2c1c0858d8b01be 0x125403281cb161a)) (q (w 0x23c040884309c2 0x23b416788d48007 0xe0018d5a80cb 0x772040c61b0b7d) (w 0x16bc040408f8cda 0x2de202832e8103 0x270205cc405046d 0x10141964167880a)))) (q (q (q (w 0x67e20289da82eb 0x2762102c4050ce9 0x101452a4225880a 0x98620289f8846f) (w 0x2a131c4051531 0x101414a400b880a 0x46202801084d3 0x239200ac4050029)) (q (w 0x101454a426f880a 0xa562028b768517 0x2dfa158c40516d9 0x101412542e9880a) (w 0xbae2028b528497 0x315a0adc40502b5 0x101465a42f1880a 0xbd62028b3685e7))) (q (q (w 0x336a187c405067d 0x10140f74315880a 0xca6202889c83df 0x2572001c2030005) (w 0x31c3ca432d95c6 0x81c454432f9086 0x6fc45388b1115a 0x19cc14486b4867f)) (q (w 0x69441b43678d5e 0x203a1bec8d3109a 0x543fc43b38016 0x4440143b58016) (w 0x266a1e9c00b002a 0x66440b40038006 0x18bc62343d58342 0x441d943f980f2))))))) (q (q (q (q (q (q (w 0x198c2e143b3802a 0x3542202c62903a6 0x106e0098009001e 0x13063838335153d) (w 0x144600580150f99 0x60a289c34917e9 0x28608480a105ee 0xad217bc0830069)) (q (w 0x187c613456f8d9a 0x15be2b787368b5b 0x16ce28380791209 0x16ea1fcc50707f1) (w 0x1d8c0b745d18b56 0x20d406e883e82df 0x1bfc0ea85ac8c3f 0xa4c14c80b88b5b))) (q (q (w 0x19d616988408ce7 0x2e238fc0ad10b5 0x232a19ec343067a 0x37c197472185a6) (w 0x112c22687568e73 0x11442c94765879e 0x5a3b7ca59143a 0x5e00580150022)) (q (w 0x1b123c6c7170a29 0x14423c7c4870c5e 0x441da45118022 0x1e4619580b8876b) (w 0x16e23cbc67d0d65 0x31343c7479b8c8e 0x1e42317c29f0c5e 0xde4673478f8662)))) (q (q (q (w 0x1e86340874a8f23 0xea4263803907b9 0x314c3218cbe8073 0x90c15a43a98e16) (w 0xcf450080b88c87 0x1ef61338ace8f5b 0xfaa3dfc2e906bd 0x4923e2c47d0716)) (q (w 0x42445741258a96 0x1a5c36147cd820a 0x1fc633c8a5c8fdb 0x200e32f86290b81) (w 0x1702407ca0f1459 0x193c2054427884e 0x148c29980148817 0x222e3648cac90eb))) (q (q (w 0x34c2432c31d10c9 0xa4c540488f80aa 0xe242e142938d2a 0x145c2a0489d8cc2) (w 0x234e1dd8010915f 0x1d82472c6770bcd 0x295a482c1830502 0x1b8c2e249518042)) (q (w 0x113c1f5495d8dae 0x270654885989363 0x1eda4eccd110cb1 0xfe24edc1910f46) (w 0x59e24385b302ce 0x16621a0c3411401 0xd0c16643f99a7e 0x1b1a1a1c1f10752))))) (q (q (q (q (w 0xc4417e43a988fe 0xc460e789ae85fb 0xebe1d783ad1275 0x1aca2d9c39f11c9) (w 0x1c2c1a148e588da 0x90612087c08687 0x163c1da49f985ce 0x37443e4a018b0e)) (q (w 0x295658d80b6941f 0x18c5044a578eb6 0x1d642288a589503 0x1c9c55d4a8f8e46) (w 0x2a561af82690536 0x22aa3c8c3610f21 0x199c05b4a9982e2 0x2b2e60889a51577))) (q (q (w 0x1af2567c68f0d89 0xb5447c4ad98d1e 0x2c362128398960b 0x186c2df8c850b81) (w 0x2c3e2d786f70cbe 0xc58dcb0510b1 0x19fc4454b379396 0x2b5c3a7874d0d02)) (q (w 0x16fc04785c49117 0x2c6e4e58b1a811f 0x2b2a047c6f7011d 0x1afa565cc110696) (w 0x92c3468c111576 0xe440ed85c49577 0x2d460ed8b0c9673 0x1afc392868f05e9)))) (q (q (q (w 0x314418d829d14ee 0x197c2e085bf0712 0x213c42b86f70b5e 0x17bc41e860d0c26) (w 0x2db6101899a96a7 0x214442382ad16a6 0x1f725bbcb371636 0x125425883f91072)) (q (w 0x15544f0897b0082 0x11d436343f9892a 0x1c94174838905ea 0x2b6217ac5c10b7e) (w 0x148447783b50cbe 0x23b430684870a62 0x1f7616a85ef1336 0x2b6645c8b0f1149))) (q (q (w 0x2ddc42183f90fb9 0x12ac59b8b1b15b2 0x229c37b8c1e87f3 0x6f40e188990c1a) (w 0x2a0c5e147dd8bde 0x2dfe30989989507 0x2a8c45c4ba791ee 0x2e9e16a8ba69787)) (q (w 0x2cdc58d83f916ee 0xbd21fccb7705be 0x1bdc53b8b730dd2 0x27ac43942f58cbe) (w 0x184c4a982f5063a 0x22a42f788c11896 0x12541fc891d05be 0xfe65bb8b1b166e)))))) (q (q (q (q (q (w 0x2aec4a4c949129d 0x17bc56c87dd05ea 0x2324309896695b3 0x2264309833e97bf) (w 0x2c1b4808e867f 0x2a3c28b8011002a 0x10ac19f8a5514b2 0x16bc5ef8703134a)) (q (w 0x2b6454185b10dee 0x197c4a74a598bde 0x2324348860d0d7e 0x1f741748abb04c6) (w 0x2f1a55dc3130bde 0x29541318ad98d36 0x2a0c5ef85b1067e 0x179219fca591576))) (q (q (w 0xb7c19f4a598d36 0x268a19fc2ad0956 0x29dc189826305d2 0x312c30989530cbe) (w 0x268e39188a90bde 0x25644d182df1181 0x2cdc5bb83f9067e 0x1834427433f9636)) (q (w 0x211c41e82f507f3 0x235a4d1c7dd0bde 0x26b616e89ad0c1a 0x235e46b860d1165) (w 0x17042df8b5111a1 0x1bdc2d7865f05ea 0x12ac3ee89a3135a 0xcfc58d8b370bde)))) (q (q (q (w 0x20f430988569347 0x237430988b2935b 0x268c4d682dd1577 0x268e19f8b1b166e) (w 0x197c17486910d7d 0x226c46b8abb04c6 0x17bc4d18313062e 0x235e19f8b1b166e)) (q (w 0x80c19f82db0e41 0xb7c41d42db91ae 0x214416e88d88e43 0x22fa16dc33f05b6) (w 0xcfe5e888c3161e 0x197c0eb8b0d0b7d 0x75e37b85af1006 0x12ac0eb82df109d))) (q (q (w 0xb7c42b41d78bde 0xb7c42841d783ae 0x1844305833f03ae 0xb6c25583d10c2e) (w 0x2c7a0ebcb1b166e 0x254a16dc2d516fe 0x26b219fc8c10c26 0x1dc458d8b3705b6)) (q (w 0x266a0ebcb6d03ae 0x2c6c16dc0030c02 0x1fc03e41d783ae 0x1c9c50d407d82aa) (w 0x2dc56c407f827a 0xbd20aac2630636 0x16c1f542f58c4e 0x80c3ee88ac9007))))) (q (q (q (q (w 0x443f747dd8c26 0x22d23f7c0150016 0x1a4413148ad859e 0x2dcc17448d78d7e) (w 0x2e40f78a5891b3 0xe244f141ef8e06 0x268e23a8ace92a7 0x1afa4f1c68f17ed)) (q (w 0x17dc5894a5984e2 0x296613d8a589577 0x1ba43938b630171 0x2b6630d8bd8959f) (w 0x1fda50ec6a11439 0x2c0e58185870b1e 0x2c362c3858f0fdd 0x6e2589c041065d))) (q (q (w 0x2a3c50e47ab8f56 0xbce1798baa943b 0xad258fc05f1411 0xc42e24b37838e) (w 0x2d4603983910262 0x8625b9c05f0425 0x13dc526421984e2 0x2dde2c18c98949b)) (q (w 0x28ba595c7091655 0x189c44e4a2f89ea 0x17de2fb8c8a913b 0x2d8a59cc6ff1671) (w 0x18844f14b638e16 0x27561b289d493c7 0x382591c23f1645 0x17e464d40e19086)))) (q (q (q (w 0x2f1e1b08bd296ff 0x33fa187c707061d 0x210c6624bd38c1e 0x1e56421879497b3) (w 0x351a5efc3631961 0x17c46334bef86c6 0xa4e3b4829297ef 0x27f20b3c50702cd)) (q (w 0x2418a4c118aba 0xd861b08aa0862b 0x282550c36319dd 0x18e420540a1801a) (w 0x192e31c864a8817 0x2d5a1d7c363075d 0x2c1c6564b578676 0x17d62fa8c94983f))) (q (q (w 0xc525f7c03d17dd 0xc2c67243158362 0x28620480a0984f 0x24ea5abc76b16ad) (w 0x1b12626c46300c2 0xb32628c4750d2e 0x2f7a62bc6e10dda 0x1ac25efc67f0cf2)) (q (w 0x2a1c3d64c61848a 0x11cc005433d867a 0x31341ee47ad88fa 0x2692543c61507b6) (w 0xd240a44c4d8856 0x4fe09f817e8293 0x81a1a4c46710ed 0x3744334c6584ee)))))))) (q (q (q (q (q (q (q (w 0x21ac06e88d098cf 0x283e50788e098f7 0x22e2401c39f1005 0x17cc4604c85914a) (w 0x20f2645cc4b117e 0x180446143f987f2 0x182c45f4c958bf2 0x2f0a452c8a5190a)) (q (w 0x226245fcaa317ae 0x10741cc47dd8fba 0x13840eb43e387c6 0x93c67c41d79636) (w 0x7ba127c5af15b2 0x1d3a0f7c6730462 0x1bc433b82cd0642 0xe7c07e85e90bce))) (q (q (w 0x155438589e1098a 0x19ce2e684c2883b 0x2f0e42785f310a1 0x17ce30585f31239) (w 0x17cc48d85ff1289 0x22c434681528be7 0xdba0a9c1bf0386 0x251600880150016)) (q (w 0x2f5e48f85f91239 0x14420dcc03b0371 0x3622642c5250a6e 0xcd45474c9780d2) (w 0x1554056885c9933 0x12dc1f44c9b8a96 0xe3430e87270f16 0xd7c54a82690b5e)))) (q (q (q (w 0xf0464b44b78df2 0xa8c1664c9783ee 0x270c5ef8c6a993b 0x213a5efc4e50aaa) (w 0x7d464e4cad8396 0xc6c13182b70f1e 0x1672658c70b05fe 0x352265ac4e51936)) (q (w 0x63c41b88150666 0x61c29d88350316 0x20dc19984b6996f 0x11b40c583b9102a) (w 0x20d442a884708ae 0x149429b8d090b32 0x61c64d84e50a76 0x20ec6588cb710ae))) (q (q (w 0x215225bc1d71092 0x3264658c5250a6e 0x1c2c25b885d197b 0x32b225bc1d71092) (w 0x16c51482110b5e 0xd6c5d580c3100e 0x5ec4c882cd03c6 0x20dc04e8333192e)) (q (w 0x115c236818b102a 0x166441a8855108e 0x14ec29285371a12 0x212437c870b0e7a) (w 0x215c0c38c9b03ae 0x1cf63b3885d0ee2 0x1cf24c8c10b0f29 0x32d425b8771135a))))) (q (q (q (q (w 0x139441e883f01fa 0x211a39ec8411392 0x187433b8285198e 0x215c2f485ed06be) (w 0x12dc16382c3135a 0x1c2c0eb8849196e 0x211a25bc1870b5e 0x178c3d9861d1212)) (q (w 0x25fc2eb867704da 0x12dc3b3885d18d6 0xbfc42785af0b3a 0xadc0e381c90396) (w 0x270c4c3839f0572 0x1c2c64d873d098a 0x20fc41e884110a6 0x12de4e484e51086))) (q (q (w 0x350a39ec60d1025 0x2740c14a298392 0x1a2a64dc57f192f 0x2132656c5af0c3a) (w 0x75c4248cb58a5a 0xed225bc4b7196f 0x233a65fc5250a6e 0x5a467c1f10e16)) (q (w 0x286200bc5250a6e 0xc8433b85e70dce 0x1074365897f0e92 0x145220ec70b0aaa) (w 0x28662af849b0e36 0x330618083070f6d 0xada662c2a90599 0x19d425b4cdb854a)))) (q (q (q (w 0x14842988854896f 0x165c41b837d1776 0x1844357437d8ee6 0x4400a83688ceb) (w 0xe4e1cb83930822 0x188c670c1f10839 0x242421c8b4299cb 0x7b221cc4c918d6)) (q (w 0x9b44bf47cf8f9e 0x10e621c8c6b098a 0x27861b1836513c1 0x130a5a1c49b0989) (w 0x157c24d84391626 0x1e4c0714b139086 0x3452071c8430ef6 0x118c35a86b30ca6))) (q (q (w 0x2422329c7e31b32 0x2122080c7810202 0x33823c9c1d70a76 0xcbc5ef4ce18c4a) (w 0x72c656884e865f 0x322415a4bdf838a 0xcbc5ef810b0da6 0x1554670883d135a)) (q (w 0x35c06d884710ae 0x342442c8793106a 0x212442e8cb710ae 0x57c0eb84b7107e) (w 0x328c41a432f9082 0x1554670c7931913 0xcbc41b885d196e 0x2bc47f8cca865f)))))) (q (q (q (q (q (w 0x35c21c87950082 0x57c3c9883501b6 0x1be442180d50b96 0x185c2aa81d71092) (w 0x10e467088368873 0x165c25f83d10a16 0x215221cc8590aaa 0xa1429285371346)) (q (w 0x18843b88b53041e 0x78c41f883d17be 0x10e44238621083a 0x212425b8ce5107a) (w 0x1a9c41f885903ae 0x32dc1978841083b 0x139465a432f90ba 0x75c4248859065e))) (q (q (w 0x32f2197c84105ae 0x75c42487030ece 0xb5421cc841065e 0x12dc29688ec896f) (w 0x72c51c89b2896f 0x337c085893a8a17 0xa9c00f83751626 0x26cc43482bb0da6)) (q (w 0x1e4e30b88430396 0x2d7247fc1cb0b71 0x36c3c3493b8f72 0x23a251cccc101ae) (w 0x12dc0eb843905aa 0x1bd625186f4896f 0x302a589c7071931 0x197c1c686271882)))) (q (q (q (w 0x14943b74b538df2 0x2bf25aec707066a 0x3212620c2bb054e 0x1f8264cc33b181e) (w 0x14dc3918a770a4a 0x2dc6678328996b 0x29046cd4cb78636 0x29060e081bf113e)) (q (w 0x199c05b8ccf0edd 0x12fc65b8aed0a4a 0x12fc52085970df2 0x1d0c5ee859a9483) (w 0x1d0c614859297bb 0x2f722c9c75d0a4a 0xc4c13182e90d2a 0x30a60e58c6e97bb))) (q (q (w 0x29dc57688ef0c8e 0x62c16f88b517ba 0xb5444288670aae 0x1c8c37c8a410836) (w 0x2d744784bdd8a76 0x2d762cb84bf17ba 0xca428987071401 0x2d32289c33b04c6)) (q (w 0x5416a836d01f6 0x14941da80110016 0x303c29d85370df2 0x1bd42084a018676) (w 0x28040e081c3113e 0x1be45ae833b181e 0xf220e0c537055a 0x17b431086f58896))))) (q (q (q (q (w 0x3c0df81c302a6 0x54e3468bfd1596 0x5fc0bd84530b21 0x197c30d824e82f7) (w 0x110c0508ce8849f 0x1b0c37086e9088a 0x5d419b86670e8a 0x1a3c16a819d06be)) (q (w 0x280616f885c8b23 0x215a565c2d510b9 0x1a542c94a419482 0xc4c13180b705d2) (w 0x164e2cb84bf0636 0x199c05b812d06bd 0x11a44d4412d95da 0x1d742a5859b1042))) (q (q (w 0x4b415086b9194e 0x164c5768667016e 0x14ec37c81d705aa 0x4b65208d7d0836) (w 0x1c0c391874702a5 0x72c55d83d282a7 0x2bb465a85250c8e 0x303c29b86f90a26)) (q (w 0x104220dcc990676 0x303c29b841b0a4a 0x14941da45138676 0xcec607853705a6) (w 0x56c46545138a26 0xc4c44d80b90d2a 0x232a0adc3170636 0x166e38385939ac6)))) (q (q (q (w 0x1a5619a889f016d 0x1494333859b0ede 0x1be425f815b15da 0xb3c3fc415b8b2e) (w 0x441d980150016 0xcec29b8c0f0a4a 0x14dc58188f68b37 0x2dc194459b8b36)) (q (w 0x11b441443298636 0x20a612f8af48edf 0x24da520c2ff0e89 0x24fc45e89351852) (w 0xdc442248d591aa 0x2d3627389189607 0x1fb25aec4510d85 0x1fb6189826305d2))) (q (q (w 0x16ea5eec57517f9 0x73630781cd06f6 0x20322ddc33b181d 0x211a607c5250a6e) (w 0x1b3c6494cb589ce 0x152c33b8cb7953a 0x333e6398a44997b 0x3ea5ebcc5917ad)) (q (w 0xa140d540cd819a 0x316635286c28357 0x2bca670c41106d9 0x26cc6378375034e) (w 0x16ac30581cb0bee 0x339e16a884899cb 0x7020b3c1b302cd 0x22e464c84e3025a))))))) (q (q (q (q (q (q (w 0x1be40a986a7117a 0x106c0964c99897e 0x22a420dc4e30382 0x54c3538937123a) (w 0x323a674c4bf0df2 0x28ac54e826b162a 0x2bf43c084e70bea 0x1b4c06482a5003e)) (q (w 0x2bb417f89b30576 0x17dc2dc84190c8e 0x2fec2d581cb0226 0x246a064c74703ae) (w 0x32449a88a70836 0x2f443538c9919d2 0x106e25f86f902a6 0x1940adc59b02b5))) (q (q (w 0x2d32032c6a70836 0xb5441e441b89ca 0x1a0c672459b916a 0x2a742fa86d30936) (w 0x28ae16a88468beb 0x364c2aa85f51b4d 0x166c5fd86a70e5e 0x107616a841c95db)) (q (w 0x23f457ec2d5065d 0xb544284b1592b2 0x2fee29d8866969b 0x32666518c8f85aa) (w 0xcbc64c82d51109 0xab425f8ca1048e 0x247457e88e69933 0x32665768c9899d3)))) (q (q (q (w 0x23064608afd1169 0xed42348b410b21 0xbfc29285370b32 0x91c19782d50f26) (w 0x57c35386f90a76 0x230430681cb160e 0x33a41568b150aaa 0x164664c8aed055a)) (q (w 0x22c444f841d1151 0xab43878aed0b22 0xff40b98ce4883b 0x17d420c837b0abe) (w 0x24dc46a8c8d0226 0x303c4a184b7085e 0x240c49c88bd1232 0x1a9c387872f083a))) (q (q (w 0x367c20d82ad00ca 0x44e45688b280cb 0x5ce47382cf11a1 0x168a032c0651ab5) (w 0x144c096441b88c2 0x12fc0a981c1025b 0x54e6c986a70df2 0x1a9c0a9815b0271)) (q (w 0x56e353815a82a7 0x20ea09cc2ad0272 0x12de44f841d85aa 0xb545fd818b1109) (w 0x164664488368a27 0x15542ce853b0a26 0x30c04e8cbe8a27 0x2d04410848900ee))))) (q (q (q (q (w 0x1a9c16a8867031e 0x32ba2fac53b030e 0x205457b82a115de 0x20d422b86a7031e) (w 0x191c20c85991752 0x21442d58c8d1576 0x1d1c29d85f5065e 0xab43068b2513c2)) (q (w 0xf442aa859d0396 0xa8404e80228beb 0x356c2fa85128f27 0x367c03281530b36) (w 0x18844d140659b02 0x1942728d8082a7 0x1394353812c80cb 0x1be44d2824f0382))) (q (q (w 0x4b66c984e50cbe 0x4e4096815b11c1 0x4e616a8806825b 0xed20adc00b002a) (w 0x14943f681c199e6 0x1e4c43f424f8a6e 0x10440c7818b1022 0x4c004800f10c2)) (q (w 0x149429d831b049e 0x2042127c1870a6e 0x240078861031e 0x1b0c15088d90026) (w 0x29dc38987490cee 0x14ec2aa865f049e 0x30412a8022849f 0x166422b824e84ab)))) (q (q (q (w 0x4b42aa84e50b3a 0x83a032cd8100ca 0x2202096c2150372 0x152c2c7859d0316) (w 0x93e19c869d0eba 0x144e134809f0045 0x61c0c78457103a 0x93c513859d0b32)) (q (w 0x218c189831b04c6 0x14ec25f8899190a 0x5541e9424f8a6e 0x10441d989610192) (w 0x1a743ae40c98fc2 0x17d618d8263016e 0x307a34ecb13113e 0x98c36882a504ba))) (q (q (w 0x23844b381cb1366 0x1a744a788b11226 0x154c2a682ff0192 0x8a3c9c54b0aaa) (w 0x163c2298ca71552 0xc4c0c38b130d3a 0x36c4c840238636 0xaec36982a7130e)) (q (w 0x21f40e589b30316 0x324011894f11c2 0x2792011c4e505fe 0xecc4d9850b0d9a) (w 0x1e52064c7e10fee 0x261c00f810b02d2 0xaec3698a17054e 0x1a7643481cb1366)))))) (q (q (q (q (q (w 0xc6c189851304c5 0x11b440f889b0a27 0x1dba3cac45711ba 0x1a74453894b0a26) (w 0x115c01180c90f2a 0x1e4c2ce8599030e 0x93c18b84e505fe 0x1be429d85250a6e)) (q (w 0x8e0328a8309ca 0x62c1af833b1101 0x68455e40c9830e 0x115c2368881103a) (w 0x3242ce85a30aae 0x3214338824d04b2 0x14ec4d288630856 0x32627288c30df2))) (q (q (w 0x1dc127c34d0185 0x20f43c9ca95013a 0x62c22b881d1102 0x218c45c8187031e) (w 0x3214684859d0b32 0x3244648a270a76 0x1be425f88991186 0x129420340c989ca)) (q (w 0x4ac1cd80a7097a 0x1bc03b8067025e 0xb8c65380c50182 0x96412b83350676) (w 0x19c4115822d049a 0x4ae0c386f9134a 0x249444b879310b9 0x11b4233818b1066)))) (q (q (q (w 0x22c44b3887d12c2 0x16640c384570256 0xd22095c6f90b3a 0x1f4c18f8b1901ae) (w 0x1b3c67183fd0216 0x2c1c2dc85bd082a 0x13940e5873d108a 0xd7a097c54d0aa6)) (q (w 0x220a1a4c33b033a 0xe6e2ab888d025e 0xe6c1a4c34905c5 0x2b43238671049a) (w 0x2a0c38781d7134a 0x16c127424d8a96 0x2740d08215152a 0x11b409788330d5a))) (q (q (w 0x25844708ca10396 0x9344a788b112ce 0x241c0eb84bf08ae 0x2ae412b424d9506) (w 0x93e0c389a50ce2 0x63c4198ab91529 0x61c12788b110fa 0x155c272824d0b46)) (q (w 0x139438786f90256 0x32429b85250a76 0x9363978d5e8257 0x168a095c12b055a) (w 0x1cf40a8859d025e 0x19c2097c4e50a16 0x2c4555424f84ae 0x2c614281cb042a))))) (q (q (q (q (w 0x226c2368a95103d 0x2a543b7425791ba 0x95c05888a71296 0xb5412787450e4e) (w 0x2372058c18706be 0x16dc0e5841517aa 0x2f5212bc97f0b72 0x8e412b894b08ca)) (q (w 0x1b243a286470ce2 0x1d3453d897f0e26 0x95e2aa8b2513c2 0x10e4428867910ad) (w 0x1c4c3a480b10737 0x95c190824f0e8a 0x13942ce8599030e 0x63c40a40b18aaa))) (q (q (w 0x27442a424f906a 0x1c4c3a282590182 0xc841a681750e9a 0x164441d824f152a) (w 0x16640c3845705ba 0x149429b80b10b3a 0x2a0c27286f90a76 0x8c09585550192)) (q (w 0x1946d4402380ca 0xd8c1b284c28163 0x4ae5898d968193 0x95613481a104a9) (w 0xed212bc31710c9 0xd8e056889f0bea 0xc5c44d85f50765 0x16742a5836286cb)))) (q (q (q (w 0x27412a441589ca 0x32844b088330626 0x115c23684151162 0x139425f859d0b46) (w 0x2c429d85250a6e 0x21fc289881884ab 0xdbc049441598aa 0x440058393002a)) (q (w 0x1052049c5370a4a 0xe342e344158b1e 0x10542fa81c31146 0x14ec37c845708ce) (w 0x24e04987430a6e 0x24c20a800b03b9 0xd8c2a5859908ae 0x61c25f818f0316))) (q (q (w 0xc6c29b85250a76 0x24c09580168127 0xab429d84e50046 0xecc2c788828127) (w 0x95c0c5831706ca 0x24e29b85250126 0x144c19b84451465 0x217441988970136)) (q (w 0xc4c131818f0316 0x24c458887d12c2 0x61c29d85250a6e 0x22d2049c0b104aa) (w 0x2c64648c851626 0x19dc35882850691 0x2214095c33b0eba 0x155c2a582ad0e1e)))))))))) (q (q (q (q (q (w 0x23dc30984e50b3a 0x1c8c2ce854b04a2 0x2c4c47b41c389ca 0x1dc1f542558fee) (w 0x112c1c6850304af 0x315440c88870b22 0x115c0c5818f097e 0xfaa189c54b0b32)) (q (w 0x2154281807706d6 0x2c1c98015105a 0x163c58684110022 0x166422b84670626) (w 0x1d72189c18f0a96 0x21fc52a835f17c2 0x62c18982510256 0x14ec4d2866b0c8e))) (q (q (w 0x61c37c87230a4a 0x5c58988668627 0x184c189c53b0626 0x1c3c15681c304aa) (w 0x191c03280b109ca 0x149401189a50cd6 0x9520e1c0930df2 0x8c4d2866b00ca)) (q (w 0x95604986f90a4a 0x221409582dd0df5 0x16742a5855704a2 0x269432384e50e1e) (w 0x95430986f90e46 0xc4a095c0930162 0x70c272870f049a 0x24c05882550c26)))) (q (q (q (w 0x29fa049c12b0046 0x24c6c940b188ce 0x140c03b83f28127 0x70e2aa859c8257) (w 0x70a126c03b17b1 0xb5441b41c389ca 0x291c177832684ab 0x1ef452342ef979e)) (q (w 0xc4e1fe8bcf1a56 0xc5e52386cb1539 0x167216ec2dd11b9 0x70c049434989ca) (w 0x302c2498cca8387 0x2741f5802b073e 0x2084442836380ee 0xed422b846d0316))) (q (q (w 0x14ec29b859910ce 0x26a4473838d0a4a 0x61c2aa84e503ae 0xd8a1b2cd0905aa) (w 0x220c1d9881f071a 0xbba1b1c8d10a0a 0x32bc1338a910f96 0x21441cd8d2b179e)) (q (w 0xcbc29d85991912 0x155459289e10e8e 0xd9441e86131ac6 0x8c27280651b52) (w 0x302a011c1c30126 0x8c6c040658a06 0x24e1ad80c28047 0x402058c05b0161))))) (q (q (q (w 0x2bca080c90901fe 0x1cf436684171662 0x8a0e1c30719ae 0x24a177c5970ee2) (w 0x28640e14365812e 0x1a740a8814f0b32 0x252c59382dd09ca 0x166c2cb80230e5e)) (q (w 0xd2442182ef1506 0x26cc62088688387 0x14543cc42dd8396 0x1b4c15389870206) (w 0x5440a78cd70d9a 0x27a410a803b05ba 0x4bc23284670d5a 0x13940e58b070b32))) (w 0xee0c5814d1086 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66527433515093),(3,963870386419851397),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,1139527817538797596),(17,77380587516760990008942679),(21,7674566192526900969608),(22,98967322140813),(28,31435318328795583880921095),(29,21923873908872966736728283542899761907775362572317),(35,999917878961578119),(50,8449568167941815607444),(62,17613853135525440916477514172351021073),(63,76471568700152851494854813),(64,9003096605238333579460),(71,626467786025566774630070681732),(72,1035950524204638342),(73,9482563290579864764552),(74,144297005627689582487645614026992335765508),(80,67103020661321796974485639),(85,68724644683836),(86,140204712902839),(87,31435318328790635742830599),(88,59544651532860622279213129),(89,1148557008503029860),(90,9445881521099398504638),(91,140200551743650),(92,102266259734690),(93,4612176964668344475698),(100,51682952798275),(102,6641530511650326749316),(105,959367336615452819),(112,1918587496001439842308),(113,3099179116718851145732),(114,4381493223491685054086858595696774),(128,982952804196371692332576399364),(133,31435318328795581733175303),(137,11274715176),(141,8191327264457543114887),(146,9408965512751395758175),(149,70125556787483128968192145),(150,88859885123836129285840932),(154,2150128559605231334346751075393563),(155,72846599224890719823233164),(156,100615112933508),(159,67103463518288104782012566),(164,42373645600374282755757428710665502862),(169,9445818460256972906672),(170,1148557008704086178),(173,981897982156136582),(179,9445818456958035107993),(183,77078356138427326098120900),(184,238715522013962260),(185,13422362676),(186,105014904504479),(189,5152286702359477369278495146066070),(196,31435318297265438351237137),(201,77380144799411770624311449),(207,623994323909329235074650570885),(211,468429893160902701),(213,797212457570738214),(220,1324114368627269641),(221,218259904036963),(224,14631420108),(225,344403642642438834804195766077192581865501),(230,454917443333464069),(232,454892702778163205),(235,16979255381),(238,810742502202318980),(239,1026919682631073957),(240,1026919682362613892),(245,32038674249289998237229062),(246,11953940565911115702276),(247,2854842513474000280329566383196065650500247714),(252,819750800968704134),(253,1035927981531660455),(254,1035923583082487942),(255,1035927981128999046),(256,1035927981531652230),(258,633901471333153050184327233708),(259,1148550411634647206),(268,126455716831369),(274,623995533130310267332200071364),(276,1806001728584532012),(280,633898146676441616215547707565),(283,103915527094429),(288,37480611392548597034950684),(291,1884262),(293,1148550411634221218),(294,2656506796896321347588),(295,702645114417979425),(296,1153061709118423223),(298,12282216478),(299,65289669010057028514816145),(304,633901471333153050184327495884),(305,139100905914530),(308,102266460979345),(311,1148541615004549255),(318,549707643026093256057979797638),(319,633902378359595187678180262094),(320,131957436235919),(325,9408947495607328972962),(329,77077913362524161107681449),(330,4949472509843348838667799039115412),(344,9408947495606255190178),(352,126456656355462),(357,105014636109975),(365,66527366406229),(366,2109620688057955812204622354128902),(372,132503634845858),(373,65894390187793823386845316),(375,76473450380627911031660631),(376,1013429776953188487),(377,68010120926460533521105029),(378,77380587593330981982404770),(379,59243416400319521383055493),(380,9076897086833086128283),(381,563017031214342189),(382,9224227823600260079773),(386,8389091357),(390,563017030408970269),(391,77078245444448234050519202),(392,17614319690372888063741565640496234533),(393,172882219891470142024655739215063527473182),(394,6862968002277859770501),(395,38387564200847579227545673),(399,1842008532686258180),(404,9408979023553701060770),(406,2064491),(407,9372085527155850805335),(414,4503148070054836992469201363058833),(415,8855473075661977755750),(416,77077212197062438848536726),(417,5152326320370296786001746906570902),(418,495453140528439334),(420,544988887534723104),(430,9482599315528928624776),(432,262473514794756239832910438404),(433,94216084477907423816883775319669931497853125871668855617676886032),(434,77681158476437948933931143),(435,7423673909982550660257605707481129),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,124804368744580),(446,9335065929973937405982),(448,11953868503918762827780),(449,11953940561512800755716),(450,12027664488512367419398),(457,1031444175731146949),(460,954875284611965060),(462,1026937276964839556),(468,77380144848956864352297136),(471,262474421489161483201370275844),(472,12027736550504854511622),(474,119860593524918),(482,8191327264457945718919),(484,963883583378350214),(485,1035941177416278150),(486,1035945575462789254),(487,1035945575865442438),(489,1035947774888738918),(490,88521356574736),(497,954878033323925636),(508,1026913084218744937),(510,15053020595190753755202),(512,923326993851793540),(513,9371954918370355814558),(514,1085493417432424617),(515,932334193106534532),(517,309519165997544756919495245870),(518,986377388634980484),(519,122106119944511073196294188),(520,119860593524899),(525,436897547534540832),(526,1499299),(531,4949482416688578056022604863799428),(540,1139537711398584407),(541,314470018906910242585411444806),(543,7933005284632488460420),(544,4685981949864469717065),(568,2271892347914856037619194541916176),(581,77380144857966263972266129),(601,396363501016604692),(603,163),(608,77380661380303427321823394),(617,999917878962077846),(620,1013428127551529110),(640,119305065365576),(644,12950091770787864870978),(648,981897982156013608),(673,138553499222172),(676,544988887534706720),(695,68723503702052),(696,2555846082063747991168796903096350),(713,1490996),(717,1376296),(726,1040457421158785193),(729,1044962118283944007),(733,1153061708514320543),(737,1062977070777794724),(740,131401304367238),(744,468430992873914404),(747,69825297096763),(755,1071984270166769830),(757,9408924972109419585698),(761,1035953272043544681),(763,463926291520200745),(783,810733705034899477),(791,42540184495352216104079571086688682153),(793,9150634525732254580777),(799,7181320242),(800,1135039063399170220),(801,490925348289396781),(802,1148555905367113890),(805,279807395833728110513388732462),(809,539028372989374371601827059867854607695913),(812,13429734148748914294828),(813,13429788193594314162220),(814,13429788191944442740780),(825,33551565774483883175895122),(826,4464621033075992297545),(835,13503521126143398363182),(836,9408852905719019782279),(837,8560320698775009566884),(842,17114325164),(847,1144046262788341966),(848,1080995317645164718),(849,1144046262788145326),(850,1144045712428351662),(859,74357793311820262300000297),(883,1071984270166614182),(890,1004420378071195782),(911,1148539963052327036),(912,1384611),(924,3136185199805092503558),(942,1153061708313116862),(943,113260906135695),(946,633902378359595182179548192902),(957,1751936540138848260),(958,67102393472023290916814995),(959,1769950938648330244),(960,1787965337157812228),(961,396363500009848852),(962,1751958533056086060),(963,1823994134176776196),(964,3984965149813753159748),(965,75566866777478066511241399),(966,563001636575395866),(967,105015642783906),(968,262470492295739760873408970758),(971,4169432591649823129647),(973,1067410293070250020),(976,572024230469156911),(977,3318049),(978,3350817),(980,3252519),(981,30830043577577798159613956),(982,1013429776953188485),(983,1769972931565568044),(984,14352044320389790793794),(985,1783483730447679532),(986,14499618272979467206722),(987,1819512527466643500),(988,1842030525603495980),(991,77380144641767090962055328),(992,37480611392548597035008028),(994,68010047270111171421732997),(998,9150301217023463555192),(999,14315123807345938309124),(1000,3219781),(1001,3252549),(1002,3318085),(1005,3252551),(1006,1139503075641204841),(1007,14942340130748496445506),(1008,1026940575633997924),(1009,14610298737421724516418),(1010,224307217989731),(1011,222108194734179),(1012,3837206520499544596488),(1013,3318097),(1015,981897982156275784),(1016,4686026999605779816518),(1017,3187055),(1018,1143994578694602878),(1019,1080983771162443888),(1020,100065357119620),(1025,7969930299079091871753),(1027,83572682702980),(1030,1008926177124515936),(1031,4612194984565888819268),(1033,3984965149811403989012),(1037,73752924623199417563848764),(1041,567041827846159105529970335794),(1044,33853833920188962692194320),(1052,15089819494550180372486),(1057,67),(1066,119860593524888),(1076,3837377668281373466665),(1082,123708883837075),(1093,172882219891470141420192829401150930583583),(1095,8191250673024489439367),(1102,1085493418036633764),(1104,8892371098750474723463),(1106,1026930677478531177),(1109,2150098844208105591415721020260358),(1111,1008928926306238620),(1115,8892362091552025682056),(1119,1080973873006977129),(1127,574474002033391393988452622470),(1129,981896882443313287),(1131,5192923329041194570895913798467746),(1132,77380587593330981109899426),(1138,4169459613798484017169),(1146,31435871735624144043712580),(1151,3984965149814423986217),(1152,14227800131),(1154,42374213577184149730500987348122329238),(1157,1080989268317249641),(1159,1026930678418055273),(1160,8781695141206178586793),(1162,4464621031974131597329),(1172,4464621033075656753200),(1181,277332120402588641210264829996),(1186,124809201172684),(1188,9371972902526926135401),(1192,26599504248259489650868229),(1193,76473561146694288360972489),(1197,1148538315999994054),(1198,1112516666678870180),(1200,1144034165945630846),(1207,954873080286290009),(1208,3800466180030908219465),(1209,1008923976489967705),(1210,3800466176732373336143),(1211,1080990366620917865),(1212,69827377741886),(1213,544987237797502998),(1214,563009332955488324),(1215,69825297276990),(1216,9408812373322977894598),(1217,572025879736934462),(1218,1153061708313116883),(1220,9408839395470833500310),(1221,9408812373322977501337),(1222,73752444949314405024301189),(1223,7969952822025367494789),(1225,495453140528439366),(1226,3837377677628765970468),(1227,73753182891143743537709225),(1228,1253416),(1229,40),(1230,74357498236005668642955430),(1231,8523368657784919367830),(1232,69826371108947),(1235,4612194982366798454852),(1237,7674552683927042113669),(1238,1080956279747190889),(1239,262470492037476332793191841836),(1240,65289669037080275546398856),(1241,454896551270432809),(1242,65287861030954679141466247),(1243,8560262140434176327816),(1244,1026904286313717869),(1245,544983389372448788),(1246,8302007728899599098006),(1247,69825297342526),(1248,1010193228122421062065237721154),(1249,4464548966684451979286),(1250,53198639728292136364343429),(1251,16711860310),(1252,1245304),(1253,249),(1254,7969952822025031950489),(1255,45633759518740),(1256,9445881522749001547998),(1257,900803498021822473),(1258,32039670540121858879045636),(1259,2150190453584585897409895756611588),(1260,277331515939669825596911108140),(1261,262460819450183661710485979152),(1262,11990861078954968186946),(1263,563007134804353069),(1265,9076883578784056991945),(1267,137997232881726),(1268,3837377660034230853670),(1269,396363501956145181),(1270,3726683695789549985833),(1271,1153025970023956541),(1272,1153025970023145505),(1273,1080989267109322861),(1274,572010484829167686),(1275,9445818464106941382829),(1276,37480611401557445557133340),(1277,108307801612370),(1278,4169401061505165942801),(1279,454911946580967497),(1280,17047036030),(1281,16845873277),(1282,1026930678417760325),(1283,68727664648261),(1284,34155733468820477919436808),(1285,15905824890),(1286,563009332955488276),(1287,9371756723147742289941),(1288,8389287996),(1289,562998337637744700),(1290,3247009800328159985684),(1291,69825297104947),(1292,69825095983130),(1293,9224227824150620070042),(1294,633902378470275652120437309614),(1295,314470321470415540720478142508),(1296,9408965508355497320607),(1297,8389099571),(1298,68723503702036),(1300,727940178934488086356751859717),(1301,13423272008),(1302,68727664943205),(1303,999917329071923353),(1304,113260906021007),(1306,70125667467947571225600133),(1307,9002984003701568995476),(1308,262463237855265752723526688774),(1309,563009334029361188),(1310,544983389372465174),(1311,34155991763778153038249992),(1312,9445872513900345131069),(1313,495453140528291910),(1314,33249297426088779860983830),(1315,572024230469492830),(1316,74357239914028594649227462),(1317,4685981958661636489264),(1318,1040455223679312073),(1319,9076770979995400183955),(1320,972895730301067411),(1321,1148555359034204343),(1322,1148557008569884834),(1323,633902378470293669817414828194),(1324,9445818463007429484711),(1325,31435871776160389450506278),(1326,554003234286264390),(1327,77380144799408473029337248),(1328,9445872513900344737901),(1329,77380144799411771631329440),(1330,77379554463065167451390111),(1331,9076870067985173766183),(1332,34155991723237509718745096),(1333,8523849788),(1334,4464575988282216226838),(1335,4990022472863264745527480802885670),(1336,9076811516241478590614),(1337,9076843046387409870919),(1338,1035937873579024425),(1339,9445872513900143747260),(1340,9076843046387410083975),(1341,69825498669118),(1342,41211057936378048911392574108870181030),(1344,34155733468820477919436817),(1345,1080989266169765993),(1346,4058752127208035786790),(1347,1260136398396154683171413077981061528412110854),(1348,62871559003799854343397511),(1349,70126220906302428157116551),(1350,9408852906269715611798),(1351,9445881522749001294014),(1353,1080947483116707881),(1355,9261373529272213880982),(1356,2150098844208105591414070947512326),(1357,9076870068535266418886),(1358,3800452665933491224649),(1359,633902378211998707192077582498),(1360,262474119257666047147497807878),(1361,1080973869852729385),(1362,9261364533069014925476),(1363,436899197539844127),(1366,100066362884112),(1367,307042076661112988414421516332),(1368,50033685340180),(1369,572010485097627680),(1370,9445881522746920779935),(1371,9445881522747390746814),(1372,12818825246),(1373,486445391383175204),(1375,140204712845471),(1376,65289669037080275546341511),(1377,9408812373322977894601),(1378,36059670601442674507880189687623368720),(1379,8228216240753963761694),(1380,62871559003799854209179781),(1381,17047150718),(1382,9408924948467973087389),(1383,5132071149981424160061995609325730),(1384,572019282063188035),(1385,572019281996062790),(1386,508960090113024032),(1387,69825297080351),(1388,9003096605238333579428),(1389,16912310332),(1390,563012082808430628),(1391,61964864639088882328150149),(1392,1010196855527141268650463993922),(1393,1024107),(1394,7969961827575153287318),(1395,8389099579),(1396,69827176046639),(1397,5906276419),(1400,7932919706341547671664),(1401,307042983687519092713074475052),(1402,33853833920188962826453008),(1403,2271892346101135253292025345753104),(1404,1040453574143418569),(1405,572025878461669447),(1407,9076798001594171465878),(1408,9408979023553701462238),(1409,7268503610982702424105),(1410,16644251768),(1411,58830852235300),(1412,9408979020803647135934),(1413,8389009453),(1415,9335137995816192082120),(1416,468430992873758767),(1419,31435871780665638412476448),(1421,120),(1422,77380661380308928101482672),(1423,34155733468820477919436807),(1424,141299458998384),(1425,37480832969660160073408558),(1426,8523702366),(1427,141295700902000),(1428,9445881516150925017278),(1429,1071983720276877513),(1430,9408924972110828986569),(1431,1004420926618451998),(1433,1040449725718405270),(1434,31435650374690861012795400),(1435,270245118056177705),(1436,8560320698774204096645),(1437,9408924949568290160800),(1438,74356870862035935812698271),(1439,3837377679278167695437),(1440,100067437314064),(1441,423388398658183190),(1442,572024229395554366),(1443,69826370846779),(1444,5111771402567281864138860839272596),(1445,77380661434358721370620077),(1446,15436537958),(1447,959345893788844048),(1448,40546159957512831582515614891845533829),(1449,76473450452711899523522708),(1450,562998337637851213),(1451,77078097884006441846825117),(1452,2271899778577775274351287710793772),(1453,2271899778577775274351287710793789),(1454,77380144848951916751347888),(1455,5172633490890096238072543470485671),(1456,8389353532),(1457,8892375605650314944687),(1458,9408947493957323702462),(1459,7969961829224622252167),(1460,9076798001594171441302),(1461,50033685340228),(1462,169),(1463,9445818437715709124753),(1464,72846304000439192561197192),(1465,3837251556495415623687),(1466,77380587633871627650302125),(1467,1148538315932745878),(1468,122408425186410819356295234),(1469,119688342092277903713206338),(1470,4612194982366664065072),(1471,4686017992406793510960),(1472,9076798001593969721415),(1473,37783101295547712558243908),(1474,968391031363379333),(1475,8389492827),(1476,74356907868128919269482655),(1477,609136625549358428175966994566),(1478,8560262142083443769477),(1479,574473094970082798742581878982),(1480,73752444949314404689027219),(1481,633902378470248625024578281678),(1482,65289669010057028514799751),(1483,7969916788280344584325),(1484,8191327264457543311495),(1485,69823657410009289765077124),(1486,69827377872990),(1487,4021863141560799633490),(1488,12027664488512367419431),(1489,277331515718200808123054522372),(1490,18611402971250227614152915402325794877),(1491,131951663980649),(1492,468430992672694351),(1493,7674638256168252850309),(1494,3579064711052628590623),(1495,68727664451613),(1496,5172623582532897679568863211520038),(1497,1076486768202145926),(1498,122608969900183),(1499,981886983952621719),(1500,77379554490087314904653984),(1501,77379554463060768935116959),(1502,334876068736615116461166612390952561721492),(1503,77380144830940816776732848),(1504,74357129233564152391721113),(1505,1035953268822319209),(1506,131404995559591),(1507,30225949719762040749342724),(1508,4169450606599229276177),(1509,63778253305456582278062212),(1510,508963389319012425),(1511,572019281996005438),(1512,1035937876733272169),(1513,3800484189480675614761),(1515,1080990367828877417),(1516,2656412220204165152772),(1517,9076770979996407218326),(1518,77380661420846272550281435),(1519,69823325301027326650556453),(1521,572019281391935567),(1522,1035925232349929606),(1523,77380144848956865694474416),(1524,454916894383218708),(1525,508966138433806372),(1526,69827377872958),(1527,3689691127350883926025),(1528,77380144799411771564171424),(1529,75566940623003906559590578),(1530,9445881516150320775343),(1531,4612194981816908029993),(1532,9408884439714182586569),(1534,9445881521099398504670),(1535,1148536116774953113),(1536,8781695141208057897161),(1537,9445881514501254799550),(1538,9445881516150522241214),(1539,8523368657784919343254),(1540,70126147096801536703266948),(1541,8449581680390569533588),(1542,9445881514501254660255),(1544,4685981954812338757649),(1545,9076770979996205965462),(1546,9002984002601856114836),(1547,9408879927867479834831),(1548,1076417492459208774),(1549,77380661308242536426627217),(1550,9076798002144061571207),(1552,114905475432536),(1553,70126220906298579530875015),(1554,1031441426146336915),(1555,68725181423645),(1556,4464598511229094764585),(1557,65289669010057028514816133),(1558,9445746397715736690841),(1559,9076798003793396162695),(1560,1040449724912705683),(1561,8892362086054467592393),(1562,67405584369311056089612424),(1563,534855084371945943980223701127),(1564,4990042282019735149658621567631494),(1565,9076622340864584368191),(1566,65289853509024612403519621),(1567,9076798003793396162710),(1569,1148557008301646007),(1570,1148541614467735735),(1571,72846340934460285912645768),(1572,7932955736241568268438),(1573,1035953266741813289),(1574,9445881522748867059900),(1575,9408911461862038323398),(1576,77380144830928721678827695),(1577,1040457421293019305),(1578,1008928926440472734),(1579,1130507972356915350),(1580,5192925804921273132636621099106478),(1581,69827377405981),(1582,68727664451629),(1583,3579091737048036663313),(1584,4169459613796068098093),(1585,68723033915437),(1586,9408924972111030116527),(1587,819740899793084437),(1588,74356907868128918665355417),(1589,4685968442364189663254),(1590,1031442526463664276),(1591,544994935452770340),(1592,32947065903626729439174726),(1593,1153061705090981983),(1594,631423777755100336306609701014),(1595,1004372544080191591),(1596,572025879535558743),(1597,7379508363184359145493),(1598,75564874335441879613825181),(1599,1076422440597127248),(1600,140204713033911),(1601,633902075796053850299794063534),(1603,8523364151435908554902),(1605,1035953269896061033),(1606,4464575992129231691817),(1607,139102516355100),(1608,9408979023553500029150),(1609,4058752127208774099017),(1610,1080956277666685031),(1611,67103020796430335752716433),(1613,68009715161141307633746065),(1614,9076653868810755031091),(1615,4612235505966143651917),(1616,1144031963700273247),(1617,436900846807277597),(1618,77379148612163800453095519),(1619,711654512695975969),(1620,9408852905719624155286),(1621,508963937866604583),(1622,1040457422299799716),(1623,69826371084375),(1624,139102516789400),(1625,2576128491667288936085707345477676),(1626,900803496478711895),(1627,33249297426092078463115337),(1628,16912818300),(1629,1144037465621381278),(1630,72241545438261959650369609),(1632,14905446626656480772125),(1633,8892402627796626940069),(1634,9076653871010919268502),(1635,4169459613798484222000),(1636,139102046625944),(1637,4686017983609291030598),(1638,9445588753034396278929),(1639,42540468350014889909091586831377022998),(1640,139102516346908),(1641,17114325144),(1642,999917878961954963),(1643,454892702778335252),(1644,4464535452036943650886),(1645,32989308690452),(1646,4686022496006420889679),(1647,4686017978111397322825),(1648,65894242622850078675615876),(1651,14228578388),(1653,1071983720276615337),(1656,436897547735506961),(1657,119860593524919),(1658,9445881521099197178046),(1659,8523849836),(1660,604186074354943536044875022504),(1661,2150190453584401461496005454520324),(1662,1472713363241877508),(1664,77077913403062607148753104),(1665,8191327264457341788313),(1666,69827377856572),(1667,572010484896292944),(1669,1035941177416278159),(1670,68723436593188),(1671,572024229798355023),(1673,68726724976693),(1675,2150158270771006118243477641109550),(1676,572025879736934494),(1677,508967238012370989),(1678,8275502925988131246486228056948781),(1679,4501284810151336255514),(1680,68727664943181),(1682,4612235524108219752525),(1683,752161617890566214),(1684,554003234286264358),(1685,4685981958661636603942),(1686,468430992672546863),(1687,508960090515767369),(1689,65289927296000907107434631),(1690,119989023840511190087385094),(1691,508963938873499696),(1692,454911946580967501),(1693,4686035993059998187599),(1702,72846304040972138493558980),(1703,1245236),(1705,9408852910117402280088),(1707,12080848948),(1708,1253428),(1709,52),(1710,83571340443700),(1712,74357498236005667501957255),(1715,16912474219),(1716,1148550411634647238),(1717,4021858607171692167176),(1718,10470236188),(1719,1474612),(1720,72846230253987597116801177),(1721,66526292647956),(1723,15033639008),(1724,107),(1725,15302074468),(1726,16107380848),(1728,1835104),(1729,16912687228),(1731,2064508),(1734,16912932988),(1735,262474119626695511910847709250),(1736,17046904958),(1737,2080894),(1738,9408695262138332397718),(1739,139100905979932),(1740,14610330271413866733609),(1742,15302320228),(1743,1867876),(1745,9335137994714801275044),(1746,13423026248),(1747,1638472),(1748,1966192),(1749,15033884768),(1752,1499188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570154,get4 s2570154 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570154 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3562081c0f31aad 0x166c1a481c30076 0x35ec1778a8303ae 0x15543b38d90825f) (w 0x165c011812f029f 0xec2ce412f991e 0xee0eb885709ca 0x353a0e1c4650b31)) (q (w 0xee4278a830076 0x15541cdc76710b9 0x4bc668803b0767 0xbbc2cb80230b36) (w 0x4be592895e8077 0xbbe3a4826d0d0d 0x105639782d51641 0x2a82282c8d307d5))) (q (q (w 0x142e26184c50082 0x2eaa0a7c14f0691 0x1fd41e7844f06b6 0x309403b836507d6) (w 0x20cc0ce838d0a06 0x144e3b38ca1124a 0x20cc30e838d0255 0x4ae3b38513124a)) (q (w 0xd22289c61d07e5 0x165c011814f0766 0x16bc3a085be829f 0x1be445f833f071a) (w 0x16bc31a43498bde 0x191c0e285c70b86 0x62435a821506e2 0x6261e8828f00c6)))) (q (q (q (w 0x8c2728d2f0829 0x15546c843b38b2e 0x165c01187670766 0x8c3b888570767) (w 0x139469745918b2e 0x16f62aa885c8b6f 0x8c3b385910b6e 0x8a1d9c5970766)) (q (w 0x258220ac597082a 0xd722c8c48108ee 0xdac26480f101fa 0x16441f58365073e) (w 0x140c61280770a4a 0x22c44198897071a 0x5ea1b2c767124a 0x29ec50c83210266))) (q (q (w 0x166422e850b0a1e 0x3f40978597097e 0x330415b417b898a 0x3542cc845706c6) (w 0x12f44e687df04da 0x2f8c4bf87490a6e 0x1b4c36584930936 0x70c42186f903ae)) (q (w 0x140c1c6852509ca 0x25d4657831286c7 0x95c40c43138cf2 0xc4c2cc817b08ae) (w 0x140c1b184c3073e 0x70c1b28da5071a 0x10544218187025e 0x1d9c01d84e50766))))) (q (q (q (q (w 0x62c0c785970046 0x14942c8417b829e 0x155409589251066 0xec25f818f02f6) (w 0x8c3b383b3029e 0x14ec43e412b8b2e 0x332c3658a4682f7 0xfac30e839f10e6)) (q (w 0x5c03b847707e6 0xe34397853b169e 0x11b42cc40178a06 0x139420a8da5002e) (w 0x8c3b3812b02f6 0x155401d83b30b2e 0x8c3b3812b02f6 0x1b2c18940178b2e))) (q (q (w 0x215a095c555148e 0x5ee2cb80230ee2 0x70e2cb839b0045 0x19e45e7816918d5) (w 0x2104167832f10a2 0x16bc30e85be84af 0x1664232812b10a2 0x4bc0e182570e82)) (q (w 0xe343b386f90192 0x8c1d9884702f6 0x53c27280170b2e 0x8c3b385bd0076) (w 0xd2200bc0170b2e 0x165c0118771192a 0x1d3a00bc03b002e 0x18b41f94023864a)))) (q (q (q (w 0xee1c6850300f2 0xf7c1ed801d03d9 0x5e5b680168257 0x53e316838d07d9) (w 0x24920bdc43910a1 0x184447341c38c22 0x17e442b425791ee 0x70c4b3431390a2)) (q (w 0xcbe005836c8387 0x5e29680171b01 0x12e1f9804b07d1 0x2a07cc0f9100d) (w 0x24321a4c47508fe 0x152c54e436395a2 0xe6e1958a1a86cb 0xece0ed83970b8d))) (q (q (w 0x1a8220ac9bf1115 0x136c13d85e1089a 0x1d6c3ae86eb18ae 0x146c29f44c58e0e) (w 0x15e427b84d08993 0x178c11880b88a7f 0x1ba4394872b16c6 0x1dac346824b19ea)) (q (w 0x23fc4a34231866a 0x128427884d08b23 0x16f630085d88b6f 0x13422fac68f1535) (w 0x273c258466b8dba 0x11fc3528cc28ce3 0x331a347c22b07fe 0x16a42e0469d8c2a)))))) (q (q (q (q (q (w 0x1cf620c86588df7 0x2ea421986cf0985 0x192430486b08e83 0x178c02b81f88c13) (w 0x75c425476f8bca 0x1e5627688468f27 0x212a3ccc0171091 0x15c16647bd823a)) (q (w 0x1fb60eb87988f97 0x212a3fac57504a1 0xb5442547ed8fda 0x207616b88589023) (w 0x212240fc3b709a1 0x1134361482d8a5a 0x21163c9882c9067 0x207e2bb84f7103d))) (q (q (w 0x21861cf867714f9 0xbfc131825d00f9 0x33545c6836c80fb 0x11cc1db881f1732) (w 0x21962bb870d09ee 0x20f442781cb0f05 0xb3c3ca883f0c3e 0x14d440e82d3105a)) (q (w 0x21fe167883e90fb 0x2f42440c3250f41 0x2142441c8bf161e 0x99442b85db161e) (w 0x33040f282130512 0x275415b87df00be 0xdcc36986cf092e 0x1e0c0e484b50962)))) (q (q (q (w 0x211c42a8835085e 0x12ac4418843107a 0x14d430f887f0f2a 0x148443e82cf0a62) (w 0x20b440e82d31af2 0x13dc2bb8bb883cb 0xda41758d4c90fb 0x5400587f707a6)) (q (w 0x180429884f70022 0x14c428847f78c26 0x17bc3ee88650fee 0x79440e82d30a42) (w 0x1f453047dd908a 0x10bc41d88431026 0x191c5bf407d830e 0x2a4c1f580270b8e))) (q (q (w 0x189c1c8885110ae 0x20fc03e884f0c3a 0xb3c41a88150c3e 0x1b74377836d036a) (w 0x2e6466a85350dd6 0xedc40f887d10ca 0x14c442a857708e6 0x20ec42e883d06fa)) (q (w 0x20740f284f70fba 0xb4c422870d1886 0x14843b9882d1af2 0x7963868c6880fb) (w 0x17b203ec2d500f9 0xdf638484d10dde 0xf2a29ac7051921 0xed23eec4430022))))) (q (q (q (q (w 0x24a23fbc5210a62 0x208447b8679051e 0x23e447e88f1116a 0xb8403e87f714be) (w 0x6cc3b985a708ae 0x2d2c350481389f2 0xce41a584470dba 0x2adc29a84d1016e)) (q (w 0x1f7440987730e0a 0x13e40d987730b4e 0x1fda19cc5210a62 0xce603e83390aee) (w 0x1484298807d0769 0x18c1478212907f 0x239c45a882111ee 0xdf45c581e30bde))) (q (q (w 0x134c22386ef021e 0x15dc1e185a709a2 0xce4384883f14be 0x13e40d9807d0ee6) (w 0x1fde23d87f68673 0x1f42d385770769 0x14c43b984f90366 0xdf440948458a42)) (q (w 0x104422184470a6a 0x16943fb8339037e 0x148429884f900fa 0x1b5c33541bf908a) (w 0x6fe16f81be8673 0xed229ac7050a7d 0x14840df853110fa 0x6fe03e87730366)))) (q (q (q (w 0x2a5a290c07d1081 0x14742ca45318dc2 0x23d228ec4d309ae 0xf0c627453f8bf6) (w 0x45c1b445a58d32 0x1bd43ae45fb823e 0x130a335c7691ad2 0x81a2d9cb9d0b66)) (q (w 0x2cda37acd6900ae 0x75c47447f78612 0x11ac0c4481391d6 0x1ee4400865c908b) (w 0x20062aa83168cbb 0x1cdc432c7170815 0x1c644324305860a 0x2006271880090cb))) (q (q (w 0x21fe24d855f1539 0x4aa441c4f90b4d 0x15b2356c6490d5a 0x13ac25845098a12) (w 0x1c8c3b18a768adb 0x225e21b89ae9117 0x1c14227845518e9 0x34d244dc18308ab)) (q (w 0x1264258489f81b2 0x9f4227817c9147 0x5b42d1427d89a6 0xf2c26d416d8b32) (w 0x22a622183ca914f 0x1662456ca110961 0x15e444148b18ab6 0x193c4be48838eda))))))) (q (q (q (q (q (q (w 0x2e842ec48b386e6 0x15e453845d98bb6 0x22a40d28a649173 0x48626a84d10242) (w 0x1d72454c1390ff1 0xf2c090844d066a 0x4863b685790e0a 0x1c3408e83330599)) (q (w 0xcf608e833c9183 0x230e27c810d1379 0x1762469c1110ff1 0x32ca3edc7e30fb6) (w 0x177c4c18d2104ce 0x23762a6859891ab 0x15cc60e48f588ce 0x1cac0f78c4e9207))) (q (q (w 0x1a3431186e90e52 0x131a0f7c76917fa 0x18544b149078d96 0x243624083ec9213) (w 0x10840ee802707d9 0x244e11285bf04a6 0x22a248cc0f10979 0xbc400a89298016)) (q (w 0x288c4d9494388fa 0x257e4ca84ae928f 0x2eea4b3c3c30be9 0xe3460441a5834a) (w 0x31422480bc92eb 0x25d4605497d835a 0x261e2c28c3e92eb 0x169c28f852b0fb9)))) (q (q (q (w 0x149c4be800a8fbb 0x149c00549918a72 0xf0c52449a38a72 0x1c045c849a58e12) (w 0x52e28d814a9353 0x1f8a4d4c4a51351 0x15cc61f49bd96c2 0x273e1de8d4c937f)) (q (w 0xaea48cc38f1231 0xdaa4f0c23d0476 0xf3a067c031019e 0x144e00280730a26) (w 0x168a4f2c7691639 0x19a41d44a1996aa 0x198431486c68753 0xffc20485448c53))) (q (q (w 0xbac1db800a9437 0x288e076813085d7 0x1cc23b89b11355 0x2b5458b87da9357) (w 0x161417584d68fb7 0x474250853715fe 0x3ee00280fa9363 0x289e386811d14e1)) (q (w 0x28ce35e82970d49 0x19345bf823b17d5 0x193611b835e8477 0x1b1a524c58d16ad) (w 0xa3435a4a339466 0x29cc2614a618c2a 0x11fc5df4a65973a 0x1c341958cc494e7))))) (q (q (q (q (w 0xa5c13188d894fb 0x259e384896691b3 0xf2a53fc6610101 0x136a541c95b185e) (w 0x1342548c11d0e1a 0x2f0254ac4a109ea 0x1bd41e44a978e1a 0x1c1c15843c99ad2)) (q (w 0x2a8613480bc9537 0x572554c76b17f9 0x25c0be4aab86ae 0x110c4c2898082fb) (w 0x98c17a4ab7888e 0x1dc446c4abd8ee2 0xd8600f836091b3 0x29563828a55151d))) (q (q (w 0x295a547c55d1945 0x295252bc7670e0a 0x9ec2f44a558ece 0x1c241de85af0c3a) (w 0xfaa13dc69f0d46 0x1cc5e5469f80d6 0x1f6e55987da8d47 0x2c02201c3ff0805)) (q (w 0xa846664ab38e0a 0x1a4c2c48ab295a3 0x2b561b984ae9567 0x1d324b3c61b12cd) (w 0xf41d842ef85de 0xcf21d8c3db07c2 0x11642cc433d832e 0x1dac3524aed8ab2)))) (q (q (q (w 0xac2352c6c10d8e 0xf1c6034aef8e0a 0x1b41dd814e878f 0xa843bb848a829f) (w 0x2bf60d485448917 0x312580c551135d 0x1352586c1b10542 0x3407d4b138e12)) (q (w 0x9fe394827e81f7 0x2eb258ac76b1651 0x17ec5994b1788b2 0x10a41cc45fb871e) (w 0x10c43a04429805e 0x126c24e8a868863 0x179c5da82cc893b 0x1c2c31181f10dce))) (q (q (w 0xe7c6938b3c8c47 0x47426a84d30de6 0x1d0600e83808dcf 0xf0638583c11ac1) (w 0x2a1e46486171249 0x16fa3c9c7931091 0x242449043938726 0xe4a45fc8bf118a)) (q (w 0x149c07d43938dfa 0x1e22484c4a3097a 0x1e32490c4ed06ee 0x7c42d9478d892e) (w 0x130c5ce85cd10a2 0xc24a84e10bde 0x39c078840683e3 0x3ae07580f88b9b)))))) (q (q (q (q (q (w 0xe1c07cc47f07e5 0x2c7637e8bf29633 0x1d8245cc7051171 0x2c9638986c91832) (w 0x2ca667b841718e1 0x25e4598c26d1739 0x4f609e8180966f 0x16ea0c0cc95067d)) (q (w 0x15ec513433f8ed6 0x33e0de80ce8b77 0xc52075c0f301d5 0x1bdc4a940f3845e) (w 0xc560d18c9a837b 0xeca0b3c77702cd 0x6cc44143b38dfe 0x1fd639487f49107))) (q (q (w 0x17d2229c45308a9 0x129c48144558c36 0x240e3138a728beb 0x2ada4a9c4f7139d) (w 0x1c3459e49cf8b12 0xbd63b882f4944f 0x226a118c7070461 0x18e432e489b8b1e)) (q (w 0x234e08788d28cbb 0x24ea539c4e915a9 0x1b84567463b8c76 0x257e1bb895e9277) (w 0x19aa064c0c90201 0x13b44ff41018dea 0x27fe6098bbc8cd7 0xf32355c6ab0d59)))) (q (q (q (w 0x185432941218242 0x10565838414879b 0x622329c2031089 0x9cc05341898c2a) (w 0x23c2139c0c5017e 0xa30ac8e70bfe 0xb4c42086ad974e 0x1ab600186ad135a)) (q (w 0x26b6420884582ce 0x143c55bc5650f69 0x1c5442a81f11a4a 0x314c42d88530772) (w 0x1fec0eb89ad05b2 0x16c435382030c32 0xc1e888430b96 0x354a567c6ad113a))) (q (q (w 0x1c8442e81ef17f2 0x16bc44e8acf02ce 0x2b3e00185ef0d5a 0x26b40f88d25156d) (w 0x216c42e88530e2a 0x7c255bc84303ae 0x217455b89ad0abe 0x7c60eb884510b6)) (q (w 0x7c44f28217040d 0x1fec24385ef159e 0x1ab435382030c32 0x172c2d883d10006) (w 0x3f464e86d483e3 0x1c545f68a3d0642 0x75c6c64217892a 0x8dc0a0839a8c33))))) (q (q (q (q (w 0x6cc0c941418e5a 0x2b8c1b041938eee 0x15941b0c4af0962 0x1c546928a650abe) (w 0x138424a870b0c32 0x16c41e880030bde 0x191c04046198b5e 0x299428586d7170e)) (q (w 0x16bc2e580030bde 0x1cb624a84e11a76 0x1fee24a855f06c1 0x34ec3fd89fb0e59) (w 0x125438a8d2511e6 0x16c435683d109c2 0x18640eb88fb0c32 0x1cb61c48a7e8c33))) (q (q (w 0x2daa285c12f0a15 0xfdc5b08b87174a 0x35a21fbc4e1092a 0x54008800b06d6) (w 0x2fe447e496192c2 0x1ab400185ef12c2 0x26b630c84b70b5e 0x1b042f282710edd)) (q (w 0x9c434688fc84e3 0x26b4330872d0dae 0x1ab424380030bde 0x7c630c81f10b5e) (w 0x34022f2ca0f0961 0x198429985e50d1a 0xb3c38589e312c2 0x17bc270849503e2)))) (q (q (q (w 0x16bc35684870006 0x2f720f8c619096e 0x2b2c2f2c7690e52 0x23f430c86ad03e2) (w 0x1ab430c81f10bca 0x18040b388b483e3 0x1ab4001884111e2 0x1da43fa461983e2)) (q (w 0x180465c88c68edf 0x34ec1b048b592ae 0x25644d6c7151a4a 0xc3b788b505b6) (w 0xf44270849503ae 0x143c0f885b10d5a 0x19cc5ce42db8c32 0x18661c883ec8a1f))) (q (q (w 0x87644e821d1205 0x231c356816710b5 0xc0f889570c02 0x7c4428467383ae) (w 0x92444e85108edf 0x27dc5f386930532 0x2262124c4870cc6 0x17bc12484c10e42)) (q (w 0x86c6ca45118c02 0x2e409183ed0552 0x54005809106d2 0x15f42c0826f0822) (w 0x18041248487043a 0x20f414985110bde 0x12fc42e82490d2a 0xb6c0f886ad0bde)))))))) (q (q (q (q (q (q (q (w 0xc3b786011082 0x142a091c6ad0eee 0x349469d87fb0a1e 0x48c3a3871507ee) (w 0xf4427084950006 0x19cc2d886ad0d4e 0xe7c1b88d708247 0x64c2a584c3095e)) (q (w 0x48c35684e1092a 0x1ab40b38bc28247 0x59e09180031916 0x2e1c1fb85b516d5) (w 0x27920f8c4e10006 0x86e39084870496 0x217410ecb9f19ed 0x211442d884f0436))) (q (q (w 0xc2f7849503ae 0x13840b381230d5a 0x349410e83608437 0xc0f887151a76) (w 0x1ab435383d1092a 0x1834463421d89c2 0x10ac35e4249929a 0x2524346876904c2)) (q (w 0x75c10d8249043a 0x1ab424380030bde 0x1f82091c1670246 0x120c3f789610c16) (w 0x1a342f289f708f2 0x8b43b487470bde 0xb04164875a82cf 0x1ca42ba821f0402)))) (q (q (q (w 0xe64002800b0052 0x74c36384790906 0x17cc14c8663080a 0x17bc115816717a2) (w 0xa7c31441678ed2 0x17cc1e981d38906 0x404452420197a2 0x1fba080c68d0c46)) (q (w 0x17cc10085ff03a6 0x15f42ba810117a2 0x12dc25f84c10d2a 0xc09181670ed2) (w 0x185400141018956 0xf2448741d38246 0x48c25f857d03a6 0x19120e9c1010006))) (q (q (w 0x2ff43ae88a518ca 0x1da425b868d03de 0x59c08081d30c2a 0x40609180030956) (w 0x59e491861112c9 0x74e44386111121 0x1c3c45f82d304ad 0x40600181230202)) (q (w 0x7be31f8d8f0da9 0x17bc25f88cf04ad 0x2f5c48585af117e 0x109a100c0030e1e) (w 0x16bc37f85ad03aa 0x95c08c83428437 0x74c42181ef0546 0x7cc2d985690abe))))) (q (q (q (q (w 0x1c546928d3b0402 0x59c0e185b10b96 0x75c45f890b17ae 0x17bc27084950e1e) (w 0x19dc10b41198006 0x314c675870b073e 0x1e4441c89ba82cf 0x59c47988e707fa)) (q (w 0x16cc6928d3b0abe 0x1b3400185ef092a 0x138442182a70da2 0x7cc01b81d71972) (w 0x16cc2af87de8387 0x349436a87e719be 0x239c47d88f30e2a 0x28040e182d311c6))) (q (q (w 0x17bc270849503ae 0x7cc2d885cb0006 0x232a0e1c1230202 0x157c3ef87e702ce) (w 0x1c5469285b319be 0x238446f88d1119a 0x7cc10d81c311b6 0x138424a81d70956)) (q (w 0x48c08080030bde 0x59e2d880050b96 0x70e4918617118d 0x44e0b986170225) (w 0x157c1578adb07f9 0x202c3f282ef0daa 0x44c6b988431072 0x125438a8d251a76)))) (q (q (q (w 0x40408c86a709c2 0x70c2d880370b96 0xc0eb812302ce 0x48c0018167150e) (w 0xb4c45241138202 0x59e0918003121e 0x185c4cc41138226 0x12fc46788410006)) (q (w 0x44c09180030bde 0x185c2cd81670b5e 0xfdc4d641738006 0x138424a8173124a) (w 0x48c08081190d4e 0x23ea080c1670b62 0x16bc08081c3119e 0x75c25f811302ce))) (q (q (w 0x40609180030bde 0x2f4430a82d910a1 0x40400185ff0246 0x4041698bd08227) (w 0x44c47381230006 0x102c67b41018246 0xdb40f287f88227 0x1a84187416786d6)) (q (w 0x229a0b9c22f0466 0x70e386800d022e 0x18ea0e9c7151459 0x287c13686a9086a) (w 0x7964bc8b9d0b32 0x1c242d7861d1339 0x197c5528a7683e7 0x3072100c6f70ee2)))))) (q (q (q (q (q (w 0x9c210bc7050af2 0x178c0ed81d507c6 0x20456c85af0e12 0x2bea0eac6ff0c36) (w 0x10cc5ce421b886e 0x155c2d0421d886a 0x87e272846d031a 0x8b6133826d0bbd)) (q (w 0x9262c38195027d 0x288a12bc39f07b9 0x14cc175426180e6 0x9be1c4890c84db) (w 0xf3a138c1c9063d 0xe3448942938c42 0xa6637e85af195a 0x12c424b84990f21))) (q (q (w 0x12a4546429f896a 0x1672160c4f9020e 0x155459b42c99942 0x11b40c685a285b3) (w 0x166409286b285b7 0x19f40f385da824b 0xc7e1d08b3485df 0x3921a1c6d90ead)) (q (w 0x39626983bf00ee 0x1bbc60480270d15 0xf4e3b687f486c3 0xf7605c86450f15) (w 0xff2072c4fb01c9 0x9942ef43e38862 0x105c39943f784be 0x1dc43df44058b32)))) (q (q (q (w 0xa842448a888823 0x120404480c0882f 0x740108214884f 0x10ce3288a608863) (w 0x102a14cc61d0531 0x102413f44378a9e 0x113e2278d0a84ff 0x108c24684450141)) (q (w 0x25c03380c3017a 0x2862be8a6280cf 0x2f642582d511d5 0x1d6a211c4870c5d) (w 0x4f2246c7030e52 0x4f6134829b02ea 0x291a270c3c71151 0x43c1e3450f8fe2))) (q (q (w 0x14462c1827e878f 0x3d607a80e91151 0x320a2cdc73d0969 0xd340ba83370cc6) (w 0xd361818ae6866f 0x22a22d0c4191745 0x13ec61883bd0d3e 0x4c403588a88b5b)) (q (w 0x160c61f45b384c2 0xeec1f445b58e0a 0x178e27989b08bbf 0x14522f9c58b1521) (w 0x1241f546158936 0x45c454405780ae 0x15e42604623823e 0x15dc2db85468983))))) (q (q (q (q (w 0x18a618588348a8f 0x148c52f85330015 0x216a317c777035e 0x1f442e883518b6) (w 0xb5427b862f1ade 0xedc2a3463f859e 0xaea2a3c3ff0812 0x20d4424830b0c3e)) (q (w 0x4dc0e2885b1ade 0xd541d4852b085a 0x13045f8800b053a 0xcd42bc87f50eba) (w 0xb5431785470c7e 0x1f427b870d059e 0xea21aac0090eee 0x48c4254547853a))) (q (q (w 0xa4c3e241239092 0x142838073188e 0xd54091838b07fe 0x301400542938a56) (w 0xe2e3bb83350fea 0x3532283c51f0015 0x33dc42e43b98772 0xd64361864710b6)) (q (w 0x24422681930b4e 0xe2c00284870eee 0xe3c28383b900fa 0x4d430a435989fa) (w 0xc8c1928655135e 0x1c544bc8cf7061a 0x213c41b8d930ad2 0x216c429884b106a)))) (q (q (q (w 0x1cc0d2807d1086 0xd645c683eb0c4e 0x14bc1c78507085e 0xe2c243877709fa) (w 0x69628b85a6826b 0x4d4186c2d50245 0x4d66d483550526 0xcd43fa8c0519e5)) (q (w 0x18a46b742938eee 0x1c5439b82cf05aa 0x14bc03e8d931b1a 0xa4e6d4830d0526) (w 0x4e6009800f0271 0x45c52889bf05d5 0x42167c70d09ee 0x13dc08f85f509b2))) (q (q (w 0x59c40343558e1a 0x4e41aa84f7059e 0x15a149c1350526 0x47c2438c49084a) (w 0x15e27b8b670de6 0xcc4174866918b1 0x15c1aac32b0f1e 0x121c3bb811f0d12)) (q (w 0xffc1aa405787fe 0x2f1421586c286ab 0xd546248a5117ca 0x121c25484f7151a) (w 0x100415581170eee 0xb4c09c85cb00ae 0xb54310885080af 0x121c2158a3286b3))))))) (q (q (q (q (q (q (w 0xd642a384c107fe 0x31221c5c1390eee 0x294437983690092 0xef44cf895316e2) (w 0xd642a3878f0716 0x4e427b84870eee 0x47c08b84008093 0x12609c80570092)) (q (w 0xa4c024852b0619 0xb544238da9026a 0x281c24b8b588093 0x9140e584b1096a) (w 0x1c5450687370f06 0x4d618588ac80af 0x10140f281630f19 0x15744bc85d70b3a))) (q (q (w 0x13ac67b82450e2a 0x341412182ba8273 0xc944d741e58612 0x18841aa42938646) (w 0xc3619a847f0752 0x212c17584f309ad 0xc3400b82d50586 0x1bac370832b05d2)) (q (w 0x1e3c33387450e4a 0x11d45ae43558ee2 0xbac26d43598b2a 0xd6416a82c30f26) (w 0x1b84375872506aa 0xba418683330e8a 0x1dc43c786670656 0x10d459f8af6861b)))) (q (q (q (w 0x16742cc874f031a 0x213c1fc8a7b0aba 0x2404424885d106e 0xd66275884886ab) (w 0x36ac16a8d7906aa 0x2af419983210092 0x1be46d48a2b0662 0x36a45158049061a)) (q (w 0xcc420e826305a6 0x213c0e58aba861b 0xa8440a4355907a 0xda60c3818d06be) (w 0x29441c5c025080d 0x2d9c175885507d6 0x128429b84bd0a4a 0x13741ac84570df2))) (q (q (w 0xdc41b4859d0b3e 0x20dc42785f70aba 0xc341698db1107a 0x36a451582f50ee2) (w 0x2174024884d10a2 0x1c342f143698fda 0x66403f84108753 0x2f1c0e5899a80ff)) (q (w 0x12d425880210932 0xdc2a084130f06 0xe6c53e814503fa 0x232010c3a9023a) (w 0x7f412d8005085a 0x1b7c3c18c49038a 0xba405c86670e8a 0xb4c08e8b6f0042))))) (q (q (q (q (w 0x3162010c07f0ee2 0x150439f83ff08fe 0x1dc4393872505d2 0xab430f8020811b) (w 0x1fb442683a906b2 0x1fc046884900fe 0x1241b487ed0752 0x36a4515830d1b62)) (q (w 0x30043c9402185aa 0x213a046c6210d72 0x16a41fc883d11fe 0x15040ab835f011a) (w 0xb543b882d305ea 0x23633286470a36 0x14ec1d480d1028d 0x12c2068c51b1666))) (q (q (w 0x25244f441459342 0x187c0a288c9129e 0x5dc1af82851092 0x13742a5859500fe) (w 0x78c163899f09b6 0x278c60085e90cee 0x2343a286db0dba 0xbd415683bd01a2)) (q (w 0x1c2c310877105a6 0xe6c425851b05aa 0x23615682d50872 0x6dc28d87bd0309) (w 0x782068c541115e 0x564294825b0016 0x12241e080a501a2 0x1d1436386db0df2)))) (q (q (q (w 0x2e40a986670a8e 0x10e404682e90822 0xb4c17a82ad05aa 0x56a046c6210ee2) (w 0x24ec1e089e30a8e 0x1c2c04686e90e4a 0x36c402480210c42 0x36a45158771061a)) (q (w 0x13424480a28043 0xa0c36282cd02f2 0x1a440fa81530de2 0x136310870b16c6) (w 0x23616a835510a1 0x32c41ac40a39b62 0x217441b8835151e 0x1b0c34b80a5909a))) (q (q (w 0x68456880a30c8e 0x13416a80490912 0xc341698a2b052e 0x2142051cda90ee2) (w 0x191c41e884f1852 0x332423a86970d86 0x36a414b8771036e 0x72c30f878281a3)) (q (w 0x20f4427884906b2 0x1fc1d482ad109a 0x12405187ed01a2 0x104402682d51b62) (w 0xb4c01082970466 0x28ac17a8771061a 0x10e442540219b52 0x7d42f382d5077a)))))) (q (q (q (q (q (w 0x13615686210d22 0x83a03fc263011a 0x37416e8b2303d2 0x26cc15d8419054a) (w 0x20d442881cb10d2 0xb54645883d109e 0x1cbc515804d00fe 0x98c12e831d05fe)) (q (w 0x1366d88da90042 0xb543f68a270149 0x314467c8a590de2 0x13431386f70cbe) (w 0x36c41568a2b0092 0xc7418d830d0ee2 0x36a40108263052e 0x1d02026c41d05a6))) (q (q (w 0x1fe63785d10832 0x2363d787c3064d 0x1232051c587027d 0x72c51d40a58aea) (w 0x4fe31184e081a3 0x1ce20a2c14b02b9 0x137c25840418082 0x13240ae4147892a)) (q (w 0x54e2a68b428297 0x55e3038649101d 0x2e6a0acc6991805 0x41c5cd415b91a6) (w 0x434572415b82b6 0x5e653c8a8a82ef 0xcba0c2c7ad1719 0x6de23e847305e2)))) (q (q (q (w 0x24a20f0c00b19c1 0x14cc43a85230022 0x1a642c489d083eb 0x78600881e084bb) (w 0x14a4141c53d0381 0x149429b81c0852f 0xb363d887ce858f 0x1cd216ec5750381)) (q (w 0x1cea186c3090c86 0x6342cf431b8c92 0xd5624b89ae865f 0xf3a1b4c70504fd) (w 0x193c095439b911e 0x17c44d344118c92 0x260422689d0883b 0x166221ac7050b12))) (q (q (w 0x282a21cc45d0aa6 0x11763ab86c30e26 0xcec2c681150ef9 0xba4566447d8332) (w 0x135e2c78c968993 0x137e36c86eb0979 0x5da09cc13914d5 0x1e344d744e1876e)) (q (w 0x9141928163043a 0x1cdc2ce8599080a 0x2b5c38a8cf712f2 0x30da283c55d09d6) (w 0x29340c24547876e 0x1cdc5ad8cf6830b 0x15642a787151652 0x3de07b8d6e8aeb))))) (q (q (q (q (w 0x161e20485831505 0x2a922c7c6d30619 0x2ba435945d18db2 0x90c5bf45d78d02) (w 0x281c23183e08487 0x7bc06584c688c7 0xf643c0822d093a 0xf34690860907ae)) (q (w 0x1a0457487a10bae 0x110438a8617044e 0x210c030805f09ce 0x210c27384410226) (w 0x3243e383268197 0xf5c21987b30452 0x157c66c8979166e 0x139c06583fb0936))) (q (q (w 0x1db44e740cb80c2 0x43c59941ef9106 0x8a615f8d6e844f 0x35ba15ec2bd1add) (w 0xb446b742bf8e02 0x76e0ed8d6e85a3 0x772171c2ad05c5 0xab40ef41dd855a)) (q (w 0xf5e4e68d6e83bf 0x35ba1fdcaf11add 0xab4604449d931e 0x157e5c28d6e898f) (w 0x23a2f1c2ad0c3d 0xab463d408f855a 0x17c659c8d6e8bd3 0x35ba0bdc2ad02f5)))) (q (q (q (w 0xab406643b38766 0x17d64d48d6e819b 0x2422016c2ad0059 0x3ac6b74607855a) (w 0x3ee15680fa81d7 0xa620eac1d51add 0xab41b04299855a 0xab6156897486c3)) (q (w 0x7461bf84b303a1 0x852259c4f90b0d 0xc42304c613051e 0x25fc30284151a72) (w 0xc463a786810cfe 0xa4e2b585630525 0x185606f89510575 0x1b6c0f188610b85))) (q (q (w 0x71432386b307be 0x11ac329821306e2 0x18c5348609122a 0xf44353870f051e) (w 0xf7a235c2030c22 0xbda304c21314ce 0x14e40e042f781da 0x2ba468b461f8a4e)) (q (w 0x33743588b8705ce 0x1c546908bed1a0a 0xc8c19281128c5f 0x44e2b1856b0a12) (w 0x1ba43778b5f0bcd 0x16242d286991222 0x11cc4a145098786 0x11cc526836888e7))))))))) (q (q (q (q (q (q (q (q (w 0xda62bc85a717e2 0x16b22f3c70516d1 0x340a2d6c3bd1856 0xb2c3b0463f8b1a) (w 0x2fe434c862506fa 0x134437786eb09a6 0x2b0a165c3bd0e12 0x2f6a1bec4a109e6)) (q (w 0xb3c4204625972a 0x5426c8013020e 0x23ea009c52b0a3e 0xb3e47788f7083a) (w 0x11e1f580470715 0xe2e250838d1816 0xb3a023c4bb008d 0x12f41b884b70716))) (q (q (w 0x43c42884a10672 0x11c25e838f1152 0x269440f83390e1a 0x11cc17584d90aee) (w 0x128427b84b70382 0x4c295851f0a5a 0x207c3868840859f 0x2634203438b8942)) (q (w 0xedc19c84a1008e 0x15dc1c583c5096e 0xb3c243801309ee 0x4e28f852b0382) (w 0x1d5a023c30b0add 0xb3e38287290b06 0xc24107823f1a09 0x75c6c3423f838e)))) (q (q (q (w 0xe2e13d8b2a8673 0x5121e2c60f12bd 0x35aa20ec22f0632 0x107c44144bb838e) (w 0x136c0868bb6897b 0x189c2df42f985f2 0x4c226cc3890cc2 0x183e03584fb021e)) (q (w 0xd26313834907e5 0x24ba21bc5d7086d 0x1d0c3204643938e 0x19607780648ccb) (w 0x199e1ae833b000d 0x7642e382590069 0x1d84187866684b3 0x5c47546678eca))) (q (q (w 0x317446a467391f2 0x132c33c87151a1a 0x359c47588f111f6 0x132e25084931086) (w 0x3f409881b315f9 0x171c0e28d930996 0x1bbc12c84a30c82 0x17bc6d486730dfa)) (q (w 0x1bac2508667073e 0x1bf437782590dca 0x112c1dd85cd06d6 0x18741ff83eb089a) (w 0x140c1f9862b0c4e 0x12dc1c68c250d46 0x199411444cb85aa 0x96426581db0766))))) (q (q (q (q (w 0xffc1dd85cd06d6 0xfac37786f30dfa 0x1a8c28183f30c4e 0x76e1c68c25096e) (w 0x364c2878ca511d9 0x6741a78c550eba 0x12e409884a106ba 0x11c4ab42298a06)) (q (w 0x36a416a822910e6 0x77411586a1038a 0x14dc295842b0b8e 0xe7c31385ef0a72) (w 0x12841e780550a26 0xe341f583f30c3a 0x356425b86a30a06 0x128c0ed81e10dfa))) (q (q (w 0xee01d86ef184a 0x76e433830b11f5 0x1512114c62b1609 0x155c2cf434f883e) (w 0xd4e1a9841c86bb 0x2a1d9c9cb1609 0x1d8449944cb8886 0x14540ba854d0a9e)) (q (w 0x32ac398840b000e 0x83c35a82d50266 0x6a414785b302ba 0xbfc42185031336) (w 0x2082003c56f1b52 0x17bc686800705aa 0x2ea003c02d038a 0x1ad43598cfb0ba6)))) (q (q (q (w 0xa3c2b7820f0612 0x24dc49e8939104e 0x17bc4218007117a 0x25b2003c1c50032) (w 0x225468381750ec2 0x20c44a084e5043e 0x171c003893112ca 0x1bac37282590c82)) (q (w 0x12e422b86a30926 0x10bc25b81b7069e 0x8942228477088e 0xa6437e838d0dde) (w 0x107c0f084750886 0x128401d8c250946 0x87c44a40078766 0x24c44b288311282))) (q (q (w 0x1d5c1a887608177 0x4ce27285991942 0x171c4d781c51a19 0x1944327867d0aa2) (w 0x1ad4359859f0c8e 0x24b4444828f031a 0x2b8c42181331176 0x155c2cc41339b52)) (q (w 0x4cc412881909ca 0x1d5c1a987608267 0x171c6c9802d03ba 0x1ad435986470cf2) (w 0x24dc49e8827051e 0x26d405d8133117a 0xa642f7800706da 0x11dc2218445044a)))))) (q (q (q (q (q (w 0x7842178475088e 0x1bf425c841f069e 0x1bac3728503071a 0x115c35184a10dde) (w 0x128c25b803b036e 0xbba003c3b3184a 0x5c415b88ab0da2 0x24f443789390616)) (q (w 0x1e5a016c8bd126e 0x237420540bb8512 0x6de1858a248267 0xfbc210844303c1) (w 0xe3437e862d132e 0x1a8c25186ef0a06 0x87e01d8c25096e 0xfbc26381bd0995))) (q (q (w 0xa3c52541bd8dde 0x23144b18955105e 0xa6600b80bc84b3 0x1c0de862b160a) (w 0x1a8c2508503071a 0x309425184b70076 0x286a003cd59043e 0xee20f84910532)) (q (w 0x6f643681b71261 0xa3c05d81330d69 0x21dc40b843908da 0x6dc181887310c6) (w 0x11b4678421f944a 0x87c4b2883110f6 0xb44a0421f89ca 0xb1c0de821f005b)))) (q (q (q (w 0xdc01d83eb0776 0x14ac17885048077 0x22a4035838d0a3e 0x140c0038919184a) (w 0x11dc560421f8dfa 0x22540db885e8533 0x61c0cd859d0aae 0xfac028802a85e3)) (q (w 0x21dc05d89da8057 0xc0c184887310c6 0x5f2028ca25036e 0x155c02888950212) (w 0x168c2cc85170a36 0xbc40158457069e 0x6f401684e5065a 0xec0548299058e))) (q (q (w 0xdc06a88430a06 0x1874611402b80d6 0xb1c28b834e805b 0xefc2a384d307d6) (w 0xee0358503021e 0xb7c01d81810055 0x1ac0168c0b07ae 0x246461288a9043e)) (q (w 0x1c03286fd0a06 0x6dc4b4402b871a 0x354170805190f2 0x302c1eb8443058e) (w 0xac1c680650a06 0xb1c028417d800e 0x7ec119814880a3 0x63c1ae41499442))))) (q (q (q (q (w 0x1f340a480588303 0x25ac39181811126 0x111c224882f04b2 0x102423b84451436) (w 0x18ac49f887900a2 0x115c0be83ef0bde 0xb460580d507ae 0xec015864300d6)) (q (w 0x246461288a9043e 0x1c03286fd0a06 0xfca01dc2df071a 0x1ac015803b0452) (w 0x24641c68c251152 0xae00385030dfa 0xfcc1f4806b06d5 0x61c1cd8ca68077))) (q (q (w 0x168c27281bc80a3 0x14941df8d7700a2 0xb41f785170a36 0x354032806b0022) (w 0x121c20f84571816 0x189c01d84750912 0x12dc61286fd1232 0x1c1eb83b30056)) (q (w 0x23a016c38d0a06 0xdbc1f7854500f2 0x121c016836b081a 0xac313803b083e) (w 0x1c1eb80651232 0x1bf425b8c250a06 0x197c1c94007871a 0x2722015c545128a)))) (q (q (q (w 0x93c2d1402d800e 0x213442584e5000e 0x9406684d3005a 0xac25185171816) (w 0x107c243848908ea 0xe341f783e908ae 0x219a016c627000e 0x2c7438588fb036e)) (q (w 0x146460580d5019e 0x32b439685450946 0x12fc00b8a1b079e 0xee2cb802d0dfa) (w 0x6da028c0071069 0x1494015405981aa 0x30cc313853700cb 0x31b4028805910b6))) (q (q (w 0xec4258597000e 0x1c426403b800e 0x108a02cc03b00a3 0x9403d40798eee) (w 0x169c1b081b51816 0x1c1c6809100f2 0x1ddc45b84870c4e 0x941b08c0a80f3)) (q (w 0x1e203ac38d00ea 0x1d41b580150772 0x16445b851f0a56 0xb4313838d096e) (w 0x54009884c802b 0x216200ac0070076 0x564e58015000e 0x1b426c88b70a89))))))) (q (q (q (q (q (q (w 0x302c5a982ad0dde 0x5400280fb0c0e 0x189c003838d0dfa 0xdb423a814e802b) (w 0x12dc25281e1098e 0x177a016c627071a 0x201a008c01108ea 0x1c0168c0b01d2)) (q (w 0x5429c85270022 0xd22016c38d0c4e 0x54293802d00ea 0x101a00ac627071a) (w 0x1bbc0f080110be2 0x3dc29c8c0b0a4e 0x542fa8627096e 0x121c015402d871a))) (q (q (w 0xdac200840707d2 0x542fa8627096e 0x12a015c02d071a 0x1272008c01108fe) (w 0xaa01dc5f10dde 0x5401d838d0022 0xaf42e140118c4e 0x93c27285a28057)) (q (w 0x216422b884b109a 0x122428f802d000e 0x10343718c1d0096 0x17d425b86270076) (w 0x128c1c680150a2e 0x1aec015402d8022 0x12c371802d0e22 0x17d425b803b081a)))) (q (q (q (w 0x5400884a31816 0xae37e838d0c4e 0x302c01582bd0d15 0x189c00a80110946) (w 0x2154293824e8023 0x122426e80070b46 0x4422b847f08ea 0xae29d8064802b)) (q (w 0x13f400380151099 0xd6c35e40158022 0x9c1f6844d0d82 0x1f2a016c627071a) (w 0x13f4028403b80aa 0x1144015404b8022 0x14dc0b787630d7a 0x13f4313838d0cbe))) (q (q (w 0x1b8c5b2402b8022 0x15628b8a9a80a3 0x1543ac869310a9 0x33dc42e8cd30ed6) (w 0x191c331884110b6 0x368c34585c30dd2 0xe3425b895d113a 0x217202ac0070c4e)) (q (w 0x16633b869318f2 0xb442e864719ed 0x9c1f6844b1536 0x215402c8cc303ba) (w 0xc2c41a85390a4e 0x12dc425885b0ade 0x542798627071a 0x440038b6d0096))))) (q (q (q (q (w 0x132013c055038a 0x1a9c1e880270056 0x560038841002a 0x546d880071081) (w 0x9e0db8834802b 0xf4400880150a01 0x1a414c40118956 0xae2aa8d18802b)) (q (w 0x1cec39b86a914b9 0xeb452184c2805b 0x3012025c5530cf6 0x2cc453d40558ed2) (w 0x1ffc5ac878516f2 0x16632c8aed0ffa 0x28da032c55d15ad 0x91402c406d86e2))) (q (q (w 0x1cdc67b840505ce 0x166276871512f2 0x2a5a03ac4670ce9 0x11841ed407989f2) (w 0x103c070407b86e6 0x12640a8801b0f0e 0x118464f841b07c2 0x91414f8b5906e6)) (q (w 0x1cdc2ba8cf70756 0x13b42ff854f0ab2 0x1c34373401b8e2a 0x158c2b583fc811f) (w 0x1b243ec85d88123 0x3365a3874b0f5e 0x33e574825f1a51 0x1c34254811709b5)))) (q (q (q (w 0x3a63668c6281c3 0x150c21484250295 0xf406f8cfc81f7 0x12d451f83b10932) (w 0x13a41b98a7300f6 0x227c14f403d88ce 0x52633c87da80f7 0x2dca0a5c0df03a1)) (q (w 0x13b4424414f8c2e 0x5443ca891682a3 0x19e0cd806682df 0x4a6268812909b5) (w 0x1c3c0c486d708d5 0x1f4c095417d8406 0x10ea0c0c7e308e2 0x62610e86830aca))) (q (q (w 0xc841a889e70e89 0x21342ae833104c6 0x20dc19a885d00fa 0x1e3c33686f70666) (w 0x9451b418f9076 0x29ec1888db0804b 0x214c421885700ca 0x1f4426884f0aba)) (q (w 0x36c44f6899a837b 0x841bb874d0d92 0x20ec1ac81bd0d4e 0x217403e884d0aba) (w 0x8640e884f1092 0x1c4c364879b0e89 0x21640e583f90e9a 0xb5c6d882d31336)))))) (q (q (q (q (q (w 0x217403e884d0aba 0xd4401086f9109e 0xcd41908263031e 0xccc41b883b0662) (w 0x212c538884c8043 0x25e42a585690aba 0x217419082c3058a 0x216c1998837066a)) (q (w 0x15744bc407d8042 0x6f62838858831f 0x212442988430a0d 0x20dc010885b00fa) (w 0x207419a885d0666 0x19e4595885083a3 0x1c5442b874b0cee 0x1a9c02441e190b6))) (q (q (w 0xb5c42c812303c2 0xb0c5c041e187a2 0x18c2a584a707be 0x20544bc899b10aa) (w 0x17bc22b848308f2 0x19dc35f86c30916 0x1ddc174866317da 0x7840b7885b108e)) (q (w 0x1e3c19a885d0042 0x1c34190832b1076 0x1f442481011096 0x1cda0fdc1d1109a) (w 0x22cc3d089af0606 0x215c4bc856b0ac6 0x214c421816f03f6 0x1c5411c8333106e)))) (q (q (q (w 0x784423885b1092 0x1f46d881d1109a 0x1e3c19a885d0042 0x74640e83211076) (w 0x266c0f0c1cb12bd 0x12430581511b62 0x215a0fdc8490d4e 0xb5c42c81fb03a6)) (q (w 0x272c0de41fb909e 0x21240e881fb109a 0x20dc010885b00fa 0x210c19a833310ba) (w 0x2c5c580402190a6 0x2a4c472407d8b3a 0x1eda0dec857102a 0x33dc47e41d19a26))) (q (q (w 0x40447541fb91f6 0x14d210fc8ed11d2 0x19dc3a54229877a 0x123413f42458d86) (w 0x2492127c70515de 0x96648b88870272 0x25e2131cbb30ec1 0xb6c410427f8aaa)) (q (w 0xc1214cc8ed110a 0xa14fc73b0872 0x17e400142ad8c26 0x31422480a6857b) (w 0x6c4115829b01e6 0x1c47340a780de 0xc2c39d42c391de 0xb4e61888a8858b))))) (q (q (q (q (w 0xf2412584430d89 0x186c3b58d690d1a 0x16943748aa885af 0xcd447642df8b12) (w 0xb9e1738b4685c3 0x1f0415c86d1034d 0x149417541a78482 0x107c00542418a6e)) (q (w 0x5744be80c50a36 0x2e041835706b6 0xd7a0aec29d04b5 0x7ba12dc76b016e) (w 0x10f431d41ef89f2 0x27a40dc821485e3 0x5c40941b98396 0x16240e0430591d6))) (q (q (w 0x14a41da43118b06 0x1c3461d432b8a7a 0xcc627d84e0865b 0x234a17ac4b705e9) (w 0x8d40a04349820e 0xd4e0d084168283 0x9721abc7050a21 0x13ec2a3425d8e06)) (q (w 0xd86382858686bb 0x2462165c5890595 0x1bc17b436b8a06 0xda627b836885ef) (w 0xc7a1b6c72314ad 0x12a40e1431f89c6 0xbbe2fe82ee8387 0x12ca1b7c7690981)))) (q (q (q (w 0x12dc0ad43938e0a 0xe6e27d85ac82b7 0x2ea1d8c63913b1 0x1405340bb8bfa) (w 0xece3058920814f 0x5ca0f8c1f10671 0x18e45ac4173846a 0xed60418990846b)) (q (w 0x34ba09ec1990279 0x99406743b989d2 0x2de05b824e819f 0x1522127c4eb1431) (w 0xeb40c443bb8316 0xeb63028adc8313 0x7fa1e4c64f0d55 0x80c0fc41ff8406))) (q (q (w 0x7f610181fc83f3 0x77a0eec20303b9 0x80c31b41df8406 0xf5e1018634879f) (w 0xb8a1f6c2030c61 0x1a9c32942038406 0x5f6353817c85c7 0xfe618484bb1a09)) (q (w 0x772200c7051491 0x94e2e285bf04a6 0x101e3428d2d0e95 0x206a204c46907bd) (w 0x103637e856f038a 0x2fa213bc27703f1 0xddc4af8a130566 0x8444ef8828881f)))))))) (q (q (q (q (q (q (q (w 0x1bf42e34417842a 0x2a44562850c8843 0x1c2c2e589cb09aa 0x134c56f850c8847) (w 0x108c37587610bc2 0x22a405482690a72 0x1c2c4e581f71462 0xb5458a84c50eda)) (q (w 0x226c0c1847d0682 0x266a211c3470332 0x1a3437485ed03f2 0x175c4d741f997fa) (w 0x323425687828853 0x113c17c44398396 0x5fc36c86e90dd6 0x163405189050306))) (q (q (w 0x28e0ca810d0e0a 0x3020cac09703f9 0x23e2022c0c5008a 0x76c39b42f98eea) (w 0x87c38a8d590a5e 0xbe447d88fd1082 0xbe63b687730b2e 0x10ee00080cb1451)) (q (w 0x266a21ec2fb0f65 0x211c30880c90876 0x2cdc17d87b30f52 0x1d1c09787151a32) (w 0x20dc65a856915ae 0x11263cc885a8877 0x1a9c3a381190876 0x40308a288233)))) (q (q (q (w 0x10f2064c7a90192 0x15a406483cd0e36 0xc1447d8b371332 0x22142b48ad7025e) (w 0x139c308844105aa 0x1d1c08c8843097e 0x245a1e6c1191b4a 0x2e7418b8923002e)) (q (w 0x46200bc2bd0cf2 0xc5e442811985aa 0x15a400b84e711cd 0x5e1e68119062e) (w 0x46628f852b10a9 0x34218bc51f0381 0x10ee42783cd8c92 0x34646908d790225))) (q (q (w 0x22a2089c7151306 0x9ec2238179171a 0x1c24595861d0b5e 0x11d41f54179877a) (w 0x42408288a884f7 0x42630683cc820b 0x20342c48a9711d9 0x249c250884d06c2)) (q (w 0x1bac482443d9256 0x11fe1cb8a3688e3 0x122e269844f0305 0x3e20eec68f03b9) (w 0x5e207cc3890c4e 0xa4012448d9862 0xa630689e8804b 0x336a042c085014d))))) (q (q (q (q (w 0x9c41fe40a78606 0x9c6205864f1a1a 0x405787d303d9 0x192432782710fc6) (w 0x8542e7820c815f 0x2e74696889683db 0x16ac50f874b1326 0x73c2dc420d8e2a)) (q (w 0x110c41941cf8cae 0x110e02e8af484e3 0x126644587050651 0x13ac0e580dd0f05) (w 0x16d41f28b76893b 0x179c28684d287cb 0xfd41c244a38796 0x275c5e387d90bba))) (q (q (w 0x12d4451877f0d9e 0xc043c181c913d6 0x13ac06e8671060e 0xcd447d43078c02) (w 0x1a4c4e786c4870b 0x235c17a8b0e894b 0x265433544a78cbe 0x186c25344a98396)) (q (w 0x2acc41f44a791b2 0x15e410b8c38895b 0x1b5c1a144b38e0a 0x12e625e81c08687) (w 0xcec04244bb86ae 0x70424780a5016e 0x13e444184bd02b6 0x2de2bc84b703de)))) (q (q (q (w 0x19bc0ec83950ba1 0x123e0f784ba872b 0x2960ac80a50381 0xe4e0f783930381) (w 0x1d6c260c7290381 0x6bc32644c380aa 0x132e2958316898f 0x7e42f680531951)) (q (w 0x1ba434689850e06 0x1b0a029c57917fa 0x70424181f98cd2 0x702029c0530786) (w 0x5662f281590a56 0x4d2270c4ff1859 0x216c42488350bc6 0x2400788a889c7))) (q (q (w 0x47c01d8ca88013 0x1a9431983951152 0x1bb4004836f0cd2 0x294c5fa81c30dd6) (w 0x70424187070af2 0x261e9833500aa 0x13842958479062d 0x65604d8194801f)) (q (w 0x70e2788a5f0995 0xc5e28f857f0381 0x7d21b7c5330381 0x11ca1e9c1b314be) (w 0x15f427044798a3e 0x13f423c85a68907 0x11e42be82dc88f3 0x10ac0e042dd8a56)))))) (q (q (q (q (q (w 0x69627b887d034a 0x70223cc0491081 0x1d6c09b8729085a 0x1b745c041378eba) (w 0x16341a38904885b 0xec25144e18e0e 0x288426986f3089a 0x1c1c2c6834709aa)) (q (w 0x23a400188ea8077 0x128e1958866868f 0x12d417f80d501f5 0x22c207dc3711426) (w 0x2640e0445988b2 0x11602280c30112 0x20da04cc0dd0269 0x216a09ac85b157e))) (q (q (w 0x2acc14b44e98a42 0x140e2758d808a03 0x66c12484d70381 0x2b0c2a58b928337) (w 0x23ec249859d0ece 0x221404c89eb0316 0x926281886711da 0x135e41b82db1029)) (q (w 0x1d9c52a83570505 0x27c0e04283896e 0x27e25b87290c8a 0x1bdc1ab8c4d0381) (w 0x141625b876714aa 0x192456e82b31419 0xc6e42d884f0636 0x216a288c977068d)))) (q (q (q (w 0x2f2289c8350132 0xecc47745198202 0x15021d9c8e713e6 0xdb46268583052e) (w 0x97425b81550dee 0xddc0ab41558ece 0xb3c16f81c082af 0x213a16fc68d0ed6)) (q (w 0xdde42b884702ae 0x146e42b8611108d 0x23ba0a7c1e9029d 0x365c473850517a6) (w 0x14862a583bb05aa 0x2ca1d5c3ab163d 0x12dc6d2836d0952 0x14844cd86131336))) (q (q (w 0xa0c42745219336 0xeec4238bd3106a 0x148442080ad0a96 0x13ec5c742839336) (w 0x21041ff83b7088e 0xdb45c989d107da 0x266c25b870f015a 0xfca1b6c7670e0a)) (q (w 0x109403b848107da 0x13ec6cb88210a0a 0x1d9c1ab81c105aa 0x20540d68426884b) (w 0x28741408275106a 0x109442083351902 0x16241dd89fd0382 0x1d9c1ab836d0a96))))) (q (q (q (q (w 0x1c144cd870f0506 0x221416a813484eb 0x91c55f872f04ea 0x75e6d481d7017a) (w 0x11642a8807b0fc5 0x210c1dc88b30756 0x369c4cd8d791b0e 0x1204139427583ae)) (q (w 0x26ac04183570382 0x49c0b3800b0722 0x3944778107021e 0xa645fb81ad00ee) (w 0x75c25b88fb0492 0x9d427d815f1336 0xe24699412785aa 0x22424088ef04e6))) (q (q (w 0x20845568bf700ee 0x13ec4cd88fb0492 0x27f40e083bb05aa 0x49c2a585890b06) (w 0x49e13a815f03ae 0xf945bb83e70185 0x1c44e240c38b6a 0x9a414080c30c46)) (q (w 0x1c1439481730ec2 0x312061c1ad066a 0xf9c66a416786b6 0x1c403488a901c2) (w 0x59c08f84c482e7 0x704044848104e6 0x30e0d683350186 0xcd426284530125)))) (q (q (q (w 0xc3a049c477035a 0x2fc14d8281013e 0x24c31180831592 0x5cc06183ff08ee) (w 0x33141344093835a 0x27e05f80c50ebe 0x36543af82190181 0x1c403488a90556)) (q (w 0x1c619a8705013e 0x188c26784cd172d 0x70422b808900e2 0x152c2c485830b32) (w 0x138c40a81ad0126 0x9d4093884105b6 0x1c60eb84b702be 0x221461380a310cd))) (q (q (w 0xee4563408991f6 0xb5404440938a96 0x2622044c7471572 0x20dc08e803b0dd6) (w 0x24c04488410a1a 0x1c40eb87470e1e 0x434238898a8077 0x1c1416a8885033a)) (q (w 0x22627d87471572 0x1d1c04482d5165d 0x315c0ca8a308113 0x474270889b0306) (w 0xf5423685a28127 0x216c6138093030e 0x2243a38ab9106e 0x163441b40939336))))))) (q (q (q (q (w 0xec04488410126 0x144201dc1d700e2 0x266c156803b1022 0x364451403b848e) (w 0xee01d8da880e3 0xee01d88ed1b56 0x2260f7876d0975 0x13a401d40938076)) (q (w 0x211c2358814813f 0x9a417940a3909e 0x6bc28940bf836a 0xa0405f80a306d2) (w 0x1cac262875d0c46 0x1c1425b8a53066a 0xec3b683570af2 0x24c04f8bf70e5e))) (q (q (w 0x1c3c04982031336 0x311403c40939336 0x24c42b857911ee 0x22442840938076) (w 0x7f2044c03b0126 0x22428c409384f2 0x6bc41a403b8076 0x5bc2748369184e)) (q (w 0xec281876d091e 0xee01d85030a32 0x23bc12e849d0945 0x266c01d81550ece) (w 0xc0c68f408991da 0x84c144840b10ca 0xd9c02f8a090086 0x1f7c3f1880900f6)))) (q (q (w 0x11640b6855102ca 0x168c1dc88b31086 0xbda04fc61308ce 0x25c05c88a903b2) (w 0x4341a081830136 0x27c55c888508fa 0xecc07d846b1042 0x172c25b874711ce)) (w 0x1c0c47681a91af2 0x23ec61388670076 0x25e281899b0112 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(3,125908377215129),(4,348491517900040969106030856349826954952745),(5,77679387575490026620911749),(7,9445818456959444754585),(8,132506520821961),(9,123709488275657),(10,7969925795479465107591),(11,60452120723882431667167285),(13,11602063207604227009053763342465940166698447945774),(16,12819292312),(17,572017632124198943),(18,9002984003701568512133),(19,702645113142550548),(20,4464566958540355608614),(21,4686036006804967399511),(22,37783101295548811599986748),(28,31435318328795583880921095),(29,77077876473532461120921653),(30,153824911881255355326926238597057849344053),(32,3136266277243238670357),(34,539804727765020336780639010951),(35,68723033800733),(36,1013410529593393224),(37,34155991790804699611586639),(38,9372085500763611988040),(40,1148548762098712766),(41,2854842513474000277851872620734457832185118893),(42,1148550411231813822),(43,172884213855163224246728339992456733204500),(44,172884214037719771400784474543111587569730),(50,69825498406943),(51,4868332962466785702914012541493383),(54,9002984003701568602181),(56,48384216309779),(58,4464621033075992436809),(60,8302034750498168823961),(61,8052379082537545988260617381126150),(62,144295842248967034686079606739600608067615),(63,6571800324508520073554724399644681),(64,9003096605238333579460),(66,779209607222534277),(68,42374274409552843957361874766163255349),(70,3910993502291873857566),(71,4503229787094415509675524343267431),(72,123315119551120690450546719),(73,1035919733113798697),(74,144297005627689582487645614026992335765508),(75,23295358739314980132935117801037634410710532005941),(76,562998337637621789),(79,11510719355271211730163029367800263546409350144031),(80,77380661380305078804144288),(82,9445881510652964077758),(83,68723436593172),(85,68724644683836),(86,140204712902839),(87,6277794504944319129871381285964953385900228503935003331469330),(88,59544651532860622279213129),(89,1148557008503029860),(90,9445881521099398504638),(91,633902377990592743962234650777),(93,508963388110790697),(94,1753174),(100,65965048913993410984572846021766619167),(101,2576175541247758888266520236204041),(102,172881721430971722680908198335741566500908),(103,572014334193311791),(104,4612172464368526991401),(105,959367336615452819),(112,999917328065290387),(113,3099179116718851145732),(114,549710364621833915466157047953),(116,68727731560493),(117,117107988676660),(121,779206857906569349),(122,117108525670534),(123,117108525670452),(124,8892362086603686486152),(125,5111721881338268821699788123340885),(128,123703179010133),(129,117108257234996),(130,87421443301508),(132,4612231016111485132841),(133,31435318328795581733175303),(137,314474553079777631188394983455),(140,123709354000536),(141,8191327264457543114887),(144,42373807876991340754220011889366286470),(145,8301998720051278184569),(146,42374213577169033840686215347250528304),(148,9076798001593970114713),(149,6571758233337705072125144948351046),(150,88859885123836129285840932),(151,17046528094),(153,170159961016932527433623635295714264170542),(154,1148536112681025566),(155,348491517859476150805311159210568207147172),(156,38388007003771790615396383),(158,67101913865684573723173006),(159,69823436044574058253271172),(160,986391135013683357),(162,465521675725584822268471689356),(163,53332153114644),(164,1416251145350923403467188999768873572403527712),(165,454911946580729861),(167,4464575976734726627335),(168,954846692007157833),(169,436899197540294678),(171,563012082606973001),(172,77380661380308377943056574),(173,8523395679932774555780),(174,8892393596405767504012),(182,436897547735785503),(184,238715522013962260),(185,8191322753160126275721),(186,105014904504479),(187,7969961827575153287321),(188,628946084029577262529404018834),(189,1139494275454263349),(190,567013112168108029847265419281),(192,83818033499225493396227565390698338531907300030431248),(194,574474001996506921287833665669),(196,4686036001306402545743),(199,572025878662856735),(201,1085491220154228889),(205,631411082262823192958776557713),(207,623994323909329235074650570885),(210,77379997225455333127299232),(211,20605184127606238906142329319758987284),(213,797212457570738214),(219,68723033743380),(220,727940178934704265738620092457),(221,218259904036963),(222,72541157635654984647057449),(223,139103322169497),(224,14631420108),(225,9445818456958974992544),(230,454917443333464069),(231,4612154448320548741165),(232,122106119953543011462660140),(233,69827377897573),(234,4888650045273899197649841059971124),(237,1135007172124975157),(238,42207877501359258044382718646785843241),(239,1026915284113858601),(240,31435797948646749223952425),(242,572025875709927444),(245,32038674249289998237229062),(246,3800349061148741763080),(248,4464616519029595217992),(249,1040457422434017446),(250,15101182109),(252,77380144857950869467300013),(253,139654889652332),(255,1035927981061619753),(256,9335137994714465665188),(257,1116992773346992169),(258,633901471333153050184327233708),(259,1148550411634647206),(262,172884213733463819398723349341585698930732),(267,9408852906269715611783),(269,69827377619015),(270,69827377635407),(271,963886880704634976),(274,623995533130310267332200071364),(275,8523364153085175996551),(276,9408879932815282159817),(278,468430990793498671),(280,9408924972660920082594),(282,277331515718263861816842534956),(283,103915527094429),(285,4686017992406457950253),(287,38388006927186405009727526),(288,9335020892328396644514),(289,38387859393793699971702821),(290,633898146602546530435076145214),(291,1884262),(293,1148550411634221218),(294,2656506796896321347588),(295,4612231007314318565408),(296,1153061709118423223),(297,604184865318429929678664278057),(298,12282216478),(299,7342272564081059201032),(300,5152256986356302003794390393880642),(301,77077913177849636404347040),(302,9445881522747994726607),(304,65289410570969868984828037),(305,5172633493308243056726681073467526),(308,102266460979345),(310,68010121102123462600966301),(311,70126147069782688925884552),(312,9445818463005751959728),(315,860287595594170409),(317,72845750557576887375790216),(318,4503229787093308596941964618891398),(319,572025878663061566),(325,9408947495607328972962),(329,314468810017930061362114166815),(330,4949472509843348838667799039115412),(331,16980230301),(332,8264961087025143750744),(335,2535581004225035443396719472394269),(342,544997683157966889),(344,9408947495606255190178),(350,544997684231725141),(351,16443416628),(352,1148541614467260563),(353,959366786456518728),(354,68726724927517),(355,16980287694),(356,9371909846632638382112),(357,9408879927867479810249),(358,2150183033198864486649485104529412),(359,1153061708313092311),(360,12282175540),(361,8523364146484884848772),(363,77077913371533560258298018),(364,572025878663061551),(366,9445881507353623863456),(367,9408924972660920344780),(368,140202766491744),(369,5030641765659958136233992359583761),(371,69826370838587),(372,132503634845858),(373,8043748802220925706402),(375,508963389318750249),(376,33854018585813373099032620),(378,1139543212245459132),(380,141302345416886),(381,563017031214342189),(382,9224227823600260079773),(386,139102583701625),(387,11053788212023427930922509269106388303815192584198),(390,563017027187785773),(392,140202699579596),(393,1080990364607651945),(394,8301967182756440096913),(395,1013432526000717983),(397,623990694179868854758224338997),(399,3837359664329499680776),(404,9408979023553701060770),(405,139102046830749),(406,7932924208294592167999),(407,436900846270406673),(408,968387732828315801),(411,5192925804921125558695575288037535),(412,8322211925),(414,549710363957796167558068674705),(415,140203907473567),(417,1153061708783010014),(418,495453140528439334),(419,963886880704634984),(420,118207768879236),(422,8389091381),(423,1135030266031120540),(425,1085478021786378375),(426,2150145892881844370974055009206316),(428,954846692007223385),(430,7933032307332046069895),(432,9408875425917187055816),(433,1080933736537448515),(434,8227711776020429946953),(435,7423673909982550660257605707481129),(436,9445881507353758081184),(437,9002970490153102155909),(439,123709689544861),(443,8855464086056989597781),(446,1148536116775346377),(448,11953868503918762827780),(449,11953940561512800755716),(450,140204645539964),(453,76775645023141755612676297),(457,77077507516134643631456409),(458,1130529414310109317),(460,954875284611965060),(461,8523364150336397279385),(462,1026937276964839556),(468,76472491149954224238117023),(469,34155954870290005618925575),(470,563016481458921508),(471,262474421489161483201370275844),(472,33853944789819433645621292),(474,7859105695256080875653),(476,508960090515742793),(477,4464548966684317442077),(480,8560329705973458854023),(482,3726638666390681493540),(483,8523368657784918974599),(484,6571810230749138753111928661917745),(485,1035941177416278150),(486,4612194982366663843881),(487,9150666052578913615913),(489,77380144799408473028927641),(491,9150666052579047833641),(494,5172618633494152180603390147264674),(497,67792777977971357927183570232320557122),(502,9150666052579048063017),(507,468430990793383983),(508,38388006927186405009727496),(509,7932919676104843591732),(510,15053020595190753755202),(512,9408924963310440538269),(513,1144037465621373086),(514,4612235510914550005837),(515,4686022491058282971183),(516,31435650374687562276151304),(517,309519165997544756919495245870),(518,69219342060633318127796277),(519,309516445619334249520724254773),(520,53836269410296945255806750403630538822),(522,2576145825548438615441329004773407),(523,20771459326489643627523600256302448648),(525,436897547534540832),(526,52291945368091361583186060),(528,8707894651364685938852),(529,347126400220962830370236260414697363447958),(532,1416263396679247620856343973083611479396532268),(534,9076901588234025484359),(536,468412297619251205),(537,4612194969170645196841),(538,77380661434343326463181007),(539,1416267481563174156626793712776967084910854202),(540,299612623073555769618189426729),(541,68914380091244353469980713),(542,5172583969057063043736360574435412),(543,7933005284632488460420),(544,4685981949864469717065),(545,2271892336428547960621492194058247),(548,684615321202122836),(551,126457260597391),(554,9076883578784258318534),(556,436897547668758559),(558,5192928282312693481392688195829885),(561,309521886228275898317894393864),(565,609135714796201053749636309009),(569,123709689569481),(572,1013393487163162696),(575,73752924578173869939130501),(577,77380661308240887159578777),(581,4665503919507254166315983365726358),(582,628946084029577262529404018841),(588,9408979020804116897954),(590,36573732722541318520512541),(593,139102046830620),(594,633902378027490730761478856880),(595,77380587593332083373277346),(596,36573843421020160629579817),(598,1148557009375469783),(601,631418941572179510276503748808),(603,163),(604,9408852907369227206809),(606,1148541614467686553),(608,140204578554060),(609,633902378211998708843492769982),(610,633902377990552206066352316566),(611,77379554345950134381330589),(612,77077913177855133291372701),(613,15101239502),(617,999917878962077846),(619,5829855753607999922264),(620,9003096601389707141321),(623,1130522268021588116),(625,9298113862042724794421),(628,15100739708),(640,1148557009375387805),(641,123153423212629),(643,314474553374939047716318625823),(644,9408884439713444389047),(645,42205057904710582898690752846672527432),(647,4685981958661636603974),(649,9297861658260273799221),(653,1080973871933235305),(654,5152341173534668555024111376777366),(664,1130522268155822230),(671,34155954829757059686801476),(687,968391031362986036),(694,544988886930702356),(695,68723503702052),(696,2555846082063747991168796903096350),(698,1416267479901497172647813991280827648346472514),(711,563017029201076269),(712,68912756696696125531791401),(713,1490996),(717,901254202544546666159089745940),(720,33853944789817235360546820),(729,534850851397385166723711402130),(731,9076811516241478590662),(733,1013428127954034847),(734,4464607518428148318249),(740,131401304367238),(753,702645110458195989),(754,1148550411634614491),(756,7379400237759766896661),(757,9408924972109419585698),(761,7933045821429597528223),(762,972894630654926900),(763,463926291520200745),(765,69823399142073764716929186),(772,334877398268874248071790659054409720602632),(775,7933005263191407755399),(778,396363500479750149),(780,70126147083293487807922309),(783,14295875741),(785,118209782145156),(786,4990007617582904262690735348285575),(788,702645113142616117),(791,314474553079809162984198832194),(793,9150634525732254580777),(797,33854018585804027250196524),(799,9408812373322172194969),(802,1148555905367113890),(805,279807395833728110513388732462),(813,13429788193594314162220),(814,37480722248663321169739820),(824,396363500479750164),(835,13503521126143398363182),(842,17114325164),(846,4169459609948582707241),(849,7785431311701242953865),(859,74357793311820262300000297),(890,1148550411634647175),(893,9003074085041038721123),(911,1148539963052327036),(926,13429734148748914237484),(928,11953868503918762827785),(942,1153061708313116862),(943,113260906135695),(957,1751936540138848260),(960,1787965337157812228),(961,396363500009848852),(962,1751958533056086060),(963,1823994134176776196),(964,3984965149813753159748),(968,262470492295739760873408970758),(976,572024230469156911),(977,3318049),(978,3350817),(981,30830043577577798159613956),(983,1769972931565568044),(985,1783483730447679532),(986,14499618272979467206722),(987,1819512527466643500),(988,1842030525603495980),(992,37480611392548597035008028),(1000,3219781),(1001,3252549),(1002,3318085),(1006,5192866378963167584043198968291488),(1007,14942340130748496445506),(1009,14610298737421724516418),(1012,3837206520499544596488),(1013,3318097),(1017,3187055),(1019,562979093835259945),(1024,4685981958111478079561),(1025,7969930299079091871753),(1033,139102583947446),(1041,567041827846159105529970335794),(1046,139103321653332),(1052,15089819494550180372486),(1055,16980385998),(1057,67),(1074,37783470270965980770877486),(1076,3837377668281373466665),(1087,4685936915517530628169),(1088,572024230469034015),(1093,1148557009375502524),(1102,1085493418036633764),(1103,14647097636781151133702),(1104,8892371098750474723463),(1108,9798992004),(1109,2150098844208105591415721020260358),(1111,1008928926306238620),(1113,4612194973569497276489),(1116,1148541614467752086),(1120,968374537145335967),(1121,1013428126947205273),(1132,1139543212245262498),(1146,4169401059855898959945),(1155,553991138517237782),(1162,4464621031974131597329),(1187,563005482785480745),(1197,1148538315999994054),(1199,3837377679278167629860),(1203,1085494519158989007),(1207,954873080286290009),(1208,3800466180030908219465),(1209,1008923976489967705),(1212,69827377741886),(1213,544987237797502998),(1214,7637744766371566289032),(1217,572025879736934462),(1218,1153061708313116883),(1219,9076784491345179041942),(1225,495453140528439366),(1229,40),(1233,117111814070405),(1234,8523409190731657134287),(1239,262470492037476332793191841836),(1241,454896551270432809),(1243,8560262140434176327816),(1244,1026904286313717869),(1246,119688268305291162239385660),(1248,1010193228122421062065237721154),(1249,4464548966684451979286),(1257,900803498021822473),(1258,32039670540121858879045636),(1259,2150190453584585897409895756611588),(1262,11990861078954968186946),(1263,563007134804353069),(1264,29140346839060),(1269,396363501956145181),(1271,1153025970023956541),(1272,1153025970023145505),(1273,1080989267109322861),(1274,572010484829167686),(1276,37480611401557445557133340),(1278,4169401061505165942801),(1279,40878426359450087458611458900663386260),(1281,16845873277),(1282,1026930678417760325),(1283,68727664648261),(1284,34155733468820477919436808),(1286,563009332955488276),(1288,8389287996),(1289,562998337637744700),(1290,3247009800328159985684),(1291,69825297104947),(1295,314470321470415540720478142508),(1298,68723503702036),(1303,999917329071923353),(1305,633902075796053850299794325710),(1306,70125667467947571225600133),(1307,9002984003701568995476),(1308,262463237855265752723526688774),(1309,563009334029361188),(1312,9445872513900345131069),(1314,33249297426088779860983830),(1315,572024230469492830),(1318,1040455223679312073),(1319,9076770979995400183955),(1320,972895730301067411),(1321,1148555359034204343),(1325,31435871776160389450506278),(1333,8523849788),(1334,4464575988282216226838),(1335,4990022472863264745527480802885670),(1337,436895898602676297),(1338,1035937873579024425),(1341,69825498669118),(1344,34155733468820477919436817),(1346,4058752127208035786790),(1351,572010484895834141),(1352,8191322758108935544991),(1353,1080947483116707881),(1354,9076798001594171441305),(1356,2150098844208105591414070947512326),(1358,3800452665933491224649),(1359,633902378211998707192077582498),(1360,56221028077815803021459592),(1361,1080973869852729385),(1363,436899197539844127),(1365,9482347116149087568012),(1366,100066362884112),(1367,307042076661112988414421516332),(1368,50033685340180),(1369,1148557009375387855),(1370,9445881522746920779935),(1372,12818825246),(1373,486445391383175204),(1380,62871559003799854209179781),(1384,9445818437715709108369),(1385,572019281996062790),(1392,1010196855527141268650463993922),(1396,69827176046639),(1397,5906276419),(1398,572010484896227401),(1399,9408924967162288111778),(1401,307042983687519092713074475052),(1402,33853833920188962826453008),(1404,1040453574143418569),(1407,9076798001594171465878),(1409,7268503610982702424105),(1412,9408979020803647135934),(1413,8389009453),(1414,8892267476372868399240),(1416,468430992873758767),(1417,8523395679932775022742),(1418,1148550411634589886),(1419,3579064710502470123551),(1420,72846340893926240267346056),(1421,120),(1423,34155733468820477919436807),(1424,141299458998384),(1425,37480832969660160073408558),(1426,631423777164660360175984369734),(1427,141295700902000),(1428,38388006927205648610959430),(1429,1071983720276877513),(1430,9408924972110828986569),(1431,1004420926618451998),(1433,1040449725718405270),(1435,69827377741871),(1437,9408924949568290160800),(1440,100067437314064),(1442,572024229395554366),(1443,69826370846779),(1444,5111771402567281864138860839272596),(1446,15436537958),(1448,40546159957512831582515614891845533829),(1451,77078097884006441846825117),(1456,8389353532),(1457,8892375605650314944687),(1459,7969961829224622252167),(1461,50033685340228),(1466,77380587633871627650302125),(1467,1148538315932745878),(1469,119688342092277903713206338),(1470,4612194982366664065072),(1473,37783101295547712558243908),(1475,8389492827),(1476,74356907868128919269482655),(1479,574473094970082798742581878982),(1483,7969916788280344584325),(1485,69823657410009289765077124),(1486,69827377872990),(1495,68727664451613),(1496,5172623582532897679568863211520038),(1499,981886983952621719),(1508,4169450606599229276177),(1510,508963389319012425),(1511,572019281996005438),(1513,3800484189480675614761),(1516,2656412220204165152772),(1517,9076770979996407218326),(1519,69823325301027326650556453),(1526,69827377872958),(1527,3689691127350883926025),(1531,4612194981816908029993),(1534,9445881521099398504670),(1535,1148536116774953113),(1542,9445881514501254660255),(1544,4685981954812338757649),(1545,9076770979996205965462),(1546,9002984002601856114836),(1547,9408879927867479834831),(1549,77380661308242536426627217),(1550,9076798002144061571207),(1552,114905475432536),(1555,68725181423645),(1560,1040449724912705683),(1562,67405584369311056089612424),(1566,65289853509024612403519621),(1572,7932955736241568268438),(1573,1035953266741813289),(1579,1130507972356915350),(1581,69827377405981),(1582,68727664451629),(1583,3579091737048036663313),(1584,4169459613796068098093),(1587,819740899793084437),(1590,1031442526463664276),(1593,1153061705090981983),(1595,1004372544080191591),(1596,572025879535558743),(1598,75564874335441879613825181),(1599,1076422440597127248),(1603,8523364151435908554902),(1606,4464575992129231691817),(1609,4058752127208774099017),(1611,67103020796430335752716433),(1615,4612235505966143651917),(1617,436900846807277597),(1622,1040457422299799716),(1625,2576128491667288936085707345477676),(1627,33249297426092078463115337),(1629,1144037465621381278),(1630,72241545438261959650369609),(1637,4686017983609291030598),(1639,42540468350014889909091586831377022998),(1640,139102516346908),(1641,17114325144),(1642,999917878961954963),(1643,454892702778335252),(1647,4686017978111397322825),(1651,14228578388),(1659,8523849836),(1661,2150190453584401461496005454520324),(1666,69827377856572),(1670,68723436593188),(1671,572024229798355023),(1673,68726724976693),(1676,572025879736934494),(1677,508967238012370989),(1678,8275502925988131246486228056948781),(1680,68727664943181),(1684,554003234286264358),(1685,4685981958661636603942),(1687,508960090515767369),(1691,508963938873499696),(1693,4686035993059998187599),(1709,52),(1710,83571340443700),(1716,1148550411634647238),(1718,10470236188),(1723,15033639008),(1724,107),(1726,16107380848),(1728,1835104),(1729,16912687228),(1731,2064508),(1737,2080894),(1739,139100905979932),(1740,14610330271413866733609),(1742,15302320228),(1743,1867876),(1746,13423026248),(1747,1638472),(1748,1966192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570154 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18fc0e08b970531 0x13ec4ad82cb02b6 0xec2818097077a 0xe245c188ee812f) (w 0x239c22b839b06e2 0x160c1dc85990382 0x23ec04b854b0b12 0x184c01d88ed0112)) (q (w 0x22616a899b0a06 0x116c02f83a507bd 0x1e041a687b2812f 0x20d204dc84300e2) (w 0x2b42a583bb052e 0x216c3b3884104ba 0x22409a80890076 0x20c0a08aa08147))) (q (q (w 0x38413788a90382 0x9ba056c1ad02e6 0x1d440e0835f0356 0x1d7c11b80ad0b06) (w 0x1a6434d81e303ee 0xef459581f30c3a 0x211c010831b035a 0x210404f84d7106a)) (q (w 0x172c25b874702be 0x1cbc6bc86130076 0x230204fc99b184e 0x1bac37987610bc2) (w 0x210408e84d309aa 0x1634381870f0a1a 0x2e60448840815b 0x1a642f184230381)))) (q (q (q (w 0x124c3b088c10962 0x2a445bb86eb0de6 0x2b41de80b9023a 0x27c41b858d1572) (w 0x1c0c25b87470146 0x213404485030076 0x215c6be80898112 0xda405b40898112)) (q (w 0x22401d876d0366 0x1c8c5298840813f 0x27c42d809f0112 0x19141ca83768147) (w 0x29411486230d36 0xcd437584c50eba 0x12dc420876d14a6 0x27c04485790076))) (q (q (w 0x266c15680bd0146 0x70201dcd5b1b52 0x2263758729134a 0xa3c48a846b1371) (w 0x1f620d807c813f 0xec474803b19cd 0x13e02780928077 0x72406f84311429)) (q (w 0x28e6b688348127 0x160c1dd81c10a7a 0x2f45848ab30a96 0x36046c383390076) (w 0x1d1c1688d5c815b 0x1d1c19c80bd07f6 0xd7a05bc03b0d4e 0x2e612580b51406))))) (q (q (q (q (w 0x71c2d084590469 0x2d8439d856f0832 0x219a05fc6151426 0x1d1c4428b2f16ae) (w 0x1cf439d40c18e0a 0x166c50640c39426 0x18c0c885a2818b 0x168425a412787b2)) (q (w 0x1e44284135941a 0xf44004407991e2 0x1c3c47d8049053a 0xec3b486a71336) (w 0x55629988348013 0x5966ad853309c5 0x1c143ad87290971 0x59e02a87690af2))) (q (q (w 0x1da43828579153d 0x1d1c0568b2e82df 0x2b601d8d871612 0x24d443883bb1119) (w 0x222c2f187830396 0x2b4280832905aa 0x361c5848ab50a96 0x12dc3a38b27016e)) (q (w 0x140c01d86a71336 0x2fbc2ee40ad8e0a 0x12d436586cf140e 0x84c5d882b30962) (w 0xd344eb8029041e 0x210c12380710126 0xec58a8d791336 0x2b438285031ab6)))) (q (q (q (w 0x12d41ec8134832b 0x83c10980bf0566 0x24c1a689d70052 0x23c4597813580e2) (w 0x152c2cc88431af2 0x1a9c09a8b4c8357 0x9544cd88430076 0x35e435387470356)) (q (w 0x266c2cc803b0b1a 0x16740c380b90a96 0xec3b5854b096e 0x2b40ca8d811ab6) (w 0xcd425140b98a06 0x2acc24c80b3093a 0x2dc01d899b096e 0x14f41dd88668167))) (q (q (w 0x160c0e083351572 0x2acc3a380b30a96 0xb84059c03b070a 0x5720cac0b9016f) (w 0x7144108663010e 0xa4107818d11de 0xd3409a89d70b46 0x35e435388f10126)) (q (w 0x219c18c807115d6 0x17c3c84093984e 0x15441ed8609026b 0x16641cf88e70ab6) (w 0x1ba422b8129165a 0x1a345fe845d130a 0x2ae414e88410126 0x1c43b5833515de)))))) (q (q (q (q (q (w 0xec4cd84b70e8e 0x24e6ad8d790e0a 0x115c34a828b03f1 0x1c1401d84b70b32) (w 0x7043aa87530a96 0x360404985830b12 0x24e05c8503032a 0x2e610386f504ed)) (q (w 0x24e00180930179 0xc05e80b30159 0x2cc184856e8167 0x36046ad899b038e) (w 0x1da426140938126 0x1e2059c5790e0a 0x1d6c3ae86eb0d1a 0x6562bc87050ed2))) (q (q (w 0x5bc3ae868d0011 0xec3b484b71612 0xec25683850af2 0x12b425e81648013) (w 0xc05e803b0166 0x59c42741658126 0x13641cf85bd0b56 0x137425984d1032a)) (q (w 0x1b6437486eb02ca 0x2cc3ad86770d1a 0x266c3b480550eba 0xec05e85790e0a) (w 0xe4a02ac0930006 0x1da425e81b306d2 0x59e19a820282cb 0x266c01d870f02ca)))) (q (q (q (w 0x13e425e808882df 0x59c3b4857917fa 0x266c01d870f02de 0x2f402a8d5b0113) (w 0x91a02ac0930006 0x1302049c99b0c02 0x17ac6b480b50896 0x239c477876b162a)) (q (w 0x2d611888ef0172 0x17bc01d84b70126 0x266c02a860d0c2e 0x59e33082de80ab) (w 0x210405f81a913dd 0x12dc43380c10ed6 0x154142803b0d4e 0x8420b7c8431336))) (q (q (w 0x227c5a689d700ba 0x31406180df0566 0x1ecc3c28af50ffa 0x1c4421803b0d4e) (w 0x266c1a680551616 0x1cdc6948b4c80bb 0xacc5f782108187 0x1b3c2588c9f095e)) (q (w 0x1c42ed8d2907ee 0x2cea062c26504be 0x3144158873035a 0x99414380c305fe) (w 0xec0b7805d04be 0x2646bc8055050a 0x117c3ef405d9336 0x63412785a3154e))))) (q (q (q (q (w 0x2fc06287b715ea 0x1a9c25b88f10182 0x210c04c8d790076 0x266c1a680551616) (w 0x2b202ec05d066a 0x10e436a40ad816e 0x30647880b78b56 0xabc06080b71699)) (q (w 0x28ec2b787830e62 0x356c4cd805d0396 0x2f428180ad1b02 0x2f202ec0930006) (w 0x5ba049c003015a 0x186c2d884b70462 0x2b601d850300ba 0x26405682310171))) (q (q (w 0x140c04980bd096e 0x17430d80031336 0x59c0ea40ad8076 0x12dc30d80ad0462) (w 0xec05e805d0d1a 0x27c405f40ad8006 0x10042a5888d0b3a 0x21c43b58335162a)) (q (w 0x2de57586a711de 0x1dac35f86211b4d 0x103c0e58a3b0c8e 0xa1425b8099016e) (w 0x24c05e805d0d1a 0xec4cd80550a06 0x36046ad80ad0006 0xec25b80b48127)))) (q (q (q (w 0x183430b85ef00ba 0x2f202ec99b0126 0x2602e81010012 0x1da434685e500a5) (w 0x5940aa40538456 0x356c0448c270166 0x40401d80bd0012 0x14c577400980ba)) (q (w 0x15e4346875d066a 0x15414284b70ed2 0x174080803b017a 0x23a467380098012) (w 0x307413140098012 0x13d42508705152a 0xc4412084d080a7 0x12dc25087050a6e))) (q (q (w 0x14940e0405589e6 0x10d202ec5371566 0x210447d84f50ece 0x305c16340898942) (w 0x211a049c4a109ea 0x13d40ad40ad89de 0x149c29c82ea8167 0x8d468940b5896e)) (q (w 0x2241e540b78446 0x1c1427a8c1d152a 0x2aaa044c0090942 0x2d245db802f0352) (w 0x1d7436c872b09be 0x22a40788bff00a6 0x11341b084d5020e 0x128427a8c1d0796))))))) (q (q (q (q (q (q (w 0x2a02017c705152a 0x23dc473882109de 0xe7c017869501e6 0x307426a81071152) (w 0x113c4cd84a109ea 0x1cbc3828009152a 0xf2c1ff843d0112 0x307454a84ab097e)) (q (w 0x24250870509ea 0x23ec4f986ae805f 0x21434a87610cee 0x36a422b841f0922) (w 0x1cc1f686d907e6 0x154003836b071e 0x22a435b802f06fa 0x135460e810703fe))) (q (q (w 0x1c143878bff09ea 0x21044cd80090942 0x14e37e847e805f 0x2a8c47b83cd11dd) (w 0x3c4029809311f6 0x2be44cd84f502b6 0xbe4208009005e 0x240178a2f0e3d)) (q (w 0x191c37d86d480ab 0x344c18181c51422 0x2266868719054a 0x12ac0958b251a41) (w 0x31fc02840938012 0x14e42a8819f0816 0x1cbc03e818b106a 0x2a4441b405188ce)))) (q (q (q (w 0x136c311859900a2 0x1f5c049839f0746 0x213c37e80890f72 0xf5c4288bf70176) (w 0x35e425087050e1e 0x211c23384331086 0x2a8c0048a2f015a 0x119c2d140519336)) (q (w 0x136c1e1861e8113 0x10ea049c4a10e0a 0x8cc0a240b980a6 0xe5c20683dd05fe) (w 0x12dc25086fd0b5e 0xf3c284861e817b 0x3d4041841d017a 0x24c08f8623022e))) (q (q (w 0x62c0c68835102a 0x1c3c41b8089030e 0x28bc423899b015a 0x2f619a80510012) (w 0x1c5c1058d370ae1 0x1cdc2b785990c9e 0x20d4504830b058a 0x4745488093073e)) (q (w 0x119c02880bd02be 0x35e42508747108e 0x28bc0568843097e 0xcd44cd8aa30012) (w 0x28bc42b802f00aa 0x2e2028c02f0012 0x20d41858a2501aa 0x188c05a831310ae))))) (q (q (q (q (w 0x13cc57c8aff09a2 0x266c250870500a2 0x1540178009145e 0x240178a2f109a) (w 0xf2c31984a4805f 0xd0c167829480a3 0xa74028868d182e 0x3c4029876b0562)) (q (w 0x135460e81071152 0x1c1438784f5152a 0xbc4cd80090942 0x23ba028c841096e) (w 0xd0c33b88f11326 0x41c454876b06d6 0x1344625839f1082 0x2be40088aff183a))) (q (q (w 0x1284382805109e6 0x146004802f1336 0x24017805d1b0d 0x343414389ae80ab) (w 0x2c5c553840903da 0x61c4e98815038a 0x20dc1af8ad102ba 0x20d420083190116)) (q (w 0x1dac4218851175e 0x19a4209829d0472 0x211c25b80ad14ea 0x1c4c39486930382) (w 0xcd41288b150eba 0x1c1402a876b0562 0x24517802f1336 0x15625b80511af2)))) (q (q (q (w 0x2c6409b82ff1449 0x9417580d50062 0x94436c872909be 0x216c3b582b1066a) (w 0x134466a88a9071e 0x154279837d183a 0x12843828051145e 0x12dc004802f00ba)) (q (w 0x23ea017cd5b1b02 0xc6004802f0a5a 0x1464a3852f03b5 0x22a4078805311de) (w 0x128410b88410582 0x24017872f09e2 0xc62c9899b0062 0x1e402ac9a50231))) (q (q (w 0x17627884a1145e 0x4c02e85cb0241 0x22e408b87050b6e 0xbc27884a1042e) (w 0xbe0048031145e 0x3052018c0f11151 0xafc25084f50206 0xbc2a5859c80bb)) (q (w 0x62c433407989de 0x1d1c29c82d5165e 0x16242c181c10012 0x14e441a408b805e) (w 0x22c41b818b0127 0x160c0e0858d00f2 0x3604004802f0b12 0x216a03cc02f0af2)))))) (q (q (q (q (q (w 0x354512408b8a6e 0x70429b8d82815b 0x2401785890b06 0x246c0e58046816b) (w 0xc2c0568c150dfa 0x704250853910d6 0x1e401785890b06 0x23ba023c00909ea)) (q (w 0x14e416a81db128e 0x266c05a8047000e 0x16242c181c10a6e 0x9a023c009005e) (w 0x213c636853901aa 0x704045899b0212 0x211c01785890b06 0x36a40048079008e))) (q (q (w 0x251c1858092804f 0x266c0138011109e 0x1e402388470116 0xbc2c485830382) (w 0xd3c31240278012 0x17d407b80eb087e 0x157c29b8387182a 0xafc02e884709e6)) (q (w 0x242508705004e 0x16242c181c10af2 0x9e25b8079005e 0xbe67b8c5d0469) (w 0x11e3b8831d15a1 0x156438a840f005d 0x47441b402f8a9e 0x23ec59084a680bb)))) (q (q (q (w 0x27542574079896e 0xf8420983a300c2 0x22e1b8839907b6 0x22a049c0271b25) (w 0xce2e085bf0066 0x2d1c176854f0a29 0x197455789d50e3a 0x8241f0837306f2)) (q (w 0xcc2d48bcd0bb6 0x1a7403a8d1b0c8e 0x210c1d586790176 0x91c23385b112de) (w 0x36a437b8d791336 0x24c387899b07ae 0xee2019cd871b4e 0x36a438a8467086e))) (q (q (w 0x1d61a68cf715da 0xb542a5850d011d 0x96468c86790666 0x1d4473891f123a) (w 0x165c38780930066 0xce013896f1086 0x24944ac8bd3129d 0x23bc5028c8c80eb)) (q (w 0xb9c3e0408b91e2 0x2d345e98d9c815b 0x36417389d6816b 0xd1467d8cd7056a) (w 0x19e40e5823b0296 0x2d448f891d1236 0x210c01980750116 0x9c6bc896f1336))))) (q (q (q (q (w 0x1b3c0f485da8067 0x119c2ae859880eb 0x6443d283fc816b 0xa8c1968a168173) (w 0xf42a780b88177 0x172c57685a30b32 0x35e442180b508ce 0x5f4019814d097e)) (q (w 0x266c049896f08ce 0xf1205ecda71b52 0x30647780bf8396 0x134c03d839f163d) (w 0xf42cc854b16f6 0x35e423385cb15da 0x143405a805d097e 0x24c060859705aa))) (q (q (w 0xcc38780bd1086 0x252a03dc96f1336 0x25bc4cd807b017e 0x10a203dcda7017a) (w 0x1b2c24b803d0602 0x5c44f58aed0ce2 0x172c051846701ba 0x35e4019807b1b26)) (q (w 0x25bc4cd8843097e 0xce6d38da9004e 0x9c412284450251 0x1b8437587130642) (w 0x1bdc3a2835f0656 0x2c8418e88d90cbe 0x12dc0d486a711f6 0x29cc3678406807b)))) (q (q (q (w 0x1c5402c802f0036 0x23c40458bd3007a 0x6e42186a71af2 0x1a9c03c84a91b3d) (w 0x4342168080805f 0x23bc323854b0aea 0x33dc02c80fb110a 0xbc3978139081e)) (q (w 0x165c0d4801b0e12 0x35e44b7899b1086 0x210404980330d4e 0xf6c09a83de8037) (w 0xf60e38214805f 0x1a0c1d186c90b79 0x7a410840799a1e 0xb5400d407b80be))) (q (q (w 0x205401080468103 0xbc023c46910b6 0x174269839f0aea 0x1a9c2a5854f0aba) (w 0xbe0f08aed00e2 0xbc02c80470b31 0x6c040850d03c2 0x210c2cb870f0126)) (q (w 0x1a9c6bc896f1336 0x211c6d2801b8066 0xbfc100401b8036 0x23ec017c371038a) (w 0x26425a87830ce2 0xb544338c6711de 0x804427404783c2 0xdc40e282ff0a26)))))))) (q (q (q (q (q (q (q (w 0x178c25a87830ce2 0xcc00d81e1008e 0x248a023c96f1336 0x1e0c338891b005e) (w 0x17a424e8099096a 0xcc00d804710d6 0x1a7200dc96f1336 0xae2017c6810512)) (q (w 0x172019c2b713f2 0x12140e040478222 0x1ddc0e1405988f6 0x13e43bb83d280bb) (w 0xc0c18487b28103 0x2e244d188a88117 0x128438680d316ce 0x261c0e0409389e6))) (q (q (w 0x1bcc0278c488133 0x5d2027c44f1522 0x12dc13440a3896e 0x2fe25b82e8817b) (w 0xbaa060c4b70495 0x12dc5cd40c3896e 0x37625b833c818b 0x2362075c4b70d45)) (q (w 0x12dc2fd40f3896e 0x3de25b826c81eb 0xea207dc4b7066d 0x12dc09e4103896e) (w 0x44625b84c8820f 0x96a072c4b701c9 0x12dc16b411f896e 0x4a625b84c68243)))) (q (q (q (w 0x60a09ac3bd0309 0x3c4029404f809e 0x227403981dc80a7 0x2e3a078c62701f2) (w 0x18841ff845508ea 0x13e08e804e81f3 0x4de0f380cf0425 0x26ba09ec3210915)) (q (w 0x31dc04741458832 0x1a14046408f8cf2 0x54e0a989c082ab 0x1acc208867b13b9) (w 0x180c52d415b8d6a 0x59619f861e82bb 0xb72018c0e70061 0x28e415c40e78eda))) (q (q (w 0xebc0164167856a 0x149400a81c0805b 0x5be23b81c0802b 0x275a0baccfb1365) (w 0x444274185839a 0x13bc6c0418b908e 0x67e11e8c60832b 0x6ae33f85590e91)) (q (w 0xccc1af82ff14d5 0xa243f487a0835b 0x2c6c00d8848836b 0x136c1e182c6839b) (w 0x34ba0eac4a10e12 0x215c0ea81d78a96 0xf4458d8617039a 0x213442d8195023a))))) (q (q (q (q (w 0x20da0eacb1b1336 0x21040ea80b5816a 0x217442d817b1096 0x215c58d8195109a) (w 0x5f442741d590a2 0x185c549881516fa 0x5f642b84671636 0x1e7c05e82e50f5d)) (q (w 0x61c0af8191035a 0x5f442080b50152 0x316c17d87790112 0x1c3c0ea872f0e2a) (w 0x213442e802f10a6 0x215c58d81951336 0x6840eb804e805f 0xf44400884b0b96))) (q (q (w 0x19e40de88410042 0x21340ca885d005e 0x215c58d899b0c2e 0x215c42e8195016a) (w 0x29b2017cb1b109a 0x2d61d38b1b199e 0xa7c38982890249 0x1ed2092c30b175e)) (q (w 0x1fcc3cf83670c9e 0xe84095417d8f3a 0x1e7c3e8817d07ea 0x6442ab8d2e82fb) (w 0x27c6698089024a 0xf340be88510e06 0x212c233844911ea 0x12ac4218853004e)))) (q (q (q (w 0x215c4cd8b1b0e8e 0xbc0ca803b109a 0x5f658d83d10a36 0x2c441e489df03a1) (w 0x1f7c0ad82cd0fa6 0x761ef801d0fc6 0x177401f820903d5 0x1b24483867d1616)) (q (w 0x34841a686af0d6a 0x14fc1ef801d0c9e 0x23d40be804b074e 0x213442584670892) (w 0x210c28d885710a6 0xbc01d80270956 0x761e88b1b032a 0x2c6c4f082430575))) (q (q (w 0x2b4455402f833e 0xbe33c802e8077 0xfe3b6833b1819 0x2344bc82f117d9) (w 0x5a40b5897882b7 0x26bc1168bec82d3 0x21fc59481e5143e 0x29c1d385ff0312)) (q (w 0x13a400e416b9636 0x20dc08984e882fb 0x210c2cb88410b76 0x2c6c425802710ba) (w 0x15625080548227 0xc540fa419f89e2 0x26ba0d6c837008e 0x2445ce867f1562)))))) (q (q (q (q (q (w 0x1b52048c0a70f72 0x227c0dd809706aa 0x29ac181808b055e 0x1c5417d88810122) (w 0x6b4048c1571166 0x840cf88490a26 0x1cbc04f88151082 0x9c384885d02fa)) (q (w 0x146c421801d1096 0x2c6c429885707a2 0x25e204bc8511336 0x118c0da8cb3011a) (w 0x2c6c38a82fb0196 0x146c421834d014f 0x266c429885707a2 0x2c6c04b817b10b6))) (q (q (w 0xfc34c81188197 0x212442880cb10ba 0x2c6c00e80970202 0x14ac052403f906e) (w 0x7408088490eda 0xfc0af801710ba 0x8442b885107a2 0xfe04b8b1b1082)) (q (w 0x205441b81a3009d 0xbec690854b0526 0x1c544c18d19013e 0x210442e870d0042) (w 0x210c00e884b004e 0x266c429885707a2 0x5f458d803f0b96 0x8b406380ae812f)))) (q (q (q (w 0x19e44c1862f148a 0xaf4220887f02d6 0x20d204fc3a71636 0x31e18580a58a5e) (w 0x20dc2c08b250e6e 0xaf442483a7003a 0x27c42e87070042 0x266c01f817d012e)) (q (w 0xf4428d885710a6 0x32e42088431636 0x2c94057c0af0e69 0xaf42a585610ace) (w 0x2ba080c3a71636 0x32dc365849b0cf6 0x2c6c15e8101153a 0x19f40f38a84815f))) (q (q (w 0x1db405a80ff015e 0x217438380cb018e 0x21244208021013e 0xfc0be8097057a) (w 0xf4428d8843003a 0x2c6c4cd885310ae 0x44c0cf8850807f 0xfc27381511096)) (q (w 0x7658d801d10ae 0xfe475802711f9 0x164204bc5730381 0x341204fc6390c7a) (w 0x187a057c3090cae 0x6c47440c792ce 0x32e0e584168037 0x3fe342832517d9))))) (q (q (q (q (w 0x4063bb81af0385 0x13a089c30511f5 0x16ac0e741578af6 0x118405583da82d7) (w 0x1c542c78cca8157 0xf0c2f9417b9636 0x20d454781c1106e 0x210429d85370a4a)) (q (w 0x734250802710ba 0xf4458d899b0c2e 0x7042f9883682fb 0x128429b8525151e) (w 0x6540be884c833f 0x216c58d84e902fb 0x6b64b3883e8347 0x6b442784a91059))) (q (q (w 0x2c6c4cd8617003a 0x734063801c835b 0x68c62d883507a2 0x21744cd861710a2) (w 0x2fb2063cb1b004e 0x2ba4014826b04ce 0x2bd20ddc7151636 0x1e9c2ae81b918be)) (q (w 0x34340dd87af02b6 0x1a9c063884f0396 0x9c42e8853003a 0x21440d1899b0c2e) (w 0xdba063cb1b09de 0x2d8c09480bf0282 0x212428988410042 0x259c2d7861b0232)))) (q (q (q (w 0x21440d1872f109e 0x31c426801d0eee 0x4043148946817f 0x212208cc99b003a) (w 0x2fc0e5811912be 0x68c58d899b0c2e 0x2fe063884d10a2 0x2fc26e805502a1)) (q (w 0x2c6c42880c7109a 0x20d4138819e80ab 0x210416387710a76 0x73400e865f01e6) (w 0x212c013885d07a2 0x2fe58d899b0c2e 0x1dec20382a702cd 0x14ec3fe871b106a))) (q (q (w 0xdd41bd865b15e6 0x17dc2d5807b1576 0x1e405f884f0396 0x13a40ca884d039a) (w 0x210c00e86a707a2 0x185c013885d10a6 0x212c02a8b1b1336 0x5544bc40bf90b6)) (q (w 0x664027854b173a 0x9c42e8853106e 0x13e42080210b96 0x1b3c24f81850051) (w 0x1f7c67b85150762 0x1edc202816315ea 0x63c2ae807d18be 0x20d41a6804f01fe))))))) (q (q (q (q (q (q (w 0x1a9c1e88c5b00f2 0x266c4298843003a 0x217405f871500aa 0x13e58d884b004e) (w 0x21340808c5b1069 0x217405f801d009e 0x13e58d884b004e 0x53c10a81c90135)) (q (w 0x2b441af89d3050a 0x741e8873705fe 0x2104010871510a6 0x21744cd80550c2e) (w 0x20dc07f8b1b004e 0x1ddc420802102ae 0x734271884d035e 0x741e8804f1092))) (q (q (w 0x266c30b802710ba 0x212c02a85cb1636 0x20d2027c0bf0e5e 0x740808055975e) (w 0x2c6c013885d0e2a 0x2fc0278151032a 0x5f2027cb1b1096 0x216c58d884b035a)) (q (w 0x78c2a58a6e80f3 0x11c19388c10e9a 0x2a3c420870d106e 0x1b3436887870f92) (w 0x59c06d80d70546 0x88c429884302e2 0x13c0e3807b0442 0x734250802710ba)))) (q (q (q (w 0xf4458d899b0c2e 0x21340e68cd11096 0x185c42583d109d2 0x214442d899b1636) (w 0x13a40ca407980f2 0x317203ccb1b00f2 0x217402780790e2a 0x13e58d884b004e)) (q (w 0x270c03181690321 0x1ebc10d831f0f3e 0x31e41a6859d0c76 0x139c16c8c5b0aaa) (w 0x29203ccb1b0c2e 0xc224884918b6 0x2c6c4cd8617009e 0xc2248079109a))) (q (q (w 0x266c0278b1b0c2e 0x1ee00e86a710a6 0x3443238c210d85 0xc22484e7003a) (w 0x2c6c4cd8617009e 0x1f40ac884c80fb 0x3043ae884f0a96 0x1a34090876b19a6)) (q (w 0x212425f801d07a2 0x266c30b804f0006 0x1843d5407d9636 0xfe411f82a700be) (w 0x1c5403d830d0442 0x1124421807d10ba 0x266c30b804f0006 0x1eda02fc8511636))))) (q (q (q (q (w 0x26ba030c2d9069a 0x60405b8063026e 0x1ee58d86171652 0x1ec0e58d0d0419) (w 0x62459487df00c2 0x185c00184e710fe 0xf8a030c3a71636 0x139c1d8812b170e)) (q (w 0x1f5c1d38b1b0006 0x155c093407b8f72 0xf6c1ef85990616 0x1e8c03d84610156) (w 0x185c27388430f6e 0x57203dc3a71636 0x1d7203eca8518e6 0x177433b86cf06ca))) (q (q (w 0x1d6204dc3a7150a 0x1c1c62b8251197a 0x3f404d81e31082 0x743b58cd3016a) (w 0x266c30b804f09ce 0x60204dc05f1636 0x5ac1fc817b00c6 0x21fc0c48b2900c2)) (q (w 0x2c6c30b800309ce 0x26c42e4061874e 0xc224805f00c2 0x214c4cd8617009e) (w 0x2c6c00e86a71086 0x8e2ae8022803b 0x13e1528301056d 0x325a02fca5102f1)))) (q (q (q (w 0x12040b740638b16 0x29602688ee8137 0x18e0cc8063052d 0x1f5406683f50705) (w 0x22a2055c7b7011a 0x34a43a440b59592 0xea05bc68503ce 0x2d201dc679005e)) (q (w 0x2d60d082a106a6 0x11205fc1c50841 0x11656488a900d2 0x3172034c4890169) (w 0x148c07b40b581d2 0x23ac00988e88183 0xd8c1498a468027 0x17e44c18d2105f6))) (q (q (w 0x31e38a8b1b0d4e 0x2cca02fc3bd00bd 0x312c44688ef023a 0x343404640cd8c1a) (w 0x152c0e581bb12f2 0x4740498aff10e2 0x2d143ef40938e1a 0x2343db865514f6)) (q (w 0x72c0dd80d11a1a 0x1c54049888d01d3 0x23ba049cb1b019a 0x33438a809301d2) (w 0x29ec0a240939636 0x23468785f71576 0x6ec0578d0d02b6 0x1722066c7150396)))))) (q (q (q (q (q (w 0x152c0c180e100d2 0x2cac1e08677173a 0x66408e83bd0b5e 0x94a034c6270666) (w 0x32b42d7861d146a 0x1fdc36682fa81d3 0x4443958c7c81e7 0x11604d804481ef)) (q (w 0x2f439582a905f9 0x149c19d80d3008a 0x7423c8b1a808b 0x9c026884081a7) (w 0x3f642d801d1636 0x40609d811504f9 0x12658d801d0091 0x34e42686a701a5))) (q (q (w 0x20da088c3390891 0x17c428808f018e 0x1c5401081d3109e 0x1a9c00e884710a6) (w 0x9c42e899b0c26 0x13dc02484e91636 0x210400e8847109a 0x1bf41c680e88093)) (q (w 0x424427851f08e6 0x266c27e80d310ae 0x124091884b0222 0x213400e88471636) (w 0x6d4401822c80bf 0x1c540638983011a 0x11cc079861310a6 0x213c1c6834d0a3e)))) (q (q (q (w 0x44406988570212 0x48c27e899b1096 0x744238b1b0092 0x17e02f8851109a) (w 0x217407381af00a9 0x74423812300be 0x1244258111109a 0xc2c41186cd1636)) (q (w 0x217407381af106a 0x424427838d00be 0x266c27e80d310ae 0x124091884b0222) (w 0x74423884d1636 0x87419782908093 0x1e143dd863b025a 0x2bc0dd87af0f4e))) (q (q (w 0x2e7442981cb1a1a 0x266c30680490aba 0x45c05d40559636 0x8444548cd703c6) (w 0xe043a08019003e 0x19542ae80550bee 0x12840688b670126 0x211c42184ab09e6)) (q (w 0x1f5c0248c5b003a 0x343442981bb0f72 0x213c30680af0396 0x2c6c013885d1336) (w 0x212428380cc8033 0x12442988430032 0x266c427802710ba 0x6642588411636))))) (q (q (q (q (w 0x7e013801d0099 0x66425801901f9 0x83c10880cf0885 0xacc06f809513ae) (w 0x210c3008d0f00ae 0x1c5439b834d10a6 0x21744cd8071016a 0x1241ac884b004e)) (q (w 0x211c00c80111092 0x13658d8857003a 0x13442880691081 0x316c2838835106e) (w 0x4442488531086 0x215c00e88470032 0x212c013885d0092 0x7c42540119636))) (q (q (w 0x2104008885b1636 0x214c02a80cc8023 0x444024899b1086 0xb2200ccb1b0022) (w 0x6403f8417031a 0x334045815f0fa6 0x214c421874705b2 0x251c0e58d0d097e)) (q (w 0x124272860d0006 0x44088801d1336 0x6342ce40199636 0x2b4441b88150aae) (w 0x6442e876b01ee 0x20d417f88570042 0x12427289470616 0x2c6c00881111336)))) (q (q (q (w 0x327c28540199082 0x155438a86011a76 0x21740f88003092a 0x640c580091092) (w 0x215c008811109ca 0x12458d899b003a 0x5cc30c88a88007 0x7dc22881bd01c2)) (q (w 0x7cc1c58677088e 0x211c1de861d1656 0x9c3538049003a 0x266c58d80030c26) (w 0x1cdc05e89ee8023 0x20dc0cb80dd045e 0x19e4063854b037a 0x840088851148e))) (q (q (w 0x1a9c387872f0ef2 0x74c42787150b2e 0x184c62d883510a6 0x2174024899b0006) (w 0x664208b1b004e 0x14942ca80251869 0x2be40818a51027e 0x13cc25086f901ea)) (q (w 0x1bc4460401f877a 0xa433b81e30bda 0x11c0318a93037a 0xef43868613106e) (w 0x266c424849d106a 0x6442d801f0042 0xc3538b1b004e 0x7442380490b2e))))))))) (q (q (q (q (q (q (q (w 0x16e4354816c804b 0x26cc36686d10e92 0x72c024855d082a 0x2c6c00186131086) (w 0x93410a404d9336 0x69c14680d90052 0x3044192804d0f82 0x942ae8065082a)) (q (w 0x21241ac849d0296 0x211c4298843003e 0x21740248597003a 0x2c6c0018613004e) (w 0x266c0e5801910b6 0x149404d83e8803f 0x2b40ba402589e6 0xd6424e814b0053))) (q (q (w 0xe7c0de80251092 0x19e417785db06e2 0x16ac11d85f715a6 0x213c00f885107da) (w 0x211c42988430e1e 0x21743538049003a 0x2c6c0018613004e 0x7e00c885b1336)) (q (w 0x293c04d8c3d1151 0xe3429280150186 0x56279853718da 0x210c4f58075060d) (w 0xd6442485b110a6 0x214433c81bd002a 0x9c42e86a70022 0x7c4cd80030c26)))) (q (q (q (w 0x212c00c885b0e1a 0x2c6c024801d108e 0x11c0108062804b 0x214433c81bd106e) (w 0x217435380490022 0x2c6c0018613004e 0x6442d801f1336 0x275c6cc803c808f)) (q (w 0x36406f889f17b2 0x8c69581e90076 0x20d4023855d00ca 0x2a400a8849004a) (w 0x444288679037a 0x214c421870d003e 0x1a9c024801d108e 0xc309802710ba))) (q (q (w 0x6442d899b1636 0x442008c8411096 0x2c6c0018011075a 0x89421585be802b) (w 0x18742d7838d0dfa 0x211c5ef8015109e 0x212439786a7003a 0x4444cd8003055a)) (q (w 0xb200acb1b0022 0x35c09287170c9e 0x2ebc0db82c501b6 0x139442988430616) (w 0xac42e87070042 0x184c088801510a2 0xc024899b1636 0xd3408840198022))))) (q (q (q (q (w 0x4ca00fcb1b0022 0x6f42368bc90cfa 0x1a9c4218a93102a 0x20dc0cb80448043) (w 0xab4424801d108e 0x6441a802b10ba 0x2144025801f0042 0x4408884e5002a)) (q (w 0x266c02480030c26 0x58428a40199636 0x1ee44d781530936 0x26ba010c5570b3a) (w 0x1abc1448465170e 0x3cc42988430d62 0x7c02484e50096 0x4408880030c26))) (q (q (w 0x1662012c99b1636 0x19f43dc873315c2 0x3cc4298843004a 0x54428801f09ca) (w 0x266c58d81110006 0x12400880190aae 0x193c4328020804b 0x16a405f820e8043)) (q (w 0x8414482ef03ce 0x7c00c80250c8e 0x2fdc025884f071a 0x214c421801510a2) (w 0x124272801d108e 0x184c07982ad1092 0x266c00881110006 0x172001c8411636)))) (q (q (q (w 0x6fc47d40118366 0x14ac18b800e802b 0x128458940198eee 0x1044bd401d89ea) (w 0x210c58d8507028e 0x27d44798d870aaa 0x26200fc81311d2 0x8627d810d0662)) (q (w 0x35dc4b985571945 0xa012c0031636 0x111465d402b85aa 0x2be41c783eb005b) (w 0x1cc169403d877a 0x11609a82d28083 0x1ac313802d07e1 0x43c2698b1b004e))) (q (q (w 0xb600184fb077e 0x219c0c380d50b65 0xeec27581490066 0x221447485d50d9a) (w 0x2dc68c8a47179e 0x12fc421850f1a56 0x134c2a5812f001a 0xc27d83bf021e)) (q (w 0x36a458d80271336 0x2c6c25f803f07a2 0x23b4003802d11e2 0xd7465d400d8006) (w 0x6a430780ef073a 0x43c2698403000a 0x9c00184fb077e 0x292016c00d1636)))))) (q (q (q (q (q (w 0x145c1b885450bee 0x13ec1e8899b146e 0x2c6c01384030006 0x23ec5908a408067) (w 0x2aec62d8a990c8e 0x210c47788670396 0x1b5c01980d51336 0x4bc298803717b6)) (q (w 0x9c4cd80b7001a 0xefc08784d30a96 0x22bc58d800309f6 0x43c2698403005a) (w 0x9c00184fb077e 0x12fc01f86a71636 0x23ba016c8f11636 0x23c4019c99b0bee))) (q (q (w 0xb41f683ef06e2 0x1c3c03583bf001a 0x2c6c4cd800309f6 0x23ec6cb82f4801b) (w 0x210c44288e90272 0x53400180071636 0x219c2ae83ba805b 0x1c016888511d2)) (q (w 0xd22016cb1b0006 0x11d460983eb00e6 0x28dc30f86d7076e 0xc27d84a10062) (w 0x16c061827a806f 0x14f410a85290656 0x23a409c88fb1646 0xc27d8843006e)))) (q (q (q (w 0x266c44280650d4e 0xc451b40379636 0x127447d88e90df2 0x106401b886718b6) (w 0x17dc55d80b706e2 0x2214477855d0396 0x266c00184fb005a 0x34744eb402d9636)) (q (w 0xec06f80d91072 0x266c06388430776 0x143c02186790046 0x1574523871b1a56) (w 0x1b401940239636 0x23a401880070df2 0x19406388fb0046 0xb46d488f3110a))) (q (q (w 0x12fc01f800309f6 0x23b400688f11636 0xd74595839c801b 0x31428e840308a2) (w 0x13ec002810f044e 0xcaa002c3bd0e12 0x10bc325402381f2 0xc941b88b6b0f12)) (q (w 0x10540ef8035052e 0x20840e580850106 0x36a424689fd11de 0x23ec43380ed0046) (w 0x19427581390776 0x221447688e90aba 0xef4384899b1086 0x10461888a9007a))))) (q (q (q (q (w 0x9c27d800d000a 0x12fc01f80031636 0x2ebc433400d9636 0x8e001800d0102) (w 0x23cc44280c711e1 0x23ec38a80231b52 0xfc001800d037e 0x2c0a016cb1b097e)) (q (w 0x12341cd88ef13e6 0x13ec00a87150046 0x2c6c4cd80270006 0x340168a4d08e6) (w 0xb5458d84bf007e 0x1804478400d8006 0x8e58d899b001a 0x1041f7839111dd))) (q (q (w 0x30c41de80051152 0xc27d80270046 0x266c006860d0bde 0x228402240059636) (w 0x121c2bb81a51466 0x13ec0d981930eee 0x8c01580048047 0x342f786131b52)) (q (w 0x2c6c013899b0006 0x141988296800b 0xd4407d400d8006 0x46c454814302fe) (w 0x1b5c371858516a2 0x3c431380210382 0x13ec58d80271336 0x14198819d021a)))) (q (q (q (w 0xb1c47440238006 0x2c6c0068867093a 0xc00283311336 0xb406688fa805b) (w 0x140af884311de 0x266c011809f0d4e 0xcc4163402d91da 0x2aa019c003000a)) (q (w 0x1b2c3678001080e 0xc1c017804f096a 0x344338c670ada 0x57c25f88430b62) (w 0x36a433c88f3000a 0xcc47484eb07a2 0xa2000cb1b1336 0xdfc24e834505de))) (q (q (w 0x23bc2fb85ab0476 0x23ec01988e90002 0x23cc58d899b1086 0x22a2000cda90cf2) (w 0x98408d80e50202 0x316c68c88670a96 0x36a447888ed0002 0x67408684fb005a)) (q (w 0x12fc01f8003000a 0x15b447440019636 0x3ac09880d511da 0x30c46438b330926) (w 0x67408684fb0002 0x658d8003000a 0x219c00a8c270025 0x12fc00088c30182))))))) (q (q (q (q (q (q (w 0x312a000c003000a 0x266c3098da90046 0x3ac4db400d9636 0x30c41de8c870042) (w 0x13ec2f7800d0e12 0x160018005021a 0xc00282d50001 0x14ec54788668003)) (q (w 0x1658d802711fa 0x36000801b1635 0x23ec0ca88ed000a 0x239c58d8003002a) (w 0x7ea002c8850002 0x1cbc1fc80cb0762 0x3fc03288f3018e 0x15742028c5f11e2))) (q (q (w 0x1438a899b110a 0x2c6c277802711fa 0x812009c00111ce 0x14c00580850c66) (w 0x4c02d81310692 0x3bc33b88211682 0x219c5ce8c5f0352 0xc62d84ef0aba)) (q (w 0x1cbc00088e70e1e 0x23f400280c711ee 0x221458d899b004e 0x23b2009c8f111e6) (w 0x23dc00180130022 0x9c47e8005018e 0x23c447988851636 0x23b404088668023)))) (q (q (q (w 0xc474800d184e 0x4c27a80108027 0x221400280c711ee 0x2c6c01388fd0006) (w 0x2dd2002c8f111e6 0x13541a580a30dc2 0xb1a008c7710916 0x43400080110b16)) (q (w 0xc37c84a1033a 0x4c40588a368023 0xa3c41080670062 0x23dc33c869d050a) (w 0x3429d86f90022 0x5447d819511da 0x2c6c01388fd1336 0x434478800111ce))) (q (q (w 0x460018005033a 0x7041b8825702ed 0x1b5c2938c15146e 0x3bc09889ff00b6) (w 0x23f462d84ef10ce 0x44738b1b004e 0xc002819d021a 0x23da00dc4a10022)) (q (w 0x122c3bb83211306 0x23b4461857b0fba 0x9c47e80010036 0x67408688f11636) (w 0x6e0088003000a 0x23dc2bd813d1305 0x6c006801311da 0x9c47e80010022))))) (q (q (q (q (w 0x67408688f11636 0x23b2002c003000a 0x1427c84f5001a 0x32ec00e40058006) (w 0x13d425087091826 0x6e1e181768023 0x43438489870382 0x2a3c442401d8006)) (q (w 0x219c0188c15003a 0x128429d86f9078e 0x23b40ca800d09ea 0x14001801511f6) (w 0x239c58d802711fa 0xbfc56840158002 0x2c084894711ee 0xd24029806f11de))) (q (q (w 0x208455680ef0022 0x317c27a88670642 0x316c277818f0aba 0x266c0018597001a) (w 0x2c6c01388fd000a 0x221400a800111ce 0x5402e80128017 0x2ca008c0030366)) (q (w 0x23bc029852b012e 0x266c25083cd134a 0xc27c8015000a 0x242009c01111ee) (w 0x23dc00988e909da 0x221400588ed0022 0x142e5899b1086 0x23cc58d802711fa)))) (q (q (q (w 0x2e00a800111ce 0x13d4433801b0c3d 0x23f4002800d18b6 0x2c00a8b1b004e) (w 0x309c433400d8006 0x4c00d88e903ea 0x2c00688ed09f2 0xb540018005002a)) (q (w 0x185c6d240058006 0x266c0018001000a 0x2c6c08980019636 0xdec08580e2800b) (w 0x21a415d86d3054e 0x2e4cd81cb1366 0x26f2006c0a10995 0x1e2008c8430f02))) (q (q (w 0x266c421806118ba 0x63423740138e2a 0x5b416487eb043a 0x334686815f0f6e) (w 0x4c16181cb015e 0xb6413f8555080a 0xc4218d7712e6 0x23ac4798b1b1336)) (q (w 0x1438a87470002 0x1fdc3698cde8027 0x32440287b30d0e 0x2cdc42184e700c2) (w 0x266c4bc8323173a 0x14416140159636 0x642a58885002a 0xc0098777001e)))))) (q (q (q (q (q (w 0x23cc002872f1336 0x3e47b800111d6 0xd3436987f700f5 0x32dc4b8815d04d6) (w 0x23ac47980051336 0xb0c58d89731aee 0x23f4000812111e2 0xc4778007001e)) (q (w 0x1b443fb401391ee 0xd3433b807b1926 0x2ae403e875d03ce 0x23c4009854b0aae) (w 0x23bc16180070242 0x23ac47980051336 0x23dc00788fd0ed6 0x4e00080031aee))) (q (q (w 0x1dc08f80871619 0x115c0c688211682 0x22142ab85990b3a 0xbfc0ed81a902ca) (w 0x1cbc4cd88e7128e 0x23f447b88eb000a 0x25cc0018d77001e 0x5600980011636)) (q (w 0x47c043897d0c3d 0x12ac433800b05fe 0x23dc00788fd11d6 0x6c45a0801512e6) (w 0x32c02d80031042 0x4c0e58d0d11e6 0x1458d899b0002 0x23ac2ab8c5f004a)))) (q (q (q (w 0x2c6c4b980031aee 0x76a005c0150002 0x2c442894702ca 0x14397899b0026) (w 0x2e00788fd11ee 0x2c0d984ff0019 0x23dc00788fd0ed6 0x34bc161400b8006)) (q (w 0x155c58d89730016 0xc00088eb1aee 0x2c002899b0212 0x2e4044400d9636) (w 0x316c2aa81ab080a 0x3e47a88430e2a 0x414083806f0769 0x14e40e0819b013a))) (q (q (w 0xe2009c0030a4e 0x28443278011059a 0x6dc16280d701b6 0x1cbc421886703b6) (w 0xb0c697855311ea 0x14479800b12e6 0xc6bb8b1b0956 0x152c009800111d6)) (q (w 0x3c47e8ab91a5e 0xb0c37e82e31042 0x144cd870f11de 0x35dc00588eb11e6) (w 0x22140008b1b12e6 0x2c0848003001a 0x3658d899b000a 0x147c0e080590905))))) (q (q (q (w 0x5c17c88fd0a56 0xc00088eb1636 0x306c28f8058801f 0xd3405388fd0eda) (w 0xb8c410800f02be 0xb0c00386fd09ce 0x3427f83cd11de 0x1447988eb0016)) (q (w 0x438780031086 0x2c6c1a38b1b1336 0x1600182d50002 0x183430b82d50585) (w 0x144cd8b1b0006 0x1600088ea8007 0x140008003003d 0x2c6c001800911fa))) (w 0x2c6c0018001043e 0xd5b0056 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h27 h58 h59 h64 h92 h96 h110 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570154 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3817,(R u1 Z3 1),(R u1 Z3 1)⟩,Z988,(R u101 Z1890 101),Z2656⟩,⟨⟨(R Z272 u5 5),Z3963,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1171 85),Z2050,Z2815⟩,⟨⟨Z530,Z4081,Z530,Z530⟩,Z1506,Z2263,(R u121 Z2982 121)⟩,⟨Z774,Z1734,Z2418,Z3321⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3902 u27 27),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1044 21),(R u101 Z1934 101),Z2679⟩,⟨⟨Z344,Z3992,Z344,Z344⟩,(R u96 Z1228 96),(R u121 Z2093 121),Z2855⟩,⟨⟨Z559,Z4111,Z559,Z559⟩,Z1553,(R u110 Z2358 110),Z3129⟩,⟨(R u96 Z811 96),Z1770,(R (R Z2460 u64 64) u176 176),Z3471⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3924 u12 12) u27 27),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1081 21),(R Z1983 u167 167),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z403,Z4027,Z403,Z403⟩,(R u92 Z1372 92),Z2188,Z2908⟩,⟨⟨Z654,Z4139,Z654,Z654⟩,Z1595,(R u110 Z2377 110),(R u110 Z3198 110)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1801,Z2589,Z3602⟩⟩,⟨⟨⟨Z157,Z3942,Z157,Z157⟩,(R u21 Z1131 21),Z2022,Z2791⟩,⟨⟨(R Z480 u12 12),Z4049,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u96 (R u92 Z1439 92) 96),Z2226,(R u121 Z2935 121)⟩,⟨⟨Z725,Z4161,Z725,Z725⟩,(R u37 (R u1 Z1666 1) 37),Z2395,Z3263⟩,⟨Z933,(R Z1844 u164 164),Z2639,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,Z995,(R u101 Z1895 101),Z2660⟩,⟨⟨Z288,Z3971,Z288,Z288⟩,Z1189,Z2056,Z2830⟩,⟨⟨Z543,Z4088,Z543,Z543⟩,Z1518,Z2269,(R u121 Z3039 121)⟩,⟨Z779,Z1750,Z2425,Z3327⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3910,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1938 101),Z2686⟩,⟨⟨Z353,Z4004,Z353,Z353⟩,(R u121 Z1274 121),(R u121 Z2106 121),Z2862⟩,⟨⟨(R u92 Z601 92),Z4121,(R u92 Z601 92),(R u92 Z601 92)⟩,(R (R Z1575 u27 27) u32 32),(R u110 Z2365 110),(R u121 Z3143 121)⟩,⟨(R u96 Z815 96),Z1774,Z2488,Z3501⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3929 u12 12),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1103 85),(R u101 Z1988 101),Z2764⟩,⟨⟨(R u1 Z414 1),Z4033,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u92 Z1376 92),(R (R Z2195 u59 59) u171 171),(R u57 Z2923 57)⟩,⟨⟨(R Z669 u69 69),Z4143,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1599,(R u110 Z2381 110),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z897,Z1813,Z2593,Z3611⟩⟩,⟨⟨⟨Z174,Z3948,Z174,Z174⟩,(R u21 Z1141 21),Z2029,Z2795⟩,⟨⟨Z492,(R Z4054 u27 27),Z492,Z492⟩,(R u21 Z1455 21),Z2234,(R u121 Z2939 121)⟩,⟨⟨Z730,Z4165,Z730,Z730⟩,(R u101 (R u65 Z1692 65) 101),Z2401,Z3298⟩,⟨Z946,Z1865,Z2644,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1013 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),Z2664⟩,⟨⟨(R Z298 u69 69),Z3977,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1206 u32 32),Z2061,Z2839⟩,⟨⟨Z548,Z4098,Z548,Z548⟩,(R u96 Z1529 96),(R u37 Z2290 37),Z3099⟩,⟨(R (R Z798 u12 12) u32 32),Z1754,Z2429,Z3385⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3916,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1064 85),(R u37 Z1959 37),Z2695⟩,⟨⟨Z371,Z4016,Z371,Z371⟩,Z1296,(R (R (R Z2140 u46 46) u58 58) u170 170),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z613,Z4131,Z613,Z613⟩,(R u96 Z1584 96),(R u110 Z2369 110),Z3167⟩,⟨(R u96 Z820 96),Z1787,Z2541,Z3519⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3933 u12 12),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1108 85),(R u101 Z1998 101),Z2768⟩,⟨⟨(R u65 Z443 65),Z4038,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 Z1423 92),Z2217,(R u57 Z2927 57)⟩,⟨⟨Z683,Z4148,Z683,Z683⟩,(R u96 (R u92 Z1639 92) 96),Z2386,Z3245⟩,⟨Z903,Z1818,Z2606,Z3633⟩⟩,⟨⟨⟨Z180,Z3953,Z180,Z180⟩,(R u85 Z1156 85),Z2035,Z2802⟩,⟨⟨Z500,(R Z4058 u27 27),Z500,Z500⟩,(R u21 Z1467 21),Z2250,(R u121 Z2943 121)⟩,⟨Z736,Z1712,Z2408,(R u96 Z3305 96)⟩,⟨Z971,Z1869,Z2648,Z3757⟩⟩⟩,⟨⟨⟨⟨Z35,Z3897,Z35,Z35⟩,Z1021,(R u37 Z1911 37),Z2670⟩,⟨⟨Z333,Z3982,Z333,Z333⟩,Z1221,(R u57 Z2074 57),Z2849⟩,⟨⟨Z555,Z4105,Z555,Z555⟩,(R u96 Z1540 96),(R u110 (R u101 Z2310 101) 110),(R u57 Z3112 57)⟩,⟨(R u96 Z806 96),Z1760,(R (R (R Z2456 u46 46) u64 64) u176 176),Z3430⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3920 u12 12),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1076,(R u37 Z1970 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z377 u136 136),Z4022,(R Z377 u136 136),(R Z377 u136 136)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u110 Z2150 110),Z2889⟩,⟨⟨(R Z643 u5 5),Z4135,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u96 Z1588 96),(R u110 Z2373 110),(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1797,(R (R Z2563 u58 58) u178 178),Z3525⟩⟩,⟨⟨⟨Z139,(R Z3937 u12 12),Z139,Z139⟩,(R u85 Z1112 85),Z2016,Z2776⟩,⟨⟨Z469,Z4043,Z469,Z469⟩,(R u92 Z1428 92),Z2221,(R u121 Z2931 121)⟩,⟨⟨(R u110 Z712 110),Z4153,(R u110 Z712 110),(R u110 Z712 110)⟩,(R u96 (R u92 Z1649 92) 96),Z2390,Z3259⟩,⟨Z928,Z1831,(R (R Z2615 u59 59) u179 179),Z3644⟩⟩,⟨⟨⟨Z187,Z3958,Z187,Z187⟩,(R u85 Z1167 85),Z2045,Z2811⟩,⟨⟨Z505,(R Z4062 u27 27),Z505,Z505⟩,(R u85 Z1490 85),Z2256,(R u121 Z2978 121)⟩,⟨Z755,Z1727,Z2414,Z3311⟩,⟨Z983,(R u37 Z1879 37),Z2652,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3818,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,(R u101 Z1891 101),Z2657⟩,⟨⟨Z284,Z3964,Z284,Z284⟩,Z1180,Z2051,Z2823⟩,⟨⟨(R (R Z533 u12 12) u27 27),Z4085,(R (R Z533 u12 12) u27 27),(R (R Z533 u12 12) u27 27)⟩,Z1507,Z2264,(R u121 Z3036 121)⟩,⟨Z775,Z1735,Z2420,Z3322⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3905,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1046 21),(R u101 Z1935 101),Z2680⟩,⟨⟨(R Z348 u69 69),Z3994,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1235,(R u121 Z2096 121),Z2856⟩,⟨⟨Z560,Z4112,Z560,Z560⟩,Z1569,(R u110 Z2359 110),(R u121 Z3132 121)⟩,⟨Z812,Z1771,(R (R (R Z2461 u46 46) u64 64) u176 176),Z3473⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3926 u12 12),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1083 21),(R u101 Z1985 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z404,Z4030,Z404,Z404⟩,(R u92 Z1373 92),(R (R Z2191 u59 59) u171 171),Z2909⟩,⟨⟨Z657,Z4140,Z657,Z657⟩,Z1596,(R u110 Z2378 110),(R u110 Z3204 110)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1808,Z2590,Z3608⟩⟩,⟨⟨⟨Z160,Z3943,Z160,Z160⟩,(R u21 Z1132 21),Z2023,Z2792⟩,⟨⟨(R Z481 u12 12),(R Z4051 u27 27),(R Z481 u12 12),(R Z481 u12 12)⟩,(R u92 Z1444 92),Z2228,(R u121 Z2936 121)⟩,⟨⟨Z727,Z4162,Z727,Z727⟩,(R u37 (R u1 Z1672 1) 37),Z2398,Z3292⟩,⟨Z936,Z1845,Z2641,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1001,(R u101 Z1896 101),Z2661⟩,⟨⟨Z293,Z3972,Z293,Z293⟩,Z1194,Z2057,Z2832⟩,⟨⟨Z544,Z4090,Z544,Z544⟩,Z1519,Z2274,(R u121 Z3040 121)⟩,⟨Z781,Z1751,Z2426,Z3328⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3911,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1060 85),(R u110 (R u101 Z1939 101) 110),Z2687⟩,⟨⟨Z359,Z4008,Z359,Z359⟩,(R u121 Z1277 121),Z2117,Z2872⟩,⟨⟨(R u92 Z605 92),Z4124,(R u92 Z605 92),(R u92 Z605 92)⟩,(R u96 Z1580 96),(R u110 Z2366 110),(R u121 Z3144 121)⟩,⟨Z816,Z1775,(R u57 Z2490 57),Z3505⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3930 u12 12),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1105 85),(R u101 Z1995 101),Z2765⟩,⟨⟨(R u1 Z420 1),(R Z4034 u27 27),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1384,(R (R Z2196 u59 59) u171 171),(R u57 Z2924 57)⟩,⟨⟨(R Z670 u69 69),Z4144,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u96 (R u92 Z1633 92) 96),Z2382,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z898,Z1814,Z2594,Z3612⟩⟩,⟨⟨⟨Z176,Z3949,Z176,Z176⟩,(R u21 Z1142 21),Z2030,Z2796⟩,⟨⟨Z495,(R Z4055 u27 27),Z495,Z495⟩,(R u21 Z1456 21),Z2235,(R u121 Z2940 121)⟩,⟨⟨Z731,Z4166,Z731,Z731⟩,(R u101 (R u65 Z1698 65) 101),Z2402,(R u96 Z3299 96)⟩,⟨(R Z957 u27 27),Z1866,Z2645,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3872,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1014 u28 28) u148 148),Z1905,Z2665⟩,⟨⟨Z308,Z3978,Z308,Z308⟩,Z1215,Z2064,Z2840⟩,⟨⟨Z550,Z4101,Z550,Z550⟩,(R u96 Z1530 96),(R u37 Z2296 37),Z3105⟩,⟨(R (R Z803 u12 12) u32 32),Z1755,Z2430,Z3412⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3917,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1066 85),(R u37 Z1960 37),Z2697⟩,⟨⟨Z372,Z4017,Z372,Z372⟩,Z1305,(R (R Z2141 u58 58) u170 170),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z618,Z4132,Z618,Z618⟩,(R u96 Z1585 96),(R u110 Z2370 110),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u96 Z822 96),Z1788,Z2547,Z3521⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3934 u12 12),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1109 85),(R u101 Z1999 101),Z2769⟩,⟨⟨Z455,Z4039,Z455,Z455⟩,(R u96 (R u92 Z1425 92) 96),Z2218,(R u57 Z2928 57)⟩,⟨⟨(R (R Z694 u46 46) u142 142),Z4150,(R (R Z694 u46 46) u142 142),(R (R Z694 u46 46) u142 142)⟩,(R u96 Z1642 96),Z2387,Z3247⟩,⟨Z922,Z1819,Z2607,Z3635⟩⟩,⟨⟨⟨Z182,Z3954,Z182,Z182⟩,(R u85 Z1158 85),Z2042,Z2803⟩,⟨⟨Z501,(R Z4059 u27 27),Z501,Z501⟩,(R Z1470 u157 157),Z2251,(R u121 Z2944 121)⟩,⟨Z741,Z1723,Z2409,(R u96 Z3306 96)⟩,⟨Z972,Z1870,Z2649,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3899,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u92 Z1023 92),(R u37 Z1912 37),Z2674⟩,⟨⟨Z334,Z3984,Z334,Z334⟩,(R u96 Z1222 96),(R u57 Z2076 57),Z2850⟩,⟨⟨Z556,Z4106,Z556,Z556⟩,(R u96 Z1541 96),(R u110 (R u101 Z2311 101) 110),(R u57 Z3117 57)⟩,⟨Z808,Z1761,(R (R Z2457 u46 46) u176 176),Z3445⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3921 u12 12),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1077 21),(R u37 Z1971 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z379 u136 136),Z4024,(R Z379 u136 136),(R Z379 u136 136)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u110 Z2161 110),Z2899⟩,⟨⟨Z645,Z4136,Z645,Z645⟩,(R u96 Z1589 96),(R u110 Z2374 110),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1798,(R (R Z2565 u58 58) u178 178),Z3545⟩⟩,⟨⟨⟨Z141,(R Z3938 u12 12),Z141,Z141⟩,Z1128,Z2017,Z2777⟩,⟨⟨Z476,Z4044,Z476,Z476⟩,(R u96 (R u92 Z1431 92) 96),Z2222,(R u121 Z2932 121)⟩,⟨⟨(R u110 Z715 110),Z4155,(R u110 Z715 110),(R u110 Z715 110)⟩,(R u96 (R u92 Z1650 92) 96),Z2391,Z3260⟩,⟨Z929,(R Z1839 u164 164),(R (R Z2616 u59 59) u179 179),Z3645⟩⟩,⟨⟨⟨Z188,Z3959,Z188,Z188⟩,(R u85 Z1168 85),Z2046,Z2812⟩,⟨⟨Z506,(R Z4063 u27 27),Z506,Z506⟩,(R u85 Z1493 85),Z2258,(R u121 Z2979 121)⟩,⟨Z771,Z1728,Z2415,Z3317⟩,⟨Z984,(R u37 Z1885 37),Z2653,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R u65 Z19 65),(R u65 Z19 65)⟩,Z990,(R u101 Z1892 101),Z2658⟩,⟨⟨Z285,(R Z3965 u27 27),Z285,Z285⟩,Z1182,Z2052,Z2824⟩,⟨⟨Z539,Z4086,Z539,Z539⟩,Z1510,Z2265,(R u121 Z3037 121)⟩,⟨Z776,Z1737,Z2421,Z3323⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3908,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1050 21),(R u110 (R u101 Z1936 101) 110),Z2683⟩,⟨⟨(R Z349 u69 69),Z4000,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1242 57),(R u121 Z2100 121),Z2858⟩,⟨⟨Z564,Z4113,Z564,Z564⟩,Z1573,(R u110 Z2361 110),(R u121 Z3137 121)⟩,⟨(R u96 Z813 96),Z1772,(R u110 Z2463 110),Z3475⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3927 u12 12),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1085 21),(R u101 Z1986 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z405,Z4031,Z405,Z405⟩,(R u92 Z1374 92),(R (R Z2193 u59 59) u171 171),Z2910⟩,⟨⟨Z660,Z4141,Z660,Z660⟩,Z1597,(R u110 Z2379 110),Z3206⟩,⟨Z883,Z1809,Z2591,Z3609⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3944,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 Z1133 21),Z2025,Z2793⟩,⟨⟨Z486,(R Z4052 u27 27),Z486,Z486⟩,Z1447,Z2229,(R u121 Z2937 121)⟩,⟨⟨Z728,Z4163,Z728,Z728⟩,(R u37 (R u1 Z1677 1) 37),Z2399,Z3293⟩,⟨Z942,Z1849,Z2642,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1010 u28 28) u148 148),(R u101 Z1898 101),Z2662⟩,⟨⟨(R Z295 u69 69),Z3973,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1195,Z2058,Z2837⟩,⟨⟨Z545,Z4095,Z545,Z545⟩,Z1520,Z2275,(R u121 Z3041 121)⟩,⟨Z786,Z1752,Z2427,Z3351⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3913,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1061 85),(R u110 (R u101 Z1940 101) 110),Z2689⟩,⟨⟨Z360,Z4010,Z360,Z360⟩,Z1288,Z2126,Z2875⟩,⟨⟨(R u92 Z610 92),Z4126,(R u92 Z610 92),(R u92 Z610 92)⟩,(R u96 Z1582 96),(R u110 Z2367 110),(R u121 Z3150 121)⟩,⟨(R u96 Z817 96),Z1782,Z2511,Z3506⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3931 u12 12),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1106 85),(R u101 Z1996 101),Z2766⟩,⟨⟨(R u65 Z434 65),Z4036,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1393,Z2203,(R u57 Z2925 57)⟩,⟨⟨Z671,Z4146,Z671,Z671⟩,(R u96 (R u92 Z1637 92) 96),Z2383,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z899,Z1815,Z2600,Z3613⟩⟩,⟨⟨⟨Z177,Z3951,Z177,Z177⟩,(R u21 Z1144 21),Z2031,Z2797⟩,⟨⟨Z496,(R Z4056 u27 27),Z496,Z496⟩,(R u21 Z1461 21),Z2237,(R u121 Z2941 121)⟩,⟨⟨Z734,Z4167,Z734,Z734⟩,(R u101 (R u65 Z1703 65) 101),Z2404,(R u96 Z3300 96)⟩,⟨(R Z962 u27 27),Z1867,Z2646,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3895 u12 12),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1906 37),Z2666⟩,⟨⟨(R Z323 u5 5),Z3979,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u96 Z1216 96),(R u57 Z2067 57),Z2841⟩,⟨⟨Z551,Z4102,Z551,Z551⟩,Z1536,(R (R Z2299 u46 46) u173 173),(R u57 Z3106 57)⟩,⟨Z804,Z1757,Z2432,Z3424⟩⟩,⟨⟨⟨Z87,(R Z3918 u12 12),Z87,Z87⟩,(R u85 Z1069 85),(R u37 Z1961 37),Z2698⟩,⟨⟨(R Z375 u136 136),(R Z4018 u27 27),(R Z375 u136 136),(R Z375 u136 136)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2143 u46 46) u58 58) u170 170),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z621,Z4133,Z621,Z621⟩,(R u96 Z1586 96),(R u110 Z2371 110),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u96 Z823 96),Z1791,Z2553,Z3522⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3935 u12 12),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1110 85),(R u101 Z2000 101),Z2770⟩,⟨⟨Z459,Z4041,Z459,Z459⟩,(R u96 (R u92 Z1426 92) 96),Z2219,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R (R Z697 u46 46) u142 142),Z4151,(R (R Z697 u46 46) u142 142),(R (R Z697 u46 46) u142 142)⟩,(R u96 (R u92 Z1644 92) 96),Z2388,Z3257⟩,⟨Z924,Z1822,Z2610,Z3639⟩⟩,⟨⟨⟨Z183,Z3955,Z183,Z183⟩,(R u85 Z1159 85),Z2043,Z2804⟩,⟨⟨Z503,(R Z4060 u27 27),Z503,Z503⟩,(R u85 Z1475 85),Z2253,(R u121 Z2945 121)⟩,⟨(R Z748 u143 143),Z1724,Z2411,(R u96 Z3309 96)⟩,⟨Z980,(R u37 Z1873 37),Z2650,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3900,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 Z1026 92),(R u101 Z1932 101),Z2676⟩,⟨⟨Z335,(R Z3985 u27 27),Z335,Z335⟩,(R u96 Z1223 96),(R u57 Z2080 57),Z2852⟩,⟨⟨Z557,Z4107,Z557,Z557⟩,(R u96 Z1542 96),(R u101 Z2313 101),(R u57 Z3118 57)⟩,⟨(R u96 Z809 96),Z1763,(R (R (R Z2458 u46 46) u64 64) u176 176),Z3469⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3922 u12 12),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1078 21),(R u37 Z1972 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z400,Z4025,Z400,Z400⟩,(R u92 Z1328 92),Z2167,Z2906⟩,⟨⟨Z647,Z4137,Z647,Z647⟩,Z1591,(R u110 Z2375 110),(R u110 Z3187 110)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1799,(R (R Z2567 u58 58) u178 178),Z3547⟩⟩,⟨⟨⟨Z147,(R Z3939 u12 12),Z147,Z147⟩,Z1129,Z2019,Z2778⟩,⟨⟨Z478,Z4046,Z478,Z478⟩,(R u96 (R u92 Z1432 92) 96),Z2223,(R u121 Z2933 121)⟩,⟨⟨Z718,Z4158,Z718,Z718⟩,(R u96 (R u92 Z1651 92) 96),Z2392,Z3261⟩,⟨Z930,(R Z1842 u164 164),(R (R Z2618 u59 59) u179 179),Z3651⟩⟩,⟨⟨⟨Z261,Z3960,Z261,Z261⟩,(R u85 Z1169 85),Z2048,Z2813⟩,⟨⟨Z512,(R Z4064 u27 27),Z512,Z512⟩,Z1496,Z2260,(R u121 Z2980 121)⟩,⟨Z772,Z1729,Z2416,Z3318⟩,⟨Z985,(R u37 (R Z1888 u5 5) 37),Z2654,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,Z992,(R u101 Z1894 101),Z2659⟩,⟨⟨Z287,Z3969,Z287,Z287⟩,Z1188,Z2054,Z2829⟩,⟨⟨Z542,Z4087,Z542,Z542⟩,Z1517,Z2267,(R u121 Z3038 121)⟩,⟨Z777,Z1749,Z2424,Z3325⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3909,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1052 21),(R u101 Z1937 101),Z2685⟩,⟨⟨(R Z352 u69 69),Z4002,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1245 57),(R u121 Z2102 121),Z2859⟩,⟨⟨(R u92 Z594 92),Z4115,(R u92 Z594 92),(R u92 Z594 92)⟩,(R (R Z1574 u27 27) u32 32),(R u110 Z2362 110),(R u121 Z3138 121)⟩,⟨Z814,Z1773,Z2486,Z3500⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3928 u12 12),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1102 u150 150),(R u101 Z1987 101),Z2753⟩,⟨⟨(R u1 Z408 1),Z4032,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 Z1375 92),(R (R Z2194 u59 59) u171 171),Z2911⟩,⟨⟨(R Z666 u69 69),Z4142,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1598,(R u110 Z2380 110),Z3211⟩,⟨Z894,Z1811,Z2592,Z3610⟩⟩,⟨⟨⟨Z172,(R Z3945 u27 27),Z172,Z172⟩,(R u21 Z1140 21),Z2028,Z2794⟩,⟨⟨Z489,(R Z4053 u27 27),Z489,Z489⟩,(R u21 Z1449 21),Z2231,(R u121 Z2938 121)⟩,⟨⟨Z729,Z4164,Z729,Z729⟩,(R u37 (R u1 Z1678 1) 37),Z2400,(R u96 Z3294 96)⟩,⟨Z943,Z1853,Z2643,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1011 u28 28) u148 148),(R u101 Z1901 101),Z2663⟩,⟨⟨(R Z296 u69 69),Z3974,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1201,Z2060,Z2838⟩,⟨⟨Z547,Z4096,Z547,Z547⟩,(R Z1524 u32 32),Z2276,Z3052⟩,⟨Z792,Z1753,Z2428,Z3375⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3915,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1062 85),Z1958,Z2692⟩,⟨⟨Z370,Z4012,Z370,Z370⟩,Z1294,(R (R (R Z2138 u46 46) u58 58) u170 170),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u92 Z611 92),Z4130,(R u92 Z611 92),(R u92 Z611 92)⟩,(R u96 Z1583 96),(R u110 Z2368 110),Z3158⟩,⟨(R u96 Z819 96),Z1785,(R u121 Z2516 121),Z3517⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3932 u12 12),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1107 85),(R u101 Z1997 101),Z2767⟩,⟨⟨(R u65 Z440 65),Z4037,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 (R u92 Z1421 92) 96),Z2214,(R u57 Z2926 57)⟩,⟨⟨Z674,Z4147,Z674,Z674⟩,(R u96 (R u92 Z1638 92) 96),Z2385,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z901,Z1817,Z2604,Z3632⟩⟩,⟨⟨⟨Z178,Z3952,Z178,Z178⟩,(R Z1154 u151 151),Z2034,Z2798⟩,⟨⟨Z498,(R Z4057 u27 27),Z498,Z498⟩,(R u21 Z1462 21),Z2240,(R u121 Z2942 121)⟩,⟨Z735,(R u101 (R u65 Z1704 65) 101),Z2406,Z3304⟩,⟨Z969,Z1868,Z2647,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3896,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1016,(R u37 Z1908 37),Z2667⟩,⟨⟨Z331,Z3980,Z331,Z331⟩,(R u96 Z1217 96),(R u57 Z2070 57),Z2842⟩,⟨⟨Z554,Z4103,Z554,Z554⟩,(R u96 Z1539 96),(R u110 (R u101 Z2304 101) 110),(R u57 Z3111 57)⟩,⟨Z805,Z1758,Z2435,Z3427⟩⟩,⟨⟨⟨Z88,(R Z3919 u12 12),Z88,Z88⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1969 37),Z2699⟩,⟨⟨(R Z376 u136 136),Z4021,(R Z376 u136 136),(R Z376 u136 136)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u110 Z2144 110),Z2886⟩,⟨⟨Z622,Z4134,Z622,Z622⟩,(R u96 Z1587 96),(R u110 Z2372 110),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z825,Z1796,(R (R Z2562 u58 58) u178 178),Z3524⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3936 u12 12),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1111 85),Z2011,Z2771⟩,⟨⟨Z465,Z4042,Z465,Z465⟩,(R u96 (R u92 Z1427 92) 96),Z2220,(R u121 Z2930 121)⟩,⟨⟨(R u110 Z701 110),Z4152,(R u110 Z701 110),(R u110 Z701 110)⟩,(R u96 (R u92 Z1645 92) 96),Z2389,Z3258⟩,⟨Z925,Z1825,Z2613,Z3641⟩⟩,⟨⟨⟨Z185,Z3957,Z185,Z185⟩,(R u85 Z1166 85),Z2044,Z2806⟩,⟨⟨Z504,(R Z4061 u27 27),Z504,Z504⟩,(R u85 Z1487 85),Z2254,(R u121 Z2977 121)⟩,⟨Z754,Z1726,Z2413,(R u96 Z3310 96)⟩,⟨Z982,(R u37 Z1875 37),Z2651,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3901,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1038,(R u110 (R u101 Z1933 101) 110),Z2677⟩,⟨⟨Z336,(R Z3986 u27 27),Z336,Z336⟩,(R u96 Z1226 96),(R u57 Z2083 57),Z2853⟩,⟨⟨Z558,Z4110,Z558,Z558⟩,Z1546,(R u110 Z2356 110),(R u57 Z3124 57)⟩,⟨Z810,Z1765,(R (R (R Z2459 u46 46) u64 64) u176 176),Z3470⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3923 u12 12),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1080 21),(R u37 Z1974 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z401,Z4026,Z401,Z401⟩,Z1339,Z2170,Z2907⟩,⟨⟨Z648,Z4138,Z648,Z648⟩,Z1592,(R u110 Z2376 110),(R u110 Z3192 110)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1800,Z2588,Z3601⟩⟩,⟨⟨⟨Z151,Z3940,Z151,Z151⟩,(R u21 Z1130 21),Z2020,Z2790⟩,⟨⟨Z479,Z4048,Z479,Z479⟩,(R u96 (R u92 Z1437 92) 96),Z2224,(R u121 Z2934 121)⟩,⟨⟨Z724,Z4160,Z724,Z724⟩,(R u96 Z1656 96),Z2394,Z3262⟩,⟨Z931,(R Z1843 u164 164),(R (R Z2619 u59 59) u179 179),Z3661⟩⟩,⟨⟨⟨Z262,Z3962,Z262,Z262⟩,(R u85 Z1170 85),Z2049,Z2814⟩,⟨⟨Z525,Z4080,Z525,Z525⟩,Z1500,Z2262,(R u121 Z2981 121)⟩,⟨Z773,Z1732,Z2417,Z3319⟩,⟨Z986,(R u101 Z1889 101),Z2655,Z3816⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
