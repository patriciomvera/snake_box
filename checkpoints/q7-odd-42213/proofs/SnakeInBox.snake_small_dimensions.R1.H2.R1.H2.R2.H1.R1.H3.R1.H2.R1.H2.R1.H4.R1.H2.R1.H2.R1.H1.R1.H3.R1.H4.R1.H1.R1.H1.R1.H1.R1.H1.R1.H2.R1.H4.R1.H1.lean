import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2755665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 57349) (lf 57349)) (node (lf 122608365609119) (lf 126458199326806) (lf 122608365609119) (lf 122608365609119)) (lf 35738356146207) (lf 53332690034775)) (node (node (lf 92919001325703) (lf 3539321) (lf 92919001325703) (lf 92919001325703)) (lf 55528894275589) (lf 127008023060679) (lf 57731273498697)) (node (node (lf 1220629) (lf 126454307012636) (lf 1220629) (lf 1220629)) (lf 7315234853) (lf 7449731143) (lf 1071986469257216176)) (node (node (lf 1261025489527685128) (lf 13087703092) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12416508055) (lf 123709622509769) (lf 3178761))) (node (node (node (lf 1409392645) (lf 3195211) (lf 1409392645) (lf 1409392645)) (node (lf 53328528793629) (lf 138553766936676) (lf 53328528793629) (lf 53328528793629)) (lf 11806208975238779502624) (lf 123710025162959)) (node (node (lf 7379454317793297612932) (lf 86871082516496) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1368103) (lf 12101532526851584983048) (lf 15638257833)) (node (node (lf 86321931657363) (lf 126454441230366) (lf 86321931657363) (lf 86321931657363)) (lf 4228243495) (lf 53331750395977) (lf 991335)) (node (node (lf 87421711769747) (lf 123158187999296) (lf 87421711769747) (lf 87421711769747)) (lf 16711622809) (lf 8265118743802991411352) (lf 3293463))) (node (node (node (lf 4764803079) (lf 3178845) (lf 4764803079) (lf 4764803079)) (lf 53330676293649) (lf 9445602263833815416992) (lf 1585320401457250336)) (node (node (lf 918828892453732493) (lf 85772107743256) (lf 918828892453732493) (lf 918828892453732493)) (lf 10920940892388331929636) (lf 12175328519692063703106) (lf 1941613)) (node (node (lf 7822230220957885309074) (lf 14227767331) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 35737416622097) (lf 15101206729) (lf 208915598639164)) (node (node (lf 85837127537679366701088780) (lf 15302418532) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 68723839311931) (lf 68725987057749) (lf 3522847))) (node (node (node (lf 1122313) (lf 3342697) (lf 1122313) (lf 1122313)) (lf 123708011454621) (lf 125907840344261) (lf 1603340847951945796)) (node (node (lf 114908697059465) (lf 15771828248) (lf 114908697059465) (lf 114908697059465)) (lf 483375) (lf 7315628109) (lf 69826438094895)) (node (node (lf 118207768879239) (lf 98967321215016) (lf 118207768879239) (lf 118207768879239)) (lf 12953460909) (lf 990910679573102740) (lf 3187075)) (node (node (lf 8117414155484147122316) (lf 13422649416) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103916399665309) (lf 123709890928845) (lf 3211569)))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 1106053) (lf 1106053)) (node (lf 122606218076303) (lf 14362329174) (lf 122606218076303) (lf 122606218076303)) (lf 11732696719620923932718) (lf 69825498701911)) (node (node (lf 92918464454789) (lf 3391869) (lf 92918464454789) (lf 92918464454789)) (lf 99517413531813) (lf 118211393151111) (lf 57731273269289)) (node (node (lf 29139004465171) (lf 10470015004) (lf 29139004465171) (lf 29139004465171)) (lf 15906250925) (lf 16040730831) (lf 2072825)) (node (node (lf 101715094446217) (lf 123157382692916) (lf 101715094446217) (lf 101715094446217)) (lf 12349390998) (lf 119311441666201) (lf 3162383))) (node (node (node (lf 10000343173) (lf 3178833) (lf 10000343173) (lf 10000343173)) (node (lf 35736342749201) (lf 136354877866086) (lf 35736342749201) (lf 35736342749201)) (lf 1441187618913386528) (lf 122609976598687)) (node (node (lf 24740957921293) (lf 105562780467216) (lf 24740957921293) (lf 24740957921293)) (lf 10847144907794593103878) (lf 119311039013063) (lf 16712016101)) (node (node (lf 117108525670547) (lf 10604232734) (lf 117108525670547) (lf 117108525670547)) (lf 11879702695) (lf 12396644407632502292496) (lf 843863)) (node (node (lf 120407060603027) (lf 136352327729216) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184553) (lf 6376104027) (lf 3424537))) (node (node (node (lf 4765048839) (lf 3375457) (lf 4765048839) (lf 4765048839)) (lf 123705863954589) (lf 1614019) (lf 123710025113761)) (node (node (lf 87420906365063) (lf 92369177608216) (lf 87420906365063) (lf 87420906365063)) (lf 92919941079177) (lf 1925325) (lf 13429788191944845393964)) (node (node (lf 1237015) (lf 15033172003) (lf 1237015) (lf 1237015)) (lf 35737416572945) (lf 8265082710607389065360) (lf 1153060608667254972)) (node (node (lf 88521223397525) (lf 1925187) (lf 88521223397525) (lf 88521223397525)) (lf 35738221977629) (lf 68725987057693) (lf 3408169))) (node (node (node (lf 40134925950983) (lf 3342701) (lf 40134925950983) (lf 40134925950983)) (lf 123708011454609) (lf 117111747289221) (lf 13134568226422339960868)) (node (node (lf 7674638247921714299016) (lf 86871887822876) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1417379) (lf 15906513101) (lf 1076488969238724782)) (node (node (lf 14429642899) (lf 109962437656616) (lf 14429642899) (lf 14429642899)) (lf 11879653521) (lf 122610110881943) (lf 3260675)) (node (node (lf 52231030431771) (lf 13422805064) (lf 52231030431771) (lf 52231030431771)) (lf 139101174472885) (lf 123709890863261) (lf 3424565)))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1204359) (lf 1204359)) (node (lf 8191075032088930599054) (lf 15772418144) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 12953575599) (lf 69825498701855)) (node (node (lf 110512261111941) (lf 3539325) (lf 110512261111941) (lf 110512261111941)) (lf 125905424130181) (lf 8486430125394151096454) (lf 66527500509225)) (node (node (lf 29138736029701) (lf 105563719991326) (lf 29138736029701) (lf 29138736029701)) (lf 15906349229) (lf 16040845519) (lf 2072805)) (node (node (lf 7969714099905612644488) (lf 136351522422836) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416622761) (lf 136903762026697) (lf 3522833))) (node (node (node (lf 11074117765) (lf 3293521) (lf 11074117765) (lf 11074117765)) (node (lf 35736342732825) (lf 16644923512) (lf 35736342732825) (lf 35736342732825)) (lf 106115557171361) (lf 53332690051153)) (node (node (lf 95117487743109) (lf 116557896908816) (lf 95117487743109) (lf 95117487743109)) (lf 127004935774343) (lf 7969930299079227113608) (lf 16712016041)) (node (node (lf 117108525703317) (lf 12080930868) (lf 117108525703317) (lf 117108525703317)) (lf 11745419407) (lf 123709085573265) (lf 17249018041)) (node (node (lf 120409073868947) (lf 13423370312) (lf 120409073868947) (lf 120409073868947)) (lf 4228358203) (lf 14967070875) (lf 3244315))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (lf 106113677910161) (lf 55530505183301) (lf 9445746397716005191840)) (node (node (lf 113810124955783) (lf 13087473688) (lf 113810124955783) (lf 113810124955783)) (lf 8560118009301034123428) (lf 1794243) (lf 16980484301)) (node (node (lf 47830433718279) (lf 15436374118) (lf 47830433718279) (lf 47830433718279)) (lf 11879702697) (lf 186923151433748) (lf 17249050817)) (node (node (lf 103914386186381) (lf 16913031292) (lf 103914386186381) (lf 103914386186381)) (lf 68723570810925) (lf 105180088500219139439820828) (lf 3522857))) (node (node (node (lf 22541666230281) (lf 3342703) (lf 22541666230281) (lf 22541666230281)) (lf 319523) (lf 8412670170696942895236) (lf 128108608413863)) (node (node (lf 1204243) (lf 105563585773596) (lf 1204243) (lf 1204243)) (lf 1925295) (lf 15906480269) (lf 17248936113)) (node (node (lf 14429642887) (lf 125355600674856) (lf 14429642887) (lf 14429642887)) (lf 33538661720085) (lf 122060287959190) (lf 3326211)) (node (node (lf 86441664369572614550798358) (lf 126458065109076) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103915996946589) (lf 139103053717661) (lf 3178813)))) (node (node (node (node (lf 1597587) (lf 3457353) (lf 1597587) (lf 1597587)) (node (lf 1318945) (lf 126459138850916) (lf 1318945) (lf 1318945)) (lf 12819226783) (lf 105784551419033653416149022)) (node (node (lf 110512261243017) (lf 3506559) (lf 110512261243017) (lf 110512261243017)) (lf 8412526040113757855906) (lf 57729796874249) (lf 136904835916005)) (node (node (lf 46732801187861) (lf 116558836432926) (lf 46732801187861) (lf 46732801187861)) (lf 3288719399) (lf 1712209) (lf 1876149)) (node (node (lf 7969822190145161560200) (lf 13087801408) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12953526425) (lf 123709622395033) (lf 3293461))) (node (node (node (lf 13221798021) (lf 3473749) (lf 13221798021) (lf 13221798021)) (node (lf 53330676293661) (lf 1925246) (lf 53330676293661) (lf 53330676293661)) (lf 9445602264933595545776) (lf 1585320401457348688)) (node (node (lf 95118293049477) (lf 126453501706256) (lf 95118293049477) (lf 95118293049477)) (lf 1384489) (lf 8560262142083443753096) (lf 893035)) (node (node (lf 99516339626117) (lf 1335363) (lf 99516339626117) (lf 99516339626117)) (lf 8781505959783715618958) (lf 114912724066449) (lf 2072701)) (node (node (lf 981886983952621714) (lf 14362894422) (lf 981886983952621714) (lf 981886983952621714)) (lf 12819325083) (lf 68725987057755) (lf 3490077))) (node (node (node (lf 11208417415) (lf 3457381) (lf 11208417415) (lf 11208417415)) (lf 106113677893785) (lf 55531042086981) (lf 1876069)) (node (node (lf 44533509398541) (lf 123155503644696) (lf 44533509398541) (lf 44533509398541)) (lf 8560118009301034107016) (lf 6241787981) (lf 9298226494919463764140)) (node (node (lf 87421443301511) (lf 16912449571) (lf 87421443301511) (lf 87421443301511)) (lf 106114751766697) (lf 121510599237829) (lf 141303956119745)) (node (node (lf 6936696433977169445004) (lf 117661166649416) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 95509714816837451367415836) (lf 123709890977949) (lf 3260715))) (node (node (node (lf 79791760605864921497911300) (lf 3424633) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 29140078370853) (lf 56629748359175) (lf 127558852591782)) (node (node (lf 10134659219) (lf 116558702215196) (lf 10134659219) (lf 10134659219)) (lf 3288703013) (lf 6376005711) (lf 17248886961)) (node (node (lf 10330320810210796666888) (lf 138549740404776) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1387141674136010772) (lf 123709622509781) (lf 3457285)) (node (node (lf 88521357615247) (lf 138552693194836) (lf 88521357615247) (lf 88521357615247)) (lf 9298010295745849426076) (lf 9298167940976811344028) (lf 3244351))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 286725) (lf 286725)) (node (lf 87421577519247) (lf 14362173526) (lf 87421577519247) (lf 87421577519247)) (lf 69823350956079) (lf 69825498701915)) (node (node (lf 110511187370119) (lf 3187075) (lf 110511187370119) (lf 110511187370119)) (lf 88253503491431971867082756) (lf 118210990497927) (lf 57731273498665)) (node (node (lf 15944596496403) (lf 10469859356) (lf 15944596496403) (lf 15944596496403)) (lf 7315365933) (lf 7449731087) (lf 1153052362329948336)) (node (node (lf 1261025489527668744) (lf 109963242962996) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12819161239) (lf 136904298930391) (lf 3178765))) (node (node (node (lf 4630683653) (lf 3244363) (lf 4630683653) (lf 4630683653)) (node (lf 18144022437905) (lf 15301853284) (lf 18144022437905) (lf 18144022437905)) (lf 1441187619047702576) (lf 123710025162911)) (node (node (lf 7379454317793767399558) (lf 10939924496) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 25841275035655) (lf 12101532530700077023240) (lf 136904835915977)) (node (node (lf 99516071190675) (lf 10604077086) (lf 99516071190675) (lf 99516071190675)) (lf 7449468967) (lf 53331750395921) (lf 991319)) (node (node (lf 102815008792731) (lf 125357211287616) (lf 102815008792731) (lf 102815008792731)) (lf 106115288703145) (lf 9150562459341049888920) (lf 3326231))) (node (node (node (lf 1543626759) (lf 3162463) (lf 1543626759) (lf 1543626759)) (lf 88521357631641) (lf 1597507) (lf 1585320401323032608)) (node (node (lf 25840603766799) (lf 86871619387416) (lf 25840603766799) (lf 25840603766799)) (lf 10920940888539839889416) (lf 1695949) (lf 68726792429645)) (node (node (lf 7822230218758660702340) (lf 14228414548) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 35737416605737) (lf 123709085524113) (lf 1711436585126035516)) (node (node (lf 85837127663781805736280084) (lf 15435874371) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570860085) (lf 53332555767837) (lf 3178789))) (node (node (node (lf 13745036271623) (lf 3178861) (lf 13745036271623) (lf 13745036271623)) (lf 106113677861009) (lf 112713432342661) (lf 1603340847951945764)) (node (node (lf 97317584773257) (lf 136349643374616) (lf 97317584773257) (lf 97317584773257)) (lf 876591) (lf 7315496973) (lf 13503516619794991923246)) (node (node (lf 14429659287) (lf 105564391079976) (lf 14429659287) (lf 14429659287)) (lf 11879686289) (lf 1761367) (lf 3195139)) (node (node (lf 8117414157133615890572) (lf 15772221512) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100906021021) (lf 139103322218709) (lf 3244337)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 122606218043535) (lf 125359358771296) (lf 122606218043535) (lf 122606218043535)) (lf 11732696719070832476190) (lf 53332690001951)) (node (node (lf 110510650499205) (lf 3416479) (lf 110510650499205) (lf 110510650499205)) (lf 95119098552453) (lf 127007486173319) (lf 66527500738633)) (node (node (lf 46732801122323) (lf 10940039198) (lf 46732801122323) (lf 46732801122323)) (lf 12684992677) (lf 14966972615) (lf 2040037)) (node (node (lf 119307280490633) (lf 125356405981236) (lf 119307280490633) (lf 119307280490633)) (lf 104465954029718) (lf 136903762043033) (lf 3244303))) (node (node (node (lf 11074084997) (lf 3211601) (lf 11074084997) (lf 11074084997)) (node (lf 53328528793617) (lf 138553901154406) (lf 53328528793617) (lf 53328528793617)) (lf 106115691421857) (lf 1008928926708908190)) (node (node (lf 9887797121270329483268) (lf 9664225296) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11745435815) (lf 119310502125705) (lf 15638241481)) (node (node (lf 117110136283283) (lf 11274616867) (lf 117110136283283) (lf 117110136283283)) (lf 12819243183) (lf 123709085573321) (lf 2039929)) (node (node (lf 120409073885339) (lf 138551351017536) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184537) (lf 6376087579) (lf 3473689))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (lf 88521357598865) (lf 1630403) (lf 123709890961569)) (node (node (lf 96217938927759) (lf 98966247473176) (lf 96217938927759) (lf 96217938927759)) (lf 101716168335497) (lf 1695939) (lf 16980484325)) (node (node (lf 17044108140563) (lf 15033720928) (lf 17044108140563) (lf 17044108140563)) (lf 11215841098488869093392) (lf 1744981) (lf 1720444884026638398)) (node (node (lf 88521223397517) (lf 16643981379) (lf 88521223397517) (lf 88521223397517)) (lf 68723839311925) (lf 68725718556749) (lf 3424553))) (node (node (node (lf 13745036271621) (lf 3211631) (lf 13745036271621) (lf 13745036271621)) (lf 7084274890716363292816) (lf 125907840311429) (lf 1062977070777794724)) (node (node (lf 7674638256168252850316) (lf 10940022812) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1532077) (lf 14832738501) (lf 16040960209)) (node (node (lf 10671546503) (lf 116559507521576) (lf 10671546503) (lf 10671546503)) (lf 12953460881) (lf 119311441649815) (lf 3285391)) (node (node (lf 52231030431767) (lf 117661971955796) (lf 52231030431767) (lf 52231030431767)) (lf 106115557073053) (lf 139103322218653) (lf 3473717)))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 1335431) (lf 1335431)) (node (lf 8191210140627843104918) (lf 136354475212896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12953575583) (lf 69825364451359)) (node (node (lf 92919001391241) (lf 3359103) (lf 92919001391241) (lf 92919001391241)) (lf 99517413499013) (lf 1646665) (lf 13282196222757368004680)) (node (node (lf 46730922074117) (lf 10603749406) (lf 46730922074117) (lf 46730922074117)) (lf 15906218125) (lf 14966972559) (lf 2072789)) (node (node (lf 7969822190145161576596) (lf 138550545711156) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416622745) (lf 119311307448473) (lf 3178773))) (node (node (node (lf 13221601413) (lf 3375445) (lf 13221601413) (lf 13221601413)) (node (lf 53328528777241) (lf 16912449643) (lf 53328528777241) (lf 53328528777241)) (lf 141300197728441) (lf 53332690051105)) (node (node (lf 95118293082253) (lf 117657408552976) (lf 95118293082253) (lf 95118293082253)) (lf 15503581351) (lf 8560226109437932765320) (lf 15638012073)) (node (node (lf 99516071190661) (lf 12885426211) (lf 99516071190661) (lf 99516071190661)) (lf 16040452263) (lf 14027448465) (lf 16711884985)) (node (node (lf 837756402579759250) (lf 14227767363) (lf 837756402579759250) (lf 837756402579759250)) (lf 4094124059) (lf 122060556427418) (lf 3277083))) (node (node (node (lf 10134610055) (lf 3539297) (lf 10134610055) (lf 10134610055)) (lf 123705863954577) (lf 55531042054213) (lf 9445746397716005126304)) (node (node (lf 927837190414786694) (lf 109961363914776) (lf 927837190414786694) (lf 927837190414786694)) (lf 8560081976655523119240) (lf 1053962173398220994) (lf 16980484269)) (node (node (lf 10256777031044682629126) (lf 1925283) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 106114751783057) (lf 186922681532436) (lf 141304224555201)) (node (node (lf 88521223348365) (lf 1032259) (lf 88521223348365) (lf 88521223348365)) (lf 68723570810909) (lf 105181121517887267174711324) (lf 3162411))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 40133852274697) (lf 40133852274697)) (lf 1351843) (lf 8412670172895966150788) (lf 131407143297191)) (node (node (lf 1543675923) (lf 10469531676) (lf 1543675923) (lf 1543675923)) (lf 1532067) (lf 8707854109071898083468) (lf 15906709713)) (node (node (lf 7895918115861830975622) (lf 126455112319016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 169328817643556) (lf 118761685827734) (lf 3350935)) (node (node (lf 86441664369572614550798350) (lf 14227955796) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139100905906333) (lf 139103053652125) (lf 3195197)))) (node (node (node (node (lf 873787397950718084) (lf 3490121) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 18144022470681) (lf 15301697636) (lf 18144022470681) (lf 18144022470681)) (lf 864796144299262110) (lf 105785658223678075989245982)) (node (node (lf 6198790635083801870468) (lf 3539327) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8412490009117514285188) (lf 12101532530700077023300) (lf 128108608659657)) (node (node (lf 46732801122309) (lf 117658348077086) (lf 46732801122309) (lf 46732801122309)) (lf 4228259887) (lf 53331750412361) (lf 1745077)) (node (node (lf 32437673631771) (lf 109964048269376) (lf 32437673631771) (lf 32437673631771)) (lf 16711688377) (lf 136904298930329) (lf 3162391))) (node (node (node (lf 7231862348606289805445) (lf 3490133) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 35736342700049) (lf 138555109113976) (lf 35736342700049) (lf 35736342700049)) (lf 9445602264933595545760) (lf 12986944728738600452128)) (node (node (lf 112710479093893) (lf 136349106503696) (lf 112710479093893) (lf 112710479093893)) (lf 26940786647049) (lf 647245) (lf 909419)) (node (node (lf 117108525670533) (lf 1597603) (lf 117108525670533) (lf 117108525670533)) (lf 1450033) (lf 15101206733) (lf 68726792364093)) (node (node (lf 1286173) (lf 15033172035) (lf 1286173) (lf 1286173)) (lf 104466222637210) (lf 68725718605909) (lf 3522845))) (node (node (node (lf 13355901063) (lf 3506533) (lf 13355901063) (lf 13355901063)) (lf 123705863938201) (lf 55531042021381) (lf 59930430971973)) (node (node (lf 44533509398537) (lf 125354526933016) (lf 44533509398537) (lf 44533509398537)) (lf 385069) (lf 7315529805) (lf 1957999)) (node (node (lf 10671562903) (lf 16912769148) (lf 10671562903) (lf 10671562903)) (lf 97318390276241) (lf 14832836821) (lf 17248821441)) (node (node (lf 8117288054694580748428) (lf 123158724870216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557187765) (lf 139103053766869) (lf 3309867))) (node (node (node (lf 84122371432583) (lf 3449251) (lf 84122371432583) (lf 84122371432583)) (lf 55528357437477) (lf 98531217821735768159698950) (lf 1071984270166769830)) (node (node (lf 10403094675) (lf 117658213859356) (lf 10403094675) (lf 10403094675)) (lf 4094042157) (lf 7449747535) (lf 17248690353)) (node (node (lf 10330320810210796666888) (lf 11275321384) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1387141674136010772) (lf 119311441764553) (lf 3482023)) (node (node (lf 105014166282395) (lf 14228111444) (lf 105014166282395) (lf 105014166282395)) (lf 1564735) (lf 9298154428528259072156) (lf 3277119))))) (node (node (node (node (node (lf 548869) (lf 3473729) (lf 548869) (lf 548869)) (node (lf 122606218076311) (lf 136353804124246) (lf 122606218076311) (lf 122606218076311)) (lf 69823350956063) (lf 53332690034719)) (node (node (lf 110512261111943) (lf 3219847) (lf 110512261111943) (lf 110512261111943)) (lf 88255274378863047984037892) (lf 127007083520135) (lf 66527500755017)) (node (node (lf 29138736029715) (lf 136349911810076) (lf 29138736029715) (lf 29138736029715)) (lf 11879686309) (lf 14027448519) (lf 1153052362061512880)) (node (node (lf 119307280507029) (lf 116560312827956) (lf 119307280507029) (lf 119307280507029)) (lf 12752191654) (lf 123709622509721) (lf 3195149))) (node (node (node (lf 78582687194285503361908741) (lf 3293515) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 35736342749209) (lf 15435915366) (lf 35736342749209) (lf 35736342749209)) (lf 1441187619047702560) (lf 123710025097375)) (node (node (lf 7379454317793767399556) (lf 92368640737296) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 56628003282983) (lf 12101532530700077006856) (lf 136904835915945)) (node (node (lf 117108257235091) (lf 136350046027806) (lf 117108257235091) (lf 117108257235091)) (lf 4228243471) (lf 53331750363153) (lf 1040487)) (node (node (lf 120407194837147) (lf 126456722931776) (lf 120407194837147) (lf 120407194837147)) (lf 106115288703129) (lf 9150593986187708924056) (lf 3375385))) (node (node (node (lf 2617434119) (lf 3211615) (lf 2617434119) (lf 2617434119)) (lf 88521357631633) (lf 565315) (lf 123710025212065)) (node (node (lf 43432789811215) (lf 10200834072) (lf 43432789811215) (lf 43432789811215)) (lf 10920940892388331929608) (lf 1679555) (lf 68726792429613)) (node (node (lf 7822230220957683957892) (lf 14362001443) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 26941055115281) (lf 14027399313) (lf 1711436585126035516)) (node (node (lf 85837127663781805736280076) (lf 15436636262) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723570860061) (lf 68725987057741) (lf 3227941))) (node (node (node (lf 22541666164743) (lf 3244397) (lf 22541666164743) (lf 22541666164743)) (lf 123705863905425) (lf 125908377215173) (lf 1603338648727093284)) (node (node (lf 6493974569610265067656) (lf 138548666662936) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 10994736881380318609442) (lf 14027432133) (lf 16040911055)) (node (node (lf 10671546515) (lf 11274838056) (lf 10671546515) (lf 10671546515)) (lf 106114751733905) (lf 1540282755446259734) (lf 3227907)) (node (node (lf 1302559) (lf 136352864600136) (lf 1302559) (lf 1302559)) (lf 106115557138605) (lf 123709890928797) (lf 3309873)))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (node (lf 122608365592719) (lf 126458870415456) (lf 122608365592719) (lf 122608365592719)) (lf 12953575611) (lf 69825498701903)) (node (node (lf 92919001325701) (lf 3441021) (lf 92919001325701) (lf 92919001325701)) (lf 125905692598437) (lf 127008023044231) (lf 66527500738601)) (node (node (lf 29139004497941) (lf 92369580261406) (lf 29139004497941) (lf 29139004497941)) (lf 11611185293) (lf 16040714439) (lf 2040021)) (node (node (lf 119309428007049) (lf 126455917625396) (lf 119309428007049) (lf 119309428007049)) (lf 12752044182) (lf 123709622493385) (lf 3260687))) (node (node (node (lf 13221568645) (lf 3244369) (lf 13221568645) (lf 13221568645)) (node (lf 53330676293663) (lf 15436071014) (lf 53330676293663) (lf 53330676293663)) (lf 106115691323553) (lf 1004422578034032798)) (node (node (lf 9887797121271134789636) (lf 13087408144) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11342766215) (lf 119311039013001) (lf 15638241449)) (node (node (lf 86321931657349) (lf 11275624488) (lf 86321931657349) (lf 86321931657349)) (lf 16040468655) (lf 14027448521) (lf 25233924200)) (node (node (lf 102815008776339) (lf 12885934144) (lf 102815008776339) (lf 102815008776339)) (lf 136901614182553) (lf 14967087323) (lf 3490073))) (node (node (node (lf 10134560903) (lf 3440993) (lf 10134560903) (lf 10134560903)) (lf 106113677910169) (lf 1613893) (lf 9445746397716005191888)) (node (node (lf 113810124972175) (lf 105563317338136) (lf 113810124972175) (lf 113810124972175)) (lf 101716168319113) (lf 1794255) (lf 15906676941)) (node (node (lf 17044108140551) (lf 15301640227) (lf 17044108140551) (lf 17044108140551)) (lf 11215908654132681342992) (lf 51132995510293) (lf 17249050873)) (node (node (lf 103914654638235) (lf 16644595832) (lf 103914654638235) (lf 103914654638235)) (lf 68723839311917) (lf 68725718556701) (lf 3457321))) (node (node (node (lf 22541666164741) (lf 3285391) (lf 22541666164741) (lf 22541666164741)) (lf 8264866511433774596240) (lf 8412670172896167502018) (lf 1892455)) (node (node (lf 7674638256168252850312) (lf 92369446043676) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1925293) (lf 15906480325) (lf 16040960177)) (node (node (lf 118208171532423) (lf 117659019165736) (lf 118208171532423) (lf 118208171532423)) (lf 7084346957107568115856) (lf 122609976533143) (lf 3293443)) (node (node (lf 86440483642843358226989070) (lf 123159530176596) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 139101174472877) (lf 139103053717709) (lf 3506485)))) (node (node (node (node (lf 1597575) (lf 3408201) (lf 1597575) (lf 1597575)) (node (lf 8191210140627843104910) (lf 138553498501216) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115691307167) (lf 69825364418591)) (node (node (lf 110511187435657) (lf 3383707) (lf 110511187435657) (lf 110511187435657)) (lf 125905692565637) (lf 44535120437257) (lf 13282196222757367775272)) (node (node (lf 46732801155093) (lf 13087522846) (lf 46732801155093) (lf 46732801155093)) (lf 8707709976289488437388) (lf 16040714383) (lf 2072757)) (node (node (lf 7969822186296669536392) (lf 12080627764) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16711622837) (lf 136903762026649) (lf 3195157))) (node (node (node (lf 11074183301) (lf 3391829) (lf 11074183301) (lf 11074183301)) (node (lf 35736342732817) (lf 16913358972) (lf 35736342732817) (lf 35736342732817)) (lf 106115557105825) (lf 53332689952801)) (node (node (lf 112710479126669) (lf 123154966773776) (lf 112710479126669) (lf 112710479126669)) (lf 15503515783) (lf 8560262138234951729288) (lf 136904835670185)) (node (node (lf 117108257235077) (lf 12886237248) (lf 117108257235077) (lf 117108257235077)) (lf 16040583343) (lf 123709085556937) (lf 141303956054201)) (node (node (lf 981871590655615122) (lf 14228676692) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819341499) (lf 1810525) (lf 3326235))) (node (node (node (lf 11208351879) (lf 3391845) (lf 11208351879) (lf 11208351879)) (lf 123708011454623) (lf 46734143692805) (lf 9445746397715736690848)) (node (node (lf 927837191354310790) (lf 116558433779736) (lf 927837191354310790) (lf 927837191354310790)) (lf 8560118005452542083208) (lf 1679437) (lf 15906480301)) (node (node (lf 10268893331) (lf 16643981347) (lf 10268893331) (lf 10268893331)) (lf 12953460911) (lf 1531274456545656852) (lf 17249018081)) (node (node (lf 121506840682645) (lf 1597566) (lf 121506840682645) (lf 121506840682645)) (lf 68723570745373) (lf 123709890978005) (lf 3195179))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 40134926016521) (lf 40134926016521)) (lf 1368227) (lf 1630279) (lf 130857454854342)) (node (node (lf 1812111379) (lf 13087506460) (lf 1812111379) (lf 1812111379)) (lf 1053944579064430754) (lf 1695823) (lf 15906513073)) (node (node (lf 1253401) (lf 11275165736) (lf 1253401) (lf 1253401)) (lf 169328817643540) (lf 999917878962077846) (lf 3416479)) (node (node (lf 86441664369572614550765582) (lf 15772319828) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 7084401006900703232156) (lf 9298167940976811344076) (lf 3277117)))) (node (node (node (node (lf 1089541) (lf 3539273) (lf 1089541) (lf 1089541)) (node (lf 18144022470673) (lf 15772450916) (lf 18144022470673) (lf 18144022470673)) (lf 1581121) (lf 123710025195735)) (node (node (lf 7379382255801213173892) (lf 83572547584016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8412526037914533249156) (lf 12101424440460528091144) (lf 16712016103)) (node (node (lf 83418980732527781374738436) (lf 123155906297886) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288719375) (lf 44535523123217) (lf 1135043460841767092)) (node (node (lf 50029859676187) (lf 116561118134336) (lf 50029859676187) (lf 50029859676187)) (lf 12416524441) (lf 136903761928345) (lf 3227927))) (node (node (node (lf 1105927) (lf 3539285) (lf 1105927) (lf 1105927)) (node (lf 53328528744465) (lf 16644030584) (lf 53328528744465) (lf 53328528744465)) (lf 9445602264933595480224) (lf 1585320401457348640)) (node (node (lf 112711552966797) (lf 138548129792016) (lf 112711552966797) (lf 112711552966797)) (lf 57727649128457) (lf 630851) (lf 1941739)) (node (node (lf 117110136283269) (lf 13422362659) (lf 117110136283269) (lf 117110136283269)) (lf 35737416622121) (lf 123709085556881) (lf 208915598770268)) (node (node (lf 51129237069845) (lf 15033983072) (lf 51129237069845) (lf 51129237069845)) (lf 1548349) (lf 68725718605853) (lf 3359007))) (node (node (node (lf 13356032135) (lf 3539301) (lf 13356032135) (lf 13356032135)) (lf 106113677893777) (lf 97926090784102505085681668) (lf 59930430971941)) (node (node (lf 82209907356971112272592904) (lf 126454038577176) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 483373) (lf 6241755205) (lf 69826438291535)) (node (node (lf 118208171548823) (lf 1032227) (lf 118208171548823) (lf 118208171548823)) (lf 11879686313) (lf 119311307415701) (lf 1157563659344150720)) (node (node (lf 8117414157133615939732) (lf 125357748158536) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187741) (lf 121510733455517) (lf 3326251))) (node (node (node (lf 92918464454791) (lf 3473785) (lf 92918464454791) (lf 92918464454791)) (lf 55528894308389) (lf 118211393167559) (lf 1908841)) (node (node (lf 10403111059) (lf 123155772080156) (lf 10403111059) (lf 10403111059)) (lf 7315267629) (lf 5436465167) (lf 1153052362330144976)) (node (node (lf 1261025489527685140) (lf 105565196386356) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 846777897163456660) (lf 136903762043093) (lf 3514795)) (node (node (lf 122606352326811) (lf 123159664394326) (lf 122606352326811) (lf 122606352326811)) (lf 35738356244511) (lf 9298167940976408625308) (lf 3350935))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506497) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 105014032031887) (lf 138552827412566) (lf 105014032031887) (lf 105014032031887)) (lf 69823216607263) (lf 53332690001999)) (node (node (lf 84122371432581) (lf 3375485) (lf 84122371432581) (lf 84122371432581)) (lf 88255274414894044026257412) (lf 127008023109831) (lf 66527500754985)) (node (node (lf 46730922074131) (lf 138548935098396) (lf 46730922074131) (lf 46730922074131)) (lf 12685025453) (lf 14966989007) (lf 1153051262549885104)) (node (node (lf 119307280507017) (lf 117659824472116) (lf 119307280507017) (lf 119307280507017)) (lf 12752191638) (lf 136903762043081) (lf 3244301))) (node (node (node (lf 9463472261) (lf 3342667) (lf 9463472261) (lf 9463472261)) (node (lf 53328528793625) (lf 15772467302) (lf 53328528793625) (lf 53328528793625)) (lf 1441187619047604256) (lf 122610245099679)) (node (node (lf 15944059559941) (lf 98965710602256) (lf 15944059559941) (lf 15944059559941)) (lf 56627600613383) (lf 110514274869385) (lf 128108608430249)) (node (node (lf 99516339626131) (lf 138549069316126) (lf 99516339626131) (lf 99516339626131)) (lf 7449468943) (lf 12396576851988690042896) (lf 1040471)) (node (node (lf 102814874558611) (lf 12885778496) (lf 102814874558611) (lf 102814874558611)) (lf 106115288604825) (lf 1794139) (lf 3408153))) (node (node (node (lf 4764917767) (lf 3318163) (lf 4764917767) (lf 4764917767)) (lf 106113677910173) (lf 581699) (lf 123710025179297)) (node (node (lf 9961593105863934074886) (lf 10939990040) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 10920940892388331913224) (lf 1794253) (lf 13429720636300764741676)) (node (node (lf 7822230220957885309060) (lf 14362632278) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 35737416605713) (lf 15101206673) (lf 141304224653501)) (node (node (lf 85837127663781805736230924) (lf 876611) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738221977645) (lf 53332555702301) (lf 3211559))) (node (node (node (lf 40133852209159) (lf 3309933) (lf 40133852209159) (lf 40133852209159)) (lf 123708011454617) (lf 117111478853765) (lf 1603340847750348836)) (node (node (lf 7674566190327676371080) (lf 10201579544) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1433773) (lf 14832771277) (lf 16040911023)) (node (node (lf 118208171532435) (lf 13087604776) (lf 118208171532435) (lf 118208171532435)) (lf 12953460905) (lf 122610110881991) (lf 3252619)) (node (node (lf 17044242358287) (lf 138551887888456) (lf 17044242358287) (lf 17044242358287)) (lf 106115557138589) (lf 139103322218701) (lf 3391797)))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 7010483411371519295630) (lf 15033262176) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115691405471) (lf 53332689936415)) (node (node (lf 110511187370117) (lf 3506557) (lf 110511187370117) (lf 110511187370117)) (lf 99517145063557) (lf 7896134315035445444742) (lf 57731139051561)) (node (node (lf 46731190542357) (lf 98966650126366) (lf 46731190542357) (lf 46731190542357)) (lf 15906218149) (lf 13893165199) (lf 2039989)) (node (node (lf 6789122479188201341064) (lf 12080472116) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12953526453) (lf 123709622493337) (lf 3457297))) (node (node (node (lf 10000375941) (lf 3260753) (lf 10000375941) (lf 10000375941)) (node (lf 18143888220177) (lf 16643981419) (lf 18143888220177) (lf 18143888220177)) (lf 141300197744801) (lf 1843297)) (node (node (lf 86321394720901) (lf 109960827043856) (lf 86321394720901) (lf 86321394720901)) (lf 15503532199) (lf 8560262142083443769540) (lf 16712016073)) (node (node (lf 99516339658901) (lf 12080021539) (lf 99516339658901) (lf 99516339658901)) (lf 12819226791) (lf 15101206735) (lf 17249018073)) (node (node (lf 120409073901723) (lf 13422362691) (lf 120409073901723) (lf 120409073901723)) (lf 9150449853405299277976) (lf 14832853147) (lf 3522841))) (node (node (node (lf 11208302727) (lf 3490145) (lf 11208302727) (lf 11208302727)) (lf 123705863954585) (lf 46734412161093) (lf 8302034753247350751392)) (node (node (lf 96217938911367) (lf 10201096216) (lf 96217938911367) (lf 96217938911367)) (lf 6789194545579406164104) (lf 1925327) (lf 15906676909)) (node (node (lf 47830836387863) (lf 15302156388) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783081) (lf 186923151433796) (lf 17249050849)) (node (node (lf 121506840682651) (lf 16912449603) (lf 121506840682651) (lf 121506840682651)) (lf 68723839311901) (lf 68725718491165) (lf 3506473))) (node (node (node (lf 40133852209157) (lf 3309935) (lf 40133852209157) (lf 40133852209157)) (lf 303139) (lf 8412634141899923931268) (lf 131407277777063)) (node (node (lf 7674638256168252833928) (lf 98966515908636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1532079) (lf 13758931085) (lf 17248936145)) (node (node (lf 14429708439) (lf 123156577386536) (lf 14429708439) (lf 14429708439)) (lf 1482805) (lf 122060287959238) (lf 3318163)) (node (node (lf 86441664234464075638292494) (lf 125358553464916) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 139101174472861) (lf 121510330736797) (lf 3522869)))) (node (node (node (node (lf 1335443) (lf 3424585) (lf 1335443) (lf 1335443)) (node (lf 8191210140627843072142) (lf 15033417824) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 12819325087) (lf 69825364353055)) (node (node (lf 110512261177481) (lf 3408255) (lf 110512261177481) (lf 110512261177481)) (lf 6641602578041397330052) (lf 57729259970569) (lf 15638257893)) (node (node (lf 29139004465157) (lf 109961766567966) (lf 29139004465157) (lf 29139004465157)) (lf 1433647) (lf 8781650092566125265038) (lf 1876181)) (node (node (lf 7969822190145161576584) (lf 12885450816) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12953526441) (lf 136904298930377) (lf 3277077))) (node (node (node (lf 13221666949) (lf 3424597) (lf 13221666949) (lf 13221666949)) (node (lf 53328528777233) (lf 1032299) (lf 53328528777233) (lf 53328528777233)) (lf 7121298999747529801888) (lf 53332555735073)) (node (node (lf 112711552868493) (lf 125353990062096) (lf 112711552868493) (lf 112711552868493)) (lf 8486285992611741450374) (lf 8560262142083443769480) (lf 9150634525732254580904)) (node (node (lf 117110136316053) (lf 548899) (lf 117110136316053) (lf 117110136316053)) (lf 16040452239) (lf 14027432137) (lf 1153058409375531192)) (node (node (lf 981886983952629915) (lf 14362001475) (lf 981886983952629915) (lf 981886983952629915)) (lf 12685107355) (lf 53332555817045) (lf 3440925))) (node (node (node (lf 13355835527) (lf 3424613) (lf 13355835527) (lf 13355835527)) (lf 88521223381137) (lf 55530236715013) (lf 9445746396616225063072)) (node (node (lf 1187857) (lf 117657945423896) (lf 1187857) (lf 1187857)) (lf 8560118009301034123400) (lf 5436448837) (lf 139104127393965)) (node (node (lf 118207768879251) (lf 16644333688) (lf 118207768879251) (lf 118207768879251)) (lf 11879702673) (lf 1531274456545656852) (lf 17249018049)) (node (node (lf 121506840682637) (lf 116561655005256) (lf 121506840682637) (lf 121506840682637)) (lf 95507501207548606221221916) (lf 139103322218715) (lf 3244331))) (node (node (node (lf 40134926082057) (lf 3408249) (lf 40134926082057) (lf 40134926082057)) (lf 1351717) (lf 47833655336967) (lf 130857454854310)) (node (node (lf 1812127763) (lf 109961632350236) (lf 1812127763) (lf 1812127763)) (lf 1417261) (lf 5436465223) (lf 17248886993)) (node (node (lf 18143619751945) (lf 136350717116456) (lf 18143619751945) (lf 18143619751945)) (lf 169328347742228) (lf 122060220711062) (lf 3449251)) (node (node (lf 88521357615255) (lf 136353669906516) (lf 88521357615255) (lf 88521357615255)) (lf 9298023808194401697964) (lf 8265136760400524181660) (lf 3211583)))) (node (node (node (node (lf 4630585349) (lf 3162443) (lf 4630585349) (lf 4630585349)) (node (lf 35736342749213) (lf 136354743648356) (lf 35736342749213) (lf 35736342749213)) (lf 35738356260913) (lf 123710025195679)) (node (node (lf 7379454313395251101828) (lf 85771570872336) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8412526040113556504708) (lf 99135754491495030974873608) (lf 15638257865)) (node (node (lf 83418980840616371454885892) (lf 125354929586206) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 7449485359) (lf 53331750412305) (lf 1040505)) (node (node (lf 10404369013426366930962) (lf 117660629778496) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 16711622825) (lf 9150593986187843240136) (lf 3277079))) (node (node (node (lf 1543577607) (lf 3359063) (lf 1543577607) (lf 1543577607)) (node (lf 53330676293657) (lf 16912466044) (lf 53330676293657) (lf 53330676293657)) (lf 9445602264933327044768) (lf 12986944728738600452128)) (node (node (lf 918828891648401540) (lf 9664708624) (lf 918828891648401540) (lf 918828891648401540)) (lf 10920688686960707141640) (lf 876623) (lf 1958123)) (node (node (lf 7822122132367603810436) (lf 13423108168) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 26941189333009) (lf 14027432081) (lf 208915598770236)) (node (node (lf 33537050976269) (lf 15301640259) (lf 33537050976269) (lf 33537050976269)) (lf 35738222026805) (lf 53332555767885) (lf 3440927))) (node (node (node (lf 7305658333200028598407) (lf 3228009) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 123705863938193) (lf 117111747322053) (lf 59930162274341)) (node (node (lf 82209907429036952849072136) (lf 10201423896) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 385059) (lf 7315497029) (lf 69826438291503)) (node (node (lf 10268893319) (lf 1335422) (lf 10268893319) (lf 10268893319)) (lf 106114751766673) (lf 14832804037) (lf 3162371)) (node (node (lf 8117414157133615939724) (lf 126457259802696) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472891) (lf 139103053766813) (lf 3178801))) (node (node (node (lf 110510650499207) (lf 3506553) (lf 110510650499207) (lf 110510650499207)) (lf 55528088969221) (lf 127007486189767) (lf 66527500755045)) (node (node (lf 84672462880915) (lf 125354795368476) (lf 84672462880915) (lf 84672462880915)) (lf 4094009381) (lf 6375989319) (lf 1153052362330144944)) (node (node (lf 1261021641035644936) (lf 12080144436) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12819308695) (lf 119311441764505) (lf 3547567)) (node (node (lf 122606352326807) (lf 125358687682646) (lf 122606352326807) (lf 122606352326807)) (lf 69823350956091) (lf 1826911) (lf 3375425))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x29063d4887b1099 0xfc41be4a438c7a 0xdf2522c1390526 0x762523c139051e) (w 0x6a524c30b061a 0x2152525c083011e 0x4541ba48559116 0x293e4458888949b)) (q (w 0x18f439e8a519096 0x72407d81b294a7 0x78c1db81b881f7 0x5742b84a5583b6) (w 0x296644a889294af 0x11f42ba4887910e 0x43c0bc4a5b8c42 0x4341ba4a5d8462))) (q (q (w 0x28ea530c3c914bf 0x29963878a638e2a 0x103e207841505e9 0x299e2ce859b13b5) (w 0x299c509859913c9 0x234c2cb88d894cf 0x1eda534ca6711c6 0x2002535c7e910f6)) (q (w 0x22144104a6d9116 0x29c62a0864c94df 0x190444988951091 0x29d643d87e894e7) (w 0x20d253bc6b50e6d 0x29ee4258a799116 0x29f61cc839d12c5 0x29f446483971199)))) (q (q (q (w 0x29fe157867894fb 0x120433c4a818902 0x213e428884e9507 0x29b43f34a85900e) (w 0x18fa544c421150f 0x1f9c1bb4a8b9096 0x15ca547c775151b 0x21ec41b4a918902)) (q (w 0x2a5631185709527 0x1e3254bc4830ae9 0xac402f476b8ed6 0x2a6644a87fe8f1b) (w 0x2a6e4018a7506f5 0x1abc39b4a9d8842 0x2a861ac82f4953f 0x195a551c45f0ac1))) (q (q (w 0x1c244c94aa58a82 0x1b2c3a44aa78e1e 0x1dbe3b787a09553 0x27da3d0c77d0f71) (w 0x2aae38487b98e26 0x13043ed88471049 0x1c244c84aad85ca 0xab41c44aaf8e2a)) (q (w 0x279438789829563 0x2ad6241801a9567 0x1f7617287730fb9 0x21da55bc4830ae5) (w 0xe2a55cc7e71116 0x28f255dc413055a 0x21d43ce4abd8e4e 0x12d427284b68f3b))))) (q (q (q (q (w 0x1e8e3b987a2957f 0x6a560c88b0fcd 0x1d224e6c957139a 0x2b162f98ac38da2) (w 0x20ec563c8510fd9 0x2b2e2a983771593 0x2b362c4859d1409 0x2b344f2858b13b1)) (q (w 0x2b3e53d8642959b 0x224a568c2ab0715 0x2b3c2ab48939532 0x2b3e428883a9533) (w 0xb6255ac44b1569 0x9d416a4ad386ce 0x21ec43c4ad584e6 0x15d256bc80310f3))) (q (q (w 0x1acc56a4ad98c46 0x2b6e2f3864c95ab 0x1ba23edc7db05c9 0x1d6c3824add8a1a) (w 0x2b86157838895bf 0x142c2d684eb09a5 0x16ca571c6550cae 0x245400d4ae58352)) (q (w 0x9d41c4490b9216 0xb6418786fe922b 0x7ec07f4ae78d66 0x57c0aa801a83f7) (w 0x1acc1b382d695d3 0x2bb64ea8ae895d7 0xdd4577ca751119 0x17241e98af18e82)))) (q (q (q (w 0x223257ac10d15e7 0x2bbc3a04af790f6 0x1d0257dc37b15f3 0x2a1c1ba4afd8b92) (w 0x2c0604a819095ff 0x2c0e19d82190851 0x2c1610c80610331 0x232a583c757133d)) (q (w 0x2672584c3a1072a 0x2c2e3a085c10eae 0x2c3609681210035 0x29b44444b0f8326) (w 0x1f22588c42514db 0x2c563f38b139116 0x292c58bc12d0331 0x292a574c15515d2))) (q (q (w 0x2ba40cb81930242 0x1f2c43d880295d3 0x1e0c44187d29633 0x12e23c1c0ab05ca) (w 0x1c9c4734b1b8a6e 0x2c7e11688c2963b 0x8b4590c405084d 0x2c9643d88169647)) (q (w 0x19042518b27909a 0x1ddc40b84a29653 0x2cb603a889c9657 0x1f5c597c8750ec9) (w 0x21ec3e54b31800e 0x1c59788229667 0x1c9c46b4b2f8982 0x1dd44448740966b)))))) (q (q (q (q (q (w 0x29465288740966f 0x29ec2a74b398c86 0x6942ef85b29677 0xf8c1f982f4967b) (w 0x2d0613e8664967f 0x153a3b8c7730ee1 0x20543b9c775106a 0x2d1613e82c09687)) (q (w 0x1d041e5870f1195 0x114c38588da968f 0x1ddc4468b469693 0x234c5a4854f106e) (w 0x170439388d70902 0x1d3446688e711ca 0x2d1e38688d50eae 0x2d262e181190aa1))) (q (q (w 0x1bfa5a5c6c10df9 0x20dc2a74b4d8d82 0x1d045a7c88d0eee 0x19925a9c3cb16a3) (w 0x2d3a5aac27d0d1e 0x12044698b4f88a6 0x236c2e0872711ae 0x239c38488e50e16)) (q (w 0x10ea5abc70d11aa 0xbd41cd8b59881a 0x1b0437f832906c2 0x9d43a0873d077a) (w 0x19cc3388b5711c2 0x114c5a988cd168e 0x1c9c46b848111a6 0x232c38588db0b82)))) (q (q (q (w 0x239c38488e50e1e 0x2d2a5a9c70d11aa 0x2234321873d0a32 0x20dc3ba87771096) (w 0x2d4c10c854f106a 0x239446d85c108a6 0x120446987090e16 0x19c4473872711ae)) (q (w 0x2d1c38688d50ce6 0x2d2e2548704968f 0x2d4e4d184531335 0x1d025abca7b0c79) (w 0x2a1c2124b119622 0x18f25aec37516b7 0xc2437e4b5f94a2 0x1c344f543098e0a))) (q (q (w 0x1bf418486d896c3 0x2d8e536873e8613 0x8fc5b2c3cb0852 0xe6c1ca899f130e) (w 0x1c1437e833b0d82 0x214440d4b678a0a 0x2dae25187cf16d3 0x60c3d7c77f0f5d)) (q (w 0x1cfc19d8b4c96db 0x1ddc400888d0852 0xdcc3f387e90eea 0x267411f83cb04fa) (w 0x27bc157896b0736 0x1c3c386870b130a 0x2dbe5a386730ce2 0x200c03b868f1655))))) (q (q (q (q (w 0x1464254842913ae 0x11d437f86fd0676 0x2dc634784a29657 0x14644eb881500ee) (w 0x22243828b4b0eea 0x1b045b2873f0676 0x2cae1e584751656 0x2cac5b2c2af12d5)) (q (w 0x2cae3398671047e 0x110421f83eb081d 0xdac4584b73848e 0xcec13e82bf00e2) (w 0xe1c0a4818096eb 0x22c4206823d00e2 0x27d41b0836b05ea 0x2dd43e6877b0f56))) (q (q (w 0x25ac15082750652 0x1a3c5b582c296eb 0x275c28c807716d7 0x9f45ba8b4b0e0a) (w 0xa8423a82af12d6 0x27bc595899d0ce6 0x1cdc38789850e16 0x2d1c5b786710e1a)) (q (w 0x2d2e229854e9657 0x22325b7c10f11dd 0x2dde2ab8b759526 0x2de61e58af91499) (w 0x223c5bdcacf0aa1 0xf2c5bfc74116fb 0x2e0e08a8b818b82 0x1d963b38765000d)))) (q (q (q (w 0x1d9e13e870b1445 0x1fb25c2c3cb15e1 0x2e1e1bb8b7b96f6 0x17044bd81150ece) (w 0x1d9e5958b47055e 0x12a45c4c39b0e6d 0x1c2c4ff44a98dfa 0x1b042544b8b84fa)) (q (w 0x1fa43bb888d0e7a 0x12044cf8b8b06ee 0xf2c39386730ce2 0x1cda254c5c115e2) (w 0x112c2d0848f16ce 0x19cc338805d0c5e 0x1d9c25487270a96 0x1fa65958b47022a))) (q (q (w 0x155c1618b131069 0x1102589c4530d1e 0x23dc1b5825d0736 0x1c403b88af1336) (w 0x268c589899a96cf 0xcbc19484389627 0x23fc22988f69717 0x152410c825d1532)) (q (w 0x1bfc220851909d2 0x1bf25c6c62f0e0a 0xbd426486bd0a92 0x10345c6836106d6) (w 0x1cdc2b58b8b070e 0x1c2c5b38b130736 0x19c415082750c5e 0xf4c1e583bd0ce6))))))) (q (q (q (q (q (q (w 0x1d9c25485c115e2 0x121c5958b47022a 0x290c0c144c98fd2 0x247c11386111487) (w 0xe1c4ee841300ee 0xe6c39b870b0ad6 0x132413e870b1346 0x2bc41e584a90fd2)) (q (w 0x2d1c08a85c10ce2 0x190a254c7671656 0xdac28c88a5047a 0x1b044b186ff0dfa) (w 0x22343a0873d0796 0x20dc3ba87771096 0x17042298557106a 0x1c2c4b844c9822a))) (q (q (w 0x25b424089690992 0x19c43b387270952 0x2d1c59582af0ce6 0x132634784a08953) (w 0x1a3c3b3cb430941 0x68c10947e980ee 0x2d3419d82c49627 0x1df444487cf0e7a)) (q (w 0x128440a881b0eea 0x262c03b868f08a6 0x11d4387870b12c2 0x170433986710542) (w 0x12a45a38b2b055e 0x2cae39389868efb 0x1c3c55989950902 0x1c40c04b4d8e56)))) (q (q (q (w 0x12a43be8b4c96cf 0x132603b84c88953 0xf2c4b089831316 0x1ddc40a888d0e82) (w 0x153c41a88370eea 0x260c229898a8efb 0x2e2e26f873c969b 0x2de4385870f1699)) (q (w 0x229a5c6c4810b82 0x1dfc3e84b8f8a4a 0x2e3423a877c8fa3 0xabc2e0870b0902) (w 0x25f23becb470e1e 0x2d544b14b8d8eae 0x268a5c8c7571336 0x1dec42c8b910eae))) (q (q (w 0x2e3408a85571072 0x1dee15784810e16 0x1dec385875716a5 0x77a3bdc5c10902) (w 0x4541bb4b918346 0x2e560d182f49727 0xb923bfc77f0fdd 0x1df43bd4b319662)) (q (w 0x190a3bdc4a9168e 0x1d5c4d6477d964e 0x258c5bc8960972f 0x1f5e3eb82e49733) (w 0x13025becb7d0e79 0xf6c17a48239046 0xfc41f082f49737 0x1dee387877a973b))))) (q (q (q (q (w 0x279a5cfc74d147d 0x1840c14ba18e12 0x2e962e18a989747 0x1f9c5d3c88b0f4d) (w 0x2eae42a87c89753 0x20625d6c02b0141 0x2ebe3d5881990e6 0xc525b7c11516dd)) (q (w 0x2ebc0c14bb18166 0x2ed640184269767 0x229603b80731149 0x2ede0c18a410c85) (w 0x2ee611f823311e1 0x1a5ddca790f4d 0x2a323afc7610ebe 0x1d8613e8183174e))) (q (q (w 0x1c2c5538a21022a 0xabc4bc8ba780ee 0x2ef624089e7047e 0xe1c1138413124d) (w 0x25e439b8ba70ad6 0x279c33882af0736 0x2ef44d587570902 0x2a9c13e8a20974f)) (q (w 0x1c245d34bbd8e16 0x15423bdcb470ef6 0x1f325d3c775106a 0x2efe3d587cd90e6) (w 0x281c5e0c727147d 0x2e5a5e2c77b1787 0x2f1e2e0872716f2 0x2f1c5e4c7271329)))) (q (q (q (w 0x2de45834bc78e1e 0x1c3c2e08bc7130e 0x15445dd817c978f 0x2f365dd85509797) (w 0x18f25e7c26f1725 0x2f1c5a34bd18bfe 0x1dee5e284a90ef6 0x200c3d4c87b0f51)) (q (w 0x1dea5e3c17d178b 0x1c9c47d477b8e12 0x1c9c1cd899e97a7 0x2f5e39389fa97ab) (w 0x78a5b5c27d16d5 0x2f140c04bd9848a 0x2f7603b818097b7 0xe1a5efc70b13dd))) (q (q (w 0x4440c14be18e62 0x2f963bd8bd697c7 0x1c2c28c8b6b13dd 0x2dae4eb84750e02) (w 0x2f9e13e868f0585 0x10940a483fb17c1 0x1dd43d388010302 0x1dc360873f1112)) (q (w 0x22263ab899d0796 0x1ddc3e58be717bd 0x2dac19d84291006 0x267411f83cb1112) (w 0x19c415080770eae 0x1c3c4c28b470ce6 0x275c38489f90952 0x1dec5f289eb0902)))))) (q (q (q (q (q (w 0x15c2254c77b16ca 0x18f40a487778bfe 0x1f2e3938a068ef7 0x3aa444c1a103b9) (w 0x1f9c1ba4b478166 0x2b1c1ba47758eea 0x2b1e5d781808fcf 0x26b25b2c36301d5)) (q (w 0x12a25b5c99f0e4e 0x1f2c5cf44a98e1a 0x2f7e13b8372975f 0x25b25f2c0270035) (w 0x1dc5f34be98e4e 0x2fb60d080fe97d7 0x2f244c34bef8252 0x2fce157896297e3))) (q (q (w 0x190a5fac7ed06e9 0x1c245e14bf7950a 0x2f9c0808b0497f3 0x21343e78a8d0c82) (w 0x205443d88511116 0x114c24d88171036 0x95c48348178d1e 0x206e08081190326)) (q (w 0x1b04428885b0cd1 0xcec2a987011076 0x2a3444587c90582 0x146429288bd1036) (w 0x2ef4229868f102e 0x279c4bc8a210bfe 0x1c24385857113f2 0x11d4150858b02c6)))) (q (q (q (w 0xabc55386730ce2 0x2eba40bc4a90742 0x205c5d7481b8e12 0x6840d3841a902f) (w 0x205e3a68816951b 0x205c39b858b17f1 0x205e25483a10ce2 0x12042ce881b0e6d)) (q (w 0x205c33884a90742 0x6940ee48178e1a 0x2c1612181929037 0x4645784baf961a) (w 0x24225fcc3d3177b 0x64a5fdc929175e 0x2c2a5fec1010432 0x23c41e9811916ee))) (q (q (w 0x1704386870b16a6 0x2dde3ab89109617 0x2ffe1e5822d16bd 0x8040c981010aa1) (w 0x15c45de88fa9803 0x223443d88371802 0xf2c2e087270e82 0x172411c8b10906f)) (q (w 0x2e0243dc3cb11f2 0x21ec41b8bfb0232 0x20de1fd8baf03ca 0x120443dc727133d) (w 0x20dc4ce89ad1616 0x1cc43978baf0e1a 0x56c5f084130896 0x2c2e5ad8372906f))))) (q (q (q (q (w 0x15c45044b5b845a 0x2e5c5ff85ff0c16 0x27ec2e089290e5e 0x2ba44f44b818e1a) (w 0x18f448484530432 0x20cc4248b490a9e 0x182c2b2883f112a 0x2e040a481631412)) (q (w 0x288c4fd89290b82 0x1c34385844b08ea 0x2c1a2b2c72f0e62 0x58c3088bff0e4e) (w 0x20fe39389ea9067 0x20ce0b188330b82 0xed407f8be503c1 0x65412c841b0772))) (q (q (w 0x172447c8b0d0326 0x2d7a574c5b50b82 0x2c3a583c3d30442 0x10be4ce88f9085e) (w 0x20d45258b530a9d 0x212c1dc888b01fe 0x86412c863d0836 0x20d65868193032a)) (q (w 0x10bc41a875711e1 0x2f845748bff160e 0x1cc4386870b0896 0x1c3441986110e5e) (w 0x1c9c48d442f8aca 0x2ff4578483382c6 0x17045bb83cb16be 0x18242b8891a906b)))) (q (q (q (w 0x246441988350bfe 0xacc41b8565085e 0x9d438687310e5e 0x10be40b84a900ba) (w 0x20ea2b2c15b1235 0x29bc42247e78fce 0x20d630d88338982 0x34a41bc3b707ed)) (q (w 0xd24214483b8662 0x222e0ba8b08908b 0x23bc1e7823916bd 0x5742b88baf0bfe) (w 0x29be59d863c9497 0x292c4878611045a 0x9d4445870b169a 0x26542e0805d0896))) (q (q (w 0x1c3c5c6858b0e1e 0x2ba638689849497 0x12a4240870f1496 0x10bc5f8842f102e) (w 0x292e1f28b9a885f 0xc22217c70f085d 0x123c26784c30a0a 0x1cdc385858b0b3a)) (q (w 0x19c402e844b0742 0x205c39c84a90ce6 0x188c327442f885e 0x19ce282864e8953) (w 0x10a240bcbc70851 0x2fe2584c3cf0462 0x56c1c34b0d8b9a 0x1fbc1bb4b0f8742)))))))) (q (q (q (q (q (q (q (w 0x2dd43a047ef9016 0x2e062e68b7e96ef 0x13a638284e90dfd 0x5ca5c6c33101a9) (w 0x15425cbc0170026 0xd5421f4b9b8b9a 0x66c0ce8aac975f 0x2ef65dd817a833b)) (q (w 0x2f9617382eb0835 0x2fe6005800902e5 0x86c0878bbd0aa5 0x215e57b885697f7) (w 0x15ba57bc6210add 0x5a42b94bfd8c3a 0x3006229855297ff 0x1c1a601c1691399))) (q (q (w 0x15ca337c7030cde 0x22ba323c5770c8e 0xbd2602c07700e2 0xbd2603c3dd07d6) (w 0xd842204c0986c2 0x20ac442880e9817 0x16c02e8388901f 0x1b7436f8aac981b)) (q (w 0x30462a084b8981f 0x1cda609c597153d 0xcbc15b4c158d3a 0x30660278196982f) (w 0xe241c38c0d182d 0x1cda60bc1630ae6 0xf4c1bc4c1b8eaa 0x301a60fc119183b)))) (q (q (q (w 0x308621f84410822 0xd5417a8c0716b1 0x292a5accc2106c2 0xf946054c2386aa) (w 0x179c29a86569817 0x309e5ba8742984b 0x30a622c86c30aaa 0x10ec2208361081d)) (q (w 0x30b631186549857 0x305c617c1631229 0x14bc3108654982f 0x30ce2f486569863) (w 0x30d630e85d90ca1 0x9d4194815f056d 0x2c5a61bc385070e 0x215c3a14b17811e))) (q (q (w 0x1fac60f47438cd2 0x15cc338838890af 0x21cc42c4c1f82c6 0x65c01481929873) (w 0x30f63aa8c149877 0x32c19c4c3f8b36 0x10342088c088673 0x2d52604c43b0882)) (q (w 0x114c42b887310b2 0xacc1c2485784fa 0x310622684f290b3 0x15c2621c40d05e9) (w 0xac1be4c458af2 0x14433c4c478052 0x153c5ba873c9893 0x1dc63b8800696eb))))) (q (q (q (q (w 0x70c0e380a90339 0x30c0ce83d5043a 0x1efc0fa81f1018a 0x19e2054c21d0f6e) (w 0x1d425240c58d2e 0x8762088bae833b 0xe221eac04f0711 0x104452547b7856a)) (q (w 0x85a3dfc441087e 0x3240764baf8196 0xcce19983849897 0x31361c3832f0711) (w 0x3ba404c80b1011 0x2ef42ab4c4f8a8e 0x13c02a80e4977b 0x954207843e98a3))) (q (q (w 0xf7c10e82f498a7 0xf7c17a421d87da 0x4645cd4c5587da 0xb9c17783f898af) (w 0x1f0640587c087f3 0x109a55ec7231579 0x308c6044c5995ae 0x114c51047bf8f7e)) (q (w 0xc3414d4c2393ce 0x1545c64c5b8062 0x20ee02a883a971b 0x1ba262dc27318b5) (w 0x112c24846e98d7e 0x123e225848e8923 0x11ca236c44908d9 0x112423744738892)))) (q (q (q (w 0x11c6224847088df 0xada52dc58114b5 0x1af436c42b784ea 0xa6e139829a8db3) (w 0xa7214bc273052d 0x9cc14f429d84e6 0xa661398298853f 0x304a56ec6bf15b9)) (q (w 0x1ae43644c138eaa 0x1b1e35c86c68d93 0x11ea154c2710551 0x9bc141447b888e) (w 0x1176222845c8507 0xa12371c6bb0dc5 0x9bc143428584de 0x2aee0b58aba850f))) (q (q (w 0x2ada576c95f15d9 0xd745734c5d8b0e 0x2b8e2248ae295cf 0x2c1a614c5cb1851) (w 0x1aec6074b078b92 0x1db63b68006981f 0x1a3b1c763000d 0x1de401240078ed2)) (q (w 0x1da63e982e4804b 0xb923bcc7d505c9 0x207c26042e58fb2 0x1f5641084c08fa7) (w 0x13023ecc8250981 0x22543de44c1904e 0x1e3e439878e8f7b 0x1eb2012c8730049)))))) (q (q (q (q (q (w 0x202c3dd47ad90a2 0x1e4640587908f77 0x1e6a3c4c8830f11 0x220c421479b9106) (w 0x1da644187689017 0x1e123e9c8830fa5 0x22143ca4785910a 0x1fce44287f28f2b)) (q (w 0x1de23b1c8850ec5 0x22143ea4779910a 0x1f1643a87c48fab 0x20ba40fc87510bd) (w 0x21b4003482190da 0xb9643682e4800f 0x20423ccc8470f31 0x211c4184811908e))) (q (q (w 0x1db6423876c904b 0x1ed23ecc8470fb1 0x132c00d47b58ffa 0x1126224801a8997) (w 0x6a221c4430035 0x131400d444b8896 0x1346268801a898b 0x6a3fec9670035)) (q (w 0x26c400d48279382 0x20c64da801a905f 0x6a421c9990035 0x275400d484793a2) (w 0x217e4dc801a90a3 0x6a436c9c50035 0x26f400d487391a2 0x220e4c0801a90eb)))) (q (q (q (w 0x6a442c8ad0035 0x64269401b91ea 0x225649d84d28033 0x134a007c00f09a5) (w 0x254c44a4015802a 0x110e49c844289a7 0x1ff244ac3971575 0x253c41347fd925a)) (q (w 0x20be49f882e904f 0x210a418c9431061 0x256c4234843926a 0x21464af8850908f) (w 0x21b242fc94710bd 0x231c439486d92a2 0x21d64a5887490e7 0x2212441c9311105))) (q (q (w 0x23ac00d48859146 0x228e13e83768037 0xdca456c27d0cd1 0xf2c48348d184fa) (w 0xac14d48eb8792 0x24b656088d091eb 0x3c00a80191399 0x215433149399462)) (q (w 0x1b3429d86fc9277 0xb54182829e9287 0x254e56b8424929f 0x259e511845313d1) (w 0x26064f4868b1445 0x26661e583cf11dd 0x19da4d8c52f0c99 0xd7c62149b5855e))))) (q (q (q (q (w 0x26e6220843b06a6 0xd4c4dec411087d 0xe224e0c9b918aa 0x15ca4e2c17118a2) (w 0x316c0f149d18292 0x43c2ab49d586fa 0x170c0878a989577 0x2ece5d984a49887)) (q (w 0x60c628cbbb0aad 0x31862e1810f18bf 0x60a631c77d0949 0xa9c5984c65979a) (w 0xd4c17a42a5854a 0x181431e4b3186be 0x9c413782c098cf 0x2cf63138b3c8583))) (q (q (w 0x684634c16701fd 0x22ea636c12718d7 0x31be4ab8a311662 0x1e7e0a980070f3d) (w 0xb140898107008a 0xb043d781830302 0x43c2a84c718fa2 0x104c1c34c738b86)) (q (w 0xe3c63bc16f18eb 0x21f263dc92518f3 0x2554160872d0f9a 0x16dc301863c98fb) (w 0x3206209892898ff 0x5f2641c5b718cd 0x212a642c1070296 0x1fd2643c63d174e)))) (q (q (q (w 0x1e5a172c3d905ca 0xc1414d4c89800e 0x198c13f845c9917 0x40c0e04c8d8cc2) (w 0x18a431389388207 0x1dc22984a48383 0x3c00a8850991f 0x22c0774c919472)) (q (w 0x1fc6254c93815e 0x325e1c78436992b 0xe1a64cc0b301c9 0x31e45dc4c9b871e) (w 0x327663c89a29773 0x1b4089845b0049 0x5340c0445b84fe 0x5bc4884c9f80ca))) (q (q (w 0x328e0b888509943 0x23a254bc16d152d 0x2ee611982271772 0x28ca652c5c10c85) (w 0x762653c6b90e7e 0x1c845154ca98406 0xcc2374cab8902 0x5b455b403389de)) (q (w 0xf161e28740956f 0x32b66498c951399 0x32be0b3816d1399 0x153a601c1711805) (w 0x32544234cb1888a 0x22f463685451926 0x2cba659c907124e 0x1141614b2f829a))))))) (q (q (q (q (q (q (w 0x1f443d780650302 0x89c11e8cb2996b 0x249a659c2190466 0x32de51f861118f2) (w 0x32ac65cc16f0aed 0x20ac3ea8c83124e 0x32dc4d583490a4e 0x190c31e85ff09f2)) (q (w 0x116438a8a331966 0x213c19d84930ee6 0x21dc53c8cb110fe 0x1c546114cb78e5a) (w 0x1cb443b8cb70ee6 0x1b4c207843c996f 0x32f638d899c9977 0x1da43ef4cbf847e))) (q (q (w 0x1f4c4144cc1869a 0x1b22662c5271987 0x15ec2b84cc785fa 0xce620c83389993) (w 0x1322011c0230305 0x20d2665c447088a 0x1c6c4fc4b2f965e 0x32de65b8ccd8e2a)) (q (w 0x325e64083e7192d 0x8fc10c8bb9135a 0x1ae439e4ccf844e 0xcec38f8cce99a3) (w 0x9c413782c2999f 0x1b0c5a5852699a7 0xd343f288250e7a 0xbec3a24cd589f2)))) (q (q (q (w 0x149a66cc6c519af 0x153c3fa84531042 0x293c3a08c7307ae 0x21fc427864309f2) (w 0x1fd6396887714f2 0x1fd222cc4590ee5 0x336453c8cd505c2 0x21fc4278643149e)) (q (w 0x1fd6396887708b2 0x149a66ac4530ee5 0x153c3ed8453104a 0x13e466887410782) (w 0x33761e0874099b7 0xcf44ae8cdb0c85 0x293c66c8a790fea 0x21dc22c887f109e))) (q (q (w 0x32d43cf47f58e5a 0x1cf4641854f0cbe 0x334c22d8107165e 0x1c406c81830302) (w 0x21f465884590fea 0x29e444087d10f5e 0x13e443b8a4f19a2 0x1cb443f884f0c86)) (q (w 0x6000815288b7 0x1f54079811f0c0a 0x1dc66581830302 0x209439e86c30a4e) (w 0x1f941e287950f36 0xd3466087e10fbe 0x33445b488810f5e 0x13e443b8a4f19b2))))) (q (q (q (q (w 0x1cb443f884f0c86 0xdf41c78cbc878b 0x60c161810104ee 0x1e5644087d10f5e) (w 0x1d8c055810307ad 0x149c41587850fe6 0x1e5403b806d00ca 0x20d43a085ab077a)) (q (w 0x334444087bb06de 0x13e43968877149e 0x9fc3b240ab93a6 0x604161814b029a) (w 0x208c414852700ee 0x1ebc05586050fa6 0x293c66888810fa2 0x190c4e984f910ee))) (q (q (w 0x2ae396887f109e 0x2aa081c6c30e79 0xdbc1e282e10632 0x293c667810319b2) (w 0x1f92055c72d10ee 0xd3403b845d1022 0x9bc16f8cd30cca 0x22043e880ab0006)) (q (w 0x2154527810319b2 0x47a055c72d10ee 0x18143a083cf0002 0x60c0c08aad01e6) (w 0x209429380771996 0x1ebc3ed87990ede 0x13e46688b691102 0x21fc42786430206)))) (q (q (q (w 0x1cb443b8a4f19ba 0x117440785268003 0x9bc669866500ee 0x2ac19e80010006) (w 0x336444087d106de 0x333c321810309f2 0x2154527887f109e 0x47a000c72d10ee)) (q (w 0x33244f440039912 0x5242ff80ab93f6 0x403885250302 0x333c321871f08b6) (w 0x213c44087af06de 0x63968cb710fe 0x8645dc8c971979 0x18f216fc227047e))) (q (q (w 0x21fc4278001199e 0x44c0c140018e5a 0x1b401143c580da 0xf5e38a89aa8047) (w 0xfa61f483e7120d 0x2a0a22dc7af1101 0x16ae4f48a2d0d3e 0xb0a302c19f03e5)) (q (w 0x1c544e7478580ee 0x1e6638a8a3e8f2b 0x10240fa84fd018d 0x1e2c3f1834d05ba) (w 0xb74204478b8ff2 0x1dac3ef87fb069a 0x7bc27e80c70f12 0x1e2c3b280f503e2)))))) (q (q (q (q (q (w 0x327c0c0817d00da 0x102605982f4818f 0xe140b7838f1221 0x32ec3a4476b871a) (w 0x1e2e38a8a328f13 0x1e6e51f87511359 0x1f8e1c783e906f9 0x60422dc45b0e59)) (q (w 0x1fce6408c9a8fcb 0x1e623fac865198d 0x120433a47998e3e 0x10941d981f28ff3) (w 0x327c3b287d707fa 0x8e01186648767 0x19a23fdc0770945 0x20341a6845d0d8a))) (q (q (w 0x1ae4331434d8fbe 0x1b1417d873e901f 0x20461ff842485f7 0x2502414c71b1365) (w 0xcec16f487d8e36 0x32f2541c5c10e3e 0x3cc001814d0fe6 0x2a0c0c081830292)) (q (w 0x1c7c44087af06de 0x1724396882910fa 0x1fce13f82bb0b82 0x186e30d85270c81) (w 0x2a0e516875d0cdd 0xe32597c71b1231 0x17fc32085191506 0xfec36080ab8156)))) (q (q (q (w 0x1da41e084250e7e 0x1ce4317861b097e 0x170443e85b90b8a 0x27ca25fc80b083a) (w 0x146c3e9861b8e36 0x1c8441084bf0946 0x1e4c3cb814d008e 0x524079811f0006)) (q (w 0xd2419e81810306 0xaec13f87f3047e 0x171419d836f05f2 0x22043d788090b72) (w 0x21f438f884f149e 0x21fc5b4882910ee 0x47e2e085c90e5a 0x190215dc0f30005))) (q (q (w 0x130430783b309fa 0xece11f87710f3e 0x19a225fc0390891 0x102c22e84250e76) (w 0x1de43b487f7101a 0x18bc055445d901e 0x10941fd841d0e72 0x1b0439080ab8782)) (q (w 0x52c22e83c10e7e 0x20242dc85c50766 0x213c52787c10f5e 0x170443e887f1052) (w 0x32d443b8855101e 0x5243968881047e 0x19a603b81828767 0xdbc01182bb0766))))) (q (q (q (q (w 0x215443e88290f5e 0x32d42e085c910ee 0xece3968881047e 0x5bc39f86c10155) (w 0x171422e8b2f0782 0x1092055c5c110fa 0x7ba22ec3c107fa 0x2ab4307864109fa)) (q (w 0x1c8405541ef88ba 0x1b400180f503de 0xecc0c0817d00ee 0x20242dc85c506de) (w 0x213c52787c10f5e 0x172443e887f1052 0x21dc42a880f0b82 0x1cb4440823f196a))) (q (q (w 0x1c7c19d833d0686 0x2ae0008799023e 0x18120f7cc79165d 0xb8418d83b3863a) (w 0x1ecc260834d0c1e 0x52c00387710ebe 0x60c03b8cbd03de 0x203c43e836f0576)) (q (w 0x8c00140078046 0x1c038818301e6 0x1902003c87d06de 0xd343e9860f018e) (w 0x1c40368077101e 0xc740f640238302 0x7bc07a80230636 0x5f40368cbd0006)))) (q (q (q (w 0xb7c65a80070302 0x1f043d7833b06de 0x1494252400390fa 0x47c0558002800f) (w 0x215442788290e3e 0x1cb4440887710fe 0x17042e285b90b92 0x27ba000c0010f32)) (q (w 0x42e080038e36 0x2ae38f8a228047 0x2882063c2b30719 0x401180f58e2a) (w 0x47e08385508047 0x1db43e282871969 0x3d20f6c7db0fae 0xdbc08f81ed19ba))) (q (q (w 0xf144df894d1436 0xd0c19e823f0f5e 0x21dc53c8a4f0006 0x288a001c72d1102) (w 0x5441340f58c22 0x247a0f6c00f0032 0x247a143c227193a 0x335a07acc9d01ea)) (q (w 0x3d431e42df85fa 0xa1c396887f109e 0x600080230006 0xe30681eb0815) (w 0xc320851b1919 0x1da43bc880d0fee 0x213c43b8855155a 0xec43e882c110fe))))))))) (q (q (q (q (q (q (q (q (w 0x22044048429084e 0x1c6c4fd40038e5a 0xc07ac4030047 0x1cb44408809084e) (w 0x1da44068c8c8007 0x3d4396887710aa 0x1ebc001818100ee 0x109c1d887d10582)) (q (w 0x22044048429079a 0x16e439d861b0e5a 0x220440484290b8a 0x1b416340038e5a) (w 0x20a400141eb84fe 0x9fe2bd8a908007 0x198a001c0031999 0x2154172827b0606))) (q (q (w 0x1f441d882c110ee 0x170c2e0872d1102 0xa1e2e0836f0f16 0x32ac2a2869f0965) (w 0x1c544f388bd1456 0x1d7c0838553089a 0x18403b806500e2 0xf6463887210fe2)) (q (w 0x1e5414382db0802 0xb0443b8a7906de 0x202421484270762 0x1cb444087d103d6) (w 0x400185c30b82 0x60c02282ba8007 0xa1e16082c50302 0x5f2011c71f0045)))) (q (q (q (w 0x2efc16342bb8f5a 0x2da443f434d8306 0x102e2e083d687b3 0x3bc208840d0811) (w 0x9742a2836b086e 0x28d448389e7117a 0x1c41c7871512b6 0x10261f4806100ee)) (q (w 0x13f63e488550cc9 0x15343f18277058e 0x116c20481830202 0x170400180010816) (w 0x32fa001c0230b86 0x8e001822703de 0x1e221ebc23f07ad 0x22bc48b875106d6))) (q (q (w 0x10264f3893f13c6 0x8f445e836b1965 0x8cc1f484090e2a 0xf5c10c8227047a) (w 0x2da401185c1191e 0xc31b872d10fe 0x9cc25f40038b6a 0xf5e56b872c8047)) (q (w 0x7ac14343e98852 0x1cb444087af0fa2 0x5bc1c641eb9366 0xe3402e8576850f) (w 0x20ac07a87788813 0x18f408184f90a4e 0x1dc03884270c86 0x7ac4048a4f109e))))) (q (q (q (q (w 0xf04440887710fe 0xfa439683cf079a 0x33344a089f3133a 0xc000836f0e36) (w 0x7ae38f89fa81eb 0x27ea205c4750aed 0x18f463c89190c22 0x1c6c396887f109e)) (q (w 0x20b207ac00301ea 0x154429381070eca 0x12fe658806500e2 0x1cf22a6c4d70ee5) (w 0x12fc163854f0cbe 0xb92302c4f9078a 0xb141d8832104f6 0x31cc1f48427058e))) (q (q (w 0x181451989ab097e 0x190c31e854d09f2 0x29e4527884f078a 0x21fc40487af0fa2) (w 0x1cb463e888110ee 0x16943bd818085cb 0x124c03b87af109e 0x1cb4172888110fe)) (q (w 0xdbc31781750e2a 0x3d42a580030002 0x40408787e285cb 0x12fc163818304ee) (w 0x18f42a684f90c0a 0x293c42783c50c86 0x21fc3d787d114f2 0x1cb463e888110ee)))) (q (q (q (w 0xb9407a80030002 0x1cb43b9887685cb 0x3d417283b188a6 0x32043b540f58006) (w 0xb141508227047e 0x5de0bb855085cb 0x109a25fc36b117d 0x1e740a946058802)) (q (w 0x109c66e83210fae 0x11466882c11012 0x60c07987d1058a 0x26b2160c7af0302) (w 0xc8607a871f047e 0xb920f7c22703dd 0x3d400181ef02ee 0x1f4443b8a790642))) (q (q (w 0x6000872d1102 0xe066853301d5 0x14cc37284870a2d 0x207ac629019a) (w 0xa841c640018e3e 0x6422541778292 0x1f6443386c683df 0xc8643886e285cb)) (q (w 0x2aa000c0010155 0x602000c0010d1a 0x1c7c504461b9482 0x1dae3908a008c6f) (w 0x1f6a3bdc3c11021 0x19da3c4c33d0686 0x281a3c5c6e70566 0x431b47958e2a)))))) (q (q (q (q (q (w 0x1e5e20884388003 0x19043cccb270949 0x5de0bb82c28f3b 0x1ece3a587250dc5) (w 0x1f8e2e0871b13ed 0x91465647f18002 0xd8c1ab8b948fe7 0x15141228cad0426)) (q (w 0x31b40b780711176 0x28c44ab89250582 0xf344258a4f140a 0xf3c482842707f6) (w 0x1fde42988090852 0x32b410983631729 0x202e5188957048a 0x2ab2406c0011479))) (q (q (w 0x202422c880f8ef6 0x2dd2408c8531096 0x190c66286c309ae 0x279466489f71022) (w 0x20464e58a2f12aa 0x214c2288809101d 0x180c306864318c6 0x3374536877a901f)) (q (w 0x1dc290880e9043 0xcf41a18811155a 0x272c51789550692 0x180c30685ff1042) (w 0x109c58c82c4901f 0x2ab420182a31053 0x44c3a08765079a 0x31c46328891020e)))) (q (q (q (w 0x20844118cc500e2 0xf3420188108547 0x11644008429084e 0x190c4fb82a30a46) (w 0x25544f287f71992 0x18342ff89cb145e 0x24940b7880f0c06 0x15c2151ca050c22)) (q (w 0xa8c249871b0b4a 0x17fc308892502de 0xa8e502862f02ea 0x14042a287fb13c9) (w 0x1b6c371870309f6 0x1f743a588710e4a 0xd2419e841f1176 0xf3451789550676))) (q (q (w 0x273409c81d8883f 0x2d407380c90412 0x1fdc2a282450382 0x1dc03889e51176) (w 0x24941608c6d00c2 0x1b0420f8427080a 0x296459289050e7a 0xf3c1e68809149e)) (q (w 0x212c424884d077a 0xa8c31e8b5f10a6 0x1fc4406875d1042 0x287c39c8a050c5e) (w 0x2492104c0011352 0x17fc51e86111972 0x151445d42a38902 0xb0619d83490e0e))))) (q (q (q (q (w 0x12cc0e084eb03c5 0x1514057880b048a 0x18403881391176 0xacc15a82bf139a) (w 0x5bc636838d0542 0x109c1fd8405124a 0x1b0432e89050582 0x1d7439e83bd079e)) (q (w 0x1f445278a3d0e82 0x18f4429884b1012 0x26a439c862f0546 0x1a0c51484810cfa) (w 0x287c34789e50fc6 0x8260008a050412 0x15ca151cc030ae1 0x107e24182c182e2))) (q (q (w 0x28a222cc8090849 0xa8416145018e4a 0x1eca3fbc38d0fe3 0x1f54556886b07fe) (w 0x41048a648f67 0x1ea440184248413 0x203e5e281829017 0x1d2a408ca590e95)) (q (w 0x21ae21388219126 0x21c62f985df1271 0x129243ec16f1249 0xb0a449c7ab1032) (w 0x184463d49e39756 0x20340008209140a 0xe2413b87f0946b 0x604080814906fa)))) (q (q (q (w 0xef43d787d10306 0x1f8c31e8b5f10a6 0x82451a8a83871e 0x279403b8a1f0d1e) (w 0x2b5e0008a650002 0x2c9e1b582510879 0x1d4451d87e314dd 0xdc01c837c965f)) (q (w 0x13b437384731496 0x113459787070e0a 0x255c34f84810966 0xe3c28089f71462) (w 0x15141b580610e36 0x2992597c0711176 0x196c2a74a839506 0x212c53c8a4f0e7a))) (q (q (w 0x2a0c53187e30c7a 0x287c38d89f7165e 0x8244068a05146a 0x321a104cad70002) (w 0x24e23f1c5c3021e 0x3aa406c52d0a6e 0x31ec4d44a35815e 0x2814104823f044e)) (q (w 0x1dcc40040018002 0x249c3088a3e8413 0x2a0e0a48bda94c7 0x288a56bc80f084d) (w 0xf143b24b2f8e4a 0x1d0a5bacc9f190a 0x2e5613d83cd0d8a 0x2eae0c08bbb0a9d))))))) (q (q (q (q (q (q (w 0x8a5dcc61116bd 0xf3c5884bdb802a 0x2d8c2124c638b92 0x183430187d896c7) (w 0x1834301882298e3 0x31f653c855298e7 0x13f613784fd19a5 0x322651c80191921)) (q (w 0x2742646c8111091 0x2a1431e49d188ea 0x29be2e08a6e950b 0xb145dfcbbf0301) (w 0x32462e0863c858b 0xbd264bc72513e1 0x1e7264ec36106aa 0x524205479d8a4a))) (q (q (w 0x60c52086408817 0x327e24685729483 0x12923ccc7990c71 0xdac2204b439686) (w 0x638780009957 0x7be23e848303dd 0x112a656c35701d5 0x118c25c412b8256)) (q (w 0x76265ac5391967 0x29b42144cb7834a 0x32ee240857494db 0x32f623e86290add) (w 0x2afe55f84730969 0x32d25dac7a91769 0x151425b4cb58116 0xb42574cbf80fe)))) (q (q (q (w 0x11cc25744b7896e 0x120c0b88574998f 0x333e05a81e2999b 0x334e1ab80cb01d5) (w 0x335e308840510d5 0x1a66cc81308f5 0x13fc320400780e6 0x181266dc51b0936)) (q (w 0x1b0c3304cdf8682 0x13b42374ce188a2 0x339623a849c99c7 0x26ba081ca4f0205) (w 0x339e22384450936 0x33a6076802701d5 0x1902675c3470851 0xaac1c24ced8c1e))) (q (q (w 0x33c653c8b9a99df 0xb62141c3010505 0xf2c39f4301851e 0x142c2b6848e99e7) (w 0x131c2fc4cf580b6 0x1d5c39b45f98bfa 0x2a7a67bc6af0bfb 0x14943204cf98b22)) (q (w 0x14ac32a4cfb847a 0x144c02980d48a57 0x87610e8c0880a7 0x155267ec45316a1) (w 0x340642d8cff959e 0x1282681c1630325 0x1442484d0588a6 0x16140ae8a949a0f))))) (q (q (q (q (w 0x342e360866a9a13 0x19aa624c04f1891 0x1b343834d0d8d9a 0x34463bf83789a1f) (w 0x344e1c4804f0329 0x2d7a68ac1630ae1 0x2c1a68bc5c907a6 0x1b4c3a44d198c22)) (q (w 0x347653c8c569a37 0x347e2e0863d1096 0x66210ec7510439 0x58c2b94d21810e) (w 0x349628584909a47 0x1ec1258159032d 0x64c02681989a4f 0x34ae28c80ec9a53))) (q (q (w 0x34b633a842f0ced 0x34be41c8c390cc9 0x34c60968087031d 0x2aea199c3350665) (w 0x1a646964abb88a6 0x1cdc38685a08d33 0x161c24084ae8b43 0x34d62a087069a67)) (q (w 0x155a4e0c2691381 0x8140ed4d3788a6 0xb7c21441ff83fe 0x150432a4205879a) (w 0x34e62d4855085bf 0xdd415dc2bb0fd9 0x34f63ac86509a77 0x5f2630c23318c1)))) (q (q (q (w 0x1a942484d3f98a2 0x17046584d418d6a 0x350e3aa864c9963 0x2fd26a2c72713a5) (w 0x1c8c4db4bf599fe 0x15042c0864c99ff 0x4ec23385609a8f 0x1d3c2a386529a93)) (q (w 0xf3c2e68b109a97 0x10a406c87829a9b 0xf3c32181c5040a 0x271c49b85c90472) (w 0x13ca002c4bd000a 0x1a3433241c58a7e 0x19ce3108672897b 0x12823c1c0bb14a9))) (q (q (w 0x3c221493787b2 0x4641ba49c78032 0x111c34884a09a9f 0x9f425e4d51888a) (w 0xfbc3a444bd888a 0x355612681929aa7 0x1cb26abc0990329 0x1a446a883d987b2)) (q (w 0x34fa6acc0771aa3 0x150425b4d3f8b9a 0x1c844e14d5b8902 0x270c54889ae9abb) (w 0x331e25b8cc69abf 0x34d42a085810da2 0x2d062228b409ac3 0x21726b1c5310ca9)))))) (q (q (q (q (q (w 0x142c2b94d658efe 0x15f42b84d678ae2 0xdd453581c29ad3 0x35ae29f870694d7) (w 0xdca54ac5831529 0x8b431e4d6d9aca 0x35c61a484269adf 0x35ce13e86830cc9)) (q (w 0x25926bac2610ca5 0x16c2b84d778d62 0x12242ba4d798ade 0x35ee0b685768913) (w 0x19e402c85830ae5 0x14ec32b4d7d891a 0x360612486509aff 0x360e22281150aa5))) (q (q (w 0x18f26c2c0730301 0x146431c4d878432 0x362e113863c9b13 0x193a54bc623152d) (w 0x8942124d8d8a6a 0x36461b387069b1f 0x364e0ab812301fd 0x271e4e48015138d)) (q (w 0x122631081610911 0x154a4e4c61d0b65 0x120433d47e78fce 0x365e35887369b2b) (w 0x36662f482490c9d 0xdca6cdc1250885 0x29cc3a54d9d8796 0x366e09a8d9a94e7)))) (q (q (q (w 0x14fc6cfc0b501dd 0x368e05781d89b43 0x109235bc2b90d6d 0x182c31e4da58472) (w 0x36a6248856e9b4f 0xe326d5c23916b9 0xe741c44dad87f6 0x270c4b28daf855e)) (q (w 0x274a6d8c6850d22 0x1c2c6d9c9cb0e3e 0xe746a889649b6b 0x111c1ec84a09aa3) (w 0xabc16a43d9888a 0x36e604181969b6f 0x339a689c15f1a25 0x96c0c9477d8efa))) (q (q (w 0x36ee0b18cfe99cf 0x1cb26dec2af1ab9 0x12f442a8dbf90ee 0x272c4b28dc18d1a) (w 0xe4c1d0839d12fe 0x345c2f788f29b87 0x16b410c89cf138e 0x370c2b081930e26)) (q (w 0x142c2ff871b12fe 0x15fc0b185710ae6 0x36d44df8d45136e 0x271c6068d9a938f) (w 0x370c0b1857f0ae6 0x36d44df8d45136e 0x1a2c33f8d5e938f 0x371653c8dbe9abf))))) (q (q (q (q (w 0x215404c84bd12c9 0x1cb41ec8877135e 0x65438a806112fe 0x154c6588101139e) (w 0x58c2228d5f1b8a 0x25fa6e2c9b31b86 0x32c425e89cf0e2a 0x1cb443b8a7910aa)) (q (w 0x25926e3c68b1366 0x26bc1c48dc71b7a 0x58c4e38dc50b12 0x26fc6a289b71b86) (w 0x58c1c34dc59b6a 0x212c6c484b89b8f 0xadc53c86b50132 0x10bc65885c10922))) (q (q (w 0x273c2ff850b181a 0x58c38485710ae6 0x272c6e3832f0b16 0x36d44df8dc31b8a) (w 0xe244d98d45136e 0x36d44df8dc302c6 0x271e4e38d45136e 0x35da658c4450aa5)) (q (w 0x35de33e89bf1682 0x4640c9825b11e5 0x166c1d08cb10202 0x18425089ae9963) (w 0x111c12d8199162e 0x17342aa4447888a 0x111a2aac4450232 0x110c2aa88f3025a)))) (q (q (q (w 0x2b3c658815f02aa 0x19f46bb885b16d2 0x26ec38489cf0b36 0x25fc6da83a1138e) (w 0x306c38689b30e1e 0x271c4dd83a10b36 0x9f46b644479b66 0x12f64b283cb097a)) (q (w 0x155601680370329 0x18aa42dc0511a45 0x80423989c7898e 0x11f40cb870b0e1a) (w 0x2ffc1c38571094e 0x2c5e1d081630aaa 0x65c6cd885b19fd 0x12f44e54cb18326))) (q (q (w 0xe841ce899712fe 0x272a25ec3990726 0x35de6e08d6d8e1a 0x108a6aec6a11ab9) (w 0xe2c16883fb0676 0x215433282771b7a 0x1cb444088771012 0x2b844e14d89888a)) (q (w 0x272c6ae8d890cfe 0x12f46bb89650e1a 0x35de38d897e9abb 0x366a6aec9971aba) (w 0x99c0c981970102 0x2c1c4894d898b1e 0x4c44bf889511e6 0x22aa44ac1371b36)))))))) (q (q (q (q (q (q (q (w 0x24c10c89af0f3a 0x6540c980610132 0x15c46af85ff112a 0x26ec39189b70afe) (w 0x111438689cb1b12 0x1ddc4db479d897a 0x172410c872316be 0x99c4dd825911e6)) (q (w 0x1c344e58cb11aba 0x15fc67f4895897a 0x1c344e58895160f 0x129c131809e912b) (w 0x15540ca819310b6 0x4dc6e0897e894f 0x111c3ce8965094e 0x129e25e8b070ae6))) (q (q (w 0x26da25ec3cb1aed 0x1c344e58723094e 0x129e44a84bd132e 0x40409b837512fd) (w 0x2204030877f032a 0x11944d7872d07b2 0x2c1c4e543d9888e 0x36c41ec879d8e1a)) (q (w 0x272c2238465135e 0x129c4df84bd0e1a 0x1724292877c87b3 0x98c4dd88f31156) (w 0x32c410c826704b2 0x272c2238465135e 0x265c25389bf0e1a 0x272c6d8879d07b2)))) (q (q (q (w 0x26fc23289af0e1a 0xdd21ecc447094e 0xe4c4bf83cb0202 0x1a4439688810efe) (w 0x11944d7839d12ca 0x265c22384a7137e 0xf641d089cb0732 0x345c0f48004897b)) (q (w 0x23cc489831b07fa 0x92c21284291376 0xf2c10c826504ae 0x293c44087bb1012) (w 0x1cb443f884f10ee 0x18425e8190800b 0x354403a88ab000a 0x26bc1ce89650d22))) (q (q (w 0x111c25389bf08ca 0xe4c4bf83a11396 0x2c1c1ec8399132e 0x161ec83a11396) (w 0x36ec0028713139d 0x1c2c23840059ada 0x26dc0b1858b0aaa 0x1600284471a8a)) (q (w 0x155458b8c5d0885 0x304c223859d02c6 0x35144db4005800a 0x1c7c4e54005800a) (w 0xf662c48a9083d3 0x36ca221c219032d 0x96c0c74005800a 0x141d081e8888f))))) (q (q (q (q (w 0x6a407f400593a6 0x146ac88ce8353 0x11961e5842483d3 0x12bc25b84ed08e5) (w 0x3c00c883088e3 0x1e32253c9f5002a 0x20c225ec48d0192 0x2a82276c121025a)) (q (w 0x8845ab4555869e 0x294a3bec5c31692 0xe7c53b478d8b82 0x90411688a08f3b) (w 0x225611f8b1e8f77 0x22ae085811b0ee1 0x21ca479c5c10ee5 0x238400780150032))) (q (q (w 0x244e2eb89c891c3 0xc60188027059d 0x19024b2c3d315f9 0x15da4cbc5250456) (w 0x34e06984870a26 0x63c0c980950b3d 0xa2c1ad82d28b3f 0x16142ba49bb8112)) (q (w 0xbbc1fb49c982c6 0x9bc6ce43f785ce 0x2b627180ac93eb 0x138e2e483cf16bd) (w 0x5f2550c2af0709 0x33c43d3480b9016 0x18446434afd82fa 0x2c5e2088cee960f)))) (q (q (q (w 0x2b5e038834915ad 0x74e07681d301d1 0x305a58fc6110c79 0x9c43c24b57983e) (w 0x5c4558427184de 0x2ac622986648f0b 0x1c7c4ae4c1f84de 0x32c6387895592aa)) (q (w 0x321a678c21f0849 0x170c67fc6110442 0x354603881829a8b 0x12f26acc85b032d) (w 0x17042a844bd80fa 0x357e29286429abb 0x123a6b6c22f0305 0x24ba6bbc6770a1a))) (q (q (w 0x369a6c4ccb113ea 0xa2c16c4d9b844e 0x16662cc8aa49b3b 0x25722e9c4d90ba5) (w 0x35946c4495d8e4e 0x19f4357893d183e 0x1c2c4a6870d1282 0x307a552c70912b2)) (q (w 0x2c0c32b4c1f8d1e 0x24f42a08b039a6a 0x1cdc1cf892b183e 0x170436089490b06) (w 0x22443a0873f0b6a 0x2b043bf8c391002 0x25744a289f50fd6 0x1c2c4a6870d1282)))))) (q (q (q (q (q (w 0x2a94658892f0796 0x36224fac70912b2 0x17043a088910efe 0xf2c4fa87551292) (w 0x1c34384894112b2 0x23124faccb1125e 0x2a62138c2710742 0x110438382190a32)) (q (w 0xde433383bd0d82 0x20f441c877f1872 0x170422981151a6e 0x25344a488c5127a) (w 0x160c2c5858712b2 0x1cdc38489410e16 0xd9c35883a90e1a 0x2514658892f04de))) (q (q (w 0x27d4499875712ba 0x1a3c03b84fc84df 0x2534462893d08a6 0x1cdc385858b0b0e) (w 0x24cc3ab895d128a 0xe6c137892b13ea 0x9c227ec9f51266 0x307c42e87d10cfa)) (q (w 0x9bc49586af127a 0x9c627e86a9129a 0x199e6588bcf125d 0x199c462858b182d) (w 0x307c42e877f04e2 0x1abc34e894d127a 0x25744a284fd0d52 0x2502137c26f1256)))) (q (q (q (w 0x2bc2137c26f0e1a 0x55c54842718b82 0x1c1c28486e889fb 0x151c61645098dfe) (w 0x9be13789548ccf 0xca462c3ef1589 0x2d62019c5610e2e 0x2ae4396492b8732)) (q (w 0x14467492f86e6 0x14e1058052800b 0x12467c581152d 0x162427e49339b06) (w 0x23163a888c489fb 0x12f249ecccb0009 0x172c08144bd82da 0x25061148cde8207))) (q (q (w 0x323a3dfc38f0f7d 0x8e463149458d1e 0x25361168cd69293 0x2b5a4aac7531381) (w 0x8cc62149598476 0x1f8e11987e292bb 0x2924e0c74f1ac1 0x51a051c0a30012)) (q (w 0x1532052c1410016 0x25c45d414189b2 0x2144e6414792ee 0x3e42b9408592ee) (w 0x16dc2df84c08a9b 0x2a5e00c8bda93eb 0x2a966028b2d11a5 0xb0a140c28106ed))))) (q (q (q (q (w 0x1c1a153c2a700ca 0xdea55cc6d306c6 0x20944334ad79592 0xddc6b28664904b) (w 0x194c2a085a2965b 0x28740f645a38ca2 0x2876346897a83db 0x2f3e00880090289)) (q (w 0x153a095c13d0255 0x2e2c2a7413d8b76 0x2e2e5278a790b96 0x64a5edc1331a41) (w 0x2402602c1570246 0x1c7c45d4c1f8e52 0x28c438f8a389887 0x18443058a089463))) (q (q (w 0x246c304892898c7 0x1c7c4944c6398c6 0x32c638f8a16991f 0x23a2665c72313f9) (w 0x227a66bc8a1046e 0x335e66b82210456 0x337e29d85e90ca5 0x348620983970715)) (q (w 0x33aa6b0c3cd0e81 0x59c2b84ceb8476 0x14c40074d838c46 0x136431e4d898a7a) (w 0x9bc05444d98c82 0x303e1378c0e8153 0x1d7a152c26f0549 0x9bc3b1475f84de)))) (q (q (q (w 0x1dc613787708ec7 0x1db23b2c26f0ec9 0x9bc3ed476d84de 0x1f7613787dc8fb7) (w 0x1da23ebc26f0fad 0x9bc3bc476984de 0x1e7e137879e8ef3 0x2ab23d9c26f0f65)) (q (w 0x9bc3c44aad84de 0x33061378cc08f13 0x22aa5bac26f16e9 0x1464383426f84de) (w 0x369e28d8aac9157 0x2a526c7c4051b1d 0x15fc5024db182de 0x165446b4db391c6))) (q (q (w 0x23522cacdb30afa 0x27326d9c9eb0b16 0x1dc26dac121025a 0x4240f881f30086) (w 0x7ca6ddc117037a 0x67c021c1f10086 0x36ec2e9810b04de 0x13043e987b51082)) (q (w 0x18f432084d909f6 0x213c3ff87bd0d76 0x16b431541f1900e 0x1a6e34d87f88ba7) (w 0x2ab26ddc76d0fb5 0x23921a3ccc5068e 0x16546d94dbd8e12 0x1c244fc4db38e56))))))) (q (q (q (q (q (q (w 0x2d6a6e1c70d1b83 0x12844eb4b5b880a 0xb5423a848100c2 0xabc3528b250cf6) (w 0x200c32f865d073e 0x9f42128b6312d6 0x1a644f78b5b04ee 0x1d2c36d870d13e2)) (q (w 0x18446e18725080a 0x19763938b61045a 0x197e15786a10ced 0x9f45b0c717143d) (w 0x27dc5ad865f12ee 0x1d2c36d865d1452 0x1c7c3928611080a 0x197e08a8b5c8cbb))) (q (q (w 0x7c416e82e10f65 0x190426c85c109f6 0x201c4278c830c7a 0x1d2c35d842516ba) (w 0x184432e865f000a 0x25b20f8c405045a 0x226a16ec9ff04fa 0x8b420281f108b2)) (q (w 0xc3c182870083e3 0x1e43af878088b3 0x1f6c3d883b280f3 0x13021d9c76d0eca) (w 0x97421e465d8ee2 0x1ec60b485708f03 0x7f60f081fd03c5 0x2d6e16b802b05a1)))) (q (q (q (w 0x371638f87211459 0x372608a810d11f1 0x372e13385850cad 0x3736189831103c5) (w 0x17426e7c3931899 0x19aa2e8c7d31082 0xbbc1fa4295852a 0x162458043f585ce)) (q (w 0x181c30088228fa7 0x181e18f86e28c03 0x1972371c3c91a9d 0x17046b7465d889e) (w 0x4d42c985609083 0xa4258459388ce 0x2202580c4670ac2 0x58c6d747ef8fde))) (q (q (w 0x35be13e82c69a9f 0x1afc33b805d0ce9 0x35ee2468d7a9ba3 0x60a6e9c1630711) (w 0x1c9451c4dd58446 0x5fa6ecca271baf 0x9f41bd4ddb822a 0x289c3518b889bbb)) (q (w 0x9a432b4ddf9bae 0x375c34e8a269bc3 0x2e262c18b889bc7 0x34b42478a110eb2) (w 0x1afc6f186751ba2 0x133e6eb8a27099e 0x28443ac85971bbd 0x1afc26786a31a5a))))) (q (q (q (q (w 0x85a267cdd7144e 0x1f741904dd184aa 0x133e2678a308643 0x340a02cc0591831) (w 0x4940ca4c198732 0x151c37e4d0382ae 0x1afc6968a110eaa 0x58c0cb4dd78d7a)) (q (w 0xdb46eb8a309bbf 0xbb626782f105da 0x64409681210895 0x316439642f184ae) (w 0xbb434e8a3086db 0x133e35f89b485db 0x26d62c18597091d 0xbb617686a1099d))) (q (q (w 0x1f72267c15d031d 0x27d462cc3bf078e 0x289e3928a269baf 0x2842543ca870845) (w 0x35e46d44a118eaa 0x379611f84269b53 0xe2a176c2ed1bb1 0x1dc1634dd982c6)) (q (w 0x15cc68381909bcf 0x21e643c872c9a0f 0xadc160c05d0581 0x17602e84909bd3) (w 0xbb435e86bf0dfd 0x1afc6968a2685db 0xbb61768a111472 0x1dd235ecb7b06e9)))) (q (q (q (w 0x378c17646bf822a 0x28462298a6e85db 0x1cf2513ca850851 0x2c641634a39969e) (w 0x15c2484a6f8852 0x2c662298c5e950b 0x28c25a7c1151801 0xa0c33042ed85da)) (q (w 0xbec6dd42838cca 0x4f6229813c8ccb 0x1e22518c76910c5 0x1e242144b7b8eda) (w 0x9ec1a182c69b77 0x330e661852884f7 0x190a5f7c16517dd 0x137629084a509ba))) (q (q (w 0x1bc03387630fc1 0x16042544de38696 0x37ae08f879e8953 0x12426f6c0770949) (w 0x8fc2324def95c2 0x37c61cb843e88cb 0x1f6a6f9c5bf0c85 0x37c26fac40307fe)) (q (w 0xb42b04df18826 0x1d4c2f58d529bef 0x37e62a387029aa7 0x355a4a9c9530e59) (w 0x114c5aa4d578b12 0x2ab26fec8551bf7 0x38064a08dff8a3e 0x3352546ca8d01fd)))))) (q (q (q (q (q (w 0x9046b84e038b82 0x381e53c8b489c0b 0x1cfa704c11b0ec9 0xc6415446c58d8a) (w 0x2472154c2c3058e 0x269a39fc24704c2 0xdea705c6b919e6 0x1b1a706c27d0792)) (q (w 0xf343624e0f9ac2 0x1a7c2a084ae8d8b 0x384e34f84ae9c23 0x275270ac3f113a9) (w 0x385e1d2812f07ce 0x1b2e36586ab0e0d 0x19e270bc2591c2d 0x9d417a4e19856a))) (q (q (w 0xe1c1c4840d0822 0x330c2524e1b85da 0xaa63e382a89c3b 0x17a19fc33f0fad) (w 0x96c2cc405f8192 0x1f1e1cc81928b33 0x387e2e585bb1045 0xdca19fc345067d)) (q (w 0x10043eb43458786 0x9644954e2187fa 0xbb4473895f1212 0x388e1d2837c9257) (w 0xe122ccc5eb0b31 0x137c3634e2584ea 0x11dc03484a089bf 0x389e3a78a1688ef)))) (q (q (q (w 0xbd2714c3491139 0xbb457142f585da 0x103e176840e95c7 0x2cfa5b9c2ed16e5) (w 0xbb45ce4b3f85da 0x292e1768a4a973b 0xc22603c2ed180d 0xbb4610430985da)) (q (w 0x30ae1768c2a9843 0x30223dfc2ed0f7d 0xbb46294c0985da 0x31561768c5498a7) (w 0x26e2007c2ed001d 0xbb459849b985da 0x5617680149663 0x327200cc2ed0031))) (q (q (w 0xbb410e4c9d85da 0x2d661768b58843b 0x25520f7c2ed03dd 0xbb42aa495585da) (w 0x36261768d888aab 0xdf2176c2ed152d 0x1efa54bca4b071e 0x3c44147bf8eb6)) (q (w 0xd5c37383389c57 0x94c6a543398566 0x6400a886c9c5b 0x9544744e2f801e) (w 0x38aa39fc73f11fa 0x38c600c8e2b802a 0x1552719c3df0aa9 0x38d6220843b081a))))) (q (q (q (q (w 0xf7c62a85551379 0x2bc01d49bd9c6a 0xefc1e387da9c6f 0x236408a89889c73) (w 0x230408c88ca9c77 0x45446d4e3d96de 0x385638c8e149c7f 0x2e5e13a8b970711)) (q (w 0x3906090812d10e9 0x77405981a305e9 0x2ab2721cb3f03c6 0x105c17a4e458802) (w 0x38cc6f84e478832 0x38ce62a84389be3 0x2422724c40d05e9 0x37c471a4e4b8b86))) (q (q (w 0x39226f8c75304aa 0x115432e4e498822 0x41c089877088ab 0x1d3c29786528cbb) (w 0x393e3ad8b589c9b 0x2c4e7238b1305e9 0x39465ad829f05a1 0xa12729c52d0dd1)) (q (w 0x327421e428585fe 0x393e1308e4e85ff 0x38d4610834f180d 0x17341e98c269c6b) (w 0x93c0c94c2798ae 0x1c3c4ab4e5582b6 0x5944e64e579262 0x35dc33c4e5982d6)))) (q (q (q (w 0x238a72dc6a51aef 0x21b272ec905021e 0x1c3c51e4e5f8e52 0x165c53b4e618e46) (w 0x96c2cd81929cc7 0x1c9c73089949ccb 0x2c5e58b8a4a9cc3 0x28b2733c3cf1701)) (q (w 0x57c09f4e698e52 0x24e207cc0f90012 0x14f449c413f8bb2 0x9046af4e6b8a62) (w 0x39b60938bec9abf 0x1d3c737c5470cad 0x39ce31289389ce3 0x306a73ac25d086d))) (q (q (w 0x39de2cd8c1b8d62 0x39e60978b9d06f9 0x130253dca7b1695 0x17045e54e7b8cba) (w 0x396c004829e9cfb 0x39fe16a82d7060a 0x3a062ec85e90031 0x6024a7c94f05ad)) (q (w 0x224c0c04bb5976a 0x3a0e12f8d4a9127 0x38d26c0c5eb1b01 0x17a409f4e3584c2) (w 0x1b34230866a827f 0x8be1178bca9d0b 0x2f2e2ec8e811c55 0x342e679844d1a15)))))))))) (q (q (q (q (q (w 0x24e2715c1a11399 0xabc72d4e878a6a 0x3a2e3938a169d13 0x1b8a746cc0d0895) (w 0xf1c6074e8f9592 0x3a4e13b8b929d23 0x3a562e585bb1559 0x1b1a74bc50f1271)) (q (w 0x1d947104a319462 0x3a6e20c838c9d33 0x315a74ec6bf0f4d 0x3a863f68e9f959e) (w 0x38d2751c5370e0d 0x203c2124e35872e 0x39de1d68e76901f 0x5f216fc59705bd))) (q (q (w 0x1ca44904ea5844a 0x1f9e22987e69d4f 0x39fa754c14f1a75 0xe7c1578e891892) (w 0x230273fc70b0d4a 0x1b044554eab8b9a 0x9cc13a82d09157 0x3abe29786e89d5b)) (q (w 0xabc53f84ab05ad 0x3ace3a889a89d63 0x3ad62eb85e71271 0x287a75bce470719) (w 0x392421c4eb98e22 0xe5c1b386d31d77 0x2b8275fc7491d7b 0x166c32a4ec1873e)))) (q (q (q (w 0x3a960a78ea49d87 0x2a7a762c1191211 0x114c5654a9f8b3a 0x9f45c34ec784fa) (w 0x1fb45678b48970f 0x3b26292819c9693 0x35425b3c23d16cd 0x111422a4ecb847a)) (q (w 0x1156372867a888b 0x287a067c0cf05e9 0x20c4e64ecd8d1e 0x3b4662a843c9d9f) (w 0x287a50eca1d1445 0x2b044514ed38cd6 0x3b5e72483849dab 0x1b2a6f8c3971be1))) (q (q (w 0x104c71246cb8a82 0xe5c1558e509c4b 0x3b662e18c869ca3 0x11525d4cba906f5) (w 0x1b84435445588fe 0x69405e893888ff 0x3b3a76dc1dd03c6 0x1c2455e4ecf811e)) (q (w 0x198e34186629dbb 0xa845f34edf9872 0x391c10b4ee180c2 0x3b9672383869dc7) (w 0x3b9e1d0815b032d 0xd36038823b0699 0x602774c8010845 0x96c32b406580ca))))) (q (q (q (q (w 0xacc74d4eeb8b36 0x3bb62d881b89d37 0x13b2777caff0845 0x15fc68a44ed8262) (w 0x3bce1c88ae09de3 0x1152742c6ab1d09 0x15fc68144558d3e 0x16663a785989a07)) (q (w 0x1b2a16fc75505bd 0xe8c58b46cb8e9e 0x26f61cb89bc962f 0x3af2758c6a71d61) (w 0x1b2c4e04ebd8ea2 0x8ec03981828d97 0x3b7e76f87ea9383 0x2c4a739c61f1ce5))) (q (q (w 0x5f25d7ce47175e 0x6941094ef58462 0x3be66da81929def 0x257a77dc3990439) (w 0x8ec5da4efd8e4e 0x1842594bb580e2 0x3c0604381909dff 0x3c0e47b81191305)) (q (w 0x762782cec51329 0x1b5c0074f078342 0x288c33f8a2c8daf 0x3c260b588508cff) (w 0x1e9a5e7c25b179d 0x1dc3b04f0b9daa 0x2584347898a9e1b 0x3c4619e8aac9e1f)))) (q (w 0x1582789c6e70e09 0x116c0c14f15806a 0x3c5e03b869108b7 0x3aa78cc3bf0f11) (w 0x24547724f1b9662 0x2bc09d81e29e3b 0x80c6c480e69e3f 0x203834a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(1,7637744768021773295756),(2,548888),(3,99135754568056224505602065),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(17,108312969494662),(18,128450877253388956818538501),(24,6789194545579405975685),(25,8117540287063126081677),(33,86441664369572614550798343),(41,122607224676495),(44,7969822193993922060423),(46,1035941177416278183),(47,59847953106111429574983815),(50,10330361346455935041543),(60,178283314408939000453610389508),(66,74960817064825511073480744),(81,900812294652559497),(82,954862087519273109),(84,38365811920806453636391324482660539411576364630033),(85,15301812324),(86,9887945740058838016004),(98,127008962560166),(99,127006345126038),(103,6862963503626974257287),(105,69823398966405338145874054),(122,1040449725315408017),(124,954848893044170887),(125,837758051981418645),(129,1878069770868924493),(143,1531274456545304595),(149,7859209291242790887558),(158,12544348975607361216585),(159,9150598491985956544632),(160,229253879308365),(163,9150490359409638965264),(187,89467520882627472208879624),(206,99135754491495030840434705),(212,986374640124461203),(224,9150589481488032718968),(226,8707854107422026244236),(233,62870636581021727692275848),(244,66525352976425),(245,14228070484),(246,1026940575633997924),(247,65894390187793823386845316),(248,4685909879624235917343),(253,7047381403118297317523),(254,67405731857672160349945996),(255,67405731727066671241920652),(257,37387782960699731743028992861302489221),(258,114859759342597481028755488),(260,176477790969924),(270,1139516820946174112),(279,27808429928247136207667217),(311,15089819494550180372486),(312,4612122914324513988628),(317,89464348029149190027550728),(319,1040449725718405270),(320,1387164214124249093),(321,881501563393400291938766487556),(322,10773348932546904498180),(323,118210252030111),(330,8707908163811694452869),(331,810742502202318980),(332,1026919682631073957),(333,1026915284316102788),(334,1026919682362613892),(335,1026919682631049348),(337,9150584978438899138680),(338,2150190453584585897409895756611588),(339,89464348038143194538647559),(340,970634455147771775115824529414),(347,1035923583082487942),(349,1391629878721429524),(352,118761685573767),(354,257506036793998641153001570312),(366,8412679160296561352741),(367,1121520017173192864),(370,269902968788186869195566759980),(374,981897982156251301),(376,4381493223491685054086858595696774),(378,102266259734690),(381,1711436584655921197),(383,77378373754336014845100192),(384,70124486754715918167769221),(388,77380550686333686760734924),(400,33551602663459632861003820),(409,16040525999),(412,127005338362001),(415,14610298719827592028177),(418,1387177408666705956),(419,144294679032498808326202026140991415001134),(422,257511174986999933356833144849),(438,4464580475937247068192),(472,4464580495730469937225),(473,1753254225954763819422961832527388271059811970501207703556),(482,10330559509787811454981),(490,101165137207431),(491,21542936680),(492,1040449724912705686),(500,4464580475937112850464),(506,864795044384989340),(507,1135012671898681519),(508,1135011022027219100),(516,999917327528149127),(517,122060219670551),(519,869299742987010207),(527,118761685852295),(535,1121523314164293729),(545,7969822186296669437985),(546,262470492295739760873408970758),(547,68008866462291280396451976),(548,887298196832829572),(549,896305396087570564),(554,127007486189734),(556,1071984268623061157),(557,4464580457792821952520),(558,11806479192865621934111),(562,96718677692073663508422681),(566,1026937276964864197),(567,1026932878649892996),(568,586853704731496090487578239174),(569,1026937276964839556),(571,99135754523020228232028167),(573,12027736550504854511622),(575,314465182650125865319953457184),(580,8302007728900203028615),(583,963883583378350214),(584,1035941177416278150),(595,981901280825409620),(596,68010194889103605864071327),(603,8560262142083443769477),(606,8523364128893101547655),(607,106114751381520),(608,15053020595190753755202),(610,923326993851793540),(612,99135643779503741924089881),(613,932334193106534532),(615,64986551926768805078007944),(616,986377388634980484),(617,119860593524899),(620,1585320401457225760),(622,871608923411475771952847912968),(623,1639370194458026028),(625,4612122919272651685917),(628,1153052362061488304),(630,707149264137011284),(638,1040449724912705683),(640,136354877923448),(644,9445795942810135167150),(661,77379554490087314904653984),(678,972895730300788883),(682,869296994543542434),(690,963854443030954014),(713,990909029500002437),(714,977398225181523992),(716,1139534414273028249),(719,41210611658986026705897795244264685713),(720,633900564306683885593407455384),(721,5192910944804581875748044407046296),(725,968365187806314568),(744,2150173130585465956269840052797468),(745,1008928926910234782),(764,1135030266232471708),(766,1121523865061171384),(768,119687567288493311217205314),(770,11806208967541325561887),(771,1648378493358686257),(781,1589788262325731336),(795,14362288214),(803,1013428126947221654),(814,15089819494548301324294),(815,25692072022796618007052313),(817,13134568225872583925796),(818,517249969057446105599272303691146228449284),(819,77379554463065164230156433),(820,10330505466592283009044),(823,9445795942258902958247),(825,68010194893611054185111712),(831,1035953267077488745),(844,1121527164602982497),(845,1071983720276877513),(859,9150634525732254580777),(862,414377898989232148),(863,1878047777884643353),(866,1711436584656052269),(867,1639370194458083372),(868,1639378441399271468),(869,626467785877943291241995747504),(875,9335119974269313196165),(876,1135037413527748780),(881,1387155418836803613),(884,131407076245678),(927,869283245211238428),(929,309517654655852345188548050980),(943,1751936540138848260),(944,30527332484806378459922440),(945,1769950938648330244),(946,1787965337157812228),(947,31435465893736026298941448),(948,1751958533056086060),(949,126458199482454),(950,1823994134176776196),(951,3318039),(952,1842008532686258180),(953,229254349103172),(954,229252201357332),(955,118761685434463),(956,1769972931565568044),(957,11806488233050628382752),(958,3579091735397427044381),(959,3547445),(960,77378373754336014173970577),(961,4462669916623847844076646281920645),(962,118209849401479),(964,14905446628855839596585),(965,15571148975),(966,4612172460519766794272),(967,3481873),(968,3547409),(970,117659891892310),(971,9445602263833815417007),(972,257520848090887012944982867976),(973,141295700901952),(974,1153058408301666473),(975,25994340227052891329839108),(976,3514653),(977,3350807),(980,3449113),(982,3514649),(983,3547417),(984,122060287959187),(985,519972560299795235629690440237428496515116),(986,3350811),(987,127005942268039),(988,139104864895060),(989,711647912471830561),(990,3383583),(991,1013416031178473632),(992,3547423),(994,3252517),(995,7969862722541807911060),(997,138552827437180),(998,3481897),(1000,3547433),(1001,64987179116064012466552977),(1002,14499618272979467206722),(1003,1783483730447679532),(1004,14942340130748496445506),(1005,1819512527466643500),(1006,1842030525603495980),(1009,436900846605934617),(1010,4464580457792821968904),(1011,3726625148993857298452),(1012,250091696365773245791533867033),(1015,207261498900500),(1016,10921224649951181832200),(1017,5030552625516973389041000359534712),(1018,1783493629475127345),(1019,89467521089827690019848200),(1020,1071984270166909129),(1021,99135754491495030974652441),(1022,756685010740740136),(1028,3547457),(1029,19647332235236435579551764),(1030,1117012568382709880),(1031,19647332235236435579535368),(1032,1860056472475123774),(1035,19647258394216945212899348),(1036,3481929),(1037,66499000599473590939918484),(1039,3252585),(1040,1445725306757038142),(1041,14610298737421724516418),(1042,2990417),(1043,1026900988382969956),(1044,257511175503540295367743766536),(1047,900800198816596040),(1048,954843394345042004),(1049,12950091770787864870978),(1050,2555846082063747991168796903096350),(1051,9298023808193998979227),(1053,113260906021007),(1055,117661972291668),(1056,106390084249006641368277023),(1057,864771401797632064),(1058,11806208974137992675345),(1059,1134987379439861884),(1063,3514721),(1064,80273342496894),(1066,3416421),(1067,37782658488106155097006109),(1068,127006345199791),(1069,972895727280791687),(1071,963850593599782998),(1077,38387453479834795660148768),(1078,1035908187637710950),(1080,9335169515514481582200),(1081,684627416702812184),(1082,1008886589873487968),(1084,28253823080),(1085,117660630114368),(1086,1117010915222290462),(1089,810728206269186100),(1090,657604719426961424),(1091,3137917),(1092,66497856775239681491239059),(1093,136901614051380),(1097,257515709381282286892631638024),(1098,711652310518341665),(1105,1387164214124421140),(1106,756683907134595081),(1109,1153049059767722065),(1110,107598382910851808959569961),(1122,139101979811997),(1127,1013428127148531847),(1128,1387164214594281513),(1136,981897982155882520),(1141,1134992872366907445),(1145,1878069770600489028),(1146,1026915284316102793),(1157,711649014467035166),(1161,1139534415481462938),(1162,12349366422),(1173,1153027615934873624),(1174,1878056573977665577),(1175,544992733543440420),(1177,186922681524277),(1179,13909313446075121041416),(1180,1117012568181407864),(1181,1878060425221546020),(1182,1477236208014221353),(1184,1441187618040832017),(1185,9445804950009323200717),(1186,99135643833552435346219033),(1188,563003284097843229),(1190,4685968444011913281567),(1191,574473093789347041394067308676),(1193,4464580475937247166496),(1194,9335065917328412917905),(1196,2398355975300804935697),(1198,3579051200253008257049),(1202,1711436584387518493),(1203,1026930674659663941),(1216,1026930674659958889),(1227,12986944728737324982289),(1228,810733703222796349),(1240,9445746397716005191887),(1242,9187491977934352736390),(1244,77378373745326614956474513),(1245,8560068465856640852101),(1246,9445872482559229968544),(1248,10330505479785952739345),(1250,64986551998826948334813319),(1251,1008928925903593630),(1252,1013431976379072665),(1254,1116972980930379896),(1256,118761684787223),(1258,4624934140076169162931527503552660),(1265,13171443665532405186568),(1274,123314344747336099095494722),(1288,37782658542160897645289504),(1294,1026913082473914473),(1299,29319919527907518755242016),(1304,32947139744644019507281964),(1306,62870636594536924620898437),(1308,4612172462718655832137),(1312,29319919473846178935898120),(1313,29319919527889374464344072),(1314,828761848849604741),(1315,6936804533563372576901),(1316,6383316631413488566420),(1317,869298644079460514),(1318,1387155418501259289),(1319,3416445),(1320,194072191664188),(1321,4612172460519766851616),(1322,544759509646406076895413289100),(1323,999917878961758361),(1324,3383679),(1325,1013428127551529110),(1326,84627943612266493228793864),(1327,1387141674135953433),(1328,1387144422915022873),(1329,1134993975838253151),(1330,12147720312),(1331,977365239832772680),(1332,977347096280104984),(1333,27807507699133690547486740),(1334,1715907196182986784),(1335,257511175429753319072771342344),(1336,9445746397716005191881),(1337,38387453493361538668937248),(1338,3449141),(1339,9445854480807251869865),(1340,3416405),(1341,1589826199973699657),(1342,101709120864280),(1343,127558852591785),(1344,1044962121573015721),(1345,1445738495661514760),(1346,1035941177416278159),(1347,1391648023146627120),(1348,11400380605617169367072),(1349,15348127970173423058976),(1350,58035486781451014327402643),(1351,229251731456020),(1352,1040450275608436886),(1353,3449173),(1354,1121520016703086742),(1355,7121258459652959781012),(1356,29319845709414273399390228),(1357,1445688469291827220),(1358,160950945671151468505186172948),(1359,1153058407294894233),(1360,127006345199785),(1361,8117540287063462060180),(1362,900803498021822473),(1363,16711122996),(1364,1153060608197492924),(1365,16979525716),(1366,262470492037476332793191841836),(1367,16979525684),(1368,13134550210373489336356),(1369,109959216431156),(1370,7933005284632488460420),(1371,972895730502197383),(1372,9445872504002324045969),(1373,102762421323924269040902169),(1374,2031703),(1375,574473094970082794893887996036),(1376,3416373),(1377,1153060607593390268),(1378,1153060606586618013),(1379,1481701871268839432),(1380,2793781),(1381,382843355278901268),(1382,977365239832690760),(1383,3514709),(1384,855785096015585430),(1385,8560158546095726952584),(1386,905324691513958536),(1387,1535760461839237140),(1388,8302007728899599098006),(1389,77380587521269540660576461),(1390,131407076188334),(1391,8781695137908314874032),(1392,127005942423702),(1393,77379554463061318557016224),(1394,999920078253432979),(1395,77380034010840044710207624),(1396,136901277941812),(1397,7416460413525734768776),(1398,84122774044798),(1399,3121461),(1400,563000534983155732),(1401,563003283292266516),(1402,563003283292266521),(1403,1013428677844263110),(1404,169882935853116),(1405,4612100382582011887636),(1406,37782067953580825005703188),(1407,176475643224084),(1408,66498890031625530464845957),(1409,435603969741889489191269949444902269493308),(1410,65288783377167763232702612),(1411,38386973855492673059938324),(1412,11806479192864883712025),(1413,2398355985748044578848),(1414,68725181423645),(1415,136901949644953),(1416,4612100385331395133472),(1417,549697972062271710891632468118),(1418,2531625),(1419,869298644079419554),(1420,250091696365773224897927086088),(1421,8560262140434176311432),(1422,10201260056),(1423,12987079838376688615455),(1424,11806488200064138477599),(1425,11806488217657465503775),(1426,3449161),(1427,9445602264933595340945),(1428,257520848090832965900962103304),(1429,117659824807988),(1430,3837377668280903565332),(1431,15301664868),(1432,869296994543485073),(1433,3449129),(1434,117657945759768),(1435,229256563753020),(1436,4612122918174146920480),(1437,194069977014340),(1438,1139531116677685405),(1439,1139514621251829917),(1440,13134550210372281212969),(1441,31435465893739874790965256),(1442,89464348029142593159110694),(1443,62870636653085369849487502),(1444,1391665616876118045),(1445,1531279404817883209),(1446,8412616116498780954676),(1447,12544240880419003080729),(1448,563000536661000252),(1449,8412616123095850721344),(1450,13134536684180303421481),(1451,8597155634078012473497),(1452,9445602261633315635357),(1453,8560118009301034123397),(1454,2398355985748044546068),(1455,4612122919274463854624),(1456,136353737015396),(1457,4612172442925433061408),(1458,7674624745369370738828),(1459,10330613552982870114321),(1460,3514697),(1461,14362869824),(1462,1950076232515354632),(1463,810733700538114069),(1464,99135643811030588717342728),(1465,77378373727307818400473245),(1466,983009019136208714960300400665),(1467,187475121897532),(1468,4612100396326712680473),(1469,2150098845719447346883892655210500),(1470,563009333223923732),(1471,563000536660934676),(1472,562996686692261908),(1473,4612122914324849532953),(1474,563000535318700052),(1475,3726656680787848798228),(1476,9445854489604955758785),(1477,229256563695693),(1478,113260906135695),(1479,6641476438213530296372),(1480,66497856896837421320347788),(1481,1387155418031357977),(1482,309516445619311720526128717865),(1483,963871486267080856),(1484,475423382946137693177195593753),(1485,1531292598487195668),(1486,851279847053607069),(1487,141303955308668),(1488,136902620446792),(1489,1261083214357930004),(1490,29319587432472643843104788),(1491,229254349103124),(1492,1265544484197007380),(1493,27808430103891370167156744),(1494,7379454324941129851014),(1495,549697367230418014353709252753),(1496,71333560125763489279221905),(1497,257515709381282286892631621640),(1498,19647332181198187853430801),(1499,29319845686869884097691656),(1500,38388006895682649101434911),(1501,2793753),(1502,227806659411078104409348145160),(1503,1337586683192983560),(1504,16912449623),(1505,16913186940),(1506,2629913),(1507,1445673074249875476),(1508,12080308276),(1509,68010231742057156204273716),(1510,154487558414356),(1511,68009899583546597808709767),(1512,1585389670891225120),(1513,117658214195228),(1514,1121513967375605824),(1515,14227791956),(1516,66497856770734981748236428),(1517,65288783476248604302254213),(1518,10330505466592283009046),(1519,169335864131637),(1520,141303955832982),(1521,10330415389651463372805),(1522,105565935476894),(1523,89464237222577360865640456),(1524,117659019501608),(1525,89464237222577360865640473),(1526,716158662482231443),(1527,117108659953811),(1528,14362771508),(1529,1040437078246555688),(1530,3394583752918306299924),(1531,1445708812874547232),(1532,963857191877664901),(1533,25692182563632427506515976),(1534,1013430327178879174),(1535,118761685827731),(1536,1531279404348022804),(1537,1117010915222388856),(1538,65289927187903518518485139),(1539,869298643609600157),(1540,9445602263833815302304),(1541,9445602261634590810272),(1542,13356171399),(1543,314470321470415540720478142508),(1544,8560302678878136598664),(1545,136904298799288),(1546,1153058409308422328),(1547,8486475169635755163801),(1548,7969961819876021706900),(1549,1121520016770400425),(1550,11363757328497979400212),(1551,126454306889756),(1552,77378373727307818400481437),(1553,9298185943824139460677),(1554,77380587521266241387438240),(1555,563009332753899549),(1556,4612140928724164378644),(1557,77378373745326614956474527),(1558,77379554463065167451390111),(1559,118209849352345),(1560,9445746394417134690464),(1561,77379554463061318959366301),(1562,77379554476576516559077533),(1563,8486358059002543538329),(1564,3481957),(1565,7969822190145161576581),(1566,1121523315909525688),(1567,1121523315909263513),(1568,8707854109071897624645),(1569,136349106561040),(1570,1013431976379195542),(1571,846777897163235461),(1572,127558852092039),(1573,62870636594538024132477063),(1574,12349464726),(1575,8301827554674377588872),(1576,1265562078530797588),(1577,633893309312739995191319216287),(1578,1139516821281816738),(1579,1531292598487392285),(1580,15089914069593136472110),(1581,125355601207437),(1582,1121514518205350023),(1583,27808430103891370167140360),(1584,3579051193653321211912),(1585,117658348167263),(1586,3394583733124747919368),(1587,12986944727639021322271),(1588,968361341395042451),(1589,968361341596369043),(1590,968373436358566035),(1591,9150454357554480742416),(1592,122408425186410819356295234),(1593,119688342092277903713206338),(1594,106115221414038),(1595,118210453504159),(1596,118210453479583),(1597,9150553440594842026014),(1598,229253879201812),(1599,12987079838376621940768),(1600,106115690905630),(1601,12986944727088862855199),(1602,10330559504839942021139),(1603,3579091739247865233428),(1604,119860593524862),(1605,1026918033095172228),(1606,1589840494832894014),(1607,10604191774),(1608,12987070831177568526368),(1609,62871559003799854209179781),(1610,62871559003799854343397511),(1611,126458065313876),(1612,53199119357155448965939336),(1613,106115624247446),(1614,106115355779234),(1615,1040450275608019079),(1616,968379483134885918),(1617,968356942811529342),(1618,12987070831176964505632),(1619,208924121587772),(1620,465513817670859332133254717580),(1621,9445602263833815285905),(1622,7674633752568625479820),(1623,9150553421901131186296),(1624,15033376864),(1625,70125667467949770584162437),(1626,8560262140434175893637),(1627,66195625320336024197562508),(1628,122060220711071),(1629,8523395679932774949014),(1630,972895730905194655),(1631,8560262138234951311495),(1632,32038895664264827462058000),(1633,262472305868950137102397882384),(1634,262470492148165809933201719312),(1635,574473094970082798742581878982),(1636,999917329072070806),(1637,123159664599136),(1638,999917878962102407),(1639,66498484090639526938181777),(1640,208915598762076),(1641,7674633752569565028492),(1642,1878056576125411401),(1643,711654512695975969),(1644,15053002578593220976646),(1645,871608923411475773052359835680),(1646,1711436584052072507),(1647,9445746397714998100125),(1648,13134644787616005333065),(1649,1067478469435760772),(1650,12101960372664677203976),(1651,68010047175511386971357332),(1652,7674638256168252850309),(1653,11806208974138261053457),(1654,12986944721041146249247),(1655,104465954103465),(1656,11806208975238779363357),(1657,1711436585125814325),(1658,122608969900183),(1659,1121515067961516216),(1660,1153058408100339896),(1661,12986944728737324933137),(1662,4612140932572992053308),(1663,38386973855492672992813076),(1664,1607835650210955284),(1665,7933059319581075726472),(1666,99135754586077220420763656),(1667,4665489063924219245439207366377620),(1668,123709487833241),(1669,940904556003774102237438550069),(1670,1044961021390258340),(1671,9445777926760882086064),(1672,1950091627557322772),(1673,972878684850651271),(1674,122060287959193),(1675,4612122919271846379549),(1676,4686035998005518393373),(1677,1153060607593250989),(1678,1878069769794920477),(1679,37782510954692559136620573),(1680,869287647956426902),(1681,118761685827737),(1682,1035950523265114246),(1683,7969822189595405721735),(1684,7969822190145161560199),(1685,6493974569610265034833),(1686,1121527164670107745),(1687,1535784654316535844),(1688,55616491367525793297211525),(1689,75264192600710592740270276),(1690,9445795942809799827632),(1691,12544240884268099248148),(1692,1531276106215890964),(1693,2213847997219260776468),(1694,75263934305763913476087968),(1695,309510702003913204751914942484),(1696,9187528000683587739782),(1697,9187491980684071469264),(1698,4685909890617405841428),(1699,9445746397716005183689),(1700,8117540287063193264261),(1701,9335065933273747423377),(1702,4612068860134003310621),(1703,127008022798489),(1704,10330361346455935025169),(1705,1139540463197888669),(1706,65289115531152180200521876),(1707,64987179224159199817810068),(1708,65289927187891973176606855),(1709,70126220946839223790018693),(1710,1531292599292960788),(1711,12986944727637813633041),(1712,1711436584052072493),(1713,77379554490087314904318097),(1714,2924853),(1715,118761685901462),(1716,1121518367436087446),(1717,9445795942808457445521),(1718,10330307299411780313096),(1719,89464348029142593159110664),(1720,11806208975237504303121),(1721,13134545706772720951337),(1722,77379554490089513994952861),(1723,8560329699376321839238),(1724,122060287959175),(1725,1040453574142976135),(1726,9187523510829600923783),(1727,9445746396616225038496),(1728,77380587521269540660175005),(1729,1013428677843869843),(1730,10330505461644010897425),(1731,1585355586030780508),(1733,12986944728738600050713),(1734,68010268698602297154412704),(1735,11806488200064943775769),(1736,9445795942808658911401),(1737,968373436022988947),(1738,8781695141207319584934),(1739,1153058408301527209),(1740,68010268680583500598075549),(1741,12986944727638752878617),(1742,70124486732196270763475077),(1743,62871706577752443885592712),(1744,7563957791726800871560),(1745,56825417187140972093513861),(1746,11806353092076257116189),(1747,17614238560735380151456110419145769004),(1748,8486502191785355886792),(1749,29318849481640505531146260),(1750,11141300287),(1751,127004935659670),(1752,136904298913951),(1753,1121515609998917656),(1754,9150292209824074612856),(1755,8560329682881567031432),(1756,65289410679057909309161607),(1757,1000352269719158943043914375200),(1758,136899399221272),(1759,27918278760),(1760,136903425753172),(1761,16711123028),(1762,1884281),(1763,118210252177561),(1764,954848886466486293),(1765,77379554481079565961142425),(1766,8744747577974843482260),(1767,99517547618454),(1768,68010268576990810476822670),(1769,118209849376921),(1770,10330316306611035054088),(1771,17614238568164229386743457245607403566),(1772,968378385838686361),(1773,10330559516384411435016),(1774,11363649245956354154516),(1775,7969961814928219381896),(1776,77379554481080115716956305),(1777,12130544221903226470881691335905116169),(1778,11806353092076257017881),(1779,89464347903039054343864345),(1780,8486475169635084075175),(1781,56494056015493839417948360825565659140),(1782,99135754491495030840434713),(1783,62267059304100378577125510),(1784,9335065917327406284959),(1785,12986944723789992796192),(1786,14905541226988472623148),(1787,8117540287059636330629),(1788,9445804952208077619345),(1789,13134536690777708732457),(1790,15385039467770274029609),(1791,17614238560735380151424580822902341649),(1792,3568263527607189246879915393821370851401130001),(1793,15385147562959034818633),(1794,11806353092076256960529),(1795,1878054376632131613),(1796,119989023840511190087385094),(1797,1711473419906539573),(1798,93091014645392451370721300),(1799,940944446718650905946759987265),(1800,8523409190730717511876),(1801,8523368653936024666308),(1802,544749234551770163685759361172),(1803,68916889154720540321357977),(1804,127558852591751),(1805,106115221520534),(1806,3657466509564507952499007104742907191694065672),(1807,119688268305299409180672066),(1808,14610298723676822274079),(1809,7121289988698641997972),(1810,106115221446815),(1811,141304223744096),(1812,5608458752491461615640),(1813,74959267587872811111186552),(1814,9335065933273747415185),(1815,1035947774888738918),(1816,981897982156111924),(1817,633901771793504323591621427362),(1818,9445746381769663594653),(1819,59243416400319521383055493),(1820,14905446628856040955950),(1821,8264952076524132671509),(1822,810733705034899477),(1823,8412399899736201928725),(1824,8264848494286016135264),(1825,5131994375935408803559223275454609),(1826,17614096554156082120668585983861948447),(1827,105014904504479),(1828,106115691282594),(1829,702630817612669013),(1830,9335065933273747808416),(1831,1013416031379800221),(1832,574473094121388438569734209705),(1833,1076486768806142126),(1834,8302007711854551572628),(1835,10939727924),(1836,1116980128896811128),(1837,75264155630653002701127814),(1838,9150287705672744869909),(1839,1035908187637710935),(1840,712756),(1841,9445854485755054194857),(1842,75263934134592488791523476),(1843,562996687027806228),(1844,15436070999),(1845,9150598490336890331256),(1846,815238954265788563),(1847,9445746396616224669841),(1848,9335065932173967360145),(1849,9150598493085333971064),(1850,58337681405931764137042065),(1851,136904298537113),(1852,55617266207344130883035289),(1853,2150158272886700134584116373004294),(1854,37782510914131023553019924),(1855,9187518997882446708905),(1856,1013431426018943123),(1857,9335065933273747398801),(1858,125907840344228),(1859,74961702832839809687953528),(1860,9187518997882446618758),(1861,15033172055),(1862,896317491789316228),(1863,1535774206540029981),(1864,21103746035594396545697033529974014005),(1865,1387199400644091929),(1866,2535563671855448907461402672087084),(1867,9150566957442246238328),(1868,2150098845719631791801134055735300),(1869,127005338362006),(1870,1265558228562255897),(1871,1932112965323366429),(1872,1391681010038906909),(1873,9445795942808457650352),(1874,10330568530181138620436),(1875,126454441107486),(1876,26296350424615404213313556),(1877,5756068766866458976280),(1878,1044936280432255139),(1879,1076486769879949486),(1880,8523373153686220308649),(1881,1157564209099112512),(1882,9335169517714511872120),(1883,774710406245769366),(1884,139104864895076),(1885,77378373745326615896096930),(1886,9335119960524209856674),(1887,77380587498735597725753506),(1888,136904701190294),(1889,77380439947316950446899353),(1890,702630816807034901),(1891,3726625148993387438100),(1892,99135754568056224505733137),(1893,10330613552982870097937),(1894,9150611947252722769961),(1895,9150490368207477612664),(1896,633901771793504319193440600224),(1897,74962108724252676436459620),(1898,1878056573507805204),(1899,869295894696345762),(1900,3579091735396017741844),(1901,41210530509533317509903960959219826808),(1902,2072663),(1903,11400574282943886073892),(1904,89466672481051857104838697),(1905,67101729398244386517729422),(1906,828756900309098646),(1907,9187451414198470516872),(1908,1873533183275270192),(1909,77380439947315850935247001),(1910,1004404982089474194),(1911,2398355985748044677140),(1912,122060220833945),(1913,127005741097110),(1914,10330469431197724491796),(1915,67103463518288104782012566),(1916,5030572427419076916943468037718136),(1917,1139516819469762713),(1918,1335383),(1919,8560226109437932765193),(1920,65287897906426778783719557),(1921,7379508363184359145493),(1922,810733703290069013),(1923,56825417196149820615712908),(1924,716155363678781566),(1925,1265567024185417748),(1926,30528070408617470642561044),(1927,8412526037910505988148),(1928,17614096554156082120668583234478899241),(1929,9445777927860393476271),(1930,8117540287062857785477),(1931,4464440851152645595156),(1932,122105418783588687511167017),(1933,515041393876433066745964642444),(1934,101166613782678),(1935,66498779238544706290983045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755665,get4 s2755665 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755665 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x362631280cd042d 0x29fa790c50701d9 0x3a263528e8900b6 0x176e2ed85ed1271) (w 0x2d72195c32b05e9 0x112c53f45ed880a 0x391c1458db69e47 0x5ac0b28f2306fe)) (q (w 0x3c9e18582f49e4b 0x80e05782490405 0x2e5a794c4e508dd 0x4a44444b979c4a) (w 0x389609489cc9113 0xf1c1bd82f90851 0x3cae1a482c685f3 0x3792796c23f12a5))) (q (q (w 0x1d8c1544f2f9bea 0x1960a880648553 0x1e220a8c23b1b09 0x1d8e214842507fe) (w 0x472572cae50031 0x476002875f0f26 0x2b823c9c2451c85 0x39a721c39d02aa)) (q (w 0x39241c34f318192 0x2c5658a837a9e67 0x2692543ca8711a1 0x2645754f358e42) (w 0x43469d4f37874e 0x1cc4f24d3b829e 0xaec4514f399176 0x3cee18c8cc08577)))) (q (q (q (w 0x43479ecba90305 0x2b1c2514f3f8792 0x16462c88a76958f 0x1c0a6b2cd6506f5) (w 0x99c77d4f418dd2 0x3d0e080817e9df7 0x13027a2c057042d 0x190a7a3c5210a36)) (q (w 0x109a2e3c5210b8e 0x1d47954f49867a 0x3d262018f489e57 0x63a1abc35705e9) (w 0x1b45f14f4b80f6 0x2f8e38f89e880db 0x3cde13a8f37127d 0x3642203c4070e95))) (q (q (w 0x4143b84d918ea2 0x3244284f4d8222 0x3c260b28f089e9f 0x1a16516868513d1) (w 0x33c27a8c16b0719 0x14dc0074cf18792 0x10341dd4f538a5a 0x3d4615a8f509eab)) (q (w 0x1f7a759c74d1d65 0x1e4a7abc34b0ed2 0x90444f43398672 0x58c1ec47938472) (w 0x3d6612f865287b3 0x3d6e24086a70cf1 0x2d8a7aec2af0719 0x162c2b94f5f8796))))) (q (q (q (q (w 0x2df62e08b7c9ec3 0x8fc78b4f63822a 0x3d9e3848a329ecb 0x371a7b4c70b1435) (w 0x1d5c4d34dc78742 0x293c387898f19e6 0x1aec35c874b112e 0x1c245198dc707f6)) (q (w 0x28963928a248d77 0x162c0b187770d75 0xb042858d408d77 0x1cdc5ab85710ae6) (w 0x162c1d081630d76 0x1aee0b183a10712 0x1aec6a0c71f145d 0x10d419987028d77))) (q (q (w 0x1b443a4843118aa 0x371e38f8a368863 0x35027b5c709145e 0x5bc6c44f6d8b06) (w 0x3dc637286749edf 0x28926bac75b1ae9 0x3dd64f08f738902 0x4547b98d3713c1)) (q (w 0x2234549870f131e 0x306a7b9c6b90e7a 0x13244ba8c1b873e 0x34f27bbc453164a) (w 0xf2c4c74d3d84c2 0x3ddc7ba4f798e1e 0x269c7bc8ca7111a 0x16d42e689031a7a)))) (q (q (q (w 0x28cc2c184751ee6 0x27cc7b485830ade 0x1aec46f8d410e1a 0x28ba481ca03146e) (w 0x3dac4814ca78e12 0x329e38f8ca69207 0x1a8c4ba8ec713c1 0x263c51281150d4a)) (q (w 0x25d61cd870f0e6e 0x289611284051ebd 0x269c38589751435 0x27cc387898f144a) (w 0x329c51986b90e1a 0x3db46a088df0eaa 0x1aec48186231246 0x3502481ca03146e))) (q (q (w 0xe6c63a49758e1e 0x27cc3c68f669437 0x2df2519c6b90e1a 0x27cc7b381150d72) (w 0x1844491816f1ad2 0x27ce519898f0bfe 0x269c519c16f1435 0x27cc113823f1246)) (q (w 0x4540be4923945e 0x25d46e38922934f 0x1aec46f8903141e 0x17f235dca03146e) (w 0x1ba422c45fd8736 0x237e17384c30a6e 0x208c70f85bd0239 0x285208ec0050eca)))))) (q (q (q (q (q (w 0x58c1c645bd8eaa 0x56c6d78c969207 0x27ce120864092eb 0x15c42b986290921) (w 0x25d64ba89fa941f 0x1b942b58c0d091d 0x2df633b86790712 0x30ac62983db1939)) (q (w 0x7340d943db9816 0x302e0fb80fd076e 0x15c2538c5d714e1 0x3b74502891303ee) (w 0x314e38485d70ca2 0x16cc0fb85710c6d 0x175c3288c530e46 0x31d617981b298a7))) (q (q (w 0x325e76e8d150c6d 0x19dc3c5827505e9 0x1bac2b78d790922 0x7343a486d30de6) (w 0x194426689130356 0x18da0e6c5d70c9a 0x9ac0e68ca79dba 0x325c5388c530ca2)) (q (w 0x34f62eb864d0a8e 0x126c4648ed51029 0x302c23a87491d7a 0x1a2c22985710ade) (w 0x235c46d88cb1226 0x193428c88d3118e 0x38f43888a711dba 0x194469e82610e2a)))) (q (q (q (w 0x19da6a0cc970bae 0x1bcc37584390702 0x6cc3a4840d0dea 0x36a42b880fd1816) (w 0x314c32684cd1226 0x1bce2eb865104c2 0x1cc34584531765 0x1bcc45989ff13b2)) (q (w 0x1c541308e3d1a82 0x86438885471a7a 0x175c32685190ca2 0x1bd65388c971dba) (w 0x19442a386f304d5 0x73462985d70c9a 0x1bce3848a04839b 0x150437a8edd039a))) (q (q (w 0x1bca0e6c5d70c9a 0x3b7437a81cd1a2a 0x27ec38f8aaa839b 0x7360e686f58e26) (w 0x2da40c0840b0945 0x29c6440887f0f5e 0x13040a5814d0ee1 0x314e38981ea9767)) (q (w 0x18da64bce9b00b9 0x34f676e81cd0b0a 0xfb46a0c71f1359 0x30026d7c6d30e92) (w 0x242451186e31592 0x36bc38f899513d2 0x38f40e685810bae 0x1c4469e8b3d18a6))))) (q (q (q (q (w 0x244c0d7871505ea 0x1c7c4af46e3994e 0xe32371c6e31593 0x16040b78577192e) (w 0x37441d74c978832 0xe341c382ab0662 0x7dc2d143318832 0x1c542d98c970662)) (q (w 0x1cac0e685d7099a 0x1b8c69e8c530a96 0x8ec11288a083ef 0x31546058ad08663) (w 0x168e1cb8ebf0856 0x1022371c01718e9 0xa6401d84d102e2 0xee4060871108da))) (q (q (w 0x1b8c26381b305d6 0x392406382f48183 0x10261f68d1a818f 0x6c42bb8491018e) (w 0x28c060801101fa 0x29437185a30183 0x133412a826904c2 0x161448985d70e2a)) (q (w 0x18740e685810af2 0x133406040c78ea6 0x244c6a58715014a 0x7342c085790b0a) (w 0x1d4c4de861d0bae 0x32c5988ed08183 0x6c441d838c8363 0x6bc209816f042e)))) (q (q (q (w 0x392421e41af899a 0x354c0d58c9d0da6 0x244c0d780c107de 0x2fa060c61d0ea6) (w 0x1b8c1f781e31d06 0x344ab814303ee 0x131c06082e9002e 0x160c48985d70e2a)) (q (w 0x18740e685790b0a 0x281205fc0c70ea6 0x1c7c37940c19dba 0x3b7405f80c79412) (w 0x50e3918636817f 0x251a0d7c71f1409 0x2af44f541b19dba 0xba6384895683ef))) (q (q (w 0x15ba2d1c72913e1 0x188472645d788fa 0x2f9c18c82c68c6f 0x386a18cc27d00ee) (w 0x10340db46e382d2 0x1bce0b4838701fe 0x191422586d70e91 0x160452d85710ae6)) (q (w 0x15c43258ebe8daf 0x1b5c323805d0c42 0x10ac3a989bd017e 0x2b841c38e1b0712) (w 0x37c437989bd0f0a 0x2fc1cb87531c6a 0x10e41dd85548c8f 0xa2c01883148aab))))))) (q (q (q (q (q (q (w 0x3222018c56f0896 0x192c01846d78e3e 0xe0c75e87490c8a 0x26f42aa8e49085a) (w 0x38d41cb86f3036a 0x5c405f8df10ea6 0x1c7c45f40318c8e 0x10b62298660836b)) (q (w 0xc42158cef18a9 0x38d44de8715014a 0xe5c37a854b0ea6 0x29656489568063) (w 0x31a018c7090062 0xc601880c79dba 0x10ae08a8715130d 0x175a0d7c1af1411))) (q (q (w 0x1d822aac6210b02 0x249450f81150446 0x1c43848711155e 0x5fa2ebc4130dea) (w 0x3b543d387c902ee 0x2abc50f811504fa 0x1c437a85d70e22 0x3b1a0bbc7091176)) (q (w 0x191675c85d7822a 0x192e2c0864793ca 0x9a437a87530cae 0xe3c4c880bf1cd6) (w 0x1c244ab817712aa 0x4546324661818e 0x104c7b746f380ee 0x2794379821b124a)))) (q (q (q (w 0x241431086550b02 0x19842da85eb1d6a 0x2554735838f1322 0x2fc3a9817704d2) (w 0x31c38489570dea 0x5de384803112ee 0x11c436584350e91 0x203424085810cae)) (q (w 0x1a0c3478a2913ca 0x1c4433e8753143e 0x1c44766443592ee 0x10d475a855513ca) (w 0x2fc4bb88e302ee 0x1c2401886f50a96 0x228c4ca4177818e 0x155c41e877f0e3e))) (q (q (w 0x1c7c4b3443596de 0x25ea21ac0ab086a 0x10d621a84718e3e 0x10d4330c71f11cd) (w 0x5dc01886f50e2a 0x27a221ac5eb0b6a 0x1b2e38f89951d8e 0x1c5437a8e3d02ee)) (q (w 0x5dc23881770156 0x2b140f640ab8062 0xfbc13080bf0c6e 0x1d4c06384350156) (w 0x5dc37a84710d96 0x38c20f6c0310e2a 0x13c431b88e1022a 0x9840f6810103c6))))) (q (q (q (q (w 0x1c5405583ef1aa6 0x31c37a80bf086a 0x1c7c4ca40ab8e22 0x10d638a8b6e83db) (w 0x1e9c4ca8ed51445 0x6d403881830e3e 0x1c4421a871508e2 0xc410c826904c2)) (q (w 0x14aa018c1770dea 0x1b5c0dac5810c42 0x2fc3a98031184a 0x5dc06380ab0b02) (w 0x11240f78e108063 0x5400c800f1c5e 0x14d421841778b02 0x16043a985e7184a))) (q (q (w 0x31c01888c70156 0x10c42aa88e08863 0x2fc06380ab0062 0x6c2055cefb0063) (w 0xc41cc80ab185e 0x2ae29d8e308063 0x358a05fc44b0add 0x14ec6e540c78c42)) (q (w 0x73630e81cc8363 0x155a218c0770c35 0x1ebc0898183003e 0x10d64258a7910a6) (w 0x14ae0b881690891 0x29ba31bc3d314bd 0x1b2e11f8343079a 0x331236bc2371a2d)))) (q (q (q (w 0x5a407f46f38682 0x199e12986668deb 0x26144fd8d191b81 0x1d4e2cd89ed0e1e) (w 0x286c4ce83c91b55 0x166c4f687531232 0xe1c1fd870f130a 0xf240f847538742)) (q (w 0x259468888909077 0x238638489f907a6 0x9f44708c3d13d9 0x23e43a9870b13de) (w 0x2b8415a896b09da 0x1c3c4c283a10712 0x1c9c6d947538202 0x110e030844291c3))) (q (q (w 0x1d5c4f6883b1339 0x1a7439b89fb187a 0x61448c84ed11f2 0xe843a9815b02be) (w 0xe220c2c70f130a 0x252447c44ed885e 0x2c3c0c983fb0486 0xf2c0f8891902b6)) (q (w 0x1a740c285fd133a 0x1c244fc870f130a 0xe8461f89ed13f6 0x6164fd817511c2) (w 0x7c23a9c75716b1 0x244e4ce88e18796 0x27c40b1872913d5 0x6142d14955830a)))))) (q (q (q (q (q (w 0xe8412c87528b47 0x29be2928b28937b 0xadc6898bcf00b1 0x39dc1c38389065e) (w 0x305a557c3a10b36 0x36cc4f581850742 0x2462568c1750b46 0x25d42fe89fb1226)) (q (w 0x168c6d98ad10d62 0x25546e08aaf13da 0x614387898502ea 0x168e3878e7e830b) (w 0x36da489c23b1089 0x2b4a4aac39f0d4a 0x3c3c6f649758d62 0x26145a6898312c2))) (q (q (w 0x120413a867895a3 0x17642694b6f928e 0x30961b38eac979f 0x251a629c3a1185d) (w 0x231c4ab8c531dfa 0x2f3e2f48bce918f 0x314e13a80131aed 0x1862632c71f10a1)) (q (w 0x161468a46199066 0x31d634f8b6e9067 0x58c7788d250ae5 0x17a46c64c978afe) (w 0x33be0858e08994f 0x2bc2463cac9118d 0x2bbc4b24ac9877a 0xeac3ab8d9695df)))) (q (q (q (w 0x344e28284909a23 0xeac68dc757153d 0x34f639089cc9a4b 0x30ba6a5cc711be9) (w 0x3b546df4c2f8732 0x2dbe5b789509aa7 0x1d663ac83a91cc5 0x19426b1c5e50ac1)) (q (w 0x17543284d7789ce 0x35426cbc61d1b1b 0x104c1c64d518476 0x150c2544dab82de) (w 0x36be0b78bae8a87 0x2b662c2815d15b1 0x36ce08381130ed9 0x30026dbc0771bb5))) (q (q (w 0x163c6b14bbb9776 0x35e630e8d789ac7 0x37063ad85471bc1 0x371e091813310bd) (w 0x372e0aa815f10bd 0x3cc2223c12f088d 0x454754407f80fe 0x211612088449ba3)) (q (w 0x376e1a482290851 0x3786298853d1911 0x3b746f6c5c1147d 0x14842e286429be3) (w 0x38462438f709c13 0x2f6645f8bd91211 0xb9c182830f0a11 0x27ec3868a3c8a13))))) (q (q (q (q (w 0x38d61188f3e9c5f 0x28fc726c3cb166d 0x16d471a89090be2 0x398e01c8f149c6b) (w 0x3d3a73fc353180d 0x92c0c880e5024a 0x3ab631385709d53 0x211275ec3cb1615)) (q (w 0x28225fbc52517ee 0x327c6e24ebf8e46 0x3b4638b89fa9d9b 0x144633a85110add) (w 0x60277dc95f0a55 0x328a77ec067008a 0x2efc5f34ca382d2 0x17740074bbf80ee))) (q (q (w 0xf0c6604f158bde 0x2cdc5b38de70632 0x21dc3d787d11c6a 0x1dc51f872d1102) (w 0x398c4f487130b6a 0x9dc51b856b0902 0x26540a48a1d1446 0x414c82f7053a)) (q (w 0x39217bc56312f6 0x2d9c31e88bf0432 0x220443f87af109e 0x17fc02985b50e5a) (w 0xac0a4856f1cc6 0x2424654892880a7 0x864119822701ca 0x1494538872c81cb)))) (q (q (q (w 0x1f922b5c077047a 0x1dc2b588bf01ca 0x14c2bd856913d2 0xb9c182830b05ee) (w 0xa7414c802b006a 0x316c4bd85630002 0x239a029c149143a 0x2bda029c05302c6)) (q (w 0x175400740e5890e 0x328c17bce630bc2 0x14c50b857901ca 0x1c6c14e40539b8a) (w 0xa764fd8ed101cb 0x1d74481866f1bd1 0x18ac2738201049a 0x15c42d6850b1912))) (q (q (w 0x64473187130ae6 0x80601a802b0afe 0x21dc48483d3166d 0x142c644872d0bde) (w 0x15cc2b88a3f0b5a 0x15ae73185b50e26 0x345a0e2c1c51911 0x7844948909044e)) (q (w 0x19be2ff85b10c4e 0x714289850701d1 0x17fc67d88bf0cde 0x3540fc85b2838b) (w 0x3a4077850f1912 0x146429284f3117e 0x7142bb84750ff6 0x1cb443f8b69109e)))))))) (q (q (q (q (q (q (q (w 0x26542ad8713147e 0x15ac2bd89e90e36 0xc3c185820111ce 0x265414c82e7060a) (w 0xac01c80350e36 0x1cac317829d0012 0x14c50e8c5b12f6 0xd64fd8e2f1da2)) (q (w 0x15e417b86210ae1 0x3b3442840e581ca 0xd40728a16838b 0x3b444fd8e2f00a6) (w 0x14e30e8570806b 0x78c130841b1eb9 0x214424880ff036e 0xc34176845f1d9a))) (q (q (w 0x188c17382eb0616 0x15cc2b8829f0a16 0x14c01c871b0abe 0x7e65488dc481cb) (w 0x22fc47380931d51 0x242468b86d70466 0x18ac182830b03fa 0x265414f8a3f0bfe)) (q (w 0x130c26384ef0ae2 0x11bc38d87130abe 0xe40728a1703f2 0x39601c895f0a56) (w 0x2da4530800717b1 0x1cb4440887f0efe 0x265414f89ad0616 0x37141578ef31a42)))) (q (q (q (w 0x106a100c039089a 0xa76570838d072e 0x3bcc14f82e705d6 0x3bec6e28201055e) (w 0x26042378a1709de 0x15e42ac88e713d2 0xe4072857f0af6 0xbac157829c81cb)) (q (w 0x1234095829f05ce 0x157401c895f0ae6 0x3b4401a8dc501ca 0x712100c9fb1c5e) (w 0x3942ae88e7024a 0xd401c89fb1da2 0x364451f41c59c5e 0x13941198d170d42))) (q (q (w 0x360c23785ff142e 0xa766e2827f0ae2 0x26b41fd83c91e59 0x2424157829d071a) (w 0x285c42889950252 0x338c311848d0256 0x9fc2b885731302 0x257c10081c51b8a)) (q (w 0xd4072855d0072 0x14ac4fd8e2f1da2 0x3d6a01cc95f0072 0x15ec24084b50592) (w 0x39633e89810cfe 0x24ba095c5e11afd 0x26b438d89950796 0x1c4c51f80e504ee))))) (q (q (q (q (w 0x2d6c6518ae081cb 0xabc0728367072e 0xd401c8dc50d42 0xd64fd8e2f1da2) (w 0x6e201cc10d1839 0xd475f40e58b5e 0x20dc0f140359c5e 0x8d421441b983b6)) (q (w 0xe646ac41c5879e 0xa7613e8b2c8403 0x358a176c52f1a85 0x1c2475c42f78262) (w 0xc361148d70860b 0x1f5c710833d1bc9 0x293c22e820516ea 0x214c42588090f5e))) (q (q (w 0x2ab43c48604861f 0x320c290851b0fb2 0x214c66e82050c86 0x1eb43d78a4f100e) (w 0x1cf225ac5c10f4e 0x146c411813d1c1e 0x29e443285c10a42 0x388421344ef949e)) (q (w 0x190c4298809040a 0x293c66e878909de 0x320c7a344ef8b82 0x1dc4277884b0c86) (w 0xf145ee814d0eda 0x8fc25a8b75190a 0xc3c6cd44b58b82 0x12d44c18587130e)))) (q (q (q (w 0x170411f898f12fe 0x109c2018994861f 0x214c1e688090fae 0x8fc3008c91144e) (w 0x33744c78db30f12 0x15440838765149e 0x2e2c4bf8a790b82 0x8fc1e2898700ca)) (q (w 0x12d60f6899080cb 0x214c3d7858700c9 0x28c439e4065896a 0x33744c789951e92) (w 0x2d2c2e0823f040a 0x214c40480651306 0x1965278a790b82 0x7be0f7847d001d))) (q (q (w 0x16b428384e71c61 0x10c6218864089df 0x156629e85311c61 0x156e26385e90f05) (w 0x6422aec88b187d 0xcdc06a455f825a 0x26343928994866f 0x2c422aec55d0ad7)) (q (w 0x18164ca8601880a 0x1802337c7251319 0x1dc630467f879e 0xcd619a82f48daf) (w 0x334a3b8c25d114d 0x59c05f47838a7e 0x32aa05fc57102da 0x14bc05547e584ba)))))) (q (q (q (q (q (w 0x20de1298c2c8157 0x194432b861d0ab1 0x31c2f48e308ab3 0x156612f85590bb2) (w 0x30c466f8bcb0ca1 0x1282445c6230492 0x1ea45a6818113a2 0x1c344018985164a)) (q (w 0x8ec249870b084e 0x232c2ac88a700e6 0x222c48784050aba 0xd241cf89609117) (w 0x26542ac88a71116 0x1734574488b92fa 0x229a497c8ef154e 0x14c1a480ab106e))) (q (q (w 0xe7c0b78b0912c2 0x22442028809121e 0x8c449787411622 0x265444588ef1332) (w 0x15744658aa712fa 0x89459048378736 0x1c1418883349117 0x311219ac3b50e0e)) (q (w 0xd54374492f82de 0xef45a846fd8dfa 0x2e3c4ae49d18882 0x30e413b8ab092bb) (w 0x289e53d863c943b 0x8641108b5911dd 0x28c649886111422 0x29462e08a510c71)))) (q (q (q (w 0x29da21ecc070879 0xe6c4c84a618b0e 0x1bf637e870695ef 0x12044c18b4d0991) (w 0x3052584c98b08ea 0x28c44874b218eae 0x261439489871466 0x260c4c6870d1316)) (q (w 0x1d5c67b8b210e16 0x2bdc4ca8991154e 0x2cb638589909463 0x23ba5a8c70d1321) (w 0x243c5b9825112ba 0x274410c8a110c22 0x114c4c3858b1196 0x2d444c285c11cc2))) (q (q (w 0x1d5c51889951262 0x2cb44c583670752 0x2fc24aec991154e 0x25744c189d18b0e) (w 0x2caa4aeca311322 0x2caa508c9830b0e 0x264451889950afa 0x30ac1aa8c06965b)) (q (w 0x2e2e5b9824706ab 0x18444c38a33121d 0x2e3e4c889950c12 0x23bc29287710ea5) (w 0x24c403b86d70f32 0x3c3c55385c112c2 0x26443858b4d12ba 0x124c596898515ee))))) (q (q (q (q (w 0x162c59546d7971e 0x264436b88cb0ea7 0x26545088a31132a 0x26e236bca311322) (w 0x17f23b8cc211cfe 0x262433785830d3a 0x2cac4c889950dae 0x147c31c46d7932a)) (q (w 0xcde28a83368f33 0x19e03780670ec9 0x84a237c71708dd 0x345228ac16f048e) (w 0x324108495d8b12 0x2dfa4dccd1300b6 0x17644c289991c7a 0x15742da80ab0baa))) (q (q (w 0x264455386d712fa 0x2df2055c98903da 0xe7c19986e9055e 0xcce35883690dfe) (w 0x243c2278ce51971 0x2584187807700ca 0x2c9439e86c10666 0x2614425884d149e)) (q (w 0x15f432189830a92 0x13bc2da85190b0e 0x2a9c266862f09ce 0x1b5c4be80ab047e) (w 0xc82032c1ed1322 0x140c1938cdd1ac2 0x29640fa874b0e4a 0x212c42487c1149e)))) (q (q (q (w 0x1844202863f10a6 0xc3c0b7890e861f 0x15c4193c1490643 0x16d428c898f00ca) (w 0x2644553899509de 0x1b5c4be80ab047e 0x1964ca8b2b03da 0x1c9c4c3858b1a29)) (q (w 0xc3c48743339196 0x263c2b8814902ba 0x162c52b444f954e 0x265403283328c7f) (w 0x1960f6899109de 0x17d2199c57d0add 0x1ce427380650e1a 0x264455380ab0c5e))) (q (q (w 0xccc2fa406583da 0xcce27384cd0a0a 0x23bc0a482390641 0x16d44c785dd1ad2) (w 0x368c05f4321954e 0x5f44878101048a 0x113c0a488cb061e 0x24c44c787350ae2)) (q (w 0x2a9c32188530f5e 0x2a9c4c78326817f 0x10bc16b8ad0864f 0x8444dc80e10d32) (w 0x2c9437786fb048a 0x1d041de80bf109a 0x15dc2d785490bf2 0xc9c2b8858b1196))))))) (q (q (q (q (q (q (w 0xc84321884b149e 0x25f403289950dee 0x38c428c85b50dae 0x1ce4055862f0666) (w 0x264427384ef154e 0x1965e4898703da 0x53408983b3084d 0xc3c2028c8701e6)) (q (w 0x232c032890f0c22 0x337419385710b16 0x20243e08a4f1ac2 0x25fc32188531096) (w 0x26142d385b5131e 0x265419085f90376 0x261c27383331c62 0x13bc36b897d1792))) (q (q (w 0x264455387390a32 0x196055862f03da 0x8b4465863f121d 0x5bc2b840bf847e) (w 0x25f405f80650b0e 0x2ac5e489870dae 0x38627781ed1322 0x384487830f1329)) (q (w 0x1942c385710292 0x2ac5e48987017e 0x264436b8aa712fa 0x263c2da84ef03da) (w 0x11bc2b040658a32 0x386313890e8157 0x3ce30884050e95 0x84631386291c61)))) (q (q (q (w 0x271a187c71f1321 0x2ec27943218986 0x2632199c463064f 0xdac3c0444f8ff2) (w 0x11be34b8e1088c7 0x11ea277c07b1e61 0x10624d84a50082 0x18e2282c2451b5d)) (q (w 0x19422a4c60d0a36 0xe222fcc65500ca 0x1d6c6fc463982d2 0x4d46fb463f86d6) (w 0x1bde02885728d33 0x362a0d6c1ad18d1 0x1d6c61646fb8c22 0x1c34187478184aa))) (q (q (w 0x26460288f30861f 0x26e630e86211c61 0xabc35089bb1d6d 0x271e11e8d849377) (w 0x2e42508c0c901d5 0xd4e1a98b31180e 0x33b2205c40b0941 0x381c4254a318a36)) (q (w 0x2c096855a94af 0xc1c195455b84b6 0x14e403f432b876a 0x14e6348872c80ff) (w 0x253a271c23909c5 0x1c3c72d80090102 0x1a96352859d0b16 0x3a624a7c16f15c1))))) (q (q (q (q (w 0x6041a1814b029a 0x220440487af0852 0x1a44112853912a6 0x52c0a6876495a3) (w 0x10041fe876895ef 0x12162428e18965b 0x28f4598c7271409 0x2e3e63289cc96ff)) (q (w 0x27325c8c71f147d 0x1c7c4e64bcb8e46 0x1a4449b853897b3 0x123470c493780ee) (w 0x30760b887b6982b 0x25b2610cedd11ad 0x8a448e4c2b9dba 0x21a426f4c5b916a))) (q (q (w 0x281c58688fa90d3 0x2412630c9eb130e 0xd240e24c69961a 0xc6c26d8aac838b) (w 0x337421484250e8a 0x9a40634205840a 0x1d160868d6c818f 0x25420acc1591e95)) (q (w 0x151c7ac49518e42 0x19042dc8da69913 0x246a654c4d90c7a 0x37bc5ff4cab8e46) (w 0x15ca66ec78502d2 0x338e3c28ae10922 0x93e127859b1dcd 0x24e2672cad70aa5)))) (q (q (q (w 0x852676c5d50bc2 0x58c6e54d218346 0x24be311892e9a87 0x3a0a6acc2531b11) (w 0xea44ba4d618bd6 0x358e0b18f6092eb 0x2a422a1c2530a85 0x1a2c6824d6d8b0e)) (q (w 0x144624385109a0b 0x80219ac32b0669 0x3b340a1420182be 0x145620985149ae3) (w 0x39425d7c245175d 0x1d6c1ed4d7f85ce 0x5de269817687b7 0x26ea14ec6830539))) (q (q (w 0x9741a944d3801a 0xd361a4834c86a7 0x354a4ddc3491769 0xb8c3794bb58d1a) (w 0x1bce6b38d0685c7 0x2fda57ec10f15f9 0xb8c1a34bf78482 0xd1e03b8ad085c7)) (q (w 0x812568c11518f9 0x4a4551420599a2 0x239408a899298fb 0x301c0d58f5499a3) (w 0x15441e98ad68357 0x28fc4ca8f051212 0x341e26185fa95af 0x145a6a9c44d1dfd)))))) (q (q (q (q (q (w 0x112c69145178a5e 0x16a62d487409b07 0x37ca6c2c7551cdd 0xe3c76b4d898a42) (w 0x36460998e229b17 0x2aba03fc0b500fd 0x2d626cdc3a1187e 0x35dc6164da38736)) (q (w 0x151c6564c2d8c46 0x35de38f8a2c995b 0x369e29886210c9d 0x26c2176c62105d9) (w 0x2b443d349b18c42 0x372e1218ef69b5f 0x17ea6c6c61f1b19 0x17ee2c18d6900a6))) (q (q (w 0x1ac431785bd0e6d 0xe7c3948a070b06 0xe7c5504d6992f2 0x1e72550cbf91e4a) (w 0x306a3cec5970eaa 0x1e747448bf98b06 0x1e764bc8d691456 0x1e746b48ec11455)) (q (w 0x1a3c6b7479d92f2 0x35a638689f89837 0x195c2d68d070c59 0x2d5a683c59b1d86) (w 0x166c39b879d0572 0x2d5e1d08a3f0f96 0x2d5a2afc08f0abd 0x28822dec62f0b7a)))) (q (q (q (w 0x29e46004b578bae 0x279c2eb8aa69adf 0x28842de88e50f3a 0x1f2a6f4c70b1ad2) (w 0x30426f7ca3f02de 0x12dc129808b15c6 0x2a543e5408b8a82 0x28aa3e5ca3f1bde)) (q (w 0x37be2408ae38e4a 0x37bc5ff84b7108d 0x165c2a0841f147e 0x3a926f7cde90d5e) (w 0x249c6f78a071e16 0x264c6688a210f96 0x1c3c38589f91356 0x1e7438686af0bfa))) (q (q (w 0x37a42cb85bd11ca 0x1e762f28d488b7b 0x1f2e0d285d90b65 0x36724c9c5891975) (w 0x3ac45be4cbb8122 0xa4416c4d9d855e 0x37a61a488288523 0x28826f7c413161d)) (q (w 0x3d4c2584df38e16 0x56612581589bef 0x28ea6fcc5b1036d 0x16246dc4e078e1e) (w 0x2e447034db982c2 0x383e6b788149c0f 0x38462dd85cb1985 0x19644ea85b50761))))) (q (q (q (q (w 0x1c3c502838f07ce 0xae400089fd04c2 0x261c080868f0cb2 0x267c08788fb022a) (w 0x604023865c821f 0x1304661823b1aa2 0x2da409e894509ee 0x21dc43f8a790206)) (q (w 0x114c347872d126e 0x26dc3878a0500ee 0x175c4c380011406 0x261c3ca87af0cb2) (w 0xc44fe43b18bae 0x281c2eb89870002 0x20f460047958cb2 0x1e544cf89378762))) (q (q (w 0x1efa215ca070856 0x1ebc0c18219128e 0x24dc4cf8c01107a 0x196400089fd00ee) (w 0x2d2a3cac5d7130e 0x13dc02387651c3e 0x207441e89450992 0x41c089810f0762)) (q (w 0x10ac2298a03136e 0x11e46708e7a926f 0x300632e8cd888f3 0x14a411d83490589) (w 0x12467087d51056 0x4f427b84791802 0x20f442e89450992 0x24dc1d88001103a)))) (q (q (q (w 0x261c2158795021e 0x280c4db80770bae 0x43e229868f0cb2 0x2612162c0771485) (w 0x1b620f6c1ed16a2 0x2232189c31309e2 0x2ff21d8c74110f2 0x34ca215ce310922)) (q (w 0x8fc65244798d46 0x1a8e5ba8e2089e3 0x30f20f6c5c103d9 0x1e563aa8583106e) (w 0x2dd23eac13d1e21 0x11a42b0482b8446 0xd5e1b18356906f 0x2e0243cc2491865))) (q (q (w 0x2a9c47789991c7a 0x24de39586d712fa 0x260c4338b4b09bd 0x296c6d9854f0e7a) (w 0x5341e68a79149e 0x256458888010292 0x232c4bf830d1376 0x2a9c5e489870aba)) (q (w 0x1cac36b897d080a 0x1c2c286830890cf 0x1d542c186b10ade 0x17e410c88668a1b) (w 0x1d545e489870b06 0x38c42868961132a 0x17644538985121e 0x1ce42ac85e50492))))))))) (q (q (q (q (q (q (q (q (w 0x19342da85f9154e 0x261c2c187551372 0x1c2c787450d9792 0x35e44c1842b0f2a) (w 0x2f244c385831c62 0x5bc302890e8857 0x1cac36b897d154e 0x160c4dc85f90432)) (q (w 0x17ec3aa8bc9130e 0x19342da850d1332 0x25f455387391372 0x261c2c1872b0dae) (w 0x261a286c7551792 0x15aa2fdcbc917f2 0x1c2c4c18f0f0f2a 0x18162fd8bc9130e))) (q (q (w 0x109445385591331 0x261c2c18aa7061a 0x1b5c4be82251792 0x15662ae88cb0e56) (w 0x1d2c36d8725089d 0x10142ac87ff14b2 0x261c2ff8623121e 0x1cac36b897d1792)) (q (w 0x220c65a826a889f 0x15c43d885e902de 0x265422785f90c9a 0x258430286af083e) (w 0x1cac36b850d0bf6 0x2f244c385830aba 0x2fe4215444f8eaa 0x113c2a0853b0a5e)))) (q (q (q (w 0x32ca215cbc9130e 0x8b4070444f8122 0x7b455340bf817e 0x283a070c42b1312) (w 0x1bea0f6c94f02de 0x26540f6890f1676 0xe7c070842b1312 0x7b6004870b169a)) (q (w 0x4b469b899916ed 0x58c04681950202 0x25f44c181ed1196 0x262c1cf872b0dae) (w 0x7b655380e10e16 0x143635a8a810ad5 0x7b628681ed15d1 0x2ffc3d8850b19b9))) (q (q (w 0x7b41cf87851106 0x29ec42041ed8a1a 0x19423c8b4c8a1b 0x2ec4c681fd0e16) (w 0x113401e88830e4a 0x321c2a781011b66 0x1f6c5ba890f0422 0x1ebc53c8f490fae)) (q (w 0xf04429884b1012 0x2d7c31e8303077a 0x358c465823f0f1a 0x25fc4c784e311de) (w 0x1b5c4be842b1312 0x7b44b080e10e56 0xc3c4c28bff0bfe 0x19ba032caa7132a))))) (q (q (q (q (w 0x135436386591612 0x2dd4431890f0422 0xf047a487d70ed2 0xc0c40487af164a) (w 0x1e34429884d16be 0x263c465823f1922 0x25f4215898912fe 0x2584070872b0dae)) (q (w 0x261403285ff03da 0x8465538995061e 0x10ac4c48a271305 0x1204337447981c2) (w 0x261403285ff08f2 0xbc223cc995061e 0x1d9a04ac483012a 0x11d449882f100c2))) (q (q (w 0x260c5a6868f1322 0x23bc29f80b5012a 0x8e4718862b114e 0x11e410c80bf0482) (w 0x1b5c4be89310cb2 0x38421589890e56 0x15b428581ed12c2 0x2654187898500ca)) (q (w 0x1c2c4c540658422 0x3454032c065012b 0x15bc240856a817f 0x11d43f4421180ca) (w 0x5245d542f18aea 0x17d2178cb4d05e2 0x232a187c4c3099a 0xbc44c540bf817e)))) (q (q (q (w 0x261403b823f01c2 0x1b5c4be806516a2 0x2fc21589890e56 0x7b44b082111306) (w 0x29b436240658e16 0x2caa05fc3cd0686 0x1d4c032c99500ca 0x1f7443441ed932a)) (q (w 0x1d2c2018b4b0a9e 0x29e452c8d2d0db6 0x21241e083cd0d3a 0x32443c68b5f1096) (w 0x10ac4c4823f131e 0x261439586d712fa 0x2d2c04a4211954e 0x15f44c280e114f2))) (q (q (w 0x2b845d6409580ca 0x1d0439a83bd062a 0x2b3c360888f0e0e 0x1c2c4c58b4b1472) (w 0x9141b180b301de 0x1a744538c150a0a 0x212c27885190a4a 0x24c449b816f012a)) (q (w 0x261439586d712fa 0x184448785ff154e 0x2fc42be80e10422 0x26244c188cb00ca) (w 0x19bc0f689950856 0x19603289d1132a 0x12d204ac0b316c9 0x18844e4406580ca)))))) (q (q (q (q (q (w 0xb414a40e1890e 0x6040a6865c83db 0x130441180670306 0x320c6c48a31190a) (w 0xbc60968f008423 0xbfa108c2270421 0x151464a42ff8ea2 0x244148442b86d6)) (q (w 0x11e62878a848523 0x12d67248d431935 0x13561cc8c37087d 0xdd2271ca4b00c9) (w 0x13c608c83c91512 0x27e22acc5791b2d 0x744669455d8b86 0x8560658245042a))) (q (q (w 0x206a2b5c74f15b5 0x9dc18a45dd8bba 0x105620a8c068beb 0x17e629f86d109e5) (w 0xc0c0df80210159 0x2b60b08c9e8043 0x6fe1d58d1b13d1 0xc0e1d58d1b122d)) (q (w 0x6fa1aac35516e5 0x17ee3958acd0e4e 0xfec2a380a9115d 0x1354683814914ea) (w 0x276c1338aaf06f6 0xc0c30a8c291a32 0xf4c6f789d904fa 0x279c60b8ab30b9a)))) (q (q (q (w 0x1c3c0df88f71e06 0x1c340c289bd0e12 0x24fc0ba80050e56 0x1ac44b48b2113c2) (w 0x1d5c39b86a913ba 0x2a669283ab0bf6 0x29820dfc70f00c9 0x212c37d43038752)) (q (w 0xcbc79344d594f2 0xcd42568aeb12ea 0x29dc21f8441076a 0x1d5c1d48367184a) (w 0x8f445845fb8d5e 0x3182302ca7314a2 0xfec1b786050c12 0x79464046059786))) (q (q (w 0x19be52b863a8c2b 0x1ad64f588fb0b82 0x23e2362cdd11901 0x1ad436289191a76) (w 0x181430a8cd718c6 0xc445e186ff0db6 0x151472483eb07da 0x11041de83350a32)) (q (w 0x1d5c67c86af087e 0x9c219accf70b0e 0x8f468b4271822a 0x27ac45888f90c12) (w 0x9c44fd43ed84e2 0xf7c1ee8bc307da 0xdac206843b077a 0x1d5c67c8335193a))))) (q (q (q (q (w 0x161c5cb8cf70b0e 0x2b3c6ae433599ee 0xf7e08a88a30fda 0x6fc054839b0669) (w 0xd9c5648440866b 0x170408a87570752 0x1c344eb870913ce 0xfb41ef896887db)) (q (w 0x1c2c4eb89e713ba 0xcd40df870d0e12 0xf7e39289de866b 0x234c1f6c6af0bf9) (w 0x10fe58e88d68877 0x10ee469843b0b0e 0xfb219ac0a9066a 0xfb639588d314d2))) (q (q (w 0x27a450b839b1825 0x3a8401c4441866a 0x25bc13e8da311fa 0x2854505894b13da) (w 0x1c243858cf91826 0xfb42fd87570736 0x17ee0df83350152 0x18161cd8b2107bd)) (q (w 0x18264b4827d0071 0x168c3838eaf0dfd 0x1dfc30483670d62 0x315c613883d0d82) (w 0xfe44eb86050b06 0x1c344f389dd11ee 0xc43858da31812 0x17ec49f89db0736)))) (q (q (q (w 0x1d5c19a83ed0882 0xcd605481bf06de 0x275a1f6c6371741 0x1c244f3870d1736) (w 0x4341f687ed159e 0x170458389e887db 0x279c4ed89d7022a 0x91c48b870d0e12)) (q (w 0x8641f688f704c2 0x3b7c01c43ed866a 0x286c48644418d82 0x45473e8149029e) (w 0x17ee4b5896f12da 0x212c50d8c631921 0x357473e8a790292 0x286c0a48afc8c0b))) (q (q (w 0x182610c891d0e7e 0x282c304814f0575 0xaee08a82190c0a 0x318a302c1151cf9) (w 0x18140a48c871436 0x45415d89fd0b82 0x2f5c4f542bb8432 0x2f0c2fd82bb0c0b)) (q (w 0xe6c2fe8c130b0e 0xfb438486af0432 0xaee386870b066a 0x1c9c2fdc7251401) (w 0x1bfa2fec7570606 0x1b62304c7071ca6 0x14dc25686eb15ce 0xd9c75885fc895b))))))) (q (q (q (q (q (q (w 0xaec3ab83a914ee 0x53c0bd45fd87da 0x10e44ba8c8100c2 0x130c36c83110a12) (w 0x182425687050dd2 0x1ebc3858d7f1b3a 0x285c08a8d5d107a 0x1d641b78a0913f6)) (q (w 0x1c245e18a7706ce 0xc0c1d485910d5e 0xfb415d85fd0eae 0x2a421d83350432) (w 0x2bbc01c40a9837e 0xaee30f87ca829f 0x355a181c5e11545 0x1df219ac12302ae))) (q (q (w 0x144c10743ed8c22 0xe3c032443b8426 0x113c65d86d8895b 0xd9c3598d350522) (w 0x15043ad8031072e 0x1a7c24084b68523 0x15042c08dc5089f 0x17f639089008b23)) (q (w 0x50a304c7230ed5 0x16b432b45918b22 0x4543f745ad8caa 0x187e39188fa8c2b) (w 0x1ad6027804d0715 0x5a4295844b095d 0x1124257452b82e2 0x14c0f780150032)))) (q (q (q (w 0x11262c085550a56 0x1504224872116dd 0x14c0f744af8ac6 0x1b162c0816917fe) (w 0x5c46bc8a5b0029 0x1c8443646d78b02 0x150422486c50d3e 0x18746a344498dae)) (q (w 0x12bc34f89508daf 0x11262c881430892 0x12be2b18c7512a1 0x104464e86d51e81) (w 0x1bae261840d1c92 0x13120fcc58103f1 0x12bc0fc817102d2 0xc0e2c6830283f3))) (q (q (w 0x164422481f90285 0x10da224cbe303f3 0x104c0ad8f1d06c2 0x1c6c03244af8732) (w 0x164638a80648b1b 0x136c29388250d8d 0x149e27e82b689b7 0x23e2149c2931b21)) (q (w 0x360a37fc5c10b92 0x1acc18045278a4e 0x21646e2430186ce 0xe3c13a8a4b1c92) (w 0x257c6c5471587ca 0x50a38ac3e50e2a 0x149a2d5c7210b56 0x447382930b12))))) (q (q (q (q (w 0x50c77987b712f6 0x39241c787231b8a 0xe0c4af87190822 0x4180897a8707) (w 0x328c4738c470e32 0x28241c18c9b02c6 0x285c1c785ab0e46 0x1c7c2248be30e2a)) (q (w 0x4542a8430180ca 0x58c0a1438394f2 0x16ae1df8a4c871f 0x1c567a48e390ec5) (w 0x15ca38dc18511a9 0x347c48447358702 0x11ae235800e8e7f 0x37923a9c5bd1429))) (q (q (w 0x9f449d4759978e 0x1d9e29e86568ec7 0x1da61d0839b1199 0x3bba1e6c3cd0fb9) (w 0x188c6c0476b880a 0x27ac2eb89d88efb 0x1e3661589ff1842 0x268c4ce85d71335)) (q (w 0x2104496884a8f2b 0x2d2a305c60b0796 0x1f2e3f68acf0b82 0x1f6e47b85d711fd) (w 0x2a1a3f4c00100c9 0x7623f7c3bf07fe 0x12dc43a40e581ca 0x244c45a8cbf0a8a)))) (q (q (q (w 0xf2c1bd8ac11002 0x12042c3875317fe 0x175c08a89db0e12 0xb0a40dc27d0d3a) (w 0x20043e484250886 0xf2c34782a1125a 0x1d4c4ed83fb0712 0x1c2439b8d6d17c2)) (q (w 0x23641d0858b02c6 0x110e13e869d1036 0x282c221870d13d9 0x2a6c48944438e16) (w 0x3a2c4fe481b822a 0x23f2221c443104b 0x175c46c89bd161a 0x1c243a9870d13da))) (q (q (w 0x252c22189a10152 0x3c8a221c70b1416 0x22d425e816f09a6 0x1e9c6c789c1123a) (w 0x236471d86bf1002 0x276a25ec36f1296 0x27b46a784bd1eb6 0xabc34e870d0c72)) (q (w 0x1d4c1cf8a170796 0x110c4b788250e12 0x2c841b38d9c897b 0x25bc1cf84bd1342) (w 0x110e0df869d0886 0x26d4261852f0611 0x1d5434e870b0cea 0x1f6c46044bd987a)))))) (q (q (q (q (q (w 0x1e5446644d3961a 0x17a405d81fe8a5f 0xaec124800f19be 0x304c269806483ff) (w 0x1ebc0bf8b348ceb 0x74c6798aa51122 0x13cc10586c10dda 0xa429d8cdf0bd2)) (q (w 0x3c080802f006e 0xaec12481ff0a5e 0x1b9430286751c9e 0x304c2c18173097a) (w 0x1c343858c3f187a 0x24006800b0292 0x1d5438780650e72 0x27642eb88d6806f))) (q (q (w 0x7fe39381d393fe 0x19401b83a10c0a 0x82e385870d0e1e 0x12f661a8cdf001d) (w 0x1ebc21481811c51 0x114c24f46759012 0x127e46d88d30d1e 0x202c40d84051141)) (q (w 0x19d440e849f022a 0x2dc44eb46ed954a 0xec13b86ed13de 0x3c2d981cb0392) (w 0x193428c853b08da 0x207444887410b6a 0x97c55280a30cea 0x11d467a84bd0432)))) (q (q (q (w 0x160c0b786790a22 0x1c2c29783cb0416 0x19415c81490e1a 0xe8434e87550e1e) (w 0x72601b83810736 0x5cc15d8879001d 0x15042cb8455089e 0x72e004800b0eaa)) (q (w 0x82e2f485d9001d 0xe041d081cb0391 0x29743ed41c9806e 0x244c45842bb893e) (w 0x1ebc59282bb0e36 0x1d04448888d1012 0x195432885190b6a 0x14bc1e5826b154a))) (q (q (w 0x245c2eb88c28577 0x2c442028919123e 0x193432a85b50432 0x11d467a82bb0a8e) (w 0x5242c1816f0cf2 0x1c3c032852f0796 0x1c2c34e87550e1a 0xaec26986048577)) (q (w 0x1c3c032870d0e16 0x347440081c48577 0x205a22ac8c1113a 0x22ca236c3490476) (w 0xf2c22a846d0e4e 0x22a42e6822e88ab 0x38f422a88f10ed2 0x8be1cd83a100ca))))) (q (q (q (q (w 0x113c0b9808b107e 0x72415d85410b2e 0xdc1d0839b0702 0x1a743aa870d0e1e) (w 0xde004800b0292 0xde01b87090b79 0x123c0e58b8111d9 0x25ac38485bd0012)) (q (w 0x894405408b8e1a 0x22c0b7890d080a 0xf2c33b86790dca 0x23244b1896b022a) (w 0xe841cd839f0702 0x1c3c03281490e1a 0xdc38485bd0d3a 0x160c2d18be88117))) (q (q (w 0xdc0458c3d1826 0x30f46098b7c806f 0x1a744bd839f055e 0x239a0e4c0370117) (w 0x288c15dc9e90bae 0x1fb474f890888ab 0xf2c4f4837b0396 0x239c4d681150bae)) (q (w 0x27ec1d0839b0702 0x1c3c032827d0e1a 0x30fc60982ba8397 0x16f451189fb0396) (w 0x1c3c03281c90e12 0xde386870b006e 0x26b41e58ba91d49 0x24a408a85d70152)))) (q (q (q (w 0x3c2413e8a0911ce 0x288c4fd8ca315da 0x1c2c384808b0b7a 0x1c3c03280370e1a) (w 0x72e22a897a8393 0x26643028e3d15e1 0x16d40328e8110f6 0x2f3c129822e8577)) (q (w 0x112c0b987fd1062 0x52416f864d0576 0xe6c1d087550e1e 0x16c2478541073e) (w 0x8be393885e82e7 0x10143d781791185 0x33cc5b18e3d1122 0x21ec4cc86c10c0a))) (q (q (w 0x26c071825f1a6a 0x11cc10c84b900c2 0x59431684c70b5a 0x123c2a08173045e) (w 0x1d5438780650292 0x16c1cf839b0742 0x21cc2eb882e8137 0x120441387fd1062)) (q (w 0x16c372809b02d2 0x1ccc33c86770b7a 0xdc386870b0e12 0x1a7438780650392) (w 0xde1c0839f0742 0x1e3202dc1ff17d1 0x258a04dc0651dba 0x175c48b40e38a5e)))))))) (q (q (q (q (q (q (w 0x16c3024173921a 0x30f460985831d12 0x1c3c0328037187e 0x110c386870b0392) (w 0x3b040ff81ca806f 0x366c61e85830c0a 0x1c3c0328c130e1a 0x2fa422180370e16)) (q (w 0x160c3028ec10396 0x366c3858c3d1826 0x1c3c032870d006e 0x1f9c4b4405b8886) (w 0x7261e5811512e2 0x1c3c032870b0395 0x38c0e481d30e4e 0x16f430280650736))) (q (q (w 0x366c02d839f0136 0x1c2c386870f006e 0x1b04581409b8886 0x22443a08cf30b6a) (w 0x1504560877f1002 0x45430241c98796 0xf2c0e4837500ca 0x1a743868bd500ca)) (q (w 0x1d542cb87090b7a 0x16d410c8d8483a7 0x35442a88183117e 0x12e43d68acf00c2) (w 0x33941bd844d0fda 0x26b413e81150796 0x74c0458a2313f6 0x150438485970b7a)))) (q (q (q (w 0x194386870b0136 0xe6c34e84430e1e 0x8942f6408b80b6 0x26c0b9891e8137) (w 0x5ce1e581150396 0x9f411284051d79 0x25ac4fd89ef1232 0x2a4454a80e302e6)) (q (w 0x22c2c187090b7a 0x1c3401b8d9b0e16 0xe6c221870f00ca 0x3aa045c05b073e) (w 0x1c1c6be83370626 0xcec46b85470e0a 0x108c3938219113a 0x24b440084251bb6))) (q (q (w 0x236c03287390796 0x10141cf88c90e16 0x1c3401b8d9b1186 0x1a7422187550e1e) (w 0x2cd202dc05b0ed2 0x1c242de805b152a 0x1c3c38680371b36 0x366c04588e70886)) (q (w 0x110c387870d006e 0x2554550829e806f 0x1204255835d15aa 0x19e46ce8b7d15c2) (w 0xe7c15787370d4a 0x16e34e870f0e16 0x1814045cb8316d5 0x168424980a9087e))))) (q (q (q (q (w 0xdc38780650c5e 0x1a74384870d1786 0x27a43938acc82e7 0x25b446889fe83a7) (w 0x1d04448877f0e4e 0x2dea0ffc3cb0b82 0x1f2c23b8b45068a 0x1a3c13e87c9102a)) (q (w 0x259c504897b11e6 0x46c0ff8a23146e 0x17041e58af10216 0x5d400281d316d6) (w 0x246c68c88fa83a7 0x215c4bd422f8e4e 0x26f41178a231256 0xa840e980a91bde))) (q (q (w 0x5d40c2859d16fa 0x1c2c395873702e6 0xdc02d870f00ca 0x1c243868bc30d3a) (w 0x239c1d08b3483a7 0x18141cd83a10116 0x74c2ce8c52845f 0x2f0c117873702e6)) (q (w 0x1c24386870f00ca 0x2d620b9c69d006e 0x3354460884b1b0e 0x236c46186111a32) (w 0x1f9445241d38b82 0x175c22988ed18be 0x1844162422f822a 0x8641178971123e)))) (q (q (q (w 0x9c458683bd1812 0x2a451981d3022a 0x1b0c3ea41d38b82 0x2a4c5a28549068a) (w 0x212c3e58b950e86 0x9f4229888d0f92 0x234c3a0892d0d1e 0xf2c00288c911b6)) (q (w 0x72c0e980e31706 0x137463841d38b82 0x1b2c38a8f491952 0x22c2117c077047e) (w 0x246412e8611132e 0x8bc4ce8a3316b2 0x201401c834511f2 0x1f345608b69109e))) (q (q (w 0x9f416187c90f9e 0x25ac4eb868f00ee 0x1c6c4f789b313f6 0x2df4150827503a6) (w 0x1c2c39b85870b16 0x1a743878065006e 0x158c35d870d00b6 0x10bc39a41d382e6)) (q (w 0x20842324275806e 0x1d2a15dc71b13f6 0x17040e58741110e 0xe342ff83fb0576) (w 0x230a15dc3cb0ae2 0x17040e58b831772 0x24620e5c8950796 0x72c16fc9fb11c2)))))) (q (q (q (q (q (w 0x120407182bb02de 0xe6c39982750cf2 0x19438581d30742 0x1b6c386805b0e1e) (w 0x5cc34e80371a5a 0x1cdc13a86788397 0x5cc34e85870902 0xe842c5873683a7)) (q (w 0x74c4f385d711ca 0x72c510897913f2 0x1c2c386870902e6 0x16c34e870f00ca) (w 0x177c2f984a680b7 0xf2c49687a682e7 0x74e77e82a88397 0x9d603b868f17ce))) (q (q (w 0x19ea15dc7cb11a1 0x6fa189c6e5090e 0x1d5c385870d01c6 0xae4249817500b6) (w 0x1bc45ad844a81c7 0x1a746968a7f182a 0xe7c31c805b006e 0x258c5f985a3087f)) (q (w 0x1d5c49a849301c6 0x1bbc69640e380b6 0x2ffc20f8843096e 0xdc34e85870902) (w 0x266c43d805b0eae 0x38e02d875701c6 0x110e0b184ed1ac5 0x1da44668727133e)))) (q (q (q (w 0x16c3ab803701c6 0xe84221803681c7 0x318c286891a8887 0x112e2e0838902b6) (w 0xabc38781ff00c9 0xe84071870b0896 0x27fc4ec8443006e 0x25b20ffc70b0886)) (q (w 0x235c2d189d9021e 0x1fa2087c70b13fe 0xf2c15d444b9706 0xaee01b870f00ca) (w 0xaec464870f1731 0x1704071805b0eae 0x253c46142bb806e 0x1c3c03288e11706))) (q (q (w 0x11560718037073e 0xaec4b8844b11b5 0x38c0ff810f08aa 0x25a215dc70b006e) (w 0x115415d88d30896 0xdc38581ff021e 0x1c344eb410f81c6 0x24f413a41ff821e)) (q (w 0x9f43d387c9102a 0x213c402822e8577 0x9d43e787cd16d2 0x21541a28b410396) (w 0x41408882bb1582 0x8fc347827d1e7a 0x27ba0e5c3cb00ee 0x403281cb0e1a))))) (q (q (q (q (w 0x43c35d870b0cda 0x25aa0e5c03701c6 0x72e08781cb0e1a 0x43c0e5870d0e35) (w 0x1c3430241cb83fe 0x1c344a7891883ff 0xe7c0df88e103fe 0x72c08780e3006e)) (q (w 0x1942eb8d68821f 0x23943858a210002 0x1d344f38a070886 0x10fa000c03700b6) (w 0x281c0008979055e 0x16c3a6810f12b6 0x7ec58740018e4e 0x217c48d8d430326))) (q (q (w 0x14ac548410f91ae 0x40416e837a8397 0x235c42f810f1c86 0x1d04448877f0e4e) (w 0x1c2c47083cb0b82 0x194242873101c6 0x72c386871b0e1e 0xdc69686ef118e)) (q (w 0x1a74000805b0e5e 0x43a681cb1786 0xdc69686ef0e5e 0x43e02d88c70d3a) (w 0x1c9c1c4856511ad 0x12dc5e1842f11c2 0x38c3a6810f089e 0x19439787310002)))) (q (w 0xdc69686ef0e1e 0x20fa071c05b0d3a 0x14aa045cbc30116 0x158c548844f18ea) (w 0x19437780e30116 0x1c3c386872f1a5a 0x1d3401b869d0002 0xc05b0eae)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16711999615),(1,7637744768021773295756),(2,548888),(3,99135754568056224505602065),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,1207024627612819469),(17,108312969494662),(18,128450877253388956818538501),(24,16980385985),(25,8117540287063126081677),(26,11073994836),(27,16711999584),(28,11363757328497979400217),(32,6653437518339196800118881595760708),(33,86441664369572614550798343),(41,1013430327178879126),(44,7969822193993922060423),(45,17181909223),(46,1035941177416278183),(47,59847953106111429574983815),(50,1474612),(51,14647043593583743614985),(54,10330415394599735599109),(60,178283314408939000453610389508),(63,61964864567030738534408327),(66,74960817064825511073480744),(74,7674624745370176069774),(77,38385793119739175319576596),(81,900812294652559497),(82,2031779),(84,16711688264),(85,66498890031623331374071940),(86,1040450275608043655),(95,4612140917726900461600),(96,139104865665144),(98,127008962560166),(99,77379554463065167384551569),(103,6862963503626974257287),(105,69823398966405338145874054),(112,1040455223410811033),(114,4482878044082744748514611005898892),(121,14093884489946423107615),(122,1040449725315408017),(124,954848893044170887),(125,837758051981418645),(129,1878069770868924493),(142,20771337599837721755763337266649415684),(143,1531274456545304595),(149,9445746394417000456352),(158,12544348975607361216585),(159,9150598491985956544632),(160,229253879308365),(161,1753209),(163,9150490359409638965264),(167,4612122896730717134873),(168,10330505479785952755729),(172,6789117975588439728263),(185,9335047913376740253780),(187,68010121102126211715899494),(194,136903425990740),(206,99135754491495030840434705),(212,986374640124461203),(213,8080543201828881580189),(214,968376734893375635),(215,16644751446),(216,77379554481079565759815833),(218,9445746393866841956512),(220,5111711971772587458231506138464396),(223,2039860),(224,9150589481488032718968),(226,11806479192864413949969),(228,6267898462954479821070139249926197),(229,574474001664461020513143373956),(230,9445872500154771898583),(233,221519073579203887520513756599410993112634187405393924),(244,66525352976425),(245,14228070484),(246,8707908163810150654085),(247,8043748802220925706402),(248,4685909879624235917343),(251,136353804877908),(252,15101141113),(254,67405731857672160349945996),(256,7969961819876021706887),(257,557121078272726585324201902213),(258,517282369375186869726752533728843304239136),(260,176477790969924),(261,1013431426018943109),(264,7140101458947501073167453675315225),(266,549708248595942827329437540497),(270,1139516820946174112),(295,1121520012944941192),(311,15089819494550180372486),(312,4612122914324513988633),(317,89464348029149190027550728),(319,1040449725718405270),(320,1387164214124249093),(321,881501563393400291938766487556),(322,10773348932546904498180),(323,118210252030111),(328,8302007721202682241157),(329,7121289988699245977733),(330,8707908163811694452869),(331,810742502202318980),(332,1026919682631073957),(333,1026915284316102788),(334,3800484180133484503060),(335,1026919682631049348),(337,9150584978438899138680),(338,2150190453584585897409895756611588),(339,89464348038143194538647559),(340,49183545467200383874201322732220628996),(347,1035923583082487942),(352,118761685573767),(354,240188780772654411993527296020),(367,64078898173705923850674229),(369,17614096561584327188257083269163991089),(370,269902968788186869195566759980),(372,16979878008),(374,9187491979584291397839),(376,65287897924442826694860933),(378,102266259734690),(379,1013427027301343385),(380,96725429056282854917668884),(381,1711436584655921197),(383,76471679389625042964070560),(384,106110992842804),(385,1013427027905683604),(386,16979525732),(388,77380550686333686760734924),(390,11806208975237504294929),(391,1135030266232471759),(393,1044962121573064870),(396,732891939054826197901163962393),(400,123160269267102),(403,71334740861516989099909253),(405,105016045478050),(408,711647910324084761),(409,71334740861516989435453573),(410,64987179224165797961343123),(411,131402243891334),(412,626467483461782226927344582801),(415,14610298719827592028177),(418,1387177408666705956),(419,20106723552424035064771149813984206852),(422,31434469571377318393446417),(425,544751954487240799467821211788),(426,77378373727300121684861085),(427,102266460979345),(438,4464580475937247068192),(449,1878051627853062169),(455,10268893305),(472,563016480854868028),(473,1753254225954763819422961832527388271059811970501207703556),(482,10330559509787811454981),(486,123617277219031559224901678),(490,101165137207431),(491,21542936680),(492,127008023060633),(493,68009198625297191075578015),(495,126457260007496),(500,4464580475937112850464),(502,4685909890618882252829),(506,864795044384989340),(507,1135012671898681519),(508,1135011022027219100),(515,14093884489946221633567),(516,1153060607593291949),(517,812155769086766438446113415176),(519,869299742987010207),(522,7121303503895436451997),(527,118761685852295),(533,7416460400330923974791),(534,13134568226422340100169),(536,240188780329932554224498057238),(538,13023815693936053395461),(541,7637807818416556556438),(542,633883637795466583818462560413),(544,4807240592208833571637136569114649),(545,136904701567129),(546,262470492295739760873408970758),(547,68008866570379870677942408),(548,15100485704),(556,1071984268623061157),(557,4464580457792821952520),(558,11806479192865621934111),(561,9445602264933595324561),(562,96718677692073663508422681),(565,1031444175261311109),(567,127008962699471),(568,11275280424),(572,126457260597391),(573,12027736550504854511622),(575,314465182650125865319953457184),(580,8302007728900203028615),(584,1035941177416278150),(596,68010194889103605864071327),(598,12953526324),(599,869298092914237593),(602,58337349292468747155570774),(607,106114751381520),(608,15053020595190753755202),(610,923326993851793540),(612,99135643779503741924089881),(613,932334193106534532),(615,64986551926768805078007944),(616,986377388634980484),(618,12581251468755078471705),(620,1585320401457225760),(621,32946918298147842523758608),(623,1639370194458026028),(625,869298643609600052),(628,1153052362061488304),(631,62870046294220767264604295),(632,25692072022792769380810781),(638,1040449724912705683),(640,136354877923448),(642,67103315863271821324558481),(644,1153049063392125093),(650,8191322748760469250202),(651,8781663611061588770958),(659,35893517101962003942278245140034273412),(668,206716306792489),(673,8302025743298309906577),(676,12987079838376689000521),(678,972895730300788883),(682,123709488226505),(684,9445746396066402181280),(685,8301958157964865118341),(686,9298113844446847803421),(687,65289410570969868984828037),(693,9335065933273479381197),(710,1744948),(712,2072628),(713,990909029500002437),(714,977398225181523992),(716,1139534414273028249),(719,41210611658986026705897795244264685713),(724,1711436584253612092),(725,11363577191111498047513),(734,138555177050236),(739,12986944719391476154397),(744,2150173130585465956269840052797468),(745,1008928926910234782),(747,3726625148993387438105),(749,9335169515514951745656),(750,66196547783641049131622548),(762,8707709976289488240677),(764,9335043405928150999180),(765,126458199531606),(766,126454307168284),(768,38388006873149807557607455),(771,1648378493358686257),(772,15436791929),(773,2535551293664055691774224993951775),(778,1697903792319922201),(780,2150173131189928875084353894891550),(781,1589788262325731336),(783,117658214146076),(795,1387177408263856153),(796,118209849376915),(799,1071986468787331217),(802,626472617706819949902139039769),(803,626472620658456634279695032345),(805,42041865961418279931623684920211480601),(814,15089819494548301324294),(815,25692072022796618007052313),(816,10201538584),(817,13134568225872583925796),(818,517249969057446105599272303691146228449284),(819,9445746394417134297233),(820,10330505466592283009044),(823,240188780772708476630941827101),(825,68010194893611054185111712),(831,38388006873149805678551069),(834,1035937873914699881),(844,8117540287059971874949),(845,1071983720276877513),(849,381133864946563473257242248670869387993113),(858,104465953792135),(859,9150634525732254580777),(861,876630),(862,414377898989232148),(863,1878047777884643353),(866,8302003219252859125907),(867,1639370194458083372),(868,1639378441399271468),(875,9445746396616426447049),(876,1135037413527748780),(881,968380035106177171),(884,131407076245678),(885,77379738894471608963424418),(889,569517707998534876020811677844),(890,118207835963539),(891,972895727079465095),(893,12987079838376688607257),(894,77379960363500629437038785),(895,954848891298914397),(906,1000352270494106844472881258528),(927,386275378032479425861524037664),(930,10330415388002196004872),(937,138555176222816),(940,240180014953544966570481205268),(943,1751936540138848260),(944,30527332484806378459922440),(945,15385071003414905135145),(946,1787965337157812228),(947,77379554481080115515359377),(949,38385793119739176460476436),(950,1823994134176776196),(951,3318039),(952,77378373727300121684844689),(953,229254349103172),(954,229252201357332),(955,118761685434463),(956,1769972931565568044),(957,11806488233050628382752),(958,77380587521266242058182813),(959,3547445),(960,8302007728900270465183),(961,7563953288127307718796),(962,118209849401479),(964,14905446628855839596585),(965,15571148975),(967,3481873),(968,3547409),(969,702640713217089569),(971,9445602263833815417007),(972,12986944728738600443921),(973,141295700901952),(974,8302007727800288780421),(975,25994340227052891329839108),(976,3514653),(977,3350807),(980,3449113),(982,3514649),(983,3547417),(984,122060287959187),(985,519972560299795235629690440237428496515116),(986,3350811),(987,127005942268039),(988,139104864895060),(989,711647912471830561),(990,3383583),(991,1013416031178473632),(992,3547423),(994,3252517),(995,7969862722541807911060),(998,3481897),(1000,3547433),(1001,64987179116064012466552977),(1003,1783483730447679532),(1004,14942340130748496445506),(1005,564561109960881122918252380185),(1006,1842030525603495980),(1009,436900846605934617),(1012,8412152194057900466201),(1015,38387121307833780555612201),(1016,10921224649951181832200),(1017,5030552625516973389041000359534712),(1018,1783493629475127345),(1019,89467521089827690019848200),(1020,1071984270166909129),(1021,99135754491495030974652441),(1028,3547457),(1030,1117012568382709880),(1031,19647332235236435579535368),(1032,1860056472475123774),(1036,3481929),(1037,210469453936931386624741416977),(1039,3252585),(1041,14610298737421724516418),(1043,1026900988382969956),(1044,257511175503540295367743766536),(1045,983009019136208714960233242641),(1047,900800198816596040),(1048,954843394345042004),(1049,123709958054041),(1050,2555846082063747991168796903096350),(1051,8117540287063461625989),(1053,4685909879623765975069),(1056,106390084249006641368277023),(1057,864771401797632064),(1058,11806353092076122742801),(1059,1134987379439861884),(1063,3514721),(1064,80273342496894),(1066,3416421),(1067,37782658488106155097006109),(1069,972895727280791687),(1071,963850593599782998),(1077,38387453479834795660148768),(1078,1035908187637710950),(1080,9335169515514481582200),(1081,684627416702812184),(1082,1008886589873487968),(1084,77379554463061318959358109),(1086,1117010915222290462),(1090,657604719426961424),(1092,66498779238544706425299091),(1093,11806488200064138469401),(1097,257515709381282286892631638024),(1098,711652310518341665),(1105,1387164214124421140),(1109,1153049059767722065),(1110,107598382910851808959569961),(1122,139101979811997),(1123,1335320),(1127,1013428127148531847),(1128,1387164214594281513),(1135,8560325190828959309989),(1136,4686035998006323879967),(1141,1134992872366907445),(1145,1878069770600489028),(1146,1026915284316102793),(1153,118210252030105),(1157,711649014467035166),(1161,11806208974137992618001),(1162,12349366422),(1169,64986404204175984134201369),(1173,1153027615934873624),(1174,1878056573977665577),(1175,123709488275615),(1177,186922681524277),(1180,1117012568181407864),(1184,1441187618040832017),(1185,9445804950009323200717),(1186,99135643833552435346219033),(1188,563003284097843229),(1190,4685968444011913281567),(1193,4464580475937247166496),(1196,2398355975300804935697),(1198,122060220735641),(1202,1711436584387518493),(1203,1026930674659663941),(1216,1026930674659958889),(1225,8523395679382079217814),(1227,12986944728737324982289),(1235,10330559516384881221654),(1240,9445746396616225120463),(1245,2398355975300804952081),(1246,1121502420960256153),(1248,10330505479785952739345),(1250,64986551998826948334813319),(1251,10330613570575056158737),(1254,1116972980930379896),(1258,4624934140076169162931527503552660),(1265,13171443665532405186568),(1273,12986944728737795022865),(1274,123314344747336099095494722),(1288,62870636594538024132509831),(1294,15680475613773018341449),(1298,38388006945207401125765145),(1304,12986944720490987782175),(1306,62870636594536924620898437),(1312,29319919473846178935898120),(1314,828761848849604741),(1315,6936804533563372576901),(1316,6383316631413488566420),(1318,1387155418501259289),(1319,3416445),(1321,4612172460519766851616),(1322,544759509646406076895413289100),(1324,3383679),(1325,1013428127551529110),(1327,1387141674135953433),(1329,1134993975838253151),(1330,12147720312),(1331,977365239832772680),(1333,27807507699133690547486740),(1335,257520848090801439051752808456),(1336,7647018130937722546051923184918536),(1337,38387453493361538668937248),(1340,3416405),(1341,1589826199973699657),(1342,101709120864280),(1345,1445738495661514760),(1349,15348127970173423058976),(1350,58035486781451014327402643),(1351,229251731456020),(1352,1040450275608436886),(1353,3449173),(1355,7121258459652959781012),(1356,29319845709414273399390228),(1358,160950945671151468505186172948),(1359,1153058407294894233),(1362,900803498021822473),(1364,1153060608197492924),(1365,16979525716),(1366,262470492037476332793191841836),(1368,13134550210373489336356),(1370,7933005284632488460420),(1371,972895730502197383),(1372,9445872504002324045969),(1373,102762421323924269040902169),(1374,2031703),(1375,574473094970082794893887996036),(1376,3416373),(1377,1153060607593390268),(1378,1153060606586618013),(1379,257515709381291294091886379016),(1381,382843355278901268),(1382,977365239832690760),(1383,3514709),(1384,1878047778421514265),(1385,8560158546095726952584),(1387,76168968166218990722129956),(1388,1013428126947205273),(1390,131407076188334),(1391,8781695137908314874032),(1392,127005942423702),(1393,138553901179004),(1394,8191345273908451582099),(1398,84122774044798),(1400,563000534983155732),(1401,563003283292266516),(1402,563003283292266521),(1403,14647012049144898576388),(1404,169882935853116),(1405,4612100382582011887636),(1407,176475643224084),(1408,66498890031625530464845957),(1410,65288783377167763232702612),(1411,38386973855492673059938324),(1413,2398355985748044578848),(1414,68725181423645),(1416,4612100385331395133472),(1417,549697972062271710891632468118),(1418,1337602078234935316),(1419,869298644079419554),(1420,250091696365773224897927086088),(1421,8560262140434176311432),(1423,12987079838376688615455),(1425,11806488217657465503775),(1426,3449161),(1427,9445602264933595340945),(1428,257520848090832965900962103304),(1430,14352044306644888551455),(1431,15301664868),(1432,136353804181624),(1433,3449129),(1435,229256563753020),(1436,4612122918174146920480),(1438,1139531116677685405),(1439,1139514621251829917),(1441,31435465893739874790965256),(1442,89464348029142593159110694),(1443,62870636653085369849487502),(1444,1391665616876118045),(1445,1531279404817883209),(1447,12544240880419003080729),(1449,8412616123095850721344),(1450,13134536684180303421481),(1451,623990693146725068796143673369),(1452,9445602261633315635357),(1453,8560118009301034123397),(1454,2398355985748044546068),(1455,4612122919274463854624),(1456,136353737015396),(1457,4612172442925433061408),(1459,10330613552982870114321),(1460,3514697),(1462,1950076232515354632),(1467,187475121897532),(1468,4612100396326712680473),(1469,2150098845719447346883892655210500),(1471,16644751480),(1473,4612122914324849532953),(1474,563000535318700052),(1475,3726656680787848798228),(1476,9445854489604955758785),(1477,9445602261633315627165),(1478,113260906135695),(1479,136349240836228),(1480,16912449657),(1481,1387155418031357977),(1486,851279847053607069),(1487,141303955308668),(1489,1261083214357930004),(1490,29319587432472643843104788),(1491,229254349103124),(1493,27808430103891370167156744),(1495,67101729398243836627697809),(1496,71333560125763489279221905),(1497,2150158270771006118226982751887364),(1498,544991083806138388),(1499,29319845686869884097691656),(1500,38388006895682649101434911),(1501,1265567026333163540),(1502,227806659411078104409348145160),(1503,250085952787394322802864758806),(1504,16912449623),(1505,16913186940),(1506,2629913),(1509,1116972980930379863),(1510,154487558414356),(1512,1585389670891225120),(1513,117658214195228),(1516,1116972980930379903),(1517,65288783476248604302254213),(1518,10330505466592283009046),(1519,169335864131637),(1520,141303955832982),(1521,13422764104),(1522,105565935476894),(1523,89464237222577360865640456),(1525,89464237222577360865640473),(1526,716158662482231443),(1527,117108659953811),(1530,3394583752918306299924),(1531,29319845655362830996938769),(1533,25692182563632427506515976),(1534,1013430327178879174),(1535,118761685827731),(1537,1117010915222388856),(1538,65289927187903518518485139),(1539,869298643609600157),(1541,103914654621847),(1542,13356171399),(1543,314470321470415540720478142508),(1544,8560302678878136598664),(1545,136904298799288),(1546,127558852731015),(1547,8486475169635755163801),(1548,7969961819876021706900),(1549,89464237222577361335427080),(1550,127008022921351),(1551,126454306889756),(1553,9298185943824139460677),(1558,77379554463065167250063519),(1559,118210453332121),(1560,9445746394417134690464),(1562,77379554476576516559077533),(1564,3481957),(1565,7969822190145161576581),(1568,8707854109071897624645),(1569,136349106561040),(1570,1013431976379195542),(1571,846777897163235461),(1572,127558852092039),(1573,62870636594538024132477063),(1574,12349464726),(1575,8301827554674377588872),(1576,1265562078530797588),(1578,1139516821281816738),(1579,1531292598487392285),(1580,15089914069593136472110),(1581,8264852992934283845665),(1582,1121514518205350023),(1583,27808430103891370167140360),(1586,80273342496889),(1587,12986944727639021322271),(1588,9150287690829337894965),(1589,968361341596369043),(1590,968373436358566035),(1591,9150454357554480742416),(1592,122408425186410819356295234),(1593,119688342092277903713206338),(1595,118210453504159),(1596,118210453479583),(1597,9150553440594842026014),(1598,66498890031623881197068435),(1599,12987079838376621940768),(1600,106115690905630),(1601,12986944727088862855199),(1602,10330559504839942021139),(1603,3579091739247865233428),(1604,9445746397716004708497),(1605,1026918033095172228),(1606,1589840494832894014),(1607,10604191774),(1608,12987070831177568526368),(1609,62871559003799854209179781),(1611,8486470664937689784454),(1612,53199119357155448965939336),(1613,106115624247446),(1614,106115355779234),(1616,968379483134885918),(1617,118207634505854),(1618,12987070831176964505632),(1619,68010268680581851062206621),(1620,479138343962291102634094280808997119688736),(1621,117658348363806),(1622,8301823051074750234764),(1623,9150553421901131186296),(1624,15033376864),(1626,8560262140434175893637),(1627,66195625320336024197562508),(1628,122060220711071),(1630,972895730905194655),(1632,32038895664264827462058000),(1633,262472305868950137102397882384),(1634,262470492148165809933201719312),(1635,574473094970082798742581878982),(1636,999917329072070806),(1637,123159664599136),(1638,999917878962102407),(1639,66498484090639526938181777),(1640,9297969744653746610197),(1641,7674633752569565028492),(1642,1878056576125411401),(1645,871608923411475773052359835680),(1647,9445746397714998100125),(1649,65289927286993157291843734),(1651,68010047175511386971357332),(1652,7674638256168252850309),(1653,11806208974138261053457),(1654,9150598491986426708088),(1655,14647097636781151133702),(1656,11806208975238309601309),(1657,1711436585125814325),(1661,12986944728737324933137),(1662,4612140932572992053308),(1663,38386973855492672992813076),(1664,1607835650210955284),(1665,7933059319581075726472),(1666,99136381775375726545518600),(1668,123709487833241),(1669,940904556003774102237438550069),(1670,1044961021390258340),(1671,9445777926760882086064),(1672,1121515067424448665),(1673,1035942826683719814),(1674,122060287959193),(1675,4612122919271846379549),(1676,4686035998005518393373),(1680,67102393593621030745907342),(1681,118761685827737),(1683,7969822189595405721735),(1684,7969822190145161560199),(1685,6493974569610265034833),(1686,1121527164670107745),(1687,1535784654316535844),(1688,55616491367525793297211525),(1690,9445795942809799827632),(1691,12544240884268099248148),(1692,1531276106215890964),(1694,1116972980930379879),(1695,309510702003913204751914942484),(1696,12885893184),(1697,84122774044758),(1698,4685909890617405841428),(1699,9445746397716005183689),(1700,8117540287063193264261),(1701,2576128492272046993798201755557932),(1702,4612068860134003310621),(1704,10330469437794794242065),(1705,8560226109437931724809),(1706,65289115531152180200521876),(1708,8301967182756440096913),(1709,70126220946839223790018693),(1710,1531292599292960788),(1711,12986944727637813633041),(1712,1139534415682314385),(1713,136903627686041),(1714,1607818055877165076),(1715,118761685901462),(1717,9445795942808457445521),(1719,1878056575655550996),(1720,118757323235449),(1721,13134545706772720951337),(1722,8302034753246813757597),(1723,15436030054),(1724,1013430327178879111),(1725,1040453574142976135),(1729,65289927088808932613865604),(1732,12986944723789791436832),(1733,869294245428904098),(1734,77379554476576516424859807),(1735,11806488200064943775769),(1737,968373436022988947),(1738,8781695141207319584934),(1740,68010268680583500598075549),(1743,62871706577752443885592712),(1744,7563957791726800871560),(1745,9445854468160250708125),(1746,11806353092076257116189),(1747,68010194893611054184792209),(1748,8486502191785355886792),(1749,118210453356703),(1750,11141300287),(1751,1265558229099126809),(1752,136904298913951),(1754,9150292209824074612856),(1755,84627943648308485461057558),(1756,7933005276386017091719),(1757,1000352269719158943043914375200),(1758,136899399221272),(1759,27918278760),(1760,1013430876934512785),(1761,16711123028),(1762,1884281),(1763,7896021699202881994838),(1764,954848886466486293),(1765,67103463518287554891948182),(1766,8744747577974843482260),(1767,99517547618454),(1769,118209849376921),(1770,10330316306611035054088),(1771,17614238568164229386743457245607403566),(1772,968378385838686361),(1773,11806208974137992667153),(1774,11363649245956354154516),(1775,7969961814928219381896),(1776,1013429776952729726),(1777,12130544221903226470881691335905116169),(1778,11806353092076257017881),(1779,89464347903039054343864345),(1780,257511175503508768520681955336),(1781,56494056015493839417948360825565659140),(1782,1134976381840236629),(1784,567506885604466773),(1785,138555176222820),(1786,14905541226988472623148),(1787,65894427067769522454855813),(1788,1004404982089482395),(1789,13134536690777708732457),(1790,15385039467770274029609),(1791,17614238560735380151424580822902341649),(1792,3568263527607189246879915393821370851401130001),(1793,15385147562959034818633),(1794,11806353092076256960529),(1795,16912916604),(1796,12987070831176427577376),(1797,1711473419906539573),(1798,93091014645392451370721300),(1799,1481739808446947348),(1800,2535563672762438451610998977085456),(1801,8523368653936024666308),(1802,544749234551770163685759361172),(1803,68916889154720540321357977),(1805,106115221520534),(1806,3657466509564507952499007104742907191694065672),(1807,119688268305299409180672066),(1808,14610298723676822274079),(1809,7121289988698641997972),(1810,74961259836229473207877752),(1811,141304223744096),(1813,74959267587872811111186552),(1814,9335065933273747415185),(1817,633901771793504323591621427362),(1819,59243416400319521383055493),(1820,14905446628856040955950),(1821,8264952076524132671509),(1822,810733705034899477),(1823,8412399899736201928725),(1824,8264848494286016135264),(1825,127004935659667),(1826,17614096554156082120668585983861948447),(1827,105014904504479),(1828,106115691282594),(1829,702630817612669013),(1830,1878069770264780853),(1831,1013416031379800221),(1834,8302007711854551572628),(1835,10939727924),(1836,1116980128896811128),(1838,9150287705672744869909),(1839,1035908187637710935),(1842,75263934134592488791523476),(1843,562996687027806228),(1844,15436070999),(1845,9150598490336890331256),(1846,815238954265788563),(1848,9335065932173967360145),(1849,9150598493085333971064),(1850,58337681405931764137042065),(1851,136904298537113),(1852,55617266207344130883035289),(1856,1013431426018943123),(1858,125907840344228),(1859,74961702832839809687953528),(1861,15033172055),(1862,896317491789316228),(1863,1535774206540029981),(1864,21103746035594396545697033529974014005),(1865,1387199400644091929),(1866,2535563671855448907461402672087084),(1867,9150566957442246238328),(1869,127005338362006),(1870,1265558228562255897),(1873,9445795942808457650352),(1875,126454441107486),(1877,5756068766866458976280),(1878,986407080079646870),(1881,141304223694912),(1882,9335169517714511872120),(1883,774710406245769366),(1884,139104864895076),(1885,77378373745326615896096930),(1888,136904701190294),(1890,702630816807034901),(1891,3726625148993387438100),(1892,99135754568056224505733137),(1893,10330613552982870097937),(1895,9150490368207477612664),(1896,15368962132),(1897,74962108724252676436459620),(1898,1878056573507805204),(1899,869295894696345762),(1900,3579091735396017741844),(1901,41210530509533317509903960959219826808),(1902,2072663),(1904,89466672481051857104838697),(1905,67101729398244386517729422),(1906,828756900309098646),(1908,1873533183275270192),(1909,77380439947315850935247001),(1910,1004404982089474194),(1912,122060220833945),(1913,127005741097110),(1914,10330469431197724491796),(1916,5030572427419076916943468037718136),(1918,10330505465492771381255),(1923,56825417196149820615712908),(1925,1265567024185417748),(1926,30528070408617470642561044),(1928,17614096554156082120668583234478899241),(1929,9445777927860393476271),(1930,995412629462950021),(1931,4464440851152645595156),(1932,122105418783588687511167017),(1933,515041393876433066745964642444),(1934,101166613782678),(1935,66498779238544706290983045),(1936,67405252188283597323616392),(1940,1026935627428962436),(1941,89464347903048400192700433),(1943,8194885799887723414043628885344281),(1944,62870046294216368882516103),(1945,869295894696312982),(1946,126456723087424),(1947,869287647755051080),(1948,9150485859658302169097),(1949,32038895664264827327799312),(1950,18135842811238431282331656),(1953,1261089810957910024),(1954,67102725648525156399890567),(1956,11806488200064071442464),(1958,15089733919008555704326),(1960,127006344994951),(1963,32038674262801896899411984),(1969,4612172460519162552345),(1970,36573585040491341865492500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755665 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e0c045c70d13f5 0x2e7c3878065006e 0x16c3ab8001135a 0x4040ad8b0481c7) (w 0x182c5788ad71252 0x37c403283cb04fa 0x3b045ad8aec821f 0x1bc4087897b055e)) (q (w 0x110c0c28d2d1412 0x38c47383a10e1a 0x2e7c34e874d0e1e 0x26b43858a23006e) (w 0x1cbc02d87570002 0xc4436c400180b6 0x3c78a8836806f 0x38e66a881480b7))) (q (q (w 0x2e92087c24b09dd 0x97c3b341fb8472 0x2f0c2c389e683ff 0x9d64048de4845f) (w 0x29ca15dcc8d0c79 0x2d7216ec51b0dc2 0x1d540e4442f877e 0x91c3ab8354887f)) (q (w 0x110e1238cb686ab 0x112e08a87a71381 0x113e48f862313fd 0xcb417386d91a69) (w 0x1504663830915ba 0xf4c57c86368613 0x115639289a4865b 0x17a40ff446d8002)))) (q (q (q (w 0x11ce1ab8ce883ff 0x2fd21f3c3e700c9 0x25ea23bc11907a6 0x121600089730e4a) (w 0x367a247c15d1aa9 0x31f224fc25d06d6 0x25da253c5ef0af6 0x3652238c48508e2)) (q (w 0x33a405044858d3e 0x3c5478f44ab81da 0x12f629f80ee896f 0x15aa102c5a90409) (w 0x170472644d38a76 0x4be097806489bb 0x192204c7510811 0x43417c43a5874a))) (q (q (w 0x334c59f44ed8462 0xfc403244ef816a 0xa26144806487e3 0x192286ca4500c9) (w 0xf940324395872a 0x4de09b806487cb 0x1921bec37d00c9 0x4e40324511948e)) (q (w 0x5161b781448273 0x192093c12700c9 0x4cc03241238246 0x14ae1b7871c8267) (w 0x192297c71900c9 0xa3c03243a38746 0xe461c88064851f 0x1921c9c39300c9))))) (q (q (q (q (w 0xdbc1d743e187c2 0xa5e1b78296875f 0xa6214fc36f053d 0x2994032429986de) (w 0x15ae5ce80648acb 0xfe22cbcc4700c9 0x31ec03243f986de 0x168663680648b3b)) (q (w 0x1922d1cc9b00c9 0x275403245a998f2 0x17666c980648b5b 0x1921fbc36f07ed) (w 0x2f6c03245df980a 0x18166e780648bdb 0x1921fac36f07e9 0xdbc71d460b9c2e))) (q (q (w 0x18de58b80648c5b 0x19232ac36f1c79 0x2a5c03246759de6 0x1a7673680648cf7) (w 0x192352c7bf00c9 0x39e403246cb9c2a 0xf6e1ed80648db3 0x192376c36f1245)) (q (w 0x111c03246ef9c46 0x6e61b781b8888f 0x1921b7c36f19a1 0x381c03246f19b16) (w 0x1c3e6e380648e0b 0x192149c29300c9 0xcd403244b5896a 0x7e00f855280cb)))) (q (q (q (w 0xcd64fb800113e1 0xdea38cc12d1c6d 0x59442f427984f2 0x1cc3a2471b82d6) (w 0x1cbe10d8f168e3b 0x1b3438384e50cd5 0x1cc6130890489cb 0x4fc61a8e870cad)) (q (w 0x27920dac1b50b02 0xf041e646698cd2 0x139e2738938879b 0xe1a399cd491c49) (w 0x120479a47358726 0x1c344d485351602 0x12046e247438b02 0x1d0c262854d0e8b))) (q (q (w 0xc0c20f89a9126a 0x14023a1c5810e1a 0x1534240870d03f2 0x28ea2a6c3030b02) (w 0x112451e47678892 0x153638684930a9a 0x11244e6879d1209 0x1c342c0841f0926)) (q (w 0x1c3424987668ed3 0x1bac3fb47678062 0x9f4496800f0f92 0x19f430e856d00e2) (w 0x304432688bb12ee 0x15043ad8dc10522 0x287c4ab85550902 0xf4c2c988e30e2e)))))) (q (q (q (q (q (w 0xa43b387690b1a 0x7e44e684670ac2 0xa463868581083e 0x273414885411601) (w 0x1c342c0841f03f2 0x5c2a686c483f3 0x26c47141f983f2 0x3714148ca3d124a)) (q (w 0x1c34080812511d6 0x1c4c1818743094e 0x16345ff86c50902 0x7e44978581002e) (w 0x21443a28b008a9b 0x107c2a685350e3e 0x1b04512456d8b02 0x164c01788e309e6))) (q (q (w 0x28f451d8925139a 0x1d0c386858d0ada 0x14d4389845f0606 0x7e42c0841f125e) (w 0x1be407443038a9a 0x193432784b904d6 0x6cc17780d50a82 0x18742d98029005e)) (q (w 0x164c233800f0ac2 0x160420f892f0f3a 0xc0c2a681f90aaa 0x231c6c18872805f) (w 0x21443868bd881d3 0x15342c0841f005e 0x33b43908176805f 0x17542f0870d0aaa)))) (q (q (q (w 0x15043c0402f805e 0x92466f41778b02 0x9ae76e8bc083f3 0x2412177c2650bd9) (w 0x182c48243038c3e 0x13ce2da85cd08bf 0x2fea29ac52f143d 0x284a2a6c07708a6)) (q (w 0x164451d85c11c9e 0x1e9c2a689050ee6 0x287c22984ad12ae 0x9847a185ac8a9b) (w 0x17044828a1307ce 0x39722b0c5b50b9a 0x5d44ab817f1c9e 0x2f442b7456d80ee))) (q (q (w 0x205442584c908ea 0x284c2d282270ee6 0x124c2a585610ada 0xae40ba8453095a) (w 0x13262a68a1f00ee 0x132626485911475 0x153610d85cd1779 0x12b428889051cba)) (q (w 0x24122b0c17508a6 0xdf408081270a9a 0x27340b48e1b0512 0x12b43c284530ac2) (w 0x15362b289570c6e 0x9741448e49086d 0x255c0808e5d06fa 0xdf22b0c365095a))))) (q (q (q (q (w 0x10dc0938e490512 0x255c288825d139a 0x34fa2b6c365095a 0x15842b689050436) (w 0x18dc2b2854d1e72 0x124c26489770f0a 0x12b455e8a0512ae 0x5d42978a1f08a6)) (q (w 0xa0c2e68d008993 0x1d7c2b687c3120a 0x272c249806f1e72 0x317a141c97708a6) (w 0x114c2a6c21b0b9a 0x144409389cc8ac3 0x4041418561120a 0x1594514837d0d02))) (q (q (w 0x25dc3c286750512 0x52c0a6852f143e 0x28142568e1b07ca 0xa0e2648149157a) (w 0x1dc288c9e31561 0x49c1be82770d1e 0xf941c482a1139a 0x14342978a1f0506)) (q (w 0x12b426481491c36 0xb0472785a48ac3 0x5d44ab84930a96 0x15840a484ad0712) (w 0xb0655e8a050992 0x284c264c6110fc5 0x39742a68a3b0062 0xa0c03b82c1120a)))) (q (q (q (w 0x287c2298175147a 0x351450942838a5e 0xb0651e8a3b0062 0x1a922a6c5cd19fd) (w 0xb042a68a1304ce 0x1442160ca3d12ae 0x1b640c7827700c2 0xb044828259025e)) (q (w 0xe2415089570c0a 0x1a3c4718163095a 0x3545a342c1943e 0x1614252830f0a32) (w 0x1f1c030804f013e 0x124c12c860b031e 0x58c70d83890c0a 0x2c7a187c591095a))) (q (q (w 0x16143e345118442 0x24142888a1304ce 0x1dcc40a884b061e 0x19ec3828c8b09e6) (w 0x1a3c16081010b22 0x114c0f2854b0572 0x386c149852f143e 0x255c30284e3095a)) (q (w 0x2af45028163147a 0x19ea160c28311c6 0x1e1414489cd0246 0x138c14982c112ee) (w 0x238c0b186051c36 0x2af450289570506 0x2dc78d4283895a 0x338c49c809f0a7a))))))) (q (q (q (q (q (q (w 0x14c0cb8d6701aa 0xb9c4ab82670b0a 0x58c1cc8e1b05d6 0x24141108ed88527) (w 0x18443e381011b6a 0x28f40f282931426 0x139c5a342c182c6 0x2d1a187c2e701aa)) (q (w 0x121c2bb85070a26 0x6a405981e3061e 0x27340b1818b013e 0xc3c6da818e861f) (w 0x28f41f6890507d6 0xb040f282931426 0x386c1738639056e 0xd840b18399139a))) (q (q (w 0x58c24983991c36 0xb0457085008583 0xb060b18a3d0732 0x212c53c8d370609) (w 0x34642e1863b1476 0x22ec48285250232 0xb0410c826304b2 0x28f41498a130c22)) (q (w 0x19ba149c1e50926 0x28f42e185250c22 0x98c45d82190583 0x99c5098259120a) (w 0x1ec16088ba861f 0x6ec1108145031e 0x4600883990a96 0x32620a2c3991ba5)))) (q (q (q (w 0xb0617588bb18de 0x17041f6c21d1475 0x265c4258a790aa2 0x63c70d81010582) (w 0x18440a28055009e 0x44482839912ae 0xc3c10085851426 0x4651e81630526)) (q (w 0xbac1f580e503c5 0x36d40c780271c36 0x24005839903ca 0x39668c8a3c80ab) (w 0x241451e8d1907d9 0x30ec2c28a1300aa 0x440b1839912ae 0x151c2554011861e))) (q (q (w 0x2af40088a0480ab 0x30c475a86568023 0x336c6418f10828b 0x200440a884b084e) (w 0x5840c84293845a 0x32a2160c0830b12 0x40d7430f98e2 0x17ea1f6c7251402)) (q (w 0x139e50284ab8002 0x149422980e30339 0x6761f68a0881c7 0x17421edc25507b5) (w 0x27ca1f6c6130c2e 0xbf467944f38a4a 0x333a17ec3cb0852 0x4544e045078bde))))) (q (q (q (q (w 0x15361e586be8a23 0x1586057813903c5 0x15b603d8161031d 0x160c5fe8d790921) (w 0x16b63a78d468adf 0x15be00084cd0add 0x21da2e8c1690aed 0xf2c10245d5974e)) (q (w 0x46c140420589f2 0x129427b8d048bc3 0x17be39d855689ef 0x24e22f3c5e71585) (w 0xa3c1be45fb8c3a 0x1a0469743a38746 0x1c52305cd3708a6 0x238a30fc06d0eda))) (q (q (w 0x1c9446e46378e3e 0x18dc473466f8002 0x1a7c2a284588c6f 0x19d603a8de888b3) (w 0x2b4a216c6810859 0x157448343a7874e 0x11ac686455d8dfe 0x153443b446b801e)) (q (w 0x224468585528a9b 0xdd43f6877f159e 0x2cc2362c3cb022a 0xa9c30f46eb8b0a) (w 0xa9e40487af0fa2 0x17de26184cd0bed 0x12603480490941 0x65237cc60d0f31)))) (q (q (q (w 0xb64238474382c6 0x1d160df8a1285b3 0x284a3afca170e3e 0x161460c47679962) (w 0x674099875f04ce 0x16142ef8b8e8ed3 0x1e061d281bf04ce 0x1d143b4819d1962)) (q (w 0x1da60ce87690f02 0x8021b3c36708e1 0x1da43af82670b0a 0xf9c3774769833a) (w 0x1a4418043e7825e 0x19ec50e88388ddf 0x27ec51181231696 0x19ee377871f10a2))) (q (q (w 0x1e06091818b1b05 0x19ec2da86cb0ab9 0x27c13183010f02 0x14bc1f285970b1a) (w 0x58c2d18e490822 0x1ce423883a5185e 0x19ec0b083d48cf7 0x1044293467b874a)) (q (w 0x30bc0b183890b46 0x19ec04785890106 0x10463b4819d074a 0x2142293c4930601) (w 0x371233dc1230266 0x1b2e0ce83a5183a 0x19ee365871f0cf5 0x133a365c58d03d5)))))) (q (q (q (q (q (w 0x1d45a144cf849a 0x170445f89670a4a 0x14bc1318be30e3e 0x1b2c3778163031e) (w 0xe9420885270cf6 0x10462388769033a 0x1044293c5910e09 0x168e72485a28823)) (q (w 0x14bc1478ab5157d 0x2643598f37074e 0xe9424980650b12 0xe9c3508dc480cb) (w 0x27ec5a589e88cf7 0x1bfc38f8b771446 0xe9c1f383bd0d5a 0x1634099828f0746))) (q (q (w 0xe9e33d84108747 0xe9c13982890969 0x6742c680650746 0x9ce29387690822) (w 0x2046328e431b89 0x9ce2088273011a 0x16721d1c2831249 0x27942c689f70506)) (q (w 0x9cc0ce8065037e 0x1dcc54540658b1a 0x27321d3c52508a6 0x10462c48db90bbe) (w 0x22ea25ac2730a69 0x23c3a145278bda 0x58c30245ed8b12 0x1b2e4ab84e30cf7)))) (q (q (q (w 0x249414185ed13c9 0x16342cb89f7099e 0x9cc0ce83a50d96 0x2ad42b942838266) (w 0x1b2e4f28acd0bdb 0x1bbe4e6816112ae 0x1bfe22985251531 0x48c2e182370dde)) (q (w 0xf9c1be89050202 0x16344fb8769074a 0x1b2a1f3c273033a 0x170c11b81610dfe) (w 0x4bc0918905139a 0x27dc4ab87690202 0xa0c45d819d0b1a 0x2732365c4b504e6))) (q (q (w 0xe9a0abc15702c2 0x96456689050b86 0x1844115818f032a 0xe9436584cf124a) (w 0x55c2c689f70ed2 0x28f414188bb033a 0x117a115c4b504e6 0x38a1d3c5b50b86)) (q (w 0x37e42b840e38d1e 0x3ea22fc3a5091e 0x27342ec845f049a 0x2b34208808304b2) (w 0xbac11580e313ca 0x11c41d283e70536 0x16344fb83a702ae 0x12d432c819d0506))))) (q (q (q (q (w 0x9cc45d876900ca 0x1941f285a280cb 0x674141815712ae 0x7942ce406584e6) (w 0x27941d18273033a 0x27dc03282630822 0x6741d282830b1a 0x11c2032c1bf04e6)) (q (w 0x2af403240818102 0x1ac42384065837e 0x8ae586806481f7 0x307a139ce7708e1) (w 0x5d446389bd0002 0xa6e0008e688507 0x305a115c22b0505 0x17a40d842839a22))) (q (q (w 0x41d582828363 0x8ae115819d0b16 0x9ac0ce858b0505 0x6141d580010456) (w 0x2c5460d422b8e1a 0x30bc6c1426b84fa 0x58474685728507 0xa0e68182830026)) (q (w 0x376216ac2d508e1 0x15b44e643a38732 0x574698812f0b42 0xffc1a187dc874b) (w 0x3d2462c84250852 0x84c0648e2a874f 0xd8418a43ab842e 0x5bc39488d687cf)))) (q (q (q (w 0x117e0df88e28823 0x12d648d87231249 0x2362267c5271399 0x149e44a891d044a) (w 0x168e43a82390035 0x1ac611c822d11d1 0x1614181821f0969 0x6c10f890a896b)) (q (w 0x12d2365c1330246 0x21c45044b58b36 0x1bbe474890b046a 0x8a400d8087113d) (w 0x6640aa86ef043e 0x6e10c81931a52 0x1b2c07c80590711 0x86425a801b026e))) (q (q (w 0x1c8c45d401b8726 0x56c1ea40f99166 0x28ea25ac3930036 0x7dc30480c11cce) (w 0x93c08081370606 0x1edc68484b5031e 0x6c0ad83930432 0x2734391870e826f)) (q (w 0x93c09981230b0a 0x56c1c9818f032e 0x1c3c3918938849f 0x132c07484d1037e) (w 0x4cc091818b098a 0x50a25ac175118e 0x33f429a46098b0a 0x299c51d83cf0b9a)))))))) (q (q (q (q (q (q (q (w 0xc0c31786090182 0x16140fb859b0b0a 0x12d472a858f0b36 0x86400d8137049e) (w 0x182472a401b8726 0x30600d812f0726 0xf544e6850d1dc9 0x39942238bed0182)) (q (w 0x5d4463839302b6 0x23d2060c01b025e 0x14bc36c8be50592 0xe4c30283870712) (w 0x107409bc175118e 0x133a0fbc0c10036 0x93e10c89250452 0x32aa164c7231a85))) (q (q (w 0xb2404380f90452 0x5540c381bf049e 0xe4c0fb816302be 0xe3c0c740c18182) (w 0x6c09782190182 0x1bac51e415f8726 0x3040cc859b02be 0xe4c10c801b025e)) (q (w 0x6c1168e8a8037 0x24940008ea68183 0x58c0ce815b0182 0x57e3dd8c5a8183) (w 0x6c060822d1961 0x58c0ad80c11956 0x22d411a88fc8183 0xac30286d90f26)))) (q (q (q (w 0x864099818f010e 0x6c0ba88c70726 0x6c3af415b8182 0x6663928a0c830f) (w 0x4bc1c987b70bf9 0x24142c58bd283ef 0x24242d18d2703ee 0x4bc09186b10f26)) (q (w 0x56c060801b0726 0x1c7c48441f78472 0x8e40df8905046b 0xe942cf424f830e) (w 0x3192164c9251176 0x1ec3028387151a 0x2212181c393031e 0xc0c0af83d517da))) (q (q (w 0x6fc127858d0592 0x61c12081f7031e 0x6c20e83930432 0x63a0adc15b0182) (w 0x8b447e812f026e 0x3040ad81e5043e 0x86420e83930036 0x323c11286610037)) (q (w 0x165c10181d88183 0x334c2b54137815e 0x2bc7238387026e 0x56e4a381390a1a) (w 0x217c027c04f1e61 0xe2472380b30d3a 0x251c0ad871b070e 0x86407c85470e46))))) (q (q (q (q (w 0x198411d80c10e56 0x3a3465c40f98036 0x24541c38e470a1a 0x3e40b786230b42) (w 0x8fc45a40f98182 0x90446c415b913a 0xd8c4e2415f8476 0x21d20fbc873030f)) (q (w 0x2cc0fb823f030e 0x24541c38e470a1a 0x149c10c816f0b42 0x6c07c815f02b6) (w 0x198411f8cca82b7 0x3e600d80f902b6 0x3e43a2823f08bd 0x2bc656415b8036))) (q (q (w 0x304c02a415f8196 0xaac194815f1cb2 0x10641c280cb02d6 0x4de09c813680ab) (w 0x15ac09b81bf1cb1 0x238a02ac0551cae 0x6fc09bc925044a 0x3e410c815b00aa)) (q (w 0x104446140558036 0x2274000822911ba 0x15407c801b11c6 0x22cc39488b882bf) (w 0xcc445d816f0002 0x3e402a815f0476 0x8ec0df88ba80ab 0x3e400d845f01f2)))) (q (q (q (w 0x3e400d845e82bf 0x39cc05a8f3082d7 0x2547238baf0d6a 0x61e2a389570192) (w 0x391c286869d1399 0x24944ab8187070e 0x57c0b58225037e 0x86407c815b00aa)) (q (w 0x241411888e280ab 0x8d20adc1bf01f3 0x198402a815f8462 0x6c02a815b0036) (w 0xe540af80f880ab 0x3e20adc01b00aa 0x6c02a83950cc2 0xe5431b415b82b6))) (q (q (w 0x15c20afc01b00aa 0x15820b5c6230b02 0xc06480a10416 0xd8c1f8809501de) (w 0x188c28280b30a8e 0x22fa0b5c16f02d6 0x864052816b1886 0x1541c883950036)) (q (w 0x5ae0af823b02b6 0xeac5d783f10ac1 0x158402789cc83ef 0x39cc05a8cd30ad6) (w 0xe346ac813f03ee 0x4fc0ef404f8a8e 0xd8c04a8003040e 0x1064723856b0166)))))) (q (q (q (q (q (w 0x396402740038a8e 0x39ca027c0030ac2 0x8540658cad016a 0x11ca0fbc5470ad6) (w 0x35640668e591a42 0x151c2f4813f1ce6 0x68409381dc8407 0xc0fb8203009e)) (q (w 0xe5410c81431176 0x57c11d815b00aa 0x1541ca80a502d6 0x8fc02a83950ece) (w 0x30409b400382be 0x6c02a83950006 0x6e0f489ae8007 0x5ca027c74f0bcd))) (q (q (w 0x1c2c69e40558be2 0x3063858b8e814b 0x217a0adc0011cbd 0x56c42f415f8e52) (w 0x211c63282e882d7 0x7a67858eca82e7 0x1cb20fbc4950c81 0x1acc23842038baa)) (q (w 0x8562298ad0840f 0x134463287091271 0x5cc26584c5108e 0x6ae17981aa82e7) (w 0x34c2118c25705e1 0x944215423584ae 0x1fe122807e8477 0x16a0b2c16517d9)))) (q (q (q (w 0x14fc24f405b8276 0xb260438718849f 0x1dc2174c68f0631 0x1d5c6d142f184ba) (w 0x93612684ae85e7 0x3842172c6b905c9 0x1a2c27b43038b82 0xca611f87588633)) (q (w 0x11c200fc113003d 0xd642384331875a 0xd6e1ad847086b3 0x11c21aec35d08e1) (w 0xa24238428b8516 0xd3e1a784708513 0x11c21b2c36508e1 0x1a84238438f8d5a))) (q (q (w 0xe963538470872b 0x11c21cfc39f08e1 0xe5c23843a98752 0xda61b48470872f) (w 0x11c21a8c35108e1 0x25c23840938126 0x26604c8470812f 0x11c2046c08d08e1)) (q (w 0x1f423840898112 0xa3e147847080fb 0x11c21cec39d08e1 0xaac23843918722) (w 0xac615884708557 0x11c2157c2af08e1 0x244238428d851a 0xb2e16584708123))))) (q (q (q (q (w 0x11c2166c2cd08e1 0xb4423842ad855a 0xb3e167847085a3 0x11c216bc2d708e1) (w 0xae415b42d385a6 0xa5e15c8296856f 0x28a14cc2b90531 0xae404f40a38572)) (q (w 0x28615c80a0813f 0x319a15cc2b9075d 0xd9c16b43ab8b72 0xebe1578678875b) (w 0x2dea1eacd8310bd 0x30441343f180d2 0x21b42c5815e8823 0x57e63289cd0002))) (q (q (w 0xf54632815b1399 0x56e0ba88c702be 0x210c5c1843f10e9 0x5cc05486af0b0e) (w 0x34f4417815b10e6 0x21cc08a85d71146 0x294413415f82b6 0x185439640a582be)) (q (w 0x27340afc27d0d1a 0x21cc052886d0002 0x1afa052c41102b6 0x454229842d0bde) (w 0x12921eac85514f2 0x30e4030842d1156 0x9dc41c841185b2 0xf543058d37102a)))) (q (q (q (w 0xea43ab868108a6 0x170442183670152 0x21cc08a81731706 0x443680fb02b6) (w 0xf561cf873682e7 0x21d4215c7550b06 0x3ec060882702e6 0x29663289cd014a)) (q (w 0x296052870d1061 0x306c1a280450cc9 0x1dc13e8beb05d2 0xb0c17d8f3a8183) (w 0xaac6034173858e 0x104c48a838b086e 0xdac161c39702de 0x2960528b8e85f7))) (q (q (w 0x29442f8bcb02d6 0x5ae4e681bf014b 0x97c627443f98ca 0x117e0578369088f) (w 0xb4e157839505a5 0xb34238c639087d 0x23423842cd8056 0xe5c1d64471873a)) (q (w 0xe141458e48875b 0x374a239c39705aa 0x2240774495873a 0x12f2058c0b106b6) (w 0x2d24526449f86d2 0x12be38489aa894b 0x18344fa44b58152 0x269225ec6430c82))))))) (q (q (q (q (q (q (w 0x131600088dd0456 0xd461ae835105e9 0x114c1498a311c89 0x2494116884b0d1e) (w 0xa4e51789570672 0x1a3c5f383f11689 0x16d42db82928673 0x22ec08c89050202)) (q (w 0x28ec347827d1e56 0xce41528a290796 0x42c1df83c70f92 0xa4e763811b145e) (w 0x20e461c86c91159 0x1a3c22982930a9e 0x33bc43283c70796 0x148402042939d8e))) (q (q (w 0x9bc40982930976 0xa9440a868f08a6 0xefc1e387c90672 0x3b1c08d8a2f0216) (w 0x28bc1df83390092 0x46c085868f08a6 0x10640a87c91d8e 0xdcc3f58c391bf5)) (q (w 0x5d4002804104fa 0x3acc55440419bfa 0x36d42418d228093 0x2642c48163032a) (w 0xf2c148411b873a 0x18842fd426f9476 0x5340a583b28527 0x27dc2f08c7f134e)))) (q (q (q (w 0x1dfc4278b230e26 0x226440487af0f82 0x10144e58a2f1136 0xf1c1df88e11476) (w 0xbb2152c83b03e2 0x32415b42ed8b06 0xd4e1a98a108673 0x12e077804b01d5)) (q (w 0x1f1a1b9c0290141 0x10fa1d9c155024a 0xacc15a82f5034e 0xfc6090843e856b) (w 0x96460c8c3b0402 0xfc2241c1630732 0x58c0cb819310b6 0xdda265cc3b07e3))) (q (q (w 0x3c546a44377820a 0x13461cc8b58899f 0x125207fc1a701fd 0xd4438041a7855e) (w 0x15cc606849089ef 0x359c00081630742 0x65462e8e408a4f 0x158666682b68a6b)) (q (w 0xa0a2c7c70b1415 0xa0e1cc800910b6 0xa7a2cdc8df052d 0xb5c16a835908e6) (w 0x2c6a14fc3a5055e 0x172230c4610d56 0x345424a8d630a16 0xa3c1be405d8002))))) (q (q (q (q (w 0x13437b44738266 0xcbe19782b6809b 0x142e0b48639070e 0x836723820d0129) (w 0x6840d180cf02d5 0x285a067c213042e 0x27c0ca459f8e4a 0x10fc1d9815504c6)) (q (w 0xe5416b41558732 0xf0c1ba4263855e 0xece157838886eb 0xb422d1c2ad0711) (w 0x1bc2195c3850656 0xe161f284e30556 0xf9608c85c3170d 0xf94271c7111445))) (q (q (w 0x17561038ea287cb 0x23922f0c6971285 0x2922f3c9f916ae 0x17be0078019002a) (w 0x10f22f8c26119bd 0x3c21f443d84c2 0x4ac007c019002a 0x3634618800e8033)) (q (w 0x4ae2bc8255185a 0x6212ac0cb0671 0x662bc8c310ab2 0x30c461a81b1001d) (w 0x23405241b184ce 0x5c41c4408d8102 0x23ca052c391055a 0xe746ef4171889a)))) (q (q (q (w 0x17ee066800e8673 0x213c44087af0421 0x25043eb45fd90fe 0x32140a68af700f2) (w 0xbe42d58933003e 0x15042544079822a 0x34009843e8953 0x89c472400d802e)) (q (w 0xd9473a4013924e 0x268c70189aa802f 0x14ec00746059336 0x2cc1ad80ee8c13) (w 0x5b402f435b848a 0x17e24682b100fa 0x5b61b68f1912a5 0x1f62158c257199d))) (q (q (w 0x18566418d891462 0xec61e585c10761 0x1cd2268c25909a1 0x4040dc463782c6) (w 0x1a603484448ccb 0xf5e1e583d70845 0x108e26e83cb1dd1 0x213c116861502d9)) (q (w 0x21dc53c893310fe 0xef45d8416d8e5a 0x19e60398de2888b 0x30224fc0b5093d) (w 0x1b41a3468b86ee 0x109c20083cc868f 0x13043ec878907d2 0x1a441d5845d1462)))))) (q (q (q (q (q (w 0x213c70488811012 0x56a1e6c53910fe 0x95c6d04135826a 0x5440888af682b7) (w 0x2cb43ef834b1382 0x293c21482fd1c42 0x21dc20088090f5e 0xf2c39689531102)) (q (w 0x12047094151844a 0x1a761c78d0e85fb 0x7d40f980f7033d 0x7d672589fa833f) (w 0x1a86090812d10a1 0x1f14033828506ed 0x7e00f8c73169e 0x19e47381a71b89))) (q (q (w 0xa161ce8163031d 0x19a2fdc5fb01d9 0x2cf451f40678e3e 0x13d428d800f194a) (w 0x154c41a81f68d4f 0x368435385510b6e 0x17f41b48929048a 0x24cc2b18a37117e)) (q (w 0x362408a887714f2 0x1cc030887f109e 0x1cb408a845b0e3e 0x9146d085fa83ef) (w 0x1d441f7846288b7 0x19c0fb81ea88c7 0x17ee1b4845a83ef 0x15420fbc1f717c5)))) (q (q (q (w 0x21dc53c871f03ea 0x7dc0338dc90e5a 0x14cc00741f783d6 0x15461b48da108b6) (w 0xe741c346a7967a 0x7740d0808c8d5b 0x77604986a6811b 0x24a44d682fb117d)) (q (w 0x89c11f823d0e3e 0x19e0fb821900ce 0x10dc17dc2ab18a9 0x22fc64083650746) (w 0x28fc4738a7d135a 0x8cc1108239046e 0x3410c8909161a 0x7ac0fb80670e3e))) (q (q (w 0x1a140d388e680cf 0x88616682d083ef 0x7de033871f03ed 0x8de4c08711147d) (w 0x7dc0338b830e3e 0xeb460a822083ef 0xabc110c39706ce 0x1c7c33e8685135a)) (q (w 0x19e0f5806703ee 0x7ae44e85d7116d 0x34e427f83251559 0xdc41df83c70946) (w 0x14942798d8901be 0x21147028f2b00ea 0x10a203ac2410692 0x10041fe87891c72))))) (q (q (q (q (w 0x20240b6822d0c2a 0x1cb443f884f1102 0x7443c1800e82db 0x32c282820f0c52) (w 0x5bc59f83f30832 0x7460068b3d048a 0x33404a86291dc5 0x34122816f0a66)) (q (w 0xc9608a8f6483ef 0x14fc158810f0d41 0x74400785f3016a 0x28fa087c1f7167a) (w 0xc94473810f0762 0x1d445f816d1252 0x22043c887d11012 0x213c5b4887714f2))) (q (q (w 0x158c35d872d10fe 0x18e403087f080eb 0x9dc3508851031e 0x1b3c14a866b182a) (w 0x288c6e28f330d2e 0x24ac3cd8e0302e2 0x5d40b182590732 0x1cb443b88810fa2)) (q (w 0x6c03a89ad0376 0x28fa087c00d00ce 0x320445f84631aba 0x239c08a85fd1d96) (w 0x6c03a89ad021e 0x21dc53c88810f5e 0x158c35d80670e5a 0x18cc1d389f480eb)))) (q (q (q (w 0xe9c260410f8c1a 0x5b630185210c6a 0x1a624d80690945 0x5c660784071559) (w 0x1d65f1871f00e9 0x242458683e5147d 0x1d603380750e3e 0xbfc00781a30875)) (q (w 0x91c1f78b3d118a 0xe744714259801a 0x213c10842ff873e 0x200c40387a90423) (w 0x29e403c89a6864b 0x212c40487af0efe 0x4543208a4110a6 0x46c4714079847e))) (q (q (w 0x1dfc17c411b8e12 0x9142a843659012 0x183416e437180c2 0x22ec0ee892485bb) (w 0x77610c8241045a 0x27040c183711175 0x1f7428d84bc8483 0x201c42982f9155a)) (q (w 0x1e9c3d687af1582 0x10144928b3d0482 0x4544e58a2f07fe 0xe7635f880086e3) (w 0x1cc429834b04e9 0x146c3f08a410c82 0x38e4556877918e2 0xdc4217865f078e))))))))) (q (q (q (q (q (q (q (q (w 0x9d608a89cb145e 0x29e440c801f0945 0x1e9c3d584751582 0x24940b782410aea) (w 0x16fc2ff86110c62 0x7e08a89cb145e 0x2f45608e930629 0x90475b87a706ba)) (q (w 0xc4c49c811502de 0xdc60068395055e 0x226c44c87af0421 0x84621386070e96) (w 0x1b441b88925064a 0xe5415783131272 0x2cfc00f87251452 0x9d4201865f062e))) (q (q (w 0x272c3ec886f147a 0x16dc2df8709145e 0x1c94108401f801a 0x2cf44928611064a) (w 0x28bc3ec886f003e 0x28f413a84031396 0xb742db85bf0e12 0x5d42d282750806)) (q (w 0x279451e854b0c5e 0x7e2db85bf0e12 0x8460b183fb0d59 0x226c18e87c1033d) (w 0xb6c36f817110d6 0x146c36e8a7282e3 0x69c280419f8c1a 0xa1216dc709147a)))) (q (q (q (w 0x12541568db5011a 0x90c3568419167e 0x238a046c00d02c6 0x7e384801f05b6) (w 0x77611f81dd11c5 0xa160a3845b1175 0x20042148ceb0676 0x27d45568c590eea)) (q (w 0x272c51785bf0b6e 0x3ada16dc80d022a 0xabc0a388bb06b6 0x1c943208a290a3e) (w 0xb76006860d10a6 0xc7615680f1087d 0xfc143876f02a6 0xd940c189a71bea))) (q (q (w 0x1b4419982dd0f5e 0x203416d84f51272 0x100c492816f167a 0x158c1fd83ff080a) (w 0x46c08a8a3d145e 0x16d438481dd003e 0x27d462c8b5c86e3 0x147c36d8a728747)) (q (w 0x109c19d834b0e02 0x24e416e86d11012 0x7740b78b3d101a 0x28f430684f5040e) (w 0x147c1a5894c85bb 0xb74492807909f6 0x2d741e387790fc2 0x272c51783a30c1a))))) (q (q (q (q (w 0xdc42178493147a 0x77400f811b022a 0xd0414242dd8e12 0xcca142c80d0676) (w 0x12cc0f78ab50da2 0x54c0788553089a 0x1ea40c18061007e 0xca4400880314f2)) (q (w 0x2cf440682851bca 0x81c0ee856303ca 0x1212078c00d022a 0x28a44a682af0db6) (w 0x184403c817105c6 0x1ed43d180f1124a 0x16dc0dd85b513ea 0x28f44e58a2f0b7e))) (q (q (w 0x4540ee842f0926 0x2cf414240798236 0x21ac18282a5124a 0x1e430686e10e96) (w 0x46c1b882dd00f3 0x1c2451e81dd003e 0x67c6eb81f0803f 0x2341088a29124a)) (q (w 0x16dc13a88e3034e 0x7744e58a2f0b7e 0x27d2078ca3d0b6a 0x67c30881710f6a) (w 0x69c0468a29124a 0x16fc2db81bb11c6 0x16d40ee89cb145e 0x28f4078840305c2)))) (q (q (q (w 0x2f42fa8a8e811b 0x24e41ae86d30f4e 0x5bc59e8eb70482 0x3408a82af0626) (w 0x226c24c8b6c817b 0x222c18f80f314e6 0x2f44928611064a 0x272c517808d022a)) (q (w 0x2cfc51e840303ba 0xc5c18286811452 0x3400f867d01e2 0x147c1e38f56811b) (w 0x1b745398b5d10d6 0x2f621783a30c1a 0x20340a385fb1175 0x1e7c18e828681e3))) (q (q (w 0x18c03587af134e 0x147c3208a4110a6 0x24e4368833301e2 0x203416d84f50c1a) (w 0xffc2028925167a 0x7744e5856307f6 0x46c08a8a3d0b6a 0x2182079c08d13ca)) (q (w 0x2f434a8b5d18b2 0x7744e58a2f01e6 0x46c08a8a3d003e 0x1e200fc08d13ca) (w 0x46c51e801f0806 0x1c240ee808d13ca 0x1e63928a3c803f 0x7e384801f0f71)))))) (q (q (q (q (q (w 0x7c48285c31555 0x90c379401f8e12 0x238c2ca813102ba 0x31ac21f408d8ac6) (w 0x2b46b38ead00b6 0x238c2ca813102ba 0x36b453940ad8ac6 0x13a438386db0a32)) (q (w 0x5bc2ff81c10daa 0x127432d84a2817b 0x11945b18803164a 0x22ec292828707f6) (w 0xa2c16980610112 0x15dc6bd847502d6 0x1c5c1ae8a1f017a 0xabc5f7816f1d6e))) (q (q (w 0x14041ca80ad047e 0x238449283cb13ca 0x2fbc0b540bd801a 0x2f42bd8d49083e) (w 0x28f4470875d124a 0x2414317841d0b6a 0x28ec2e089f70b92 0x7c451e40f3803e)) (q (w 0x170404580f28237 0x54e3928334828f 0x3cc0a381718e1a 0x170404541478b82) (w 0x28fc0008ae28117 0x1b5456e84f6833f 0x106420b8e470a6e 0x359c7568387001e)))) (q (q (q (w 0x41cf816f0ae6 0x776006858701f6 0x7c0798147033d 0x3bf45f58b60803f) (w 0x2f740c181050f3e 0x158c59987a900da 0xc3a079c0771396 0x10a438a8f490686)) (q (w 0x3cc401884d0ef6 0xf2c11f8a3d11c2 0x51e4f289cb145e 0x58c4818ee10321) (w 0xf2c116842507f6 0x2494056808c833f 0x211445d8257033e 0x287c49688010f92))) (q (q (w 0x238c2ca81310e2e 0xf2c2b189e5028e 0x32bc5f785ec811b 0x15ec6a4811b124a) (w 0xf2c4fb8905011a 0x35946b9408d801a 0x1c94045411b84fa 0x1714046870d066a)) (q (w 0x16d400f85c10b92 0x23639289fa8117 0x2d820a3c70d066a 0x1c4c51d42118d1e) (w 0x187a13ac08b0483 0x1d82142c8090f5e 0x8fc13e8acb1aa6 0x6840b542a5822a))))) (q (q (q (q (w 0x2d403f833303be 0x2cf412289390da2 0x151415242db8a8a 0xc1413e834d1176) (w 0x191c34f8481022a 0x1514152830485bb 0x45420289591176 0xa9651e869f0902)) (q (w 0xf1c52084031bfd 0x206c03889590fde 0x9f408a823f0692 0x914277800e85c3) (w 0x2cf440680f505b6 0x207c411430f801a 0xb8452086930a3e 0x249418788bb00e2))) (q (q (w 0x8fc4e58a2f054a 0x191c51e8493022a 0x22ea152ca2905ba 0x24943d4830f1aa2) (w 0xa9408786111006 0x16dc4e58a2f147a 0x170c48281150b7e 0x9d44fb8a290c8e)) (q (w 0x16d400f808b1476 0x2aac51d410f80f2 0x158c02042758116 0x28ec18289e50083) (w 0x238c045801f07b2 0x43e5148275021e 0x10fa13ac2570fa5 0x574160855f02ca)))) (q (q (q (w 0x1e408741658486 0x162c1d084ca821f 0xb063848a2a854b 0xb7608780010116) (w 0x43a152c1630549 0x37ca170c08b1b86 0x1843b043058e12 0x151414e844d0972)) (q (w 0x279c11788bd0d5e 0x23942f3823f069a 0x9f4341870906de 0x8be2a583050cb2) (w 0x7c44a687ef1d21 0x90c45e89270692 0x5d400282a504ae 0x1c243858a21147e))) (q (q (w 0x8be2df85b7045e 0x152c11787090ab9 0x22c08782dd05c2 0x26c46d401f803e) (w 0x1b5c2b7408b889e 0x2014445410f8eaa 0x1c416389fb0f9a 0x7fc48c88b10692)) (q (w 0x43c007853b10f2 0x1d544f7827d0d06 0x2354385858305da 0x8be386833513da) (w 0x1d54775810f0c11 0x1c344f6829d85da 0xb763aa83d4854b 0x1c34170c42b13d9))))))) (q (q (q (q (q (q (w 0x8be152822f01f6 0x22a152c3cb0ed5 0x16d4117408b8796 0x175c505422f803e) (w 0xc3e5e28912860b 0x83414343138a22 0x334c15b843f0f62 0x3c05a8cb500fe)) (q (w 0x342a281f7048a 0x8361878d5080ff 0x40b78ead00fd 0x40cc407f8d5e) (w 0x14d20ccc01f142e 0xcc42c5805d0132 0x38fc045405d82c6 0x230c40d88a08117))) (q (q (w 0xc3c2028b0a861f 0x22e1e5808b04fa 0x1a0c13e81150699 0x28b451188bf11ce) (w 0x21e432b82190116 0x3c29d81ff0c9a 0x1c2c1768755021e 0x160c00085b50ac6)) (q (w 0x14c429e800e8117 0xc5e08a809a861f 0x7c384808b0ea5 0x16d414e8199045e) (w 0x3ec16e408b8332 0x22e0cc808b0b06 0x37720ccc7090ea5 0x1f6c47f86af0392)))) (q (q (q (w 0xf2c2c1870b0eaa 0x43928900845f 0x51c0cc85cd1212 0x1ee4045c08b003e) (w 0x20044968b60828f 0x238c49789251b1e 0x22c00f8a1313ee 0x22c0a38a3b0796)) (q (w 0x1d2a0ccc08b147a 0x296433b86db07da 0x28946c784e10ffe 0x24bc1578925080a) (w 0xf2c47189cb145e 0x7c0458a1313ee 0x6ec3928a29072a 0x22c0a38a3b0332))) (q (q (w 0x10820a3c08b147a 0xef445d8349073a 0x24e42028ac503fe 0x7344d88925026e) (w 0x192c3a788e30efa 0x854225419991c6 0x1a742ea8a1f13ca 0x7fc1f188bb06a2)) (q (w 0x24e456286d10a76 0x343a781cd1362 0x368409b8ba285bb 0x97c1b486230526) (w 0x45428888bb1ac2 0x114c6d7825f91c6 0x16044f28711143e 0x666471819905ba))))) (q (q (q (q (w 0x51c00f8a130b6a 0x124465c42dd8116 0x5bc2a1818703ee 0x2820c3c2490c46) (w 0x324223869703da 0xd8c05981870d9e 0x22ec2a38505012a 0x27942eb8313143e)) (q (w 0x16d431182490952 0x51c471801f1426 0xae416e8a3b0796 0xa44006808b083a) (w 0x51c1e588e3022a 0x25604582dd1476 0x1442064c07d087d 0x27941e588bb1d3a))) (q (q (w 0x7b60458500830f 0x12743a584f90605 0xf2c35f8815112e 0x11342298ed28573) (w 0xc4438086db0572 0x68414381df07f6 0xb34030843f08ea 0xd6c05880b30aee)) (q (w 0x28bc0b78505055e 0x35c4f286231396 0x17c1ca83690a8e 0x924254818703da) (w 0x28ec2da801f1426 0x22c471814705ba 0x454148800d012a 0x28ec0a383cb11c6)))) (q (q (q (w 0x22c51e808b05ba 0x19cc029860880bf 0x188c56c815d0c9e 0xa4a04ac25b0b0a) (w 0x1d3c0a286510a76 0x35417381b88163 0x368402580eb0312 0x19941524145816a)) (q (w 0x51e20e833b06c6 0x51c02581451df1 0x28ec492841d016a 0x1a5c624809e828b) (w 0x23445148a1f0d36 0x1c9436d8ac10322 0x2d7443588010202 0x22ec114830d0692))) (q (q (w 0x14ec2028157028a 0x18841498a3d0ab6 0xf2c04a89250bfe 0x161412d80b11476) (w 0x24c24f41459066 0x2041658470828f 0x2d7408081910326 0x55c0a388bb0452)) (q (w 0xa4c51e855b080a 0xf2c492825b0b0a 0x2c451d81451066 0x17c04a825b0b0a) (w 0x22c2da801f1426 0x5d417f83f080bf 0x5d417f81631876 0x28f404d89248103)))))) (q (q (q (q (q (w 0x238c08683c90c46 0x24bc4fb4095920a 0x241400f8a130b9a 0x3a04dc08b00be) (w 0x1d3c26981cd1362 0x28ec04d826e828f 0x2414471810d028e 0x7c509805f012a)) (q (w 0xc5a04dc5b50116 0x38b44928a3d0792 0x1afc3d385111176 0x27dc4f285cd1476) (w 0xf2404d85790b02 0x17c04a890511c6 0x16d4045801f1426 0x2a7413e8eb88137))) (q (q (w 0x13c20abc8bb0692 0x1ba438181878676 0xe540c387068327 0x55a0c3c6d10326) (w 0xfd455581870232 0x1924492804f080a 0x188c149821904ca 0x51c058874f0c42)) (q (w 0x161448283c9083a 0x26c02f85b5009f 0x2c600f808b1426 0x10c3a585030239) (w 0x1ffc3de8a5903e6 0x33c40848117037a 0x249410f840516ba 0x7c50985ff0c46)))) (q (q (q (w 0x26c0ba83c9145e 0x24140588a3b0b9e 0x26c778808b00be 0x2c451d85cd13ee) (w 0x28f4045805f120a 0x17044d5401f8116 0xea439b40439342 0x236202fc75701f6)) (q (w 0x22e2f385c1060a 0x10c38580a900be 0x7c38481710a96 0x10e021899c8137) (w 0x1f443bf8a4f0181 0x214c4258111020a 0x149467d8a410862 0x3062be81528163))) (q (q (w 0x3042e0870b0bcd 0x163a060c0a90afa 0x30446c89ed0bae 0x15f438480430152) (w 0x782060c01f0136 0xa4013800b1dda 0x142415682d9013a 0x386c1c482eb07d6)) (q (w 0x15741aa802785e2 0x3ec1b380010b6a 0xa600683a90eae 0xd540068367004d) (w 0x27b43a985cd11fa 0x30407d83a90052 0x15a438480430eae 0x16d404d857d0b0e))))) (q (q (q (q (w 0x9e0068001003e 0x2a40a9870b0115 0x383c00340298086 0x308c34082f1117a) (w 0xdbc4728a2b1442 0x2a4000855d0b82 0x5ea045c00d0eae 0x35bc3d388150816)) (q (w 0xbc410c88b500e6 0x2834340875716b2 0x1c2c50584530002 0x23f400680a90752) (w 0x23643a9862d0b9a 0xea438581530116 0x161c38480430052 0x7c013870d0136))) (q (q (w 0xe7c6508f1c804f 0xf4413c40299222 0x26e6f689fa8117 0x285c01387090e1a) (w 0xe5c3cb4027804e 0x704067409d869e 0x212060c0b3081e 0xabc14f86390122)) (q (w 0xe5c75d4085801a 0x3420483ef06ce 0x4260f488ba819f 0x287c0678e4908c6) (w 0x16d475984090092 0x24141f788e3022a 0x284c38989f70b86 0x3400f80271352)))) (q (q (q (w 0x222420a82128093 0x3412381670342 0x45e12382c2819f 0x35240678ab50ae9) (w 0x29ba08ec00d0af6 0x51e4f288bb1e72 0x344c0a3825d1469 0x26004847508f2)) (q (w 0xabc131802b05a1 0xd9c3928a29072a 0x168c21f4153872e 0xe5c0a981579806) (w 0x18e4157850082a7 0x26a40a9c39702a6 0x743454171803e 0x20740b587d10efe))) (q (q (w 0x85c3fd8ac700ae 0x104c0b7888d08ea 0x1dc34780f31972 0x9f449289cb145e) (w 0x3524657811c803b 0x287c00e89e50af6 0x249412380cf0e2e 0x17fc31886330c22)) (q (w 0x27dc00f89a90b6a 0x762e489050b82 0xd4a067cf451971 0x34123853f016a) (w 0x78c74d8c06823b 0x11e428789390176 0x32e428a8217034a 0x91c249841302de)))))))) (q (q (q (q (q (q (w 0x35220c3c00d0276 0x61c0c9c9e50af6 0x10fc6bd8500830f 0x27dc2e48905030e) (w 0x16d400f89a90b82 0xec3c180a2830f 0x15ec60383eb0532 0x2ec234805b03fa)) (q (w 0x189c31482470276 0x8f4058403b801a 0x15ec55b40a380e2 0x47445d80a313ca) (w 0x61c0e0803b087e 0x1c5c50f89cb145e 0x17244828171003a 0x12451d85c113ee))) (q (q (w 0x284c00f89a911c6 0x24145f780270b6a 0x28ec2e089f70b92 0xee0138a130092) (w 0x2ca412e836b1a55 0x1445148689028e 0x279403b8057091a 0x10cc381405188ea)) (q (w 0x2ca43738f330a32 0x124c2bb84750012 0x2600683eb180e 0x1f3402bc34502e5) (w 0x1e9c3d58ac1149e 0xdc004814917ba 0x3c7c0578a55098e 0x28c45d825d06d6)))) (q (q (q (w 0x26a42da80770d1e 0x89c4e58a2f003e 0x2c50f827d124a 0x24142e089f70276) (w 0x16d40c98a3b0b92 0x172448285c113ee 0x3a5c07640099476 0x146409481a9049e)) (q (w 0x5ac050825d06d6 0x1dc34781471652 0x15dc4f2847500a2 0x287c0048c031992) (w 0x241400f89a90e2e 0x742e089f70b92 0xec492822702e2 0x12451d8a1311c6))) (q (q (w 0x3bb40ed4009804e 0x97478f80af07ba 0x64a005c13b0016 0x28bc00588bb0146) (w 0x213c518400b9396 0x3d3415484c10f9e 0x1c943b08111020a 0x89c4e58a2f007a)) (q (w 0xde347807704fa 0x6a431585131e41 0xdc0b580a10252 0x28c45d825d06d6) (w 0x300c4e58a2f0926 0xde50988e3124a 0x2ad4028c1a903dd 0x15ec2b9841f0e66))))) (q (q (q (q (w 0x2c601803713ca 0x241908717143e 0x7c4d485b50076 0x172448285b90b8a) (w 0x5c400e85c113ee 0x284c47180491476 0x9c51e800d004e 0x10341cb84388013)) (q (w 0x16cc07e81b31816 0x26c429d8939188a 0x15e409580190c9a 0x16d448285cd13ee) (w 0x243ad80311476 0x2e00f89a906ce 0x7600683971c9d 0x7c4d480090016))) (q (q (w 0x9e03c8a288017 0x341cb82af1dad 0x9c1ca87070daa 0x7c4d483670eb6) (w 0x2400582930a76 0x195c2e687308017 0xbc2c0854113ee 0x1d6c0188a3b0b6a)) (q (w 0x9f422086fc806f 0x1c5c3248a1f0d6e 0x28ec4718a291b52 0x26c400c89050062) (w 0x9201dc75b0af2 0x53415480a708ae 0x1f243f581790296 0x9f449680390f4e)))) (q (q (q (w 0x19b438b8211143e 0x249410c88bb0076 0x15e409580191b82 0x173408683d313ee) (w 0x28ec4e585b5120a 0x2c03b875b0062 0x7c4d4803713ca 0x1452012c8e30012)) (q (w 0x113414a403b834a 0x11d4572849d087e 0x10f4367837f0aee 0x6ac40c8c9d05ea) (w 0x393c60a878b0f56 0xec49282230cd2 0x322449c85191176 0x45403b85f11aea))) (q (q (w 0x175c50f846f0d2e 0x1d6c130801913ee 0x12600689e511c6 0x9dc1dd846b0569) (w 0x19a43d587cd057e 0x392445d82a10446 0xd8464e836b018a 0x1c1c2b38c070676)) (q (w 0x178436686570dce 0x188c14989250a76 0x11bc34b80490c3a 0x4542eb8a1f004e) (w 0x94130801913ee 0xdc4f2800b00ee 0x16d44d488e30eb6 0x2e0068009003e)))))) (q (q (q (q (w 0x3cf2012ceab11a9 0x23e44f783d304fa 0x124c55282190e16 0x37246e0805f0152) (w 0x1c3401885bd004a 0x3c29d865704c2 0x1d542c182ed021e 0xde2da800b0012)) (q (w 0x9401b85cd0fb5 0x124c38680310b7a 0x1c2c02f80a904c2 0x43c007853b0cae) (w 0x1d542c185b505da 0x26b2004c0090016 0x4004802588aa 0x24e2004c01f0016))) (q (q (w 0x2e6b385710b62 0x2aac2e184d11209 0x26a40048a3b1d66 0xde0068a13003e) (w 0x27dc48285950905 0x284c01b85c10b92 0x26a400481750ac6 0x1d6c00c4037803e)) (q (w 0x28ec13385cd13ee 0x7c4d480090062 0x1d6c0d84049806e 0x12448280798b0a) (w 0x2400f89a9006e 0x126386899c806f 0x8ac38687090085 0x10e00f8009006e)))) (q (q (q (w 0x1c242de85cd0091 0x10c14e822b11e2 0x16d400f8009006e 0x5bc1ac8f1c8013) (w 0x10e200fc397022e 0x104c01bc38b05f6 0x10e006839702de 0xde0068397006d)) (q (w 0x10242fb85d31b51 0x287a024c00d1c92 0xb3c1c782770c16 0x300c155808905ae) (w 0x12421c803718aa 0x27dc51489e50b4a 0x3acc021826d0e26 0xe5c10e8367083a))) (q (q (w 0x39247194037801a 0x25c1d68ab90556 0xe5c1b382070a8a 0x10c1368037001a) (w 0xd9c20e8eb3043a 0x31da01bc00d072e 0x3944924049872e 0x284c01b8a3b0092)) (q (w 0x244718905021a 0x10747598042806f 0x1f4166404386ce 0x98c10e82d104da) (w 0xe541b38397055e 0xde01b8043001a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,4362502177),(2,548888),(3,99135754568056224505602065),(4,118205553811509),(5,74961370777932931831873656),(6,163),(7,14631420108),(8,614076595801589187452196003871),(9,9297870665461944557601),(10,119860593524871),(11,58337681405931762861875240),(12,1153045214095122592),(13,109959283499049),(14,123708011421736),(15,968380033428332584),(16,1207024627612819469),(17,108312969494662),(18,15436611648),(19,16644882552),(20,75263565235748051983073310),(23,123709488275657),(24,16980385985),(25,8117540287063126081677),(26,11073994836),(27,42041865958941794578648544237326868520),(28,11363757328497979400217),(29,8191340775255888355485),(32,337595834091463480866841962982755514359849),(37,7674638256168252833927),(38,118761685328007),(39,344406965955945976841425411006790824894517),(40,4361223205077002545746731664048275),(41,1013430327178879126),(42,1139532215585316948),(43,34714098604284611795319531371762158008762554777608),(44,7969822193993922060423),(45,8043753310768690602117),(46,75263897380715929820463144),(47,136903694753832),(50,12953264180),(51,64987585124560023427915816),(52,446468079780808867878734050117595882135570),(54,10330415394599735599109),(58,532378297340395715772730220597),(60,1013428126611644569),(63,616559429491383829517118349353),(64,65289927079803932852027432),(66,41210753670516480689284055878324363304),(68,79723788017704),(69,11363757328498583478292),(70,14227923028),(72,110510113595432),(73,84122371432488),(74,5030594722128839932375007329001525),(76,110511187370024),(77,1135023662786420829),(78,1153027620096827432),(79,7379346223155702169641),(80,7379382251952721133609),(82,118206560108584),(84,16711688264),(85,66498890031623331374071940),(86,614088082884690667022253490200),(94,23386791782377294792794032006821256429580516237352),(95,4612140917726900461600),(96,22655672986440319593175471943100393820926055055480),(99,77379554463065167384551569),(100,657605269384101928),(103,67103315944335515105542279),(105,69823398966405338145874054),(112,1040455223410811033),(113,30528956027997586175893521),(116,7969961794035753451544),(120,614084153359024889931694931984),(121,573076716323975168376695621866691634642969),(122,1040449725315408017),(124,9150287705672744706081),(125,16712015912),(127,842259452048605331),(129,1878069770868924493),(132,5030394144708429722278157502062612),(141,31133566403657354145243156),(143,1531274456545304595),(145,84122639949876),(147,86321663205428),(149,9445746393867244544159),(151,86321931657268),(153,84122639835188),(154,959350843269857414),(155,9150296712871999447073),(156,86321663090740),(158,12544348975607361216585),(159,9150598491985956544632),(160,229253879308365),(161,1753209),(162,41210631956251816527201770136832221225),(167,4612122896730717134873),(168,170161290184098410164844868781086121123865),(169,9150553440591218147368),(170,4381527897298908496645739768741929),(171,74961333744801308583329832),(172,6789117975588439728263),(173,7563957790077264994440),(175,4464566976132877197337),(178,65289927264452617354551444),(181,80273342496888),(182,3568292112821534112499934936021202642653323305),(187,1013428127148810399),(194,136903425990740),(204,2821381865111109442285259161529045948752732213),(206,1753174),(207,1961815805537148163579914554259763916393855733975031816223),(211,127008022667304),(214,968376734893375635),(215,16644751446),(218,633900261816934025358023565432),(220,5111711971772292256281481385705525),(223,2039860),(224,9150589481488032718968),(226,11806479192864413949969),(228,6267898462954479821070139249926197),(229,574474001664461020513143373956),(230,9445872500154771898583),(232,9335020879131438194833),(233,221519073579203887520513756599410993112634187405393924),(238,1121514518205423656),(245,564546602408323900595048357904),(248,4685909879624235917343),(250,954848891366023261),(251,968387730009727121),(252,9445746397714998091933),(253,29319587432472646057697300),(255,9445746394416463192209),(256,7969961819876021706887),(257,544992735691186196),(258,63144820480370397701593152072028954656),(259,15638011944),(260,176477790969924),(261,1013431426018943109),(262,2398346968101550194705),(266,15385039467770274029593),(270,1139516820946174112),(272,8560329699925607890984),(277,16711688345),(279,2776749067073458177866799600294682614223282196),(280,7969700589106730508421),(282,6789108968389319204997),(283,900789203029139561),(285,905329638645047431),(288,136353737048184),(294,106115489849497),(295,923344037020311688),(298,8486254462465070981161),(300,76472491059876182766100630),(303,25579100035155912076451119256542970342274922618920),(309,250085953045702788528489005064),(312,4612122914324513988633),(313,136904298405928),(314,64987179102553213584441489),(317,89464348029149190027550728),(319,1040449725718405270),(320,1387164214124249093),(321,7969961830873352577159),(322,589390163151597349977310011418315700977670),(323,118210252030111),(324,95118829191208),(325,95118829854760),(326,125905692565544),(327,90718635196456),(329,9150598493086072537208),(331,774709854475821097),(333,16711139415),(337,9150584978438899138680),(339,39553304301884672546131437626621137573016617820178),(341,11745419304),(343,15503515688),(344,66498484090637877402304657),(347,1035923583015108649),(349,38387453493361539474243616),(352,136904633712742),(354,240188780772654411993527296020),(356,7231862353554964619397),(361,1040428281952796712),(362,8560118003803140194344),(364,8560118009300698333224),(365,344406965854521546704351475561605421473912),(367,64078898173705923850674229),(368,75264192528651341917749288),(369,17614096561584327188257083269163991089),(370,32946918338680239438708780),(372,89464237222577361268318233),(375,68010047175509187411091508),(376,9445602261633315610769),(377,1121502420960280733),(378,102266259734690),(379,1013427027301343385),(380,96725429056282854917668884),(382,8523368657784785150148),(384,106110992842804),(385,309517049787042104611669819408),(388,42540407606811128029641675656232796361),(390,11806208975237504294929),(391,123709689569425),(396,812125239503877955159625072648),(400,123160269267102),(403,71334740861516989099909253),(405,70124671235661956251926568),(406,563000534513197081),(407,1035932928863944745),(408,136901614051368),(411,131402243891334),(412,7969961801733609947176),(415,14610298719827592028177),(419,3122269042073628697510251163484095463016357913),(424,102266460979240),(427,102266460979345),(430,11879686184),(434,15975173130948329078804),(435,12953460776),(436,11879456808),(438,4464580475937247068192),(439,9297843628468399939605),(441,7379382258549992243241),(442,1387177408666705940),(443,1387137824704372755),(446,846777896022474804),(449,1878051627853062169),(450,869298642803392552),(456,12415565864),(457,12416393268),(458,15638257704),(459,12953526312),(466,128108608430120),(468,136902151184424),(469,12987070831177366765599),(471,127558852591656),(473,127005942267944),(482,10330559509787811454981),(486,20771641868173959839391464044267569183),(491,37783396443433098956677168),(492,127008023060633),(493,8301904129063323426868),(495,126457260007496),(496,103916399468596),(499,8707732500884695056524),(500,4464580475937112850464),(504,65289927187891973445066884),(507,1135012671898640437),(508,1135011021691519029),(516,139102986444973),(519,869299742987010207),(520,318052719921580956535181401367876347594797930439540776),(522,7121303503895436451997),(527,118761685852295),(529,37782510914149167978160176),(534,13134568225872584286281),(538,13023815693936053395461),(542,633893309312767016789217656989),(543,9798992004),(545,66195809913877550859452556),(546,71333117390389973095686205),(547,8301827553025110147208),(548,15100485704),(556,8781690621112198930577),(558,11806479192865621934111),(559,8301741978034516303912),(560,1031443075682607240),(566,136902083600448),(567,127008962699471),(569,6936804518167793008680),(571,4612100396326914007069),(572,126457260597391),(573,12027736550504854511622),(575,314465182650125865319953457184),(577,972895729965310105),(580,8302007728900203028615),(583,65289927228437564365152404),(594,3579051189256885346329),(595,7933059331129169125523),(596,8302025743298309914783),(597,136903559995478),(598,12953526324),(599,136902083575872),(602,136897519747136),(603,64382900799802073301524613),(607,106114751381520),(608,15053020595190753755202),(610,136896043286552),(612,4685909890617405841433),(615,7969952819826344042629),(618,12581251468755078471705),(620,1585320401457225760),(621,32946918298147842523758608),(622,15385147560759206092853),(623,1639370194458026028),(625,16979574884),(626,9445777926760680521892),(627,117656267980886),(630,96725429056282854917644313),(638,1040449724912705683),(640,136354877923448),(642,67103315863271821324558481),(643,64382863906313925882445969),(645,8486470648991214256169),(646,828757449729155124),(650,8191322748760469250202),(651,8781663611061588770958),(659,9187451444437791744150),(661,1135043460841766965),(663,1876020),(668,206716306792489),(676,12987079838376689000521),(678,13909408028264029921305),(680,65892360843259539224592424),(682,123709488226505),(684,9445746396066402181280),(687,65289410570969868984828037),(688,569519521424225362647801192489),(690,8322482228),(693,851275997957562420),(694,64986551926765506207555719),(710,1744948),(712,2072628),(713,990909029500002437),(714,977398225181523992),(715,846777894210412596),(716,1139534414273028249),(717,574473699027114673195324973097),(718,9150553440590747828254),(719,15033229408),(720,968361341596360756),(724,118210453299252),(725,11363577191111498047513),(726,9335065933273747873993),(734,138555177050236),(739,12986944719391476154397),(744,122060220711059),(745,1008928926910234782),(747,3726625148993387438105),(748,968358592548855860),(749,9335169515514951745656),(750,66196547783641049131622548),(751,65289927187891973176582196),(755,623990696393653794982947364905),(759,119860593524789),(760,9445746397714998370461),(764,9335043405928150999180),(768,38388006873149807557607455),(770,1032518163503258994000532250688),(772,123709689569486),(773,31133566511757490439618580),(778,8215247431306696700396243467370527),(780,2150173131189928875084353894891550),(781,1589788262325731336),(795,118210251923508),(796,118209849376915),(799,1071986468787331217),(802,626472617706819949902139039769),(810,702645110458195989),(814,15089819494548301324294),(816,10201538584),(817,13134568225872583925796),(819,9445746394417134297233),(820,693321382779867144933582512148),(823,136899399245848),(825,68010194893611054185111712),(826,257513593465923039463133675537),(828,1480779323962796200058800211902473),(829,118209245290548),(831,38388006873149805678551069),(844,8117540287059971874949),(848,707149264137011326),(849,381133864946563473257242248670869387993113),(850,1013416029903388724),(861,876630),(862,414377898989232148),(866,574473395282684437937206501401),(867,1639370194458083372),(881,968380035106177171),(884,131407076245678),(886,64984448817771826033106969),(889,569517707998534876020811677844),(890,118207835963539),(892,12987079838376689000465),(893,12987079838376688607257),(898,16912449588),(910,10330505473189151449105),(919,36572699452641923228180500),(921,5030582340612753309935096401281144),(927,386275378032479425861524037664),(937,138555176222816),(945,15385071003414905135145),(946,1787965337157812228),(950,1823994134176776196),(953,229254349103172),(954,229252201357332),(955,118761685434463),(957,11806488233050628382752),(959,3547445),(964,14905446628855839596585),(965,15571148975),(967,3481873),(968,3547409),(975,25994340227052891329839108),(976,3514653),(982,3514649),(983,3547417),(985,519972560299795235629690440237428496515116),(998,3481897),(1000,3547433),(1001,64987179116064012466552977),(1003,1783483730447679532),(1009,436900846605934617),(1012,8412152194057900466201),(1017,5030552625516973389041000359534712),(1018,1783493629475127345),(1020,1071984270166909129),(1028,3547457),(1031,19647332235236435579535368),(1032,1860056472475123774),(1036,3481929),(1041,14610298737421724516418),(1044,257511175503540295367743766536),(1045,983009019136208714960233242641),(1053,4685909879623765975069),(1056,106390084249006641368277023),(1063,3514721),(1066,3416421),(1067,37782658488106155097006109),(1077,38387453479834795660148768),(1080,9335169515514481582200),(1086,1117010915222290462),(1097,257515709381282286892631638024),(1109,1153049059767722065),(1127,1013428127148531847),(1128,1387164214594281513),(1136,4686035998006323879967),(1161,11806208974137992618001),(1174,1878056573977665577),(1175,123709488275615),(1180,1117012568181407864),(1186,99135643833552435346219033),(1188,563003284097843229),(1196,2398355975300804935697),(1198,122060220735641),(1202,1711436584387518493),(1203,1026930674659663941),(1216,1026930674659958889),(1225,8523395679382079217814),(1235,10330559516384881221654),(1245,2398355975300804952081),(1251,10330613570575056158737),(1254,1116972980930379896),(1316,6383316631413488566420),(1319,3416445),(1321,4612172460519766851616),(1324,3383679),(1325,1013428127551529110),(1327,1387141674135953433),(1329,1134993975838253151),(1333,27807507699133690547486740),(1336,7647018130937722546051923184918536),(1340,3416405),(1341,1589826199973699657),(1345,1445738495661514760),(1350,58035486781451014327402643),(1352,1040450275608436886),(1353,3449173),(1359,1153058407294894233),(1365,16979525716),(1366,262470492037476332793191841836),(1370,7933005284632488460420),(1373,102762421323924269040902169),(1376,3416373),(1381,382843355278901268),(1382,977365239832690760),(1383,3514709),(1388,1013428126947205273),(1391,8781695137908314874032),(1400,563000534983155732),(1401,563003283292266516),(1402,563003283292266521),(1403,14647012049144898576388),(1404,169882935853116),(1405,4612100382582011887636),(1407,176475643224084),(1411,38386973855492673059938324),(1414,68725181423645),(1416,4612100385331395133472),(1417,549697972062271710891632468118),(1420,250091696365773224897927086088),(1426,3449161),(1427,9445602264933595340945),(1431,15301664868),(1435,229256563753020),(1436,4612122918174146920480),(1438,1139531116677685405),(1443,62870636653085369849487502),(1445,1531279404817883209),(1449,8412616123095850721344),(1450,13134536684180303421481),(1455,4612122919274463854624),(1456,136353737015396),(1459,10330613552982870114321),(1460,3514697),(1468,4612100396326712680473),(1471,16644751480),(1473,4612122914324849532953),(1474,563000535318700052),(1476,9445854489604955758785),(1477,9445602261633315627165),(1478,113260906135695),(1480,16912449657),(1481,1387155418031357977),(1491,229254349103124),(1493,27808430103891370167156744),(1495,67101729398243836627697809),(1497,2150158270771006118226982751887364),(1498,544991083806138388),(1499,29319845686869884097691656),(1500,38388006895682649101434911),(1501,1265567026333163540),(1503,250085952787394322802864758806),(1506,2629913),(1510,154487558414356),(1518,10330505466592283009046),(1519,169335864131637),(1520,141303955832982),(1521,13422764104),(1523,89464237222577360865640456),(1525,89464237222577360865640473),(1527,117108659953811),(1531,29319845655362830996938769),(1535,118761685827731),(1537,1117010915222388856),(1539,869298643609600157),(1544,8560302678878136598664),(1545,136904298799288),(1546,127558852731015),(1560,9445746394417134690464),(1564,3481957),(1565,7969822190145161576581),(1568,8707854109071897624645),(1573,62870636594538024132477063),(1574,12349464726),(1576,1265562078530797588),(1579,1531292598487392285),(1582,1121514518205350023),(1583,27808430103891370167140360),(1588,9150287690829337894965),(1592,122408425186410819356295234),(1595,118210453504159),(1599,12987079838376621940768),(1601,12986944727088862855199),(1603,3579091739247865233428),(1604,9445746397716004708497),(1608,12987070831177568526368),(1609,62871559003799854209179781),(1611,8486470664937689784454),(1617,118207634505854),(1618,12987070831176964505632),(1619,68010268680581851062206621),(1623,9150553421901131186296),(1624,15033376864),(1628,122060220711071),(1630,972895730905194655),(1632,32038895664264827462058000),(1633,262472305868950137102397882384),(1634,262470492148165809933201719312),(1635,574473094970082798742581878982),(1636,999917329072070806),(1641,7674633752569565028492),(1651,68010047175511386971357332),(1654,9150598491986426708088),(1661,12986944728737324933137),(1666,99136381775375726545518600),(1668,123709487833241),(1670,1044961021390258340),(1675,4612122919271846379549),(1690,9445795942809799827632),(1691,12544240884268099248148),(1696,12885893184),(1701,2576128492272046993798201755557932),(1702,4612068860134003310621),(1708,8301967182756440096913),(1709,70126220946839223790018693),(1710,1531292599292960788),(1711,12986944727637813633041),(1713,136903627686041),(1715,118761685901462),(1717,9445795942808457445521),(1720,118757323235449),(1723,15436030054),(1725,1040453574142976135),(1735,11806488200064943775769),(1740,68010268680583500598075549),(1746,11806353092076257116189),(1747,68010194893611054184792209),(1749,118210453356703),(1750,11141300287),(1752,136904298913951),(1754,9150292209824074612856),(1755,84627943648308485461057558),(1757,1000352269719158943043914375200),(1758,136899399221272),(1759,27918278760),(1762,1884281),(1764,954848886466486293),(1765,67103463518287554891948182),(1766,8744747577974843482260),(1770,10330316306611035054088),(1773,11806208974137992667153),(1776,1013429776952729726),(1779,89464347903039054343864345),(1781,56494056015493839417948360825565659140),(1787,65894427067769522454855813),(1792,3568263527607189246879915393821370851401130001),(1796,12987070831176427577376),(1797,1711473419906539573),(1798,93091014645392451370721300),(1805,106115221520534),(1806,3657466509564507952499007104742907191694065672),(1807,119688268305299409180672066),(1811,141304223744096),(1827,105014904504479),(1828,106115691282594),(1831,1013416031379800221),(1838,9150287705672744869909),(1845,9150598490336890331256),(1848,9335065932173967360145),(1856,1013431426018943123),(1858,125907840344228),(1863,1535774206540029981),(1866,2535563671855448907461402672087084),(1869,127005338362006),(1878,986407080079646870),(1881,141304223694912),(1882,9335169517714511872120),(1883,774710406245769366),(1884,139104864895076),(1890,702630816807034901),(1891,3726625148993387438100),(1892,99135754568056224505733137),(1893,10330613552982870097937),(1895,9150490368207477612664),(1896,15368962132),(1898,1878056573507805204),(1901,41210530509533317509903960959219826808),(1912,122060220833945),(1914,10330469431197724491796),(1923,56825417196149820615712908),(1925,1265567024185417748),(1926,30528070408617470642561044),(1929,9445777927860393476271),(1931,4464440851152645595156),(1940,1026935627428962436),(1943,8194885799887723414043628885344281),(1948,9150485859658302169097),(1950,18135842811238431282331656),(1956,11806488200064071442464),(1958,15089733919008555704326),(1960,127006344994951),(1969,4612172460519162552345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755665 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43401b8af31475 0xde50988e3120a 0xc5437a828b02ad 0x1b4c0ea81d7039e) (w 0x87421c8e490812 0x10741f78eb3072e 0x10e006803706ce 0x22ec79c8525176d)) (q (w 0xf443eb404993ca 0xecc514407d8786 0x5ec0a480978e4a 0x184432088530f5e) (w 0x7c4928227072e 0x28f445d8f390a4a 0x300c1c440a393ca 0xc54514828b055e))) (q (q (w 0x5c72480b30e4a 0x3451e839706ce 0xe5c0428500802f 0x1c5c64389f6810b) (w 0x1b0400b80a3010a 0x2ee41de861114a6 0x7c4928227147a 0x30c06e40a38012)) (q (w 0x2bdc3c3807d0042 0x279479c8525138e 0x22ec11389cb145e 0x1c5c04240218222) (w 0x28c08a89f70042 0x1b043d78791002e 0x1bec52983bd10a6 0x184411380091772)))) (q (q (q (w 0x5e51e801f124a 0x130c19084cf0545 0x133423e8df6803f 0x86267809108ce) (w 0xdc02180171475 0x37aa00bca1311c6 0xde425843514f2 0x369431e85c71a95)) (q (w 0x2b04403885309da 0x8fc3d387ad0f5e 0x3dc53540438792 0x60c01f806f0f3e) (w 0x8fc41d80431dea 0x158c51e810d0792 0x24144e58a2f0012 0x284c47180171352))) (q (q (w 0x814321403f93ca 0x293c40388530c7a 0x10e3d387ad0f5e 0x60c18f814b0cf1) (w 0x20243d7842702fa 0x1bec1e382bb10a6 0x8fc0f884050c22 0x28ec3ae80bc80df)) (q (w 0x28f450989a90e26 0x317c22685f8810b 0x21c449c8061016a 0x3ab412281f70aa2) (w 0x28f4037892502de 0x4545c180491476 0x2404289f70b4a 0x284c4d4823f1396))))) (q (q (q (q (w 0x238c00b803f13ca 0x28ec2ff8d16807f 0x24940b787131992 0x26a411f8a3d1076) (w 0x12435e89f68093 0x4344d483c90012 0x4a425380508093 0x107c601843f0ae6)) (q (w 0x124482857b0042 0xb8c7974021801a 0x31fc37c84d718e2 0x16ac2ab863d0c86) (w 0x29e4403885305f2 0x1e9c3d687af1582 0x3cba028c115047e 0x36c404836518e2))) (q (q (w 0x18f4321883d0a46 0x1ac3cf8037023e 0x1444d3818300c6 0x158c0f28b3d01e2) (w 0x8fc4e58a2f0012 0x2e0c51d81150926 0x18e5838924806f 0x27dc08a8a3d006e)) (q (w 0x26a411f80090042 0x238c01f8049120a 0xe200bc0171426 0x1c4c51d83d315f2) (w 0x241438b8a1f04fa 0x8600b88e30012 0x382455682e905c9 0x214c04583750e7a)))) (q (q (q (w 0x1ebc5608a4f0f9a 0x180c30687a70f56 0xde03b82c50306 0x2faa01fc413164d) (w 0x1c5c6d58a1f0542 0x238c3d587cd00d7 0x24578406f93ca 0xf425b843e810b)) (q (w 0x9f41bb82810f3e 0x2fbc0fb8717143e 0x7944e585631582 0x238c04283bd048e) (w 0x2143e4806a810b 0x8f445d806f02fe 0x272c5178a3d006e 0x27943898a3b00ee))) (q (q (w 0x238c50980170042 0xdc51e406b8012 0x28ec0358925044e 0x28bc00489e50e26) (w 0x5c50988e31396 0x32f4267843e80d7 0x1be2bd8bef083e 0x9fc65e84cf195d)) (q (w 0x2162bd87251452 0x133c39986f502d5 0x33246b3800b0ba6 0x2e2bd841f003e) (w 0x12c40308f0b02f1 0x133c233847d0a5a 0x89c00581491806 0x287c51e8085124a)))))) (q (q (q (q (q (w 0x26a403587170af6 0x8400b8a1311c6 0x60c0218240803f 0x272c00489e500ee) (w 0x23841204043847e 0x1ae51e806f124a 0x284c471801f0086 0x213200fc021002e)) (q (w 0x2794004864301e6 0xef425b404383ca 0x1f2401e892d087e 0xa845df8beb0f3e) (w 0x7dc38b8dab143e 0x2fbc02185251176 0x41408889cb0ac6 0x26a412381e513ca))) (q (q (w 0x17742838938807b 0x2fac3e4892d077a 0x1c5c6d58a1f0542 0xf411e88bb03ee) (w 0x27944d48101048e 0x1c9423d849c807b 0x137c36384bb0a42 0x219403e881305d2)) (q (w 0x2f740a68af71e9a 0xf443d787d1164a 0x2ee45298853109a 0x1dc08886110df6) (w 0x28ec51e8043844e 0x279401e89250e26 0x272c51780090ac6 0x89c30d86fa807b)))) (q (q (q (w 0x14b417e850080fb 0x2c60184cf08ce 0xf42bd8a3d010a 0x20240b6400b9426) (w 0x2ce45af88910a36 0x28f401ec3cb0e82 0x28bc00487131476 0x2164f2823f1396)) (q (w 0x1f4429814d0509 0x36ea03ec23f0df6 0x1ac042408b88ba 0x238c010801f0016) (w 0x19a2005c0171426 0x8cc00fc115179a 0xfc0848a1e8043 0x45425283bd0e22))) (q (q (w 0x2c3451d8eb31352 0x27dc00b88e31426 0x132451e406b8016 0x238c509806b124a) (w 0x122035c00b13ee 0x24010806b083a 0x2c4fb8a13002e 0xfbc01f402191c6)) (q (w 0xbd2024c9a91d66 0x76401581a307ce 0x12c66983730142 0x93c29f80b50d9a) (w 0x3a015c00d06d6 0x52401581f71d5a 0x9c41de8bcd1b6e 0x249445d80491476))))) (q (q (q (q (w 0x7c10c8227047a 0x27942d285d7143e 0x45450980170012 0x2414471800b13ee) (w 0x962015c9a90042 0xb92024c41302de 0x190c63f84d70c1a 0x214c2ab873d1922)) (q (w 0x1e9c3d78a79149e 0x3bc64980c080d7 0x1842a2836b049e 0x3b2c0c181491176) (w 0x341238115134e 0x1e9c76a806a810b 0x4544e58009010a 0x1ae13883d1147a))) (q (q (w 0x1b6c660831b0e95 0x9dc14b8459057e 0x3a1415082b700c2 0x7046d580cb049e) (w 0x104c28a820f0bfe 0x287c1c187c9112e 0x28f44718a2f0012 0x6841238c930476)) (q (w 0x26a41b587f302ce 0x1d2a042c8bb0a8a 0xafc660831b063e 0x36ac12782a100c2) (w 0x225c28a85ff0382 0x21413e8ed50f92 0x15141b587f30342 0xf44035823d1176)))) (q (q (q (w 0x12451d82710786 0x284c00b8a2f147a 0x238c00589f7022a 0xac4d48021120a) (w 0x1bec1c1884a8057 0x240158925147a 0x238c00589f71426 0x7e11f801e8057)) (q (w 0x1260fb887105b5 0x1ae10688bb03a2 0x21608a8009174d 0x1e9c76580491175) (w 0x2400f806b077a 0x21408a8b831476 0xac11f8a3d00c6 0x27dc08a8021120a))) (q (q (w 0x284c47180090016 0xcfc06f400b802e 0x29c0bc8af703ce 0x195a00bc19b00e2) (w 0x31c2ac8ced1cd6 0x375200fc2690af2 0xa1a010c8bb1e72 0x32e2015ccb90ce2)) (q (w 0x33c069404988f2 0x14c0074063842e 0xbd2035c58114b6 0x342074071801a) (w 0x28e006856a810b 0x872053c00d180d 0x3472440af801a 0x2ee0068e468163))))))) (q (q (q (q (q (q (w 0x1a9205ec00d1c9d 0x3458940c1801a 0x3160068eb68187 0x1412063c00d175d) (w 0x3417840cb801a 0x34e00682f2819f 0x2e2a06dc00d06ad 0x340e540dd801a)) (q (w 0x396006841481bf 0x2ad2076c00d07b5 0x3421e40ef801a 0x3ce006835081e3) (w 0xcaa07bc00d0709 0xcb4482400d801a 0x26a40188a3b0012 0x238a07ec8e30016))) (q (q (w 0x1d04448877f14be 0x3f2084c3d30012 0x43e00589a9003a 0x12c07583370c7d) (w 0xb640118c10822f 0x8e103843f0122 0x70c0e380d9002d 0x1fb43c787ad0f42)) (q (w 0x9f413580390fd6 0x2d841e9810d00ee 0x86413088bb120a 0x4ac00c801f124a) (w 0x238c4e58a2f0012 0x26a43ad80311476 0x5e4f2810f0016 0x3c015830b09c9)))) (q (q (q (w 0xedc2d7804900e2 0x3564109821707f2 0x188c209803f0ca6 0x22ec492854706d6) (w 0x1c740a482190436 0x2e9c3d38db70cd2 0x1d6c01880090376 0x287c08a800b1352)) (q (w 0x279400b89f70bae 0x12200fc10f11c6 0x7e410b893908de 0x188c209816f0076) (w 0x27dc2eb8a1f0eb6 0x43c47189e5002e 0x26a400f890504c2 0x2f34010402b8016))) (q (q (w 0x27dc08a800901ae 0xac49288e3002e 0xe623785008043 0x98436680b5022d) (w 0x4fa01fc36b0a8e 0xfc1498c890072 0x26a43ad80211176 0x27dc2eb8a1f0016)) (q (w 0x43c47189e5002e 0x28f4015801f120a 0x7e13081b4802f 0x26a43ad801701fa) (w 0x2de44fb40178016 0xae49789248043 0x3e400580090c02 0x28f400b89050792))))) (q (q (q (q (w 0x1c4451d80210073 0xfe00b88e30012 0x238c4f28e8f1575 0x2aac01c8a3a8123) (w 0xfc50f809113ee 0xe600b8009120a 0x1c4451d87170041 0xfe47180170012)) (q (w 0x4542298c5104bd 0x238c004871313ee 0xaa048c0170016 0x1d0444888091b1e) (w 0x238c0058009147a 0x28ec01080170796 0xfc50f80910043 0x238c00b80090072))) (q (q (w 0x19144fb402b93ca 0xac4f288e30e26 0x238c00b80090042 0xae5c28a3a8043) (w 0x155475a80950b59 0xe600b800b0042 0xe451d81091209 0x5c2f581988073)) (q (w 0xe451e802f13ee 0x454015800b0042 0x5c010802f13ee 0x2e00488e30016) (w 0x287a00bc049042d 0xa0c64b40219d8e 0xae0ba85630b2a 0x27dc0088c771249)))) (q (q (q (w 0xe644f2802b0073 0x176c204402b8016 0x6542e98698807f 0xde40808155091e) (w 0x284c4b288910efe 0x16546b382830732 0x3bc40b1856302ea 0xfc51d83d30016)) (q (w 0x1c5c6b38a1f04fa 0x24140ba85630b2a 0xe640158e1b034e 0xe6401c800b02c6) (w 0xae4d489e50016 0x1d6c00c8c6913ed 0xac0188a3b04ce 0x28f2015c9a90016))) (q (q (w 0xe600585e3009e 0xfe01381a70015 0x27dc38881190041 0xfc4f289050e26) (w 0x272c004803c8043 0x241411c89e5145e 0x28ec509802b007e 0x180201eca3d0042)) (q (w 0x249451e8a3b043e 0xf24004892f0072 0xe6015803d120a 0x113413b86971a19) (w 0x215c23b8afb143e 0x14c4fb89390232 0x240b1803901c2 0x161448283c913ca)))))) (q (q (q (q (q (w 0xac01f800b007a 0x860108a3b004e 0x1184742808f0b35 0xf64013402b8d56) (w 0x8600580210073 0xf60e08dcb1271 0x1260ac82351399 0x8b459b88010115)) (q (w 0x1614244404f8796 0x161412d80808117 0xf2040c0210016 0x36d4221403d82ba) (w 0x3940428d7b0166 0x2160e08939007a 0x334c02480a71e0d 0x14fc05a818b031a))) (q (q (w 0x3d41b5808502b6 0x29a024c15d0486 0x287c34b824d0f16 0x27dc02488bb01c6) (w 0x9c00580090afe 0x8401f8a1313ca 0x12600580210906 0x279401f80410015)) (q (w 0x27dc75c80419426 0x21602489a90e26 0x1272047c1750159 0x113428c8069057a) (w 0x15dc335870708ea 0x169c0d286cf1492 0x28bc0e08939018e 0x1b346b540698676)))) (q (q (q (w 0xb22034c33b00d2 0x6e44e684eb17be 0x1c1c06d8363035a 0xf4366853f016a) (w 0x1dfc034842307f6 0x1d042a4875d1122 0x11bc085815d0486 0x305426e884b102a)) (q (w 0x4041e58bf71176 0x2450989a9170a 0x2c010808f13ee 0x28f401386971476) (w 0x23c4fb8041143e 0x2c02489a9010a 0xfc4f280270042 0x842bf8482807b))) (q (q (w 0x2a024c9a90016 0x26a402489f70022 0x464f2803d124a 0x20043e48257033d) (w 0xf2c5fb892d1176 0x15fc38b8a3b143e 0x2c00487130262 0x249450989e50042)) (q (w 0x12601f8011007a 0x13c26e884b0c29 0x28bc4e587111476 0x287c4fb822d13ca) (w 0x2402489f70082 0xf4492803f1426 0xf604080118022 0xf40a280e1027d))))) (q (q (q (q (w 0x2c00880791352 0x2c01c80270042 0x461e484a48017 0x5b200bc16f002d) (w 0x2e0c4fd4021978a 0x41604027947e 0x10b4455863a8073 0x20e453c8c391096)) (q (w 0x31dc69b801314c6 0x1c3451089f9022a 0xd9c3ab87091b7a 0xe425780fb0752) (w 0x13544904013896a 0x27c408a8c771a6e 0x269450c83a90e1a 0x426289df145a))) (q (q (w 0x9dc40c84108073 0x114c69b860b1072 0x1c9447389fb022a 0x1d5c3868b2f0d02) (w 0x3ec1d483670152 0x1b0422288f0807b 0x10b44b2874106d2 0x30e444788a90052)) (q (w 0x2b3c13b80070df6 0x182c40a884b1072 0x4545a986051a6e 0x268c340870d133a) (w 0xf44cd88cd135a 0x1c2c00987390072 0x2832003c0090016 0x402f85830b3e)))) (q (q (q (w 0x2c0038001004a 0x28642eb89f0800f 0x232009c001098a 0x1c3400540298bae) (w 0x2bdc22887f48073 0x2f746f38b550cc6 0x212c3d787d110aa 0x1844292863b10a6)) (q (w 0x37406789191162 0x86478681111b92 0x26cc13e85e7015e 0x10c01b403d8bae) (w 0x34c06e82191232 0xe6c01e814f11f2 0x9f42eb89fb1366 0x2a43ab86bb165e))) (q (q (w 0x7ac0678654806f 0x2354071839b0c16 0x1a24597827d006e 0x158c386870b0026) (w 0x1d5c05480070012 0xa459740378016 0x27b2009c0a90026 0x4a014ca0b0bae)) (q (w 0x230201ec6a90e1a 0x16f41cd8857017a 0x236446d88d50062 0x2a4354870d007a) (w 0x1c343858012807b 0x4c5c488d88027 0x2c3ab8037007a 0x2c0008025000e)))))))) (q (q (q (q (q (q (q (w 0x27c45c182c0800f 0x1c9447340138002 0x840c1402591ba 0x146c03b823f058a) (w 0x27c408a8021976e 0xde03b823f1386 0x8603b823f0041 0x4a01ec725006d)) (q (w 0x2e0c4f340138e4a 0x4c013403f93ae 0xb82009c70d0e12 0x1d4c013cb7901f6) (w 0x4e009870d0e12 0x4e009866f11cd 0x7440fb80550e91 0x357c33188b10d82))) (q (q (w 0x2464153885310ba 0x4144f7807d04fa 0x8fc01081151b92 0x26fa010c68900ee) (w 0xdc01089b30bae 0x4c38580010dda 0x1d3400380390012 0x2c00083df0016)) (q (w 0xfc35d803c8043 0x4c00085630042 0xe4004800b000e 0x27ec2eb8a228043) (w 0xe4010803793d2 0x2c00380130e16 0x199c48c40218012 0x160c3aa8b791162)))) (q (q (q (w 0x1d5433340298052 0x276c45789170b06 0x20244898d8f0052 0x1d4c1e587411122) (w 0x8401c80370e12 0x2400580130e16 0x2c0008025000e 0x27c45c18a2a800f)) (q (w 0x8623689ac8027 0x1c249800b0152 0xdbc5318c868053 0xb7a01cc23f13f2) (w 0x77401cc0391706 0x9a01ec7090e1a 0x1c2401e87530e1a 0x22f40288eca804f))) (q (q (w 0xdbc008890700fe 0x124c4e789f9147e 0x158c35d80270b0e 0x232008c70d0e12) (w 0x400980111706 0x1c3401c870d0e12 0x2de44f640118e12 0x454706822e8027)) (q (w 0x228448c891f03fe 0x224440489131b1e 0x161c35787410392 0xe63aa870b0796) (w 0x1b04163833b1a69 0x30e4608866300c2 0x46c3f5844d0f9a 0x9f4341811506f6))))) (q (q (q (q (w 0xe45168a2313f6 0x1c2c3aa83091b62 0x1d4c1e5870d0026 0x2401480270022) (w 0x161c35787090002 0x4012800b000e 0x8ac01040078016 0x162c0b185268023)) (q (w 0x48409680ee8027 0x23840ee89208043 0x1c240008a2d1456 0x20ec0108906804b) (w 0x7746b18195124e 0x1c242c58a3f02c6 0x92010c3310132 0x9600880130e4a))) (q (q (w 0x8642ff86a10e7d 0x107c19c895d032a 0x614010802502c6 0x264198870d0022) (w 0xe22008c0130b16 0x2a7c62e8be1065e 0x600081630742 0x304a008c0130022)) (q (w 0x8611589a10742 0x223447e8a9318ad 0x1c344f6874100ba 0x1d4c01083cb04e6) (w 0x400987090022 0x2400580070026 0xe0412a82168003 0x260008b7e800f)))) (q (q (q (w 0x2e3ad8f1301e1 0x2c38386cf0161 0x24e2005c75b0d2e 0x76c01681a5064e) (w 0x4fc1b980a11b9a 0x2d1c05980cd088e 0x462a3824906c6 0x4d2009c2af0189)) (q (w 0x12c06a4021824a 0xfdc18380b3168e 0x22012c1e30372 0x450480010956) (w 0x322013c7270003 0x9c14d40298112 0x29c2000c0090002 0x27ea004ccfb0bfe))) (q (q (w 0x2013c00100ea 0x1c4c4fd402d8e3e 0xf639180008073 0x2611e85250011) (w 0x44f6806713d5 0x285c03a8a08807f 0x882020c00113f6 0x288a021c2af072a)) (q (w 0x1c4c38889fb042a 0x1cb443b802d147e 0x124c11b40498002 0x4024871f0002) (w 0x1a4403681d28093 0x1ebc03b84930036 0x9f41bb87d117d6 0x429c88810efe)))))) (q (q (q (q (q (w 0x10e0218a08809f 0x21fc42780730011 0x10e02189ac8013 0x24511827d00ad) (w 0x28dc24980270e2e 0x1f4403b86911412 0x21dc52788810efe 0x14600080430a72)) (q (w 0x24242f8803b001d 0xdc4fd846f161a 0x12424986230256 0x1cba01dc75b005a) (w 0x2a02ac001021a 0x88c45f84bf0a8e 0xdc4fd81151e2e 0x15448482610032))) (q (q (w 0x285c3ad803b1252 0x26b4504804300a2 0xb451680490926 0xa445f400b8002) (w 0x1cb41ae800905a6 0xd44c0801317de 0x2824249816f1212 0x2bd45c1803f0e2e)) (q (w 0x285c0008a2d0926 0x6614686c48013 0x644c087751b7d 0x5bc4fd8013022a) (w 0x124c0048a09125e 0x451683950796 0x3cf424b8aca8013 0x3b4408a86c504ee)))) (q (q (q (w 0x274c51b81511302 0xe540048929044a 0xf2c0008a2d0926 0x4e38b8a228013) (w 0x10450b823f009e 0x6600086910926 0x64497854d13f5 0x449480090a72)) (q (w 0xb4024800b1412 0x6411283468033 0x21dc3d78a4f1c16 0x2400d85391102) (w 0x124c005841d0796 0x1c8c01680490002 0x15e401940098002 0x439080088017))) (q (q (w 0x1862004c0010cc2 0xc450b40199766 0x12041d7401b947e 0x28b41ca89e90053) (w 0xc6004802d1412 0xc2019c02d1411 0x2018c0010e46 0x2ed451140359b8a)) (q (w 0x1c4c4fd81150e22 0xc6018802d0002 0xc60188b910001 0x10fa00dc01b1359) (w 0x9441b5823b1926 0x43908030806f 0xde2a280368063 0x1aa01dc36715bd))))) (q (q (q (q (w 0x27ea01fc16f194e 0xe940144043961a 0xb44f48a091b8a 0xa60008009007a) (w 0xf600484490001 0x2bd4484806f1411 0x57c00040499252 0x9dc742800e809f)) (q (w 0x1dfc2e88b930c4e 0x11bc45f883d006e 0x37147658d5d0902 0x13c51183830f4e) (w 0x26c08a8b83135a 0x24a402489fb1412 0x2bd448489e90e72 0x2bdc5b3400f8002))) (q (q (w 0x190c3078823198a 0x1d8c39d86c30c7a 0x213c03683ab125a 0x220443b887f0f5e) (w 0x1c5c511868d0e5a 0x89c00089d3146e 0x183c26d4037801e 0x212c6438ecb194a)) (q (w 0x13c1e883830f4e 0x26c08a82711ec6 0x3c113803713f6 0x2401e8a170e72) (w 0x1c8c01680290062 0x2600086610002 0x46bb8033034e 0x3e33680010e46)))) (q (q (q (w 0x195a014c53b0bdd 0x389c0e68c310c12 0x40078dc48063 0xe1c155841a801f) (w 0x3ba019c63901fe 0x174c2d885930dea 0x3a201bcef10c56 0x1346b38bef00b6)) (q (w 0xf344f4403d9d5a 0x1c4c6b38a3f006e 0x3c0ba80050ae6 0x8b435d800902c6) (w 0x450b85631252 0x190426c8e00806f 0x8b40048175000a 0xff41e38c830eee))) (q (q (w 0xdb41f48809109e 0x1cb41a4888110fe 0x9c4fd8275117e 0x240b1800f006e) (w 0x158c494822d0d76 0x28fa002c001142e 0x3bc42ff87131a2e 0x12650b80378012)) (q (w 0x27ec0fa81190405 0x144848049009f 0x450b8929045a 0x9c0778572800b) (w 0x58c0988121025a 0x1450b80278012 0x46b880208093 0x80a028c00902c6))))))) (q (q (q (q (q (q (w 0x15602889fb03ea 0x285c00281010092 0xf402040058002 0x5d412181650322) (w 0x26b4002800902c6 0x13a002c02d0ac6 0x144848239006e 0xb400089ad142e)) (q (w 0x4040138054800b 0x40168a17000a 0x9e38f8040800b 0x24002857f0b12) (w 0x27a002c0010ac6 0x2c34c8f29004a 0xbdc389804d1ace 0x3c01787170bca))) (q (q (w 0x2412d85850322 0x369c15885ee8017 0xbe004825b0b0a 0x1cac004802b0a55) (w 0x13f42cc800f0002 0x1ac041855f01d2 0x96c2c2819102ea 0x1400481630016)) (q (w 0x19cc014864e8017 0x188c0048ad90b0a 0x28fc2f580308053 0x96c2c2862f0796) (w 0x1d1c620402b8012 0x11d401780250942 0x2ffc74080b503fe 0x1ec07080e90bde)))) (q (q (q (w 0x22fc6f082310de6 0x21fc4048b691bb6 0x2c4f485391102 0x3c0ba89290056) (w 0x64403080530002 0x1412d858502c6 0x14684802d0012 0x2bfc6ed400b8012)) (q (w 0x36b41eb4025801e 0x39c0258b8d0676 0x9445f8de1016a 0x24a40808a3f0796) (w 0xfc40c48001005a 0x584029801504b6 0x10fc002808b0b0a 0x240058121025a))) (q (q (w 0x14c00a85e90062 0x96c2c2862f005a 0x10fc0b080050116 0x240058121025a) (w 0x542f480288057 0x22c0b0802b00a6 0x2c090812d087e 0x24002858504b6)) (q (w 0x2e9c2da8e708017 0x27ec4688012802b 0x944008ec51582 0x24241e4800f038a) (w 0xa843e48be68027 0xee4511838d125a 0x27ec37a8717036e 0x1ec0438b0d087e))))) (q (q (q (q (w 0x1f4c0c889e900c2 0x58c0298909001e 0xa600482650b0a 0x22fc01480510085) (w 0x24a448483c90026 0xe2009c0090b0a 0x3b1c27140299d8a 0x1c4c3e989fb13d2)) (q (w 0x9940148163001e 0x5443b402b8012 0xac02889fb0e5a 0xa401288bf04ca) (w 0x24241e48013147e 0x1614000802d1252 0x34240058009000a 0x46a08009000a))) (q (q (w 0x1a1c6bb8000800b 0x58c548800f0002 0xb44f4400b8012 0x3c000800b0d22) (w 0x16245f1400b800a 0x1434880090016 0xd2002c001001e 0x652005c00907b2)) (q (w 0x174c01080ab0d32 0x3bc41418d670642 0x9c0b183990afe 0x2c00085630c5e) (w 0x2009c009000a 0x3aa009c0131962 0xd7c5c685ef016e 0x142c3718639090e)))) (q (q (q (w 0x27c21f830f17fe 0x14c61d81970402 0x3c00982670b0a 0x58c00283990016) (w 0xe6463b40138012 0x160048013000a 0x2c002869117c5 0x2002c001001e)) (q (w 0x1634000c0050286 0x2600081be800b 0x1432005c0010a5d 0x4256400f8002) (w 0x56000837c8027 0x4ca010c0010245 0x42c840258002 0xa600083e0804f))) (q (q (w 0x28a015c0010ac9 0x42cb402d8002 0xc6000859c805f 0x1fa201ac0010b41) (w 0x42ec40378002 0xf600085de8073 0x1c12020c0010181 0x418040438002)) (q (w 0x12e00081268093 0xe4a026c0010b51 0x4097404f8002 0x14e000813880a3) (w 0xbba02ac00101d9 0x403240578002 0x176000828e80b7 0xe42001c0010005)))))) (q (q (q (q (q (w 0x4144405f8002 0x196000867a80c3 0x292033c00108e5 0x407b40698002) (w 0x6000863680d7 0x145a036c2290ce9 0x189437280d10916 0x14e029843e80df)) (q (w 0x117a02ac39700a9 0x2447140738112 0x101443e838680eb 0x94c003407987f6) (w 0x1ee6a68904800f 0x1c7c03ec00513ed 0x170c53d8d5e80ff 0x10fc28c8c4a8103))) (q (q (w 0x404010802503f6 0xda4049824b031e 0x84012843e8107 0x58c2c48099032a) (w 0x1c2012c06900be 0xe400a83b900c2 0x86033843f0042 0x16244c985610711)) (q (w 0x2ea01cc04f00ca 0xd41c3843f001e 0x3e034805f02de 0x8d42b68a8d087d) (w 0x58c027805104ae 0x22ea030c0650002 0x241420d80810106 0x279401683b508a6)))) (q (q (q (w 0x26a403480250042 0x40b1804f143e 0x8600588e300ca 0x27945668ecf0329) (w 0x22ec2e08a8d01c6 0x9c02880610086 0x40b1804f143e 0x2c01088e300ca)) (q (w 0x24144a4802a8043 0x238c00083fb0042 0x1fe44f240219352 0x29e45148b4b072a) (w 0xaec42587250db6 0x101430888410b82 0x3c01389251476 0x960058a1f0006))) (q (q (w 0x1844492816f012d 0x17c01289050fc6 0x26a45098021006e 0x6bc005807f0e3e) (w 0x9602580528043 0x2814509803702a5 0x8402d871f11c6 0x203a010c0090016)) (q (w 0x3a5426083c10cba 0x82025c5cb0b76 0x11f410540218e4e 0x3664254843f198e) (w 0x15042c08249006a 0x287a029c00b119e 0x196005871f0012 0x10a02cc059087d))))) (q (q (q (q (w 0x1446734043804e 0x13c03c89f700f6 0x1614001800502c6 0x1d402180090042) (w 0xea021c71f033a 0x26a201dc541040e 0x1c7c03a805b0012 0xa400a40438086)) (q (w 0x8c21f80f300ba 0x5a40194023804a 0x37a011c0250046 0x15042c0869f1ab6) (w 0x1a402f80228053 0xaa011c0210b02 0xcc21f402b8e3e 0x1a4012805f1806))) (q (q (w 0x10945418c4c8067 0x5479c83bd005a 0x94019805d00e6 0x1a44d4802300f2) (w 0x56010801d00be 0x8e01080290a01 0xc32012c51d1289 0x1eca019c4530412)) (q (w 0xc8c52c8b25004a 0xc3443587ff1006 0x1014032834900da 0x27945dd8668804b) (w 0x44c30b801880a3 0x18bc4dd8959004a 0x9620280430042 0x2c943a584fb1289)))) (q (q (q (w 0x1dec3ff880314b2 0x53457b804b0fae 0x12e20280bf00ee 0x1e9418184fb1021) (w 0x19422981811126 0x387c19e847e80cf 0x1940338af70096 0x224a025c40500ee)) (q (w 0x12c30b83030032 0x172c01280510226 0x272c010862f0b76 0x2794229804300ee) (w 0x6603280bf0e3e 0x1e24414832310d5 0x53457b876d0fae 0x41c0898bab080a))) (q (q (w 0x20047a4402598be 0x2fc57b87730fae 0x12e2028b110782 0x224c3d381031985) (w 0x185c309804b0302 0xcc1e08113004a 0x101400c8b1118be 0x272c010862f017e)) (q (w 0x2794229804300ee 0x2f200cc0650e3e 0x8c00c40138026 0x4c4d48137002a) (w 0x5d4010800513ee 0x249435d802b0086 0x27437440138e3e 0xa42aa806b0076))))))))) (q (q (q (q (q (w 0x1f200cc0210eb6 0x2c62012c67f0b9a 0x5d44fb8e5d0b9a 0x3ce40028033920a) (w 0x944d4804104d2 0x241410d802313ca 0x19401089250026 0x24015871f0086)) (q (w 0x188c2c0803e8027 0x2e421f40238492 0x30c76d81e300de 0x4045148e9b005a) (w 0x8412480510e4a 0x5bc31185b50006 0x3c01a892f13ee 0x1e7a016c0210046))) (q (q (w 0xd633a89bb008a 0x7dc065813f1db5 0x2c441de80351176 0x26a400189cb0c46) (w 0x3c12481e50062 0xd6010802313ca 0xacc061801100c5 0xfec14380171ea2)) (q (w 0x4040898107006a 0x1dc229802d18be 0x924007802313ca 0x27dc0b7862302ea) (w 0x26a40018021125e 0x1a008c1e50062 0x71433488bb0052 0xa1c02f88090f5e)))) (q (q (q (w 0x1d041fd80791122 0x39741e785cd1622 0x27dc0018011120a 0x5d4018892f1352) (w 0x24010862303ca 0xac38f80430026 0x1a3c4f2400780ca 0x1d6c00e801f0023)) (q (w 0x5e0148a288027 0x76347868313ca 0x10c0ba8137002a 0x19400380131352) (w 0x3a009c71f0042 0x188c02989e50d1e 0x19401080050026 0x3e38f80070cfa))) (q (q (w 0x144f28f390065 0x8402082690032 0x86c01289a9003a 0x4e4828021124a) (w 0x460bb801100a9 0x1ebc34180170cd1 0x1d0403c889100be 0x27dc72e85cd1622)) (q (w 0x26a407c83cf125e 0x3c48280130022 0x1c7c02181750042 0x2400380650056) (w 0x1e393871f09ce 0x3e00387211479 0xba008c0071459 0x17c02e82d5001a))))) (q (q (q (q (w 0x328c0a1400d855e 0xe240038395001a 0x3c008805f055e 0x360048007147a) (w 0x3e003800b1445 0x46003800513f5 0x2c0038037142d 0x9c04d4013801a)) (q (w 0x58c01c85ff0c7a 0x21fc42788e70006 0x14511868d0e5a 0x56005800d000e) (w 0x22fc03081f50a9d 0x544f489671d92 0x21dc43f8a7916d2 0x4c50b88e70e5a))) (q (q (w 0x1a343918a09135a 0x140088a3d1446 0x16005800d000e 0x114c34683191c39) (w 0x3712009c00d0022 0xf402c40158052 0x19d445f826500ae 0xfec150801513d2)) (q (w 0x13c0b180010712 0x28244d685850006 0x28f4511868d0e46 0x2c0068007000a) (w 0x1c00a89e88003 0x20b41868528802b 0x11c3cf87650d46 0x9ec0c08319020e)))) (q (q (q (w 0x114c78b81411a0a 0xf1400a894500ee 0x1ebc3e88b690006 0x220443b887f1012) (w 0x18bc00088e70e5a 0x1a343918a09000a 0x274c51189ad147a 0x1c008800d146e)) (q (w 0x1074000c0090016 0x239c02d80008007 0x124c0244005800e 0x20ac41140158002) (w 0x1dc09e83190026 0x24a400a89e912ce 0x1ebc53c810316d2 0x21dc43f804d0036))) (q (w 0x1cb450480371102 0x274c51e868d0e46 0x14008800f146e 0xc0058007001a) (w 0x90002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h28 h44 h58 h59 h64 h91 h120 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z760,Z4126,Z760,Z760⟩,Z1561,Z2383⟩,⟨⟨Z175,Z3864,Z175,Z175⟩,Z903,Z1799,Z2650⟩,⟨⟨Z459,Z3954,Z459,Z459⟩,(R u21 Z1083 21),(R u37 Z1970 37),(R u120 Z2908 120)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4037,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u91 Z1375 91),Z2254,Z3351⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z781,Z4146,Z781,Z781⟩,(R Z1627 u28 28),Z2413⟩,⟨⟨Z191,Z3897,Z191,Z191⟩,Z936,(R Z1842 u44 44),(R u120 Z2680 120)⟩,⟨⟨Z486,Z3974,Z486,Z486⟩,(R u21 Z1140 21),Z2022,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z645,Z4070,Z645,Z645⟩,(R u91 Z1430 91),Z2271,Z3428⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3742,(R u1 Z92 1),(R u1 Z92 1)⟩,Z797,Z1658,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z297 u69 69),Z3918,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1011 u28 28),(R u37 (R Z1888 u5 5) 37),Z2753⟩,⟨⟨Z508,Z3995,Z508,Z508⟩,Z1190,(R u120 Z2054 120),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z693,Z4088,Z693,Z693⟩,Z1504,Z2341,Z3467⟩⟩,⟨⟨⟨Z141,Z3800,Z141,Z141⟩,Z819,Z1750,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z386,Z3935,Z386,Z386⟩,(R u21 Z1050 21),(R u37 Z1913 37),Z2826⟩,⟨⟨Z547,Z4017,Z547,Z547⟩,(R u120 Z1223 120),(R Z2165 u105 105),Z3318⟩,⟨⟨Z722,Z4108,Z722,Z722⟩,Z1532,Z2366,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z765,(R Z4132 u127 127),Z765,Z765⟩,(R Z1575 u27 27),Z2388⟩,⟨⟨Z179,Z3874,Z179,Z179⟩,Z920,Z1809,Z2657⟩,⟨⟨Z465,(R Z3960 u127 127),Z465,Z465⟩,(R u85 Z1106 85),(R u101 Z1987 101),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z605,Z4041,Z605,Z605⟩,(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2258,Z3382⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3689,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z785,Z4151,Z785,Z785⟩,(R (R Z1632 u28 28) u64 64),Z2426⟩,⟨⟨Z261,Z3903,Z261,Z261⟩,(R Z962 u27 27),Z1849,(R u120 Z2684 120)⟩,⟨⟨Z492,(R Z3980 u127 127),Z492,Z492⟩,(R u85 Z1156 85),(R Z2035 u56 56),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z651,Z4076,Z651,Z651⟩,Z1438,(R u37 Z2278 37),Z3434⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R u1 Z104 1),(R u1 Z104 1)⟩,Z807,(R u101 (R u65 Z1692 65) 101),Z2470⟩,⟨⟨Z331,Z3922,Z331,Z331⟩,Z1018,(R u101 Z1892 101),(R Z2777 u56 56)⟩,⟨⟨Z512,Z3999,Z512,Z512⟩,Z1199,Z2059,(R Z3208 u125 125)⟩,⟨⟨Z698,Z4092,Z698,Z698⟩,Z1512,Z2345,Z3509⟩⟩,⟨⟨⟨Z151,Z3817,Z151,Z151⟩,Z823,Z1756,(R Z2567 u58 58)⟩,⟨⟨Z402,Z3940,Z402,Z402⟩,(R u85 Z1061 85),(R u101 Z1934 101),(R Z2858 u127 127)⟩,⟨⟨(R u91 Z554 91),Z4022,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u120 Z1227 120),Z2203,Z3323⟩,⟨⟨Z740,(R Z4113 u127 127),Z740,Z740⟩,Z1539,Z2370,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z772,Z4136,Z772,Z772⟩,(R u91 Z1584 91),Z2392⟩,⟨⟨Z183,Z3879,Z183,Z183⟩,Z925,Z1814,Z2667⟩,⟨⟨Z473,Z3966,Z473,Z473⟩,(R u85 Z1111 85),(R u101 Z1998 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z613,Z4047,Z613,Z613⟩,(R u91 Z1422 91),Z2263,Z3399⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3694,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z789,Z4157,Z789,Z789⟩,Z1644,Z2437⟩,⟨⟨Z285,Z3907,Z285,Z285⟩,Z972,Z1866,(R u120 Z2691 120)⟩,⟨⟨Z498,Z3984,Z498,Z498⟩,(R u85 Z1167 85),Z2046,(R u122 Z3091 122)⟩,⟨⟨Z663,Z4080,Z663,Z663⟩,(R u21 Z1449 21),(R u101 Z2317 101),Z3445⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,Z811,Z1724,Z2484⟩,⟨⟨Z344,Z3927,Z344,Z344⟩,Z1037,(R u101 Z1898 101),(R u120 Z2793 120)⟩,⟨⟨Z521,Z4004,Z521,Z521⟩,(R u120 Z1215 120),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u120 Z3305 120)⟩,⟨⟨Z705,Z4100,Z705,Z705⟩,Z1518,Z2351,Z3515⟩⟩,⟨⟨⟨Z158,Z3825,Z158,Z158⟩,(R u21 (R u1 Z842 1) 21),Z1762,Z2630⟩,⟨⟨Z406,Z3946,Z406,Z406⟩,(R u85 Z1068 85),(R u101 Z1941 101),(R u120 Z2894 120)⟩,⟨⟨(R u91 Z558 91),Z4026,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1305,(R (R Z2219 u105 105) u123 123),Z3327⟩,⟨⟨Z747,Z4117,Z747,Z747⟩,Z1543,Z2374,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3656,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z777,Z4141,Z777,Z777⟩,(R u91 Z1596 91),Z2404⟩,⟨⟨Z187,Z3885,Z187,Z187⟩,Z931,Z1837,Z2675⟩,⟨⟨Z478,Z3970,Z478,Z478⟩,(R u21 Z1130 21),Z2011,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z617,Z4066,Z617,Z617⟩,(R u91 Z1426 91),Z2267,Z3418⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3712,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z793,(R Z4161 u127 127),Z793,Z793⟩,Z1654,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z290,Z3911,Z290,Z290⟩,Z989,Z1870,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z502,Z3991,Z502,Z502⟩,Z1180,Z2050,Z3158⟩,⟨⟨(R Z670 u69 69),Z4084,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1487 85),Z2332,Z3456⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3780,(R u65 Z128 65),(R u65 Z128 65)⟩,Z815,Z1729,Z2541⟩,⟨⟨Z369,Z3931,Z369,Z369⟩,Z1041,(R u37 Z1907 37),Z2804⟩,⟨⟨Z543,Z4013,Z543,Z543⟩,Z1219,Z2154,Z3309⟩,⟨⟨Z718,Z4104,Z718,Z718⟩,Z1525,Z2359,Z3522⟩⟩,⟨⟨⟨Z164,Z3860,Z164,Z164⟩,Z894,Z1775,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u65 Z434 65),Z3950,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1077 21),(R u37 Z1960 37),(R u120 Z2903 120)⟩,⟨⟨(R Z586 u28 28),Z4032,(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R Z1313 u25 25) u58 58),Z2250,Z3334⟩,⟨⟨Z752,Z4122,Z752,Z752⟩,Z1551,Z2378,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z761,Z4127,Z761,Z761⟩,Z1562,Z2385⟩,⟨⟨Z176,Z3866,Z176,Z176⟩,Z904,Z1800,Z2651⟩,⟨⟨Z460,Z3955,Z460,Z460⟩,(R u21 Z1085 21),(R u37 Z1974 37),(R u120 Z2909 120)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4038,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u91 Z1384 91),Z2255,Z3372⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z782,(R Z4147 u127 127),Z782,Z782⟩,(R (R Z1628 u28 28) u64 64),Z2415⟩,⟨⟨Z192,Z3899,Z192,Z192⟩,Z942,(R Z1843 u44 44),Z2681⟩,⟨⟨Z488,Z3975,Z488,Z488⟩,(R u21 Z1142 21),Z2026,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z647,Z4071,Z647,Z647⟩,Z1431,Z2273,Z3430⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3750,(R u1 Z99 1),(R u1 Z99 1)⟩,Z804,Z1659,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z308,Z3919,Z308,Z308⟩,(R Z1013 u28 28),(R u101 Z1889 101),Z2770⟩,⟨⟨Z509,Z3996,Z509,Z509⟩,Z1193,Z2055,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z694,Z4089,Z694,Z694⟩,Z1507,Z2342,Z3488⟩⟩,⟨⟨⟨Z146,Z3810,Z146,Z146⟩,Z820,Z1751,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z396,Z3937,Z396,Z396⟩,(R u21 Z1052 21),(R u37 Z1915 37),(R Z2829 u56 56)⟩,⟨⟨(R u91 Z548 91),Z4019,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u120 Z1224 120),Z2170,Z3319⟩,⟨⟨Z723,Z4109,Z723,Z723⟩,Z1536,Z2367,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z768,Z4133,Z768,Z768⟩,(R Z1579 u27 27),Z2389⟩,⟨⟨Z180,Z3875,Z180,Z180⟩,Z921,Z1810,Z2661⟩,⟨⟨Z469,Z3962,Z469,Z469⟩,(R u85 Z1107 85),(R u101 Z1995 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z606,Z4042,Z606,Z606⟩,(R (R u91 Z1392 91) u123 123),Z2259,Z3385⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3690,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z786,Z4152,Z786,Z786⟩,Z1635,(R Z2432 u127 127)⟩,⟨⟨(R Z270 u5 5),Z3904,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u91 Z967 91),Z1853,(R u120 Z2685 120)⟩,⟨⟨Z495,Z3981,Z495,Z495⟩,(R u85 Z1157 85),Z2042,Z3052⟩,⟨⟨Z654,Z4077,Z654,Z654⟩,Z1439,(R u37 Z2291 37),Z3436⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,Z808,(R u101 (R u65 Z1698 65) 101),Z2474⟩,⟨⟨Z334,Z3923,Z334,Z334⟩,Z1023,(R u101 Z1894 101),(R u120 Z2790 120)⟩,⟨⟨Z513,Z4000,Z513,Z513⟩,(R Z1205 u56 56),Z2117,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z699,Z4097,Z699,Z699⟩,Z1513,Z2346,Z3510⟩⟩,⟨⟨⟨Z152,Z3820,Z152,Z152⟩,Z824,Z1757,(R Z2590 u113 113)⟩,⟨⟨Z403,Z3942,Z403,Z403⟩,(R u85 Z1062 85),(R u101 Z1936 101),(R u120 Z2888 120)⟩,⟨⟨(R u91 Z555 91),Z4023,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u120 Z1228 120),Z2205,Z3324⟩,⟨⟨Z743,Z4114,Z743,Z743⟩,Z1540,Z2371,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z773,Z4138,Z773,Z773⟩,(R u91 Z1585 91),Z2398⟩,⟨⟨Z184,Z3880,Z184,Z184⟩,Z926,Z1818,(R Z2668 u56 56)⟩,⟨⟨Z474,Z3967,Z474,Z474⟩,(R u85 Z1112 85),(R u101 Z1999 101),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z614,Z4048,Z614,Z614⟩,(R u91 Z1423 91),Z2264,Z3412⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z790,Z4158,Z790,Z790⟩,Z1645,Z2439⟩,⟨⟨Z287,Z3908,Z287,Z287⟩,(R u91 Z980 91),Z1867,(R u120 Z2692 120)⟩,⟨⟨Z499,Z3987,Z499,Z499⟩,(R u85 Z1168 85),(R u120 Z2047 120),(R u122 Z3094 122)⟩,⟨⟨(R Z665 u69 69),Z4081,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u21 Z1455 21),(R (R Z2325 u105 105) u125 125),Z3446⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R u65 Z125 65),(R u65 Z125 65)⟩,Z812,Z1726,Z2485⟩,⟨⟨(R Z349 u69 69),Z3928,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1038,(R u101 (R Z1904 u69 69) 101),(R u120 Z2794 120)⟩,⟨⟨(R Z538 u27 27),Z4008,(R Z538 u27 27),(R Z538 u27 27)⟩,Z1216,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3306⟩,⟨⟨Z708,(R Z4101 u127 127),Z708,Z708⟩,Z1519,Z2354,Z3517⟩⟩,⟨⟨⟨Z159,Z3830,Z159,Z159⟩,(R u85 (R u65 Z862 65) 85),Z1763,Z2639⟩,⟨⟨(R u1 Z408 1),Z3947,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1069 85),Z1957,(R u120 Z2897 120)⟩,⟨⟨Z560,Z4027,Z560,Z560⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R Z2220 u105 105) u123 123),Z3328⟩,⟨⟨Z748,Z4118,Z748,Z748⟩,Z1546,Z2375,Z3599⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3658,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z778,Z4142,Z778,Z778⟩,(R Z1603 u127 127),Z2408⟩,⟨⟨Z188,Z3886,Z188,Z188⟩,Z932,(R Z1839 u44 44),Z2676⟩,⟨⟨Z479,Z3971,Z479,Z479⟩,(R u21 Z1131 21),Z2016,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z621,Z4067,Z621,Z621⟩,(R u91 Z1427 91),Z2268,Z3422⟩⟩,⟨⟨⟨Z87,Z3713,Z87,Z87⟩,⟨Z794,Z4165,Z794,Z794⟩,Z1655,(R Z2457 u44 44)⟩,⟨⟨Z291,Z3915,Z291,Z291⟩,Z1001,(R u37 Z1873 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z503,Z3992,Z503,Z503⟩,Z1182,(R u120 Z2051 120),Z3178⟩,⟨⟨Z671,Z4085,Z671,Z671⟩,(R (R Z1496 u89 89) u125 125),Z2335,Z3458⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3782,(R u65 Z129 65),(R u65 Z129 65)⟩,Z816,Z1732,Z2553⟩,⟨⟨Z372,Z3932,Z372,Z372⟩,(R u21 Z1044 21),(R u37 Z1908 37),Z2806⟩,⟨⟨(R u91 Z544 91),Z4014,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1220,(R u122 Z2155 122),(R u120 Z3310 120)⟩,⟨⟨Z719,Z4105,Z719,Z719⟩,Z1527,Z2361,Z3524⟩⟩,⟨⟨⟨Z172,Z3861,Z172,Z172⟩,Z896,Z1791,(R Z2645 u123 123)⟩,⟨⟨(R u65 Z437 65),Z3951,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1078 21),(R u37 Z1961 37),(R u120 Z2905 120)⟩,⟨⟨(R Z587 u44 44),(R Z4033 u127 127),(R Z587 u44 44),(R Z587 u44 44)⟩,(R (R Z1314 u28 28) u58 58),Z2251,Z3335⟩,⟨⟨Z753,(R Z4123 u127 127),Z753,Z753⟩,Z1553,Z2380,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3617,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z763,Z4130,Z763,Z763⟩,Z1563,Z2386⟩,⟨⟨Z177,Z3868,Z177,Z177⟩,Z906,Z1801,Z2655⟩,⟨⟨Z462,Z3958,Z462,Z462⟩,(R u85 Z1103 85),(R u101 Z1985 101),(R u120 Z2910 120)⟩,⟨⟨Z595,Z4039,Z595,Z595⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2256,Z3373⟩⟩,⟨⟨⟨Z61,Z3668,Z61,Z61⟩,⟨Z783,Z4148,Z783,Z783⟩,(R (R Z1629 u28 28) u64 64),Z2417⟩,⟨⟨Z193,Z3900,Z193,Z193⟩,Z943,(R Z1844 u44 44),Z2682⟩,⟨⟨Z489,Z3978,Z489,Z489⟩,(R u21 Z1143 21),Z2029,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z648,Z4072,Z648,Z648⟩,Z1432,Z2275,Z3432⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3752,(R u1 Z102 1),(R u1 Z102 1)⟩,Z805,(R u37 (R u1 Z1666 1) 37),Z2465⟩,⟨⟨Z309,Z3920,Z309,Z309⟩,(R Z1014 u28 28),(R u101 Z1890 101),Z2771⟩,⟨⟨Z510,Z3997,Z510,Z510⟩,Z1194,(R u120 Z2056 120),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z695,Z4090,Z695,Z695⟩,Z1510,Z2343,Z3491⟩⟩,⟨⟨⟨Z149,Z3813,Z149,Z149⟩,Z821,Z1752,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z400,Z3938,Z400,Z400⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1932 101),(R u120 Z2838 120)⟩,⟨⟨(R u91 Z550 91),Z4020,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1225,(R (R Z2192 u41 41) u44 44),Z3321⟩,⟨⟨Z724,Z4111,Z724,Z724⟩,Z1537,Z2368,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z770,Z4134,Z770,Z770⟩,(R u91 Z1580 91),Z2390⟩,⟨⟨Z181,Z3876,Z181,Z181⟩,Z922,Z1811,Z2662⟩,⟨⟨Z471,Z3963,Z471,Z471⟩,(R u85 Z1108 85),(R u101 Z1996 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z611,Z4043,Z611,Z611⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2260,Z3386⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z787,(R Z4153 u127 127),Z787,Z787⟩,Z1640,(R Z2434 u127 127)⟩,⟨⟨(R Z272 u5 5),Z3905,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u91 Z970 91),Z1862,(R u120 Z2686 120)⟩,⟨⟨Z496,Z3982,Z496,Z496⟩,(R u85 Z1159 85),(R u120 Z2043 120),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z656,(R Z4078 u127 127),Z656,Z656⟩,Z1440,(R u101 Z2304 101),Z3437⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R u65 Z116 65),(R u65 Z116 65)⟩,Z809,Z1712,Z2482⟩,⟨⟨Z335,Z3925,Z335,Z335⟩,Z1029,(R u101 Z1895 101),(R u120 Z2791 120)⟩,⟨⟨Z517,Z4001,Z517,Z517⟩,(R Z1206 u56 56),Z2135,(R u120 Z3301 120)⟩,⟨⟨Z700,Z4098,Z700,Z700⟩,Z1515,Z2348,Z3512⟩⟩,⟨⟨⟨Z155,Z3823,Z155,Z155⟩,Z825,Z1759,Z2594⟩,⟨⟨Z404,Z3943,Z404,Z404⟩,(R u85 Z1064 85),(R u101 Z1937 101),(R u120 Z2889 120)⟩,⟨⟨Z556,Z4024,Z556,Z556⟩,Z1229,Z2214,Z3325⟩,⟨⟨Z745,Z4115,Z745,Z745⟩,Z1541,Z2372,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3653,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z774,Z4139,Z774,Z774⟩,Z1587,Z2401⟩,⟨⟨Z185,Z3881,Z185,Z185⟩,Z928,Z1831,(R Z2672 u56 56)⟩,⟨⟨Z475,Z3968,Z475,Z475⟩,Z1128,(R u101 Z2000 101),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z615,(R Z4049 u127 127),Z615,Z615⟩,(R u91 Z1424 91),Z2265,Z3413⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z791,Z4159,Z791,Z791⟩,Z1646,Z2444⟩,⟨⟨Z288,Z3909,Z288,Z288⟩,(R u91 Z982 91),Z1868,Z2693⟩,⟨⟨Z500,Z3988,Z500,Z500⟩,(R u85 Z1170 85),Z2048,Z3097⟩,⟨⟨(R Z666 u69 69),Z4082,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1475 85),Z2329,Z3449⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3776,(R u65 Z126 65),(R u65 Z126 65)⟩,Z813,Z1727,Z2486⟩,⟨⟨(R Z352 u69 69),Z3929,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1039,Z1905,(R u120 Z2795 120)⟩,⟨⟨(R u91 Z541 91),Z4011,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u120 Z1217 120),(R (R Z2142 u41 41) u58 58),(R u120 Z3307 120)⟩,⟨⟨Z710,(R Z4102 u127 127),Z710,Z710⟩,Z1520,Z2356,Z3519⟩⟩,⟨⟨⟨Z160,Z3854,Z160,Z160⟩,(R u85 (R u65 Z868 65) 85),Z1765,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u1 Z411 1),Z3948,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 (R Z1075 u69 69) 85),Z1958,(R u120 Z2901 120)⟩,⟨⟨Z565,Z4028,Z565,Z565⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R Z2221 u123 123),Z3331⟩,⟨⟨Z749,Z4119,Z749,Z749⟩,Z1547,Z2376,Z3602⟩⟩⟩,⟨⟨⟨⟨Z35,Z3660,Z35,Z35⟩,⟨Z779,Z4143,Z779,Z779⟩,Z1606,Z2409⟩,⟨⟨Z189,Z3895,Z189,Z189⟩,Z933,(R Z1840 u44 44),(R u120 Z2678 120)⟩,⟨⟨Z481,Z3972,Z481,Z481⟩,(R u21 Z1132 21),Z2018,(R u122 Z2998 122)⟩,⟨⟨Z622,Z4068,Z622,Z622⟩,(R u91 Z1428 91),Z2269,Z3425⟩⟩,⟨⟨⟨Z88,Z3715,Z88,Z88⟩,⟨Z795,(R Z4166 u127 127),Z795,Z795⟩,Z1656,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z293,Z3916,Z293,Z293⟩,Z1008,(R u37 Z1874 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z505,Z3993,Z505,Z505⟩,Z1187,Z2052,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z678,Z4086,Z678,Z678⟩,Z1500,Z2339,Z3460⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3783,(R u65 Z130 65),(R u65 Z130 65)⟩,Z817,Z1734,Z2554⟩,⟨⟨Z375,Z3933,Z375,Z375⟩,(R u21 Z1046 21),(R u37 Z1910 37),Z2823⟩,⟨⟨Z545,(R Z4015 u127 127),Z545,Z545⟩,(R u120 Z1221 120),Z2158,(R Z3313 u127 127)⟩,⟨⟨Z720,Z4106,Z720,Z720⟩,Z1529,Z2362,Z3525⟩⟩,⟨⟨⟨Z173,Z3862,Z173,Z173⟩,Z898,Z1796,Z2647⟩,⟨⟨(R u65 Z443 65),Z3952,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1080 21),(R u37 Z1962 37),(R u120 Z2906 120)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4035,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R Z1335 u89 89),Z2252,Z3337⟩,⟨⟨Z754,Z4124,Z754,Z754⟩,Z1556,Z2381,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3618,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z764,Z4131,Z764,Z764⟩,Z1573,Z2387⟩,⟨⟨Z178,Z3873,Z178,Z178⟩,Z908,Z1808,Z2656⟩,⟨⟨Z463,Z3959,Z463,Z463⟩,(R u85 Z1104 85),(R u101 Z1986 101),(R u120 Z2911 120)⟩,⟨⟨Z600,Z4040,Z600,Z600⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2257,Z3375⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z784,Z4149,Z784,Z784⟩,(R (R Z1631 u28 28) u64 64),Z2421⟩,⟨⟨Z258,Z3901,Z258,Z258⟩,Z946,Z1848,Z2683⟩,⟨⟨Z491,Z3979,Z491,Z491⟩,(R u21 Z1145 21),(R Z2034 u56 56),(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z650,Z4073,Z650,Z650⟩,Z1437,Z2276,Z3433⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R u1 Z103 1),(R u1 Z103 1)⟩,Z806,(R u37 (R u1 Z1672 1) 37),Z2468⟩,⟨⟨(R Z323 u5 5),Z3921,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1015 u28 28),(R u101 Z1891 101),(R Z2776 u56 56)⟩,⟨⟨Z511,Z3998,Z511,Z511⟩,Z1196,(R u120 Z2057 120),Z3199⟩,⟨⟨Z697,Z4091,Z697,Z697⟩,Z1511,Z2344,Z3500⟩⟩,⟨⟨⟨Z150,Z3816,Z150,Z150⟩,Z822,Z1753,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z401,(R Z3939 u127 127),Z401,Z401⟩,(R u85 Z1060 85),(R u101 Z1933 101),(R u120 Z2839 120)⟩,⟨⟨Z551,Z4021,Z551,Z551⟩,(R u120 Z1226 120),Z2201,Z3322⟩,⟨⟨Z735,Z4112,Z735,Z735⟩,Z1538,Z2369,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z771,Z4135,Z771,Z771⟩,Z1582,Z2391⟩,⟨⟨Z182,Z3878,Z182,Z182⟩,Z923,Z1813,Z2663⟩,⟨⟨Z472,Z3964,Z472,Z472⟩,(R u85 Z1109 85),(R u101 Z1997 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z612,Z4044,Z612,Z612⟩,(R u91 Z1421 91),Z2262,Z3395⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3692,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z788,Z4156,Z788,Z788⟩,Z1642,Z2435⟩,⟨⟨Z284,Z3906,Z284,Z284⟩,(R u91 Z971 91),Z1865,(R u120 Z2690 120)⟩,⟨⟨Z497,Z3983,Z497,Z497⟩,(R u85 Z1166 85),(R u120 Z2045 120),(R u122 Z3090 122)⟩,⟨⟨Z660,Z4079,Z660,Z660⟩,Z1446,(R u101 Z2311 101),Z3439⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R u65 Z117 65),(R u65 Z117 65)⟩,Z810,Z1723,Z2483⟩,⟨⟨Z343,Z3926,Z343,Z343⟩,Z1036,(R u101 Z1896 101),(R u120 Z2792 120)⟩,⟨⟨Z519,Z4002,Z519,Z519⟩,Z1213,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u120 Z3304 120)⟩,⟨⟨Z701,Z4099,Z701,Z701⟩,Z1516,Z2349,Z3514⟩⟩,⟨⟨⟨Z156,Z3824,Z156,Z156⟩,(R u21 (R u1 Z836 1) 21),Z1761,Z2627⟩,⟨⟨Z405,Z3944,Z405,Z405⟩,(R u85 Z1066 85),(R u101 Z1938 101),(R u120 Z2893 120)⟩,⟨⟨(R u91 Z557 91),Z4025,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1288,(R (R Z2217 u105 105) u123 123),Z3326⟩,⟨⟨Z746,Z4116,Z746,Z746⟩,Z1542,Z2373,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3654,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z775,(R Z4140 u127 127),Z775,Z775⟩,(R u91 Z1591 91),Z2402⟩,⟨⟨Z186,Z3882,Z186,Z186⟩,Z930,Z1834,(R u120 Z2674 120)⟩,⟨⟨Z476,Z3969,Z476,Z476⟩,Z1129,Z2009,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z616,Z4065,Z616,Z616⟩,(R u91 Z1425 91),Z2266,Z3417⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z792,(R Z4160 u127 127),Z792,Z792⟩,Z1653,Z2450⟩,⟨⟨Z289,Z3910,Z289,Z289⟩,Z985,Z1869,Z2697⟩,⟨⟨Z501,Z3989,Z501,Z501⟩,(R u85 Z1171 85),(R u120 Z2049 120),(R Z3103 u123 123)⟩,⟨⟨(R Z668 u69 69),Z4083,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u85 Z1481 85),Z2330,Z3454⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3778,(R u65 Z127 65),(R u65 Z127 65)⟩,Z814,Z1728,Z2487⟩,⟨⟨Z353,Z3930,Z353,Z353⟩,Z1040,(R u37 Z1906 37),Z2799⟩,⟨⟨Z542,Z4012,Z542,Z542⟩,(R u120 Z1218 120),(R (R Z2143 u44 44) u58 58),(R u120 Z3308 120)⟩,⟨⟨Z712,Z4103,Z712,Z712⟩,Z1521,Z2358,Z3521⟩⟩,⟨⟨⟨Z161,Z3859,Z161,Z161⟩,Z883,Z1774,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z417 1),Z3949,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1076,(R u37 Z1959 37),(R u120 Z2902 120)⟩,⟨⟨Z576,Z4031,Z576,Z576⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z2222 u105 105) u123 123),Z3333⟩,⟨⟨Z751,Z4121,Z751,Z751⟩,Z1548,Z2377,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3661,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z780,Z4145,Z780,Z780⟩,Z1608,Z2412⟩,⟨⟨Z190,Z3896,Z190,Z190⟩,Z934,Z1841,(R u120 Z2679 120)⟩,⟨⟨Z484,Z3973,Z484,Z484⟩,(R u21 Z1133 21),Z2020,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨(R Z643 u5 5),Z4069,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u91 Z1429 91),Z2270,Z3427⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3716,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z796,(R Z4167 u127 127),Z796,Z796⟩,Z1657,(R Z2459 u64 64)⟩,⟨⟨(R Z296 u69 69),(R Z3917 u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1010 u28 28),(R u37 Z1880 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z507,Z3994,Z507,Z507⟩,Z1188,(R u120 Z2053 120),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z688,Z4087,Z688,Z688⟩,Z1501,Z2340,Z3463⟩⟩,⟨⟨⟨Z139,Z3795,Z139,Z139⟩,Z818,Z1749,Z2560⟩,⟨⟨Z378,Z3934,Z378,Z378⟩,(R u21 Z1049 21),(R u37 Z1911 37),Z2824⟩,⟨⟨(R u91 Z546 91),(R Z4016 u127 127),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1222,(R u122 Z2160 122),Z3317⟩,⟨⟨Z721,Z4107,Z721,Z721⟩,Z1530,Z2365,Z3545⟩⟩,⟨⟨⟨Z174,Z3863,Z174,Z174⟩,Z899,Z1797,Z2649⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3953,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u21 Z1081 21),(R u37 Z1969 37),(R u120 Z2907 120)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4036,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u91 Z1373 91),Z2253,Z3339⟩,⟨⟨Z757,Z4125,Z757,Z757⟩,Z1557,Z2382,Z3614⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
