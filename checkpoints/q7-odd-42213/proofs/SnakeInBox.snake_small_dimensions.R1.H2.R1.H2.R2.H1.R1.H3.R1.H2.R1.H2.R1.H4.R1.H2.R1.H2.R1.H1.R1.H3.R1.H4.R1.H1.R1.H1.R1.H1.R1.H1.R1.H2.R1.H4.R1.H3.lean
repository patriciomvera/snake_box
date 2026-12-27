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
private def s2755665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 57349) (lf 57349)) (lf 53328528777241) (lf 1581121) (lf 53332689952801)) (node (node (lf 40133852274697) (lf 3539325) (lf 40133852274697) (lf 40133852274697)) (lf 15503532199) (lf 12101532530700077023240) (lf 909419)) (node (node (lf 46730922074131) (lf 126454441230366) (lf 46730922074131) (lf 46730922074131)) (lf 12819226791) (lf 14966972559) (lf 208915598770236)) (node (node (lf 7969822190145161576596) (lf 12885778496) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9150449853405299277976) (lf 9150593986187708924056) (lf 3375385))) (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (lf 123708011454623) (lf 1597507) (lf 1876069)) (node (node (lf 110511187435657) (lf 126453501706256) (lf 110511187435657) (lf 110511187435657)) (lf 128104984289447) (lf 647245) (lf 1648378493627121710)) (node (node (lf 99516339626131) (lf 13423108168) (lf 99516339626131) (lf 99516339626131)) (lf 11215908654132681342992) (lf 14027448465) (lf 17249050817)) (node (node (lf 981886983952621714) (lf 1597547) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723839311925) (lf 53332555767837) (lf 3309861))) (node (node (node (lf 13221666949) (lf 3490145) (lf 13221666949) (lf 13221666949)) (lf 303139) (lf 117111747322053) (lf 130857454854342)) (node (node (lf 918828891648401540) (lf 125354526933016) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532077) (lf 1679437) (lf 17248886961)) (node (node (lf 1252017190627065862) (lf 98967321215016) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 169328817643556) (lf 186922681532436) (lf 3195139)) (node (node (lf 8117414157133615890572) (lf 126458065109076) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557073053) (lf 139103322218701) (lf 3178801))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (lf 125905692598437) (lf 12027736546106338197510) (lf 15638257893)) (node (node (lf 6493974569610265067656) (lf 123155772080156) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992677) (lf 15906480269) (lf 1876181)) (node (node (lf 1237127) (lf 109963242962996) (lf 1237127) (lf 1237127)) (lf 12953526453) (lf 14564368585) (lf 3195149)) (node (node (lf 122608365592719) (lf 15435915366) (lf 122608365592719) (lf 122608365592719)) (lf 12953575611) (lf 123710025195679) (lf 3350935)))) (node (node (node (node (lf 286727) (lf 3195211) (lf 286727) (lf 286727)) (lf 35736342700049) (lf 1441187619047702576) (lf 1585320401457348640)) (node (node (lf 92918464454791) (lf 86871082516496) (lf 92918464454791) (lf 92918464454791)) (lf 8486285992611741450374) (lf 119311039013063) (lf 68726792429645)) (node (node (lf 29139004497941) (lf 138549069316126) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 53331750412361) (lf 17249050845)) (node (node (lf 17044376608787) (lf 13422362691) (lf 17044376608787) (lf 17044376608787)) (lf 4228341787) (lf 1558297154291458074) (lf 3490073))) (node (node (node (lf 1409392645) (lf 3391835) (lf 1409392645) (lf 1409392645)) (lf 106113677893777) (lf 1630403) (lf 1603340847951945796)) (node (node (lf 7379454317793297612932) (lf 85772107743256) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8560081976655523119240) (lf 876623) (lf 1958095)) (node (node (lf 117108525703317) (lf 15033720928) (lf 117108525703317) (lf 117108525703317)) (lf 11879702673) (lf 15101206733) (lf 2105569)) (node (node (lf 85837127663781805736280084) (lf 16912449603) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570810925) (lf 68725718556749) (lf 3260711))) (node (node (node (lf 1543577607) (lf 3424613) (lf 1543577607) (lf 1543577607)) (lf 1351717) (lf 117111478853765) (lf 130857387475110)) (node (node (lf 9961593105863934074886) (lf 136349643374616) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1925307) (lf 5436448781) (lf 1153052362330144944)) (node (node (lf 87421443301511) (lf 109962437656616) (lf 87421443301511) (lf 87421443301511)) (lf 1387141674136010772) (lf 14564368533) (lf 3285391)) (node (node (lf 52228882882575) (lf 138552693194836) (lf 52228882882575) (lf 52228882882575)) (lf 139100905971869) (lf 121510330736797) (lf 3326257))) (node (node (node (lf 13355901063) (lf 3408249) (lf 13355901063) (lf 13355901063)) (lf 99517413499013) (lf 127007083520135) (lf 15638257833)) (node (node (lf 7674638256168252850312) (lf 136349911810076) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906349229) (lf 7449747535) (lf 2039929)) (node (node (lf 10330320810210796666888) (lf 126455917625396) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12953526441) (lf 16711950553) (lf 3244303)) (node (node (lf 1318945) (lf 16643981419) (lf 1318945) (lf 1318945)) (lf 12953575583) (lf 15101321423) (lf 3506497)))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 1335429) (lf 1335429)) (lf 88521357631641) (lf 1441187618913386528) (lf 141302345474265)) (node (node (lf 110512261111943) (lf 98965710602256) (lf 110512261111943) (lf 110512261111943)) (lf 57727649128485) (lf 119310502109321) (lf 16980484325)) (node (node (lf 46732801155093) (lf 12080930868) (lf 46732801155093) (lf 46732801155093)) (lf 35737416622121) (lf 53331750395921) (lf 16040845503)) (node (node (lf 10404369013426366930962) (lf 15033172035) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 104466222637210) (lf 122060556427418) (lf 3293467))) (node (node (node (lf 4630683653) (lf 3162463) (lf 4630683653) (lf 4630683653)) (lf 123705863905425) (lf 55531042054213) (lf 13134568226422339960868)) (node (node (lf 95117487743109) (lf 92369177608216) (lf 95117487743109) (lf 95117487743109)) (lf 385069) (lf 1794253) (lf 17248936173)) (node (node (lf 99516339626117) (lf 15436374118) (lf 99516339626117) (lf 99516339626117)) (lf 12953460909) (lf 123709085524113) (lf 17249050849)) (node (node (lf 86322065875085) (lf 125357748158536) (lf 86322065875085) (lf 86322065875085)) (lf 106115557187765) (lf 139103322218715) (lf 3506473))) (node (node (node (lf 2617434119) (lf 3359079) (lf 2617434119) (lf 2617434119)) (lf 55528894308389) (lf 7822338331541218279556) (lf 57731273498665)) (node (node (lf 113810124972175) (lf 10940022812) (lf 113810124972175) (lf 113810124972175)) (lf 4094042157) (lf 7315496973) (lf 1153051262549885104)) (node (node (lf 10268893319) (lf 126455112319016) (lf 10268893319) (lf 10268893319)) (lf 12819308695) (lf 14564253847) (lf 3350935)) (node (node (lf 86441664369572614550798358) (lf 15772418144) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9298010295745849426076) (lf 9298154428528259072156) (lf 3506485))) (node (node (node (lf 22541129293831) (lf 3506553) (lf 22541129293831) (lf 22541129293831)) (lf 8412490009117514285188) (lf 1646665) (lf 15638241449)) (node (node (lf 1812111379) (lf 98966650126366) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 14027448519) (lf 16712016057)) (node (node (lf 1261025489527668744) (lf 138550545711156) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 16711622825) (lf 16711884953) (lf 3178773)) (node (node (lf 53328528793629) (lf 138555109113976) (lf 53328528793629) (lf 53328528793629)) (lf 12953575583) (lf 14967070879) (lf 3195205)))) (node (node (node (node (lf 1597575) (lf 3260753) (lf 1597575) (lf 1597575)) (lf 88521357598865) (lf 9445602264933595545760) (lf 9445746397716005191840)) (node (node (lf 92919001325701) (lf 109960827043856) (lf 92919001325701) (lf 92919001325701)) (lf 10920940892388331929608) (lf 8560226109437932765320) (lf 16980484269)) (node (node (lf 83418980840616371454885892) (lf 1597475) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 26941055115281) (lf 123709085573321) (lf 140753462083774)) (node (node (lf 102814874558611) (lf 15435874371) (lf 102814874558611) (lf 102814874558611)) (lf 68723570860085) (lf 53332555816989) (lf 3359007))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (lf 8264866511433774596240) (lf 55531042021381) (lf 131407277777095)) (node (node (lf 112711552868493) (lf 13087473688) (lf 112711552868493) (lf 112711552868493)) (lf 876591) (lf 1925327) (lf 17248936113)) (node (node (lf 1237015) (lf 16643981347) (lf 1237015) (lf 1237015)) (lf 12953460881) (lf 1744981) (lf 141303956119745)) (node (node (lf 8117288054694580748428) (lf 136352864600136) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100906021021) (lf 139103053766813) (lf 3244331))) (node (node (node (lf 9597689991) (lf 3244397) (lf 9597689991) (lf 9597689991)) (lf 88255274378863047984037892) (lf 1630279) (lf 66527500738633)) (node (node (lf 44533509398541) (lf 10469531676) (lf 44533509398541) (lf 44533509398541)) (lf 7315234829) (lf 14832738501) (lf 2039989)) (node (node (lf 1237139) (lf 138549740404776) (lf 1237139) (lf 1237139)) (lf 12752191638) (lf 14497136790) (lf 3514795)) (node (node (lf 105014166282395) (lf 15301697636) (lf 105014166282395) (lf 105014166282395)) (lf 1432179870104240174) (lf 53332689936415) (lf 3277117))) (node (node (node (lf 22541666164741) (lf 3391869) (lf 22541666164741) (lf 22541666164741)) (lf 56627600613383) (lf 57729796874249) (lf 136904835670185)) (node (node (lf 84672462880915) (lf 109961766567966) (lf 84672462880915) (lf 84672462880915)) (lf 4228243495) (lf 14966972615) (lf 1153058409375531192)) (node (node (lf 119307280490633) (lf 116561118134336) (lf 119307280490633) (lf 119307280490633)) (lf 106115288604825) (lf 136904298930377) (lf 3162391)) (node (lf 35736342749201) (lf 12819226783) (lf 14966972575) (lf 3162439))))) (node (node (node (node (node (lf 155653) (lf 3490121) (lf 155653) (lf 155653)) (lf 35736342732817) (lf 35738356260913) (lf 53332555735073)) (node (node (lf 40134926016521) (lf 3383707) (lf 40134926016521) (lf 40134926016521)) (lf 11745419399) (lf 12101532530700077006856) (lf 1941739)) (node (node (lf 29139004465171) (lf 10604077086) (lf 29139004465171) (lf 29139004465171)) (lf 11745419407) (lf 16040714383) (lf 208915598639164)) (node (node (lf 7969822186296669536392) (lf 15772155968) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1531963) (lf 1794139) (lf 3408153))) (node (node (node (lf 1409359877) (lf 3473749) (lf 1409359877) (lf 1409359877)) (lf 88521223381137) (lf 565315) (lf 59930430971973)) (node (node (lf 110512261177481) (lf 15771762704) (lf 110512261177481) (lf 110512261177481)) (lf 101716168319113) (lf 630851) (lf 1958119)) (node (node (lf 117108525670547) (lf 14227767331) (lf 117108525670547) (lf 117108525670547)) (lf 11879702697) (lf 123709085556937) (lf 2105593)) (node (node (lf 1286173) (lf 1925315) (lf 1286173) (lf 1286173)) (lf 35738221912093) (lf 68725987057741) (lf 3162407))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (lf 319523) (lf 125907840344261) (lf 130857454854310)) (node (node (lf 17043571204103) (lf 126454038577176) (lf 17043571204103) (lf 17043571204103)) (lf 1925293) (lf 5436448837) (lf 15638077617)) (node (node (lf 87421443301523) (lf 105564391079976) (lf 87421443301523) (lf 87421443301523)) (lf 169328817643540) (lf 1531274456545656852) (lf 3227907)) (node (node (lf 1302559) (lf 14227955796) (lf 1302559) (lf 1302559)) (lf 139101174472877) (lf 123709890863261) (lf 3211569))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (lf 99517145063557) (lf 13893181639) (lf 128108608659657)) (node (node (lf 7674566190327676371080) (lf 125354795368476) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11611185293) (lf 8707854109071898083468) (lf 1876149)) (node (node (lf 1253401) (lf 116560312827956) (lf 1253401) (lf 1253401)) (lf 12416622761) (lf 16711885013) (lf 3293453)) (node (node (lf 8191075032088930599054) (lf 15772467302) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115691405471) (lf 15101321423) (lf 3408193)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 53328528744465) (lf 1441187619047702560) (lf 12986944728738600452128)) (node (node (lf 110510650499207) (lf 9663963152) (lf 110510650499207) (lf 110510650499207)) (lf 1384489) (lf 128107132035271) (lf 68726792429613)) (node (node (lf 46731190542357) (lf 11274616867) (lf 46731190542357) (lf 46731190542357)) (lf 16040452239) (lf 44535523123217) (lf 1153060608667254972)) (node (node (lf 32437673631771) (lf 13423370312) (lf 32437673631771) (lf 32437673631771)) (lf 12819341499) (lf 14967087323) (lf 3522841))) (node (node (node (lf 2483134469) (lf 3244381) (lf 2483134469) (lf 2483134469)) (lf 123705863938193) (lf 1613893) (lf 1603340847951945764)) (node (node (lf 9887797121270329483268) (lf 86871619387416) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8560118005452542083208) (lf 12175328519692063703106) (lf 1958063)) (node (node (lf 99516071190661) (lf 15301640227) (lf 99516071190661) (lf 99516071190661)) (lf 97318390276241) (lf 123709085556881) (lf 2105537)) (node (node (lf 85837127663781805736280076) (lf 16913031292) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723570810909) (lf 68725718556701) (lf 3408169))) (node (node (node (lf 2617319431) (lf 3457381) (lf 2617319431) (lf 2617319431)) (lf 29140078370853) (lf 125907571875973) (lf 1908841)) (node (node (lf 87420906365063) (lf 138548666662936) (lf 87420906365063) (lf 87420906365063)) (lf 1053944579064430754) (lf 6241755205) (lf 1071986469257216176)) (node (node (lf 10671562903) (lf 116559507521576) (lf 10671562903) (lf 10671562903)) (lf 12685090997) (lf 990910679573102740) (lf 3293443)) (node (node (lf 52231030431767) (lf 125359358771296) (lf 52231030431767) (lf 52231030431767)) (lf 139100905906333) (lf 139103053652125) (lf 3391797))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (lf 125906229502117) (lf 15503843527) (lf 128108608430249)) (node (node (lf 7674638256168252833928) (lf 138548935098396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906218125) (lf 5436465167) (lf 25233924200)) (node (node (lf 1261025489527685140) (lf 12080472116) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12953526425) (lf 15101272217) (lf 3260687)) (node (node (lf 18144022470681) (lf 16644923512) (lf 18144022470681) (lf 18144022470681)) (lf 1581247) (lf 15101321375) (lf 3522881)))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 1597573) (lf 1597573)) (lf 88521357631633) (lf 106115691389089) (lf 141302345474257)) (node (node (lf 84122371432581) (lf 105562780467216) (lf 84122371432581) (lf 84122371432581)) (lf 57727649128457) (lf 119311039013001) (lf 15906676941)) (node (node (lf 29139004465157) (lf 12885426211) (lf 29139004465157) (lf 29139004465157)) (lf 26941189333009) (lf 53331750363153) (lf 17181819102)) (node (node (lf 87421711769747) (lf 15033983072) (lf 87421711769747) (lf 87421711769747)) (lf 1548349) (lf 1810525) (lf 3440925))) (node (node (node (lf 4630814725) (lf 3211615) (lf 4630814725) (lf 4630814725)) (lf 123708011454617) (lf 46734143692805) (lf 1062977070777794724)) (node (node (lf 112709673787525) (lf 98966247473176) (lf 112709673787525) (lf 112709673787525)) (lf 483373) (lf 1925325) (lf 16040960209)) (node (node (lf 117108525670533) (lf 1925155) (lf 117108525670533) (lf 117108525670533)) (lf 11879686289) (lf 14027399313) (lf 17249050817)) (node (node (lf 121506572230805) (lf 126457259802696) (lf 121506572230805) (lf 121506572230805)) (lf 106115557187741) (lf 123709890977949) (lf 3522857))) (node (node (node (lf 4764917767) (lf 3408231) (lf 4764917767) (lf 4764917767)) (lf 55528088969221) (lf 8412634141899923931268) (lf 66527500755017)) (node (node (lf 96217938911367) (lf 92369446043676) (lf 96217938911367) (lf 96217938911367)) (lf 7315267629) (lf 14027432133) (lf 2072825)) (node (node (lf 1253527) (lf 11275165736) (lf 1253527) (lf 1253527)) (lf 12416508055) (lf 14966907031) (lf 3416479)) (node (node (lf 86441664369572614550798350) (lf 136354475212896) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1564735) (lf 9298167940976408625308) (lf 3522869))) (node (node (node (lf 22541666164743) (lf 3539321) (lf 22541666164743) (lf 22541666164743)) (lf 8412526040113556504708) (lf 44535120453641) (lf 16712016073)) (node (node (lf 1812127763) (lf 105563719991326) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 14966989007) (lf 16711884985)) (node (node (lf 84122774184073) (lf 12885450816) (lf 84122774184073) (lf 84122774184073)) (lf 16711622809) (lf 123709622493385) (lf 3195157)) (node (lf 18144022437905) (lf 12819325087) (lf 1827023) (lf 3227973)))) (node (node (node (node (lf 1335443) (lf 3293521) (lf 1335443) (lf 1335443)) (lf 106113677910169) (lf 9445602264933595480224) (lf 9445746397716005126304)) (node (node (lf 110511187370117) (lf 116557896908816) (lf 110511187370117) (lf 110511187370117)) (lf 10920940892388331913224) (lf 8560262138234951729288) (lf 15906480301)) (node (node (lf 86321931657363) (lf 1335363) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605713) (lf 14027448521) (lf 15973728446)) (node (node (lf 120407060603027) (lf 15436636262) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860061) (lf 68725718605909) (lf 3522847))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (lf 8265006124671624773776) (lf 97926090784102505085681668) (lf 131407277777063)) (node (node (lf 95118293049477) (lf 109961363914776) (lf 95118293049477) (lf 95118293049477)) (lf 10994736881380318609442) (lf 1794243) (lf 17248919785)) (node (node (lf 17044108140563) (lf 16644333688) (lf 17044108140563) (lf 17044108140563)) (lf 7084346957107568115856) (lf 51132995510293) (lf 17248821441)) (node (node (lf 8117414157133615939732) (lf 138551887888456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557138605) (lf 123709890928845) (lf 3260715))) (node (node (node (lf 10134560903) (lf 3309933) (lf 10134560903) (lf 10134560903)) (lf 88255274414894044026257412) (lf 56630151028807) (lf 66527500738601)) (node (node (lf 82209907356971112272592904) (lf 13087506460) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11879686309) (lf 15906480325) (lf 2072805)) (node (node (lf 10671546503) (lf 105565196386356) (lf 10671546503) (lf 10671546503)) (lf 12349390998) (lf 122060287819926) (lf 3547567)) (node (node (lf 105014032031887) (lf 15772450916) (lf 105014032031887) (lf 105014032031887)) (lf 1432179870104240158) (lf 1576312102422429726) (lf 3211583))) (node (node (node (lf 40133852209157) (lf 3416479) (lf 40133852209157) (lf 40133852209157)) (lf 10847144907794593103878) (lf 12101532530700077023300) (lf 9150634525732254580904)) (node (node (lf 1220629) (lf 116558836432926) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 16040714439) (lf 2072701)) (node (node (lf 119309428007049) (lf 123158187999296) (lf 119309428007049) (lf 119309428007049)) (lf 136902151184553) (lf 123709622395033) (lf 3227927)) (node (lf 53328528793617) (lf 1564847) (lf 1843297) (lf 3342663))))) (node (node (node (node (node (lf 286725) (lf 3539273) (lf 286725) (lf 286725)) (lf 53328528777233) (lf 35738356162593) (lf 1585320401457348688)) (node (node (lf 40134926082057) (lf 83572547584016) (lf 40134926082057) (lf 40134926082057)) (lf 15503581351) (lf 128106595147973) (lf 1958123)) (node (node (lf 46731190509587) (lf 15771877406) (lf 46731190509587) (lf 46731190509587)) (lf 16040452263) (lf 8781650092566125265038) (lf 1711436585126035516)) (node (node (lf 7969822190145161576584) (lf 136352327729216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4228358203) (lf 6376104027) (lf 3424537))) (node (node (node (lf 2483101701) (lf 3490133) (lf 2483101701) (lf 2483101701)) (lf 106113677893785) (lf 581699) (lf 59930430971941)) (node (node (lf 110512261243017) (lf 136349106503696) (lf 110512261243017) (lf 110512261243017)) (lf 6789194545579406164104) (lf 745549) (lf 16040911055)) (node (node (lf 86321931657349) (lf 14228414548) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783057) (lf 14027432137) (lf 17249018081)) (node (node (lf 51129237020685) (lf 16643981379) (lf 51129237020685) (lf 51129237020685)) (lf 68723839311917) (lf 53332555702301) (lf 3211559))) (node (node (node (lf 7231862348606289805445) (lf 3539297) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1351843) (lf 112713432342661) (lf 127558852591782)) (node (node (lf 25840603766799) (lf 10201423896) (lf 25840603766799) (lf 25840603766799)) (lf 1532079) (lf 6241787981) (lf 17248690353)) (node (node (lf 10268893331) (lf 11274838056) (lf 10268893331) (lf 10268893331)) (lf 169328347742228) (lf 1531274456545656852) (lf 3252619)) (node (node (lf 52231030448159) (lf 15772319828) (lf 52231030448159) (lf 52231030448159)) (lf 139101174472861) (lf 139103322218653) (lf 3244337))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (lf 125906229469349) (lf 15503794375) (lf 16712016103)) (node (node (lf 7674638247921714299016) (lf 126454307012636) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906218149) (lf 5436465223) (lf 1745077)) (node (node (lf 18143619768341) (lf 123157382692916) (lf 18143619768341) (lf 18143619768341)) (lf 12416622745) (lf 14564368537) (lf 3326221)) (node (node (lf 8191210140627843104918) (lf 136354877866086) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12953575611) (lf 1843423) (lf 3440961)))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 1106053) (lf 1106053)) (lf 53330676293657) (lf 11806208975238779502624) (lf 1585320401457250336)) (node (node (lf 92919001325703) (lf 10939924496) (lf 92919001325703) (lf 92919001325703)) (lf 26940786663433) (lf 128106595147913) (lf 13429720636300764741676)) (node (node (lf 29138736029701) (lf 11275624488) (lf 29138736029701) (lf 29138736029701)) (lf 8781505959783715618958) (lf 53331750412305) (lf 17248936127)) (node (node (lf 50029859676187) (lf 14227767363) (lf 50029859676187) (lf 50029859676187)) (lf 12685107355) (lf 14832853147) (lf 3244315))) (node (node (node (lf 4630618117) (lf 3277149) (lf 4630618117) (lf 4630618117)) (lf 123708011454621) (lf 46734412161093) (lf 1603338648727093284)) (node (node (lf 9887797121271134789636) (lf 10200834072) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8560118009301034123400) (lf 1695949) (lf 16040911055)) (node (node (lf 117108257235077) (lf 15302156388) (lf 117108257235077) (lf 117108257235077)) (lf 11879686313) (lf 14027432081) (lf 17248821441)) (node (node (lf 85837127663781805736230924) (lf 116561655005256) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 95507501207548606221221916) (lf 105181121517887267174711324) (lf 3424553))) (node (node (node (lf 4764803079) (lf 3506533) (lf 4764803079) (lf 4764803079)) (lf 55528357437477) (lf 125908377247941) (lf 66527500755045)) (node (node (lf 113809185431687) (lf 86871887822876) (lf 113809185431687) (lf 113809185431687)) (lf 1417261) (lf 7315497029) (lf 1153052362329948336)) (node (node (lf 10671562903) (lf 123156577386536) (lf 10671562903) (lf 10671562903)) (lf 846777897163456660) (lf 14967054535) (lf 3318163)) (node (node (lf 86440483642843358226989070) (lf 126458870415456) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 9298023808194401697964) (lf 9298167940976811344076) (lf 3424565))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125905692565637) (lf 15503777927) (lf 16712016101)) (node (node (lf 1204243) (lf 10940039198) (lf 1204243) (lf 1204243)) (lf 8707709976289488437388) (lf 6375989319) (lf 17249018041)) (node (node (lf 1261021641035644936) (lf 15772057652) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 16711688377) (lf 16711885001) (lf 3490065)) (node (node (lf 18144022470673) (lf 16912449643) (lf 18144022470673) (lf 18144022470673)) (lf 106115691307167) (lf 1827035) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (lf 106113677910173) (lf 7121298999747529801888) (lf 9445746397716005191888)) (node (node (lf 92918464454789) (lf 9664225296) (lf 92918464454789) (lf 92918464454789)) (lf 10920940892388331929636) (lf 8560262142083443769540) (lf 15906676909)) (node (node (lf 46732801187861) (lf 12886237248) (lf 46732801187861) (lf 46732801187861)) (lf 35737416622097) (lf 12396576851988690042896) (lf 17181819070)) (node (node (lf 102815008792731) (lf 15301640259) (lf 102815008792731) (lf 102815008792731)) (lf 35738222026805) (lf 53332555817045) (lf 3490077))) (node (node (node (lf 78582687194285503361908741) (lf 3277151) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 123708011454609) (lf 55530236715013) (lf 1892455)) (node (node (lf 95118293082253) (lf 105563317338136) (lf 95118293082253) (lf 95118293082253)) (lf 385059) (lf 1695939) (lf 16040927409)) (node (node (lf 6641530511650192507012) (lf 1335403) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953460905) (lf 15101206673) (lf 17249018081)) (node (node (lf 121506572230797) (lf 13422649416) (lf 121506572230797) (lf 121506572230797)) (lf 139101174472891) (lf 139103053766869) (lf 3162411))) (node (node (node (lf 4765048839) (lf 3178861) (lf 4765048839) (lf 4765048839)) (lf 55528894275589) (lf 8412670170696942895236) (lf 66527500754985)) (node (node (lf 927837191354310790) (lf 98966515908636) (lf 927837191354310790) (lf 927837191354310790)) (lf 7315234853) (lf 14832771277) (lf 2040037)) (node (node (lf 10671546515) (lf 15771959336) (lf 10671546515) (lf 10671546515)) (lf 12819161239) (lf 14899937478) (lf 3449251)) (node (node (lf 86441664369572614550765582) (lf 138553498501216) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738356244511) (lf 1826911) (lf 3178813))) (node (node (node (lf 40133852209159) (lf 3187075) (lf 40133852209159) (lf 40133852209159)) (lf 1368103) (lf 57729796874309) (lf 16712016041)) (node (node (lf 10134659219) (lf 10603749406) (lf 10134659219) (lf 10134659219)) (lf 3288719375) (lf 16040730831) (lf 141303956054201)) (node (node (lf 88520954912905) (lf 13087801408) (lf 88520954912905) (lf 88520954912905)) (lf 106115288703145) (lf 123709622493337) (lf 3277077)) (node (lf 35736342749209) (lf 1564859) (lf 14966972575) (lf 3293509)))) (node (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (lf 106113677910161) (lf 9445602264933327044768) (lf 9445746397715736690848)) (node (node (lf 110512261111941) (lf 123154966773776) (lf 110512261111941) (lf 110512261111941)) (lf 101716168335525) (lf 8560262142083443769480) (lf 139104127393965)) (node (node (lf 99516071190675) (lf 1597603) (lf 99516071190675) (lf 99516071190675)) (lf 35737416572945) (lf 15101206735) (lf 2105597)) (node (node (lf 120409073885339) (lf 876611) (lf 120409073885339) (lf 120409073885339)) (lf 35738221977645) (lf 53332555767885) (lf 3178789))) (node (node (node (lf 11074117765) (lf 3440993) (lf 11074117765) (lf 11074117765)) (lf 8265006124671624741008) (lf 97926681079912863791333380) (lf 128108608413863)) (node (node (lf 112710479093893) (lf 116558433779736) (lf 112710479093893) (lf 112710479093893)) (lf 1433773) (lf 1925339) (lf 15906709713)) (node (node (lf 17044108140551) (lf 16912449571) (lf 17044108140551) (lf 17044108140551)) (lf 1482805) (lf 186923151433796) (lf 3162371)) (node (node (lf 8117414157133615939724) (lf 123159530176596) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557138589) (lf 139103322218709) (lf 3309867))) (node (node (node (lf 11208302727) (lf 3342701) (lf 11208302727) (lf 11208302727)) (lf 99517413531813) (lf 56629748359175) (lf 57731139051561)) (node (node (lf 82209907429036952849072136) (lf 109961632350236) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12685025453) (lf 13758931085) (lf 2072789)) (node (node (lf 10671546503) (lf 12080144436) (lf 10671546503) (lf 10671546503)) (lf 104465954029718) (lf 14899789974) (lf 3358983)) (node (node (lf 122608365592731) (lf 136354743648356) (lf 122608365592731) (lf 122608365592731)) (lf 1432179870104141854) (lf 15101321435) (lf 3244351))) (node (node (node (lf 40134925950981) (lf 3441021) (lf 40134925950981) (lf 40134925950981)) (lf 11745435815) (lf 99135754491495030974873608) (lf 1925227)) (node (node (lf 15944596496403) (lf 123155906297886) (lf 15944596496403) (lf 15944596496403)) (lf 12819243183) (lf 13893165199) (lf 68726792364093)) (node (node (lf 6789122479188201341064) (lf 125357211287616) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184537) (lf 136904298930329) (lf 3277079)) (node (lf 53330676293663) (lf 1564831) (lf 53332690051153) (lf 3408201))))) (node (node (node (node (node (lf 548869) (lf 3162443) (lf 548869) (lf 548869)) (lf 53330676293661) (lf 35738221944865) (lf 12986944728738600452128)) (node (node (lf 84122371432583) (lf 85771570872336) (lf 84122371432583) (lf 84122371432583)) (lf 15503515783) (lf 110514274869385) (lf 1941613)) (node (node (lf 46732801122323) (lf 136350046027806) (lf 46732801122323) (lf 46732801122323)) (lf 12819226767) (lf 1712209) (lf 1711436585126035516)) (node (node (lf 7969822190145161560200) (lf 138551351017536) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4094124059) (lf 6376087579) (lf 3473689))) (node (node (node (lf 4630585349) (lf 3539285) (lf 4630585349) (lf 4630585349)) (lf 123705863938201) (lf 1614019) (lf 59930162274341)) (node (node (lf 7379454313395251101828) (lf 138548129792016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034123428) (lf 745551) (lf 16040911023)) (node (node (lf 99516339658901) (lf 15033172003) (lf 99516339658901) (lf 99516339658901)) (lf 12953460911) (lf 114912724066449) (lf 17249018049)) (node (node (lf 85837127537679366701088780) (lf 16644595832) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 68723839311901) (lf 68725987057693) (lf 3227943))) (node (node (node (lf 1105927) (lf 3391845) (lf 1105927) (lf 1105927)) (lf 1368227) (lf 125908377215173) (lf 1071984270166769830)) (node (node (lf 43433863667727) (lf 15771828248) (lf 43433863667727) (lf 43433863667727)) (lf 1925295) (lf 7315529805) (lf 1153052362330144976)) (node (node (lf 10268893331) (lf 13087604776) (lf 10268893331) (lf 10268893331)) (lf 1387141674136010772) (lf 14564368581) (lf 3260675)) (node (node (lf 52231030431771) (lf 136353669906516) (lf 52231030431771) (lf 52231030431771)) (lf 103915996946589) (lf 139103053717709) (lf 3309873))) (node (node (node (lf 11208417415) (lf 3375481) (lf 11208417415) (lf 11208417415)) (lf 125905424130181) (lf 13490512007) (lf 15638257865)) (node (node (lf 7674638256168252850316) (lf 15771861020) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12684992653) (lf 6376005711) (lf 991335)) (node (node (lf 18143619751945) (lf 125356405981236) (lf 18143619751945) (lf 18143619751945)) (lf 16711622837) (lf 15101272265) (lf 3162383)) (node (node (lf 8191210140627843072142) (lf 138553901154406) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 12953575599) (lf 15101321375) (lf 3473729)))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 1204357) (lf 1204357)) (lf 53330676293649) (lf 1441187619047604256) (lf 1585320401323032608)) (node (node (lf 110511187370119) (lf 92368640737296) (lf 110511187370119) (lf 110511187370119)) (lf 26940786647049) (lf 114912455598217) (lf 13429788191944845393964)) (node (node (lf 46730922074117) (lf 12080021539) (lf 46730922074117) (lf 46730922074117)) (lf 1450033) (lf 53331750395977) (lf 17248805055)) (node (node (lf 10404224882845128286226) (lf 14228676692) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12819325083) (lf 14967070875) (lf 3277083))) (node (node (node (lf 2483200005) (lf 3293533) (lf 2483200005) (lf 2483200005)) (lf 106113677861009) (lf 55530505183301) (lf 1603340847750348836)) (node (node (lf 86321394720901) (lf 10939990040) (lf 86321394720901) (lf 86321394720901)) (lf 8560118009301034107016) (lf 1679555) (lf 16040911023)) (node (node (lf 117110136316053) (lf 15435874339) (lf 117110136316053) (lf 117110136316053)) (lf 106114751766673) (lf 15101206729) (lf 17249050873)) (node (node (lf 103914654638235) (lf 123158724870216) (lf 103914654638235) (lf 103914654638235)) (lf 95509714816837451367415836) (lf 123709890978005) (lf 3457321))) (node (node (node (lf 2617368583) (lf 3539301) (lf 2617368583) (lf 2617368583)) (lf 29139809902597) (lf 117111747289221) (lf 57731273498697)) (node (node (lf 96217938927759) (lf 10469269532) (lf 96217938927759) (lf 96217938927759)) (lf 3288703013) (lf 7315628109) (lf 1153052362061512880)) (node (node (lf 10268893319) (lf 125355600674856) (lf 10268893319) (lf 10268893319)) (lf 12819308711) (lf 14967054487) (lf 3326211)) (node (node (lf 86441664234464075638292494) (lf 15033262176) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 9298023808194401632412) (lf 9298167940976811344028) (lf 3473717))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (lf 6641602578041397330052) (lf 8486430125394151096454) (lf 15638241481)) (node (node (lf 1543675923) (lf 92369580261406) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 6375989263) (lf 16712016089)) (node (node (lf 1261025489527685128) (lf 136351522422836) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12416524441) (lf 14564270233) (lf 3522833)) (node (node (lf 35736342749213) (lf 16913358972) (lf 35736342749213) (lf 35736342749213)) (lf 12953575599) (lf 14967070879) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 1335431) (lf 1335431)) (lf 123705863954589) (lf 9445602264933595545776) (lf 8302034753247350751392)) (node (node (lf 110510650499205) (lf 13087408144) (lf 110510650499205) (lf 110510650499205)) (lf 10920940888539839889416) (lf 7969930299079227113608) (lf 16980484301)) (node (node (lf 46732801122309) (lf 548899) (lf 46732801122309) (lf 46732801122309)) (lf 35737416605737) (lf 12396644407632502292496) (lf 17181687998)) (node (node (lf 120407194837147) (lf 15302418532) (lf 120407194837147) (lf 120407194837147)) (lf 68723839311931) (lf 68725987057755) (lf 3522845))) (node (node (node (lf 10000343173) (lf 3293535) (lf 10000343173) (lf 10000343173)) (lf 7084274890716363292816) (lf 55531042086981) (lf 13208364209916567142438)) (node (node (lf 112710479126669) (lf 10201096216) (lf 112710479126669) (lf 112710479126669)) (lf 483375) (lf 1794255) (lf 17248936145)) (node (node (lf 7822230220957683957892) (lf 1925283) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879653521) (lf 8265082710607389065360) (lf 17249018049)) (node (node (lf 6936696433977169445004) (lf 15772221512) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399665309) (lf 121510733455517) (lf 3195179))) (node (node (node (lf 79187223900077411688054791) (lf 3195245) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 88253503491431971867082756) (lf 8412670172895966150788) (lf 57731273269289)) (node (node (lf 44531361882121) (lf 105563585773596) (lf 44531361882121) (lf 44531361882121)) (lf 7315365933) (lf 15906513101) (lf 2040021)) (node (node (lf 10671546515) (lf 136350717116456) (lf 10671546515) (lf 10671546515)) (lf 12752191654) (lf 14899937430) (lf 3457285)) (node (node (lf 88521357615255) (lf 126459138850916) (lf 88521357615255) (lf 88521357615255)) (lf 35738356146207) (lf 53332690034719) (lf 3195197))) (node (node (node (lf 40134925950983) (lf 3219847) (lf 40134925950983) (lf 40134925950983)) (lf 56628003282983) (lf 44535120437257) (lf 15638012073)) (node (node (lf 10403111059) (lf 13087522846) (lf 10403111059) (lf 10403111059)) (lf 7449485359) (lf 14027448463) (lf 136904835801273)) (node (node (lf 101715631349909) (lf 109964048269376) (lf 101715631349909) (lf 101715631349909)) (lf 101716973658265) (lf 119311307448473) (lf 3293461)) (node (lf 53328528793625) (lf 12819325087) (lf 1826975) (lf 3342661)))) (node (node (node (node (lf 873787397950718084) (lf 3391829) (lf 873787397950718084) (lf 873787397950718084)) (lf 123705863954577) (lf 9445602263833815416992) (lf 9445746396616225063072)) (node (node (lf 92919001391241) (lf 125353990062096) (lf 92919001391241) (lf 92919001391241)) (lf 101716705222823) (lf 8560262142083443753096) (lf 9298226494919463764140)) (node (node (lf 117108257235091) (lf 13422362659) (lf 117108257235091) (lf 117108257235091)) (lf 11215841098488869093392) (lf 123709085573265) (lf 17249050849)) (node (node (lf 837756402579759250) (lf 1925187) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738221977629) (lf 68725987057749) (lf 3227941))) (node (node (node (lf 13221601413) (lf 3473761) (lf 13221601413) (lf 13221601413)) (lf 1335331) (lf 97926681115943859833552900) (lf 131407143297191)) (node (node (lf 112711552966797) (lf 123155503644696) (lf 112711552966797) (lf 112711552966797)) (lf 1417379) (lf 1053962173398220994) (lf 15906513073)) (node (node (lf 1252013892092182534) (lf 16912769148) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 33538661720085) (lf 186923151433748) (lf 3187075)) (node (node (lf 8117414155484147122316) (lf 125358553464916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139101174472885) (lf 123709890928797) (lf 3326251))) (node (node (node (lf 13355786375) (lf 3162479) (lf 13355786375) (lf 13355786375)) (lf 95119098552453) (lf 12027628456416746422278) (lf 66527500509225)) (node (node (lf 97317584773257) (lf 116558702215196) (lf 97317584773257) (lf 97317584773257)) (lf 15906250925) (lf 15906611405) (lf 2072757)) (node (node (lf 1302679) (lf 13087703092) (lf 1302679) (lf 1302679)) (lf 12752044182) (lf 15101272277) (lf 3178765)) (node (node (lf 122606218043535) (lf 138553766936676) (lf 122606218043535) (lf 122606218043535)) (lf 1432179320012783646) (lf 15101321435) (lf 3277119))) (node (node (node (lf 22541666230281) (lf 3506557) (lf 22541666230281) (lf 22541666230281)) (lf 11342766215) (lf 12101532526851584983048) (lf 893035)) (node (node (lf 29138736029715) (lf 125354929586206) (lf 29138736029715) (lf 29138736029715)) (lf 11879702671) (lf 16040845519) (lf 208915598770268)) (node (node (lf 7969714099905612644488) (lf 126456722931776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614182553) (lf 136903761928345) (lf 3293463)) (node (lf 35736342732825) (lf 12819226783) (lf 53332690051105) (lf 3424585))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27ce3c2886d1079 0xf1c1a649f58c12 0xd324fbc13104d2 0x6da4fcc13104c6) (w 0xb2a4fdc2e105c6 0x211a1f2c3e507de 0x4441a1484790f6 0x27fe2f9855493fb)) (q (w 0x20ec500c87b10f1 0x281630486ff1407 0xfec38a830506bd 0x1c2c1dc83cb0596) (w 0x7041c681a0940f 0x5342ab4a098372 0x178c231855a9417 0x283e0848342941b))) (q (q (w 0x250a3d4c8610f51 0x27c2508c98506fe 0xb2a509c6d90dbe 0x1e4a1f1c3e307da) (w 0x1f8a3c9c7cd10da 0xdf45084a1590f6 0x21dc4044a118df2 0x28662978614942f)) (q (w 0x155a3e6c86d0f99 0x28764788a1b8bee 0x1c5250fc46700d9 0x288e1f58a218d46) (w 0xff41ae4a259202 0x28a633c86f8944f 0x207a515c3fd06b1 0x28be41d8a2d90f6)))) (q (q (q (w 0x28c61b5836f1285 0x28c445883691169 0x119414086449463 0x250c4bb897f1467) (w 0x21064218840946b 0x28543e54a378fd2 0x28d4335897e9473 0xd1251ac94312ee)) (q (w 0x11942ac4a3b8f96 0x28fe4368820947b 0x17dc520c4670ab5 0x1d263a4876a9487) (w 0x1be23b5c64d1395 0x11042a54a458ce6 0x292610881e2948f 0x292e36c86d312e1))) (q (q (w 0x1dfa526c6910e15 0x1d643ca474d8e9a 0x1b4c36e89c68eb3 0x1ef441c880e8eff) (w 0xb2a3cac2bb0956 0xd6a527c6850d56 0x119c00f4a5184fe 0x295612e834c94a7)) (q (w 0x295e10d83f10839 0x1efe15d87510f7d 0xd7252cc4670ab1 0x103a52dc3e904fe) (w 0x17dc5054a5d87a6 0x1dee432877a9417 0x297e1b2836f1281 0x298624d84d30939))))) (q (q (q (q (w 0x1f2a16dc2db0595 0x269c00f4a6390f6 0x1a5c38549a79276 0x1f42533c5cb14cb) (w 0x29ae4128a699086 0x26e2536c541068a 0x208a537c56f0ae2 0x183a538c84b10c6)) (q (w 0x48c2a54a73945e 0xb2a53ac4410b92 0x28e42084a7787ea 0x29ce539854494f3) (w 0x294a412c8431049 0xcd41574a538852 0x21ae436886a94f7 0x17745204a7d8fca))) (q (q (w 0x214644188509483 0xaea53fc5c10c29 0xa041ad47bd8f7a 0x2a0e0cd85909503) (w 0x7a542c3350839 0x51c47bc8ed11ee 0xd6a543c14d02a2 0xcd41564a89848e)) (q (w 0x1f3443e4a8b8cee 0x2a3638183430f9b 0x424547c5a70756 0x2a4e436887c9523) (w 0xd243e6c7cd0e05 0x2a5e2d38702952b 0x5fa54cc5c9148d 0x7a42084a9b8142)))) (q (q (q (w 0x1bc24f4a9d861e 0xd9c4594a9f8a0e 0x285443c4aa186e6 0x226a551c40b142b) (w 0x21b43f24aa5863a 0x21d43da4aa78f5a 0x2aa605582bb0ebe 0x1104555c525093d)) (q (w 0x2abe3e68340955b 0x22aa558c3ab0b4e 0x21b43ff4ab383fa 0x120455ac83d0fff) (w 0x221255cc60d156f 0x21943a14abb8106 0x2afe00587b9157b 0x202a3d6c86d0f59))) (q (q (w 0x2af6255800b157a 0x21e63a988790e05 0x183c501ca030e05 0x207c43d87fc9583) (w 0x2b16517853c9587 0x2b1e0cb85b90b21 0xb2a564c0b701c5 0x18b21dcc3b90796)) (q (w 0x1d443a74acb84a2 0x1d4c40f853c8e9f 0xa52566c7fd0ea3 0x45429f4acf84a2) (w 0x9241a24ad18b42 0x1d54410853c95a7 0x1c0c410c87d0eab 0x94432e862c95ab)))))) (q (q (q (q (q (w 0x2086218882095af 0x25da56cc3e10831 0x182256dc97d0862 0xe4c20d4add945e) (w 0x2a8c3814adf83d2 0xd0c51c840a9547 0x13c434d84be9473 0x2b8621486cf0d92)) (q (w 0x1c52501ca030c11 0xb7c3634ae3869e 0x15343894ae58d9e 0x18fc31e8ae30df2) (w 0x1b1c572869e95c7 0x2ba650a870095cf 0x1e2a401c8431005 0x4e40b7478b8eb6))) (q (q (w 0x2bb6218853c95d7 0x21f2577c10b11a9 0x1f344fe4af1947e 0x209429f4af38742) (w 0x1c0c43fc87f15eb 0x4442cf83a115ef 0x1d143a1800a95f3 0x1d161d08a8c8e87)) (q (w 0xd1457acaf50fa1 0xc0417d841695f7 0x27d64fa817095fb 0x1b2436784d70d3d) (w 0x2c0632e847e95ff 0x21432e8acd08fd 0x2c0e34386fe959b 0x1c0a582c19503c9)))) (q (q (q (w 0x2145804b078726 0x258421889669603 0x2c2e26686fe9613 0xd123d9c75b0f65) (w 0x6541654b0d8222 0x1d6e3ad87d2961f 0x183a55fcabf0575 0x2bcc4a04b11956a)) (q (w 0x1ee415d4b139286 0x21fe43f86fe8f73 0xb2a405c80b0955 0xedc1654b158762) (w 0x2ad423d43b7878e 0x1b4c4dd4b178c1e 0x17c40cb85909633 0x2c7603781709637))) (q (q (w 0x1b1a58fc87b0f05 0x211c3d54b2189aa 0x2c9601c80a89647 0x1e1c400c8631001) (w 0x2bbe0888aee964f 0x223a594c7e5081d 0x183a595c0850102 0x235a596c17113e6)) (q (w 0x1e0a597c20d0402 0x1cf40054b31945a 0x2c7c51d473d8e7e 0x14fa39fc25102e2) (w 0x1eba40fc753103e 0x28ee3c387af90c6 0x1c5258fc5a10c11 0x2cc40b54b3387d6))))) (q (q (q (q (w 0x2cc429f4b358a7e 0x2c361208b0c966f 0x2b8a59cc8790fc5 0x21b43c24ae38e46) (w 0x5aa59dc7e50f0b 0x2140b74b3d81f6 0x2d0636a89be967f 0xd625a1c3fd0e35)) (q (w 0x4340b846ed8dda 0x94432e8296968b 0x2d262ea8556968f 0x39a5a5c6090272) (w 0x1f2c1a14b4d816a 0x29a41a147538ea6 0x2c9c0b747cb8f12 0x2c9e07f816a94d3))) (q (q (w 0x2d1a5a7c33301cd 0x64c07c4b51810a 0xd0a5aac12316a7 0x28dc3074b578fa2) (w 0x2d6604980e2946f 0x1be25adc5710df1 0x65c0dd4b5d8e46 0xeac08a8a8c96bf)) (q (w 0x2d8e07d853e96c3 0x2d961d581f11405 0x176c2558a171065 0x2d660578b58942f) (w 0x1c6a5b3c38d0799 0xc742084b6987ea 0x2db636b896296d7 0x2d8258ac3bb1629)))) (q (q (q (w 0x1f4c1a24b618b56 0x16ac57b47d38fda 0x1b3c26b86c896df 0x2dc618180d489af) (w 0x14fa5b9c0850531 0xc9c20e4b758b56 0x62c0c6879496ef 0x2dee598816896f3)) (q (w 0x120a5bec0b50381 0x2a4c4244ac39586 0x2dfe2f185549527 0x15625c0c5dd0aa9) (w 0x10c42a04b8382b2 0x2e1e0ac89a6970b 0x2e261f585e50e2d 0x2e2e042807f1131))) (q (q (w 0x2e361d983c10595 0xb2a5c7c5eb0e2d 0xcc420f4b918662 0x1fc643b87f09727) (w 0x1ac1ad4b95902a 0x14bc24f4b9780d2 0x15e62bc8a449733 0xa225cdc6650df1)) (q (w 0x1740c24b9d8602 0xd645cb8b9c973f 0x2e760a9855906b6 0xd1a5d0c7350df1) (w 0x2e9608a8ba38756 0x107420f83e71719 0xb2c5c68ad8974f 0x2b665d38331064e))))))) (q (q (q (q (q (q (w 0x2e4a5d4c3271629 0x21b44244b938776 0x1c14549862a9093 0x26da436c68b049a) (w 0x29c43144bab8ce6 0x2ebe0c681a8975b 0xf8a016c02d0155 0x2ec620c841f0662)) (q (w 0x2e745d9c1531511 0x14742f1861c973b 0x14a42e1861e976b 0x17742d98618976f) (w 0x2eee33989ac9773 0xfac38a863b06ad 0x1c1654987048c77 0xd6a549c7cf1749))) (q (q (w 0x2e960a985590c7a 0x6025dec8631095 0x2e6a5dfc185006e 0xc325cdc57d0e6a) (w 0xf9c5c8430d819e 0x2e4620c841f07c2 0x2a4c431884b15ad 0xb2a425c2510862)) (q (w 0x6541c84a9387c2 0x2f0e1f583569783 0x2e225e2c55f0aad 0x19544d94b898e5a) (w 0x15ac0c24bc78cbe 0xb6e17e82da9793 0x79a5e5c05f0c89 0x2bc437f4bcd81a6)))) (q (q (q (w 0x1a8c3894af18a7a 0x1d3e3a7800a979f 0x19125e8c5e50ab5 0x20c2414bd38cc2) (w 0x2dde1f38b7697ab 0x2c525ebc28706b5 0x2f6620f841d07ce 0x3a25edc0cf03cd)) (q (w 0x1a8c1444bdd8196 0x2f7e38a83570d56 0xd5a53bc3fb14ed 0xc041ad4be1860a) (w 0x11a424e4be386b2 0x2f9e2f2855697cb 0xd623f5c7ed0fd5 0xfac1ac4be994ee))) (q (q (w 0x2dee5bd854497d7 0x2fb602e806301c1 0x2fbe11083e30839 0xf0c1da8b770595) (w 0xf0c1da82ca96ef 0x2fc608a8b74876b 0xb1615e82c507a1 0x103a1e8c7ed0f35)) (q (w 0xe9c472479b94fa 0x52c5154bf393ce 0x2f645d48b9097eb 0xb2c1fb87169753) (w 0x26ec21889de97b3 0xf4171827097ef 0x2dc60318b7084e3 0x11ba138c24504e1))))) (q (q (q (q (w 0x109c22b446f8852 0x1146213845088af 0x1152229c42708a5 0x159c5064455884e) (w 0xa261238288941b 0x9ba34fc6830d3d 0x914139426f848a 0x2fe61b08bea84e7)) (q (w 0xb6a5fac36517e9 0x1cd42bc42db848a 0x1a3e33f868e8af3 0x9ea346c67f0d19) (w 0x108c21f427b8486 0x10f6211843c887f 0x118222fc42508bd 0x90412b4461884a))) (q (q (w 0x1a0634086a084af 0x96221dc4230875 0x90412d42598482 0x56e0ad8a5a84b7) (w 0x2d62350c15d1485 0x1ba45084a438446 0x29662b68a589423 0x2d9252dc2c315c1)) (q (w 0x1d2c0054ae18b4e 0x1d063a0800a8e97 0xd2005c7470015 0x1d7402b40358eae) (w 0x1d1e3da82ba80af 0xaea3abc7b70575 0x201c25542bb8f76 0x1ed640484aa8ebb)))) (q (q (q (w 0x12aa3dbc80d0955 0x204425547bb901e 0x162641485888957 0x15a3ccc8830f31) (w 0x21ec2c440579106 0xd643180348b13 0x1e223b6c8430ed9 0x1fb43cb47899086)) (q (w 0x1dbe3f6876e8f2f 0x1de23b3c8750ecd 0x21d43d1477990ea 0x1fb643a87f88f47) (w 0x217a3fcc8751061 0x21d43a3480790ea 0x1d7643a875c8e8f 0x1dca3b0c8770ec1))) (q (q (w 0x21dc3eb477390ee 0x202643b88568faf 0x1d5a3a0c8770e81 0x21dc3da475790ee) (w 0x1e7e432879e8f6b 0x1fca3d3c8650f4d 0x218440c47f390ca 0x2e430800a901b)) (q (w 0x1eda15dc8610575 0x20e43b147b790c2 0x1dde41c87768ec7 0x1fd23c8c8390f21) (w 0x20e440d47f59072 0x204641c882e901f 0x1d2a40cc839106d 0x20e43dd474b9072)))))) (q (q (q (q (q (w 0x1d963f087648f77 0x7a3e4c7e10f91 0x12d400f47e19346 0x109e213801e896b) (w 0x7a40dc919003d 0x108400f48299342 0x10a6214801e8843 0x7a257c4af003d)) (q (w 0x251c00f44bb8976 0x20c64cb801e905f 0x7a41bc98b003d 0x25d400f4839931e) (w 0x215e4d5801e9087 0x7a42fc99b003d 0x264c00f48619172 0x21964af801e90c7))) (q (q (w 0x7a43ac897003d 0x7425f401f91b6 0x21de48e84be803b 0x12fa009c013097d) (w 0x24dc43b40198032 0x1f8649b87e0897f 0x20a240dc23f1035 0x246c2104829926a)) (q (w 0x56e1b4815a8843 0x20c2417c90d105d 0x248441b4831925a 0x20e64928838906f) (w 0x215a421c9151085 0x24c442f4857927e 0x2186457886090bf 0x2192431c92910c5)))) (q (q (q (w 0x223443a48659222 0x7e468801e90eb 0x18c243bc2510689 0x9441a0487b84a2) (w 0x197c32d89b09107 0x225e5318882911b 0x4c00c801d134d 0x211c31548b993d6)) (q (w 0x14bc225849e91a3 0x51421348db8cde 0x14a43634919829e 0x17a400c491d8d26) (w 0x29f420549478bbe 0xb4c266879492bf 0x25d6315862d0cfe 0x262e47f865911f1))) (q (q (w 0x263e1d083a711a9 0x264e2f4851d0c29 0x265e4b0865912cd 0x266e4ef86591375) (w 0x26860a7814510c9 0x1a8c4d1c2810c85 0x10725acc6711357 0x29e41a04b6587de)) (q (w 0xc941978a9294f3 0x1062197c41f0832 0x9c40e0441996ee 0x42c2a24a93869a) (w 0x2fee598854496ef 0x16840858bfd82e2 0x3006588848297ff 0x1572601cb3702e1))))) (q (q (q (q (w 0x9e455f4c058baa 0x175c304427784ee 0x90c1208294980f 0x2b1e2f78ac69813) (w 0x302e0c9815701f1 0x2bc4188c0d8242 0x504005877c981f 0x43c08080510efb)) (q (w 0x1e2c0b8816f0532 0x14fa608c7b31812 0x30562d08c138216 0x305e0af83e906b1) (w 0x306e4838c1986c2 0x43c080813d0e9d 0x1e2c0b8816f1822 0x307e3d7886e983b))) (q (q (w 0x24e46048c218dd6 0x30962ca853c9847 0xf72613c5f70e2d 0x301a1edc3db056e) (w 0x4ec0b543dd8b2a 0x20ea615c1011853 0x30be3048c2d903e 0x1f62618c5ed1171)) (q (w 0x1c5a619c3af0576 0x30d639085f707e2 0x10ea61bc00b0ee9 0x30e6314862b04a6) (w 0x27fa0d3c0fd034d 0x17bc45c4c3b88c6 0x744214c3d8bea 0x3aa61fc0130032)))) (q (q (q (w 0x10c42414c41815e 0x25c0754c43810a 0x1c8438b4c45815e 0x2f760458bdc988f) (w 0x287e04580cb143d 0x1052624c3f10835 0xd841ac4c4b86c2 0x313e60c8b2e989b)) (q (w 0xd2628cc1912f9 0x94c03c810f0872 0x1cc09e816e806b 0x904315892a98a7) (w 0x237423288e498ab 0x7dc62788cc98af 0x167c3074c4f8402 0x9a426f82ec98b3))) (q (q (w 0xb2c00981310382 0x65c0ca8831181e 0x79406580d1019e 0x30344ed892d03ce) (w 0x9a613482ec981f 0x279a62dc3eb0e35 0x317e2328c5d8dce 0x318626e803f08a5)) (q (w 0x1c0a631c5f50ab5 0x2f744d3439b8736 0x5744d34c65988a 0x5845c34c6782ae) (w 0x31a6211853c970f 0x14cc6228bdd10ad 0x23ac48488a7181a 0x31ae09e8abc97bb)))))))) (q (q (q (q (q (q (q (w 0x1cc0b78051052d 0x1c5a636c7b30f16 0x31c638e8c6f87fa 0x8040fb820b17b9) (w 0x30644844bdd83d2 0x20543da83dd18e7 0x4e45fc4c7593da 0x31d428a807f02de)) (q (w 0x57c2ae4c7589ce 0xf744848c5f18ef 0xc7428a88150f6a 0x17542738c75130e) (w 0x27b45ee860f0c12 0x11c43a884370dbe 0x2104439878b061e 0x21a45168c6910e2))) (q (q (w 0x20243e14c758dd6 0x1a3a63cc3210d1e 0x2fda63dc75d10aa 0x21a463a87510dbe) (w 0x1e414b4c758dd6 0x31ee33f8c7a98fb 0x31fe34c83e30835 0x834640c6e512f1)) (q (w 0x32161698c7a9907 0x1f02624c72b1891 0x32261908c878e8e 0x204a645c0310c61) (w 0x323e28a8c8d8eba 0x1a3a648c4650aa9 0x1d3c3fb4c9385a6 0x325621180310876)))) (q (q (q (w 0xc3264bc5610aad 0x1c74389430d87f2 0x326e01881709933 0x327621284231601) (w 0x327e18e851312ed 0x1c5a650c71d0e2d 0x32963958ca387d6 0x329e0b0815910ad)) (q (w 0x2722635cc6b142d 0x32ae36f8ca98dca 0x1f242554c7598ea 0xfac1de8c4a8f93) (w 0x311406588429897 0xff460681e70a66 0x25dc479889302be 0x8340f48c4f1896))) (q (q (w 0x31da656c20b03ee 0x21424088f308b2 0x7a46278cad1896 0x1bfa657c1f7041a) (w 0x18046574cb18cfe 0x1bac4388803061e 0x90414b46018baa 0x2bb428a4caf8486)) (q (w 0x1f1c40786ff0d12 0x1c1a659c4e70642 0x32de3458cb585a2 0x1f64218880d0a29) (w 0x1c0c60a83ad0a7a 0x210430784e71402 0x1bac4348a2d10e2 0x32e621b87508fb3))))) (q (q (q (q (w 0x28b465982b70fb1 0x21043078a01196e 0x1bac4348cb910e2 0x32ce21887508fb3) (w 0x1ef4218880f0a29 0x32c438183970a7a 0xe5c3814cbb89ce 0x32ee65d860e997b)) (q (w 0x24bc35186670d95 0x201c22f86810c6e 0x145448f88130fda 0x31546578687010a) (w 0xc4465d82430012 0x21cc3d9830f0fb2 0x219c4288847145a 0x139c2838a01196e))) (q (q (w 0x32e443888410c1e 0x1df2004c6eb10d2 0xf7429e862718da 0xd40808c6b0dfe) (w 0x3640b8816f195e 0x31a465c800900fe 0x21cc3d9878b10de 0x21a45008cb1145a)) (q (w 0x21c4420860f09ce 0x40a040098dd6 0x3bc08c85d7006b 0x32740b8816f0f6a) (w 0x1bfc3448515010a 0xe6c3b98779101e 0x32243e187c10f8e 0x200c439878b0642)))) (q (q (q (w 0x21a45008cb71962 0x21c4420860f09ce 0xd84640439b8dd6 0xa5c07d8249069a) (w 0x21cc3d9878b02e2 0x2ac0d383ac88bf 0x20543b087d70e82 0x21403c80730a2a)) (q (w 0x1c0c2c3839308be 0x21cc3cb833d142e 0x1bac4348a011962 0x87462441a789ce) (w 0x25cc44a88f5162a 0x69e0d3891b133e 0x4ec09e82530e85 0x1454042816f052e))) (q (q (w 0x8763ae880b1026 0x266434386a30d99 0x25cc31b86290e56 0x21a442384250846) (w 0x8721d6c86710a2 0x1ecc3c581a70bae 0x21a45008cb110e6 0x183c28383ad09ce)) (q (w 0x69e37588711082 0x69a10ec6890dfd 0xbbc15b82f705e2 0x32dc187833d0736) (w 0x21a45008601043a 0x1fd43e341a78dd6 0x18b419080850876 0x1412082b5195e)))))) (q (q (q (q (q (w 0x32dc43987b3034e 0x21a44238a01043a 0xd408c41a78dd6 0x3bc2eb8703074e) (w 0x32740b8816f0f2a 0x1d344078515010a 0x21cc3c587bd0eee 0x8742738cb11006)) (q (w 0x32f443888410c1e 0xd637588691402 0x21421d8b950a29 0x141208caf0c5a) (w 0xcf40d38311006a 0x139c65b88730f66 0x2104300860f043a 0x21a44238a0110e2))) (q (q (w 0x30dc08c40058dd6 0x69e10a8c48806b 0xc744bc8c97193d 0x1fc0b7813917f2) (w 0x18043078009000a 0x21cc3c5833d0baa 0x1bac63a88711082 0x262fb88f2800b)) (q (w 0x7a46278cad1896 0x2bb415ac1f7041a 0x1bac4348a2d061e 0x313c6258c8085ef) (w 0xbdc1cdc20d03d2 0x21c442080050c12 0x2892002c30f0dd6 0x31bc47942f79832)))) (q (q (q (w 0x43c0b843ad85ee 0x1b7c49e445f80f2 0x1a0603c8c9a8c03 0x5c40b780ef0e9d) (w 0x261a3a6c28f04a6 0xef447547618dbe 0x1e2c43943bf877e 0x1de61fe8c268ee7)) (q (w 0x17dc48447b591e6 0x1f5e0c881d28f8f 0x322a3ecc085052d 0x1d3463e47ed84a6) (w 0x201e42a885d0e7a 0x1d32409c6df1351 0x13ac064474d98a6 0xc8415983d903aa))) (q (q (w 0x1da63ee87690f8a 0x1f7c19082b307b1 0x3243b387490f82 0x3c40e881cf09d6) (w 0x5ac03c87690e86 0xf62064cc5302de 0x73c1c482bb0fbe 0xfac20b474983aa)) (q (w 0xacc2678c7a8ecf 0x18c23b4c9750c56 0x16b2428c4cb099e 0x20b4433c10101fa) (w 0x20b640587b70e86 0x31e2437c0b50595 0xd84479497585a6 0x28961af835702be))))) (q (q (q (q (w 0x18a2056c1a50159 0x2e5661c81a58a76 0x321261bcc7f0e15 0x166408c4c49899e) (w 0x2b406d4c4b8b2a 0x25d442e84ef0eca 0x16142678c93190a 0x1d9636f89ec815b)) (q (w 0x176a627cbf90ec1 0x46409e87710ff2 0x12842ce85a5006a 0x313a62ac0ef0b0a) (w 0xa3c0b78c4f8272 0x31d637588730f16 0x1fb46354c798bfe 0x1fb607785851892))) (q (q (w 0x2b44ba802901b5 0x2b629d8c948053 0x2b431882d30051 0x1fb427684ef0902) (w 0x21440b7817101de 0x20b4614874e8053 0x36e2c28a170956 0x1c74277cca5130d)) (q (w 0x25d431543ad875a 0x17f43b2802900fe 0x21c4401876f0f16 0x214443985ff18da) (w 0x1bac434884718f2 0x176437383ac8053 0xbc414b807901b6 0x31e463688510052)))) (q (q (q (w 0x1e2c2ff85d50eca 0x21a442388730f66 0xa630088130dd6 0x200c15a8c430735) (w 0xc3c30186eb10e2 0x1c74395898681b7 0x36e06d8004856b 0xeb61b083bf0699)) (q (w 0xbde15a82f70f69 0x75617982f503a9 0x1c622ffc7730dd5 0x279c3e38c298d46) (w 0x31ae2ca8caa9893 0x31ac416859d1955 0x5bc0b5807900e6 0x30c13d8296905b))) (q (q (w 0x1d244ba87a300fe 0xb4c64981d510aa 0x2144373862b05ee 0x1e1c42387990f5e) (w 0x30e3b287830f02 0xbde3da86df18e5 0x3f43f9882b0b59 0x2b629d80ad0876)) (q (w 0xacc1ec819103a1 0x1f743c687c50642 0x7542d081010e86 0x18b442783d11956) (w 0x128425382f7015a 0x21403c807300fe 0x30c0b7816b105a 0x31d462782b50eca))))))) (q (q (q (q (q (q (w 0x204c00280db0052 0x1d943f640298c02 0x1b2a061c16f02e2 0x26ec35186670a66) (w 0x1b7c06dc8a713ce 0x190207ec30f0d0e 0x1a8c33381d188ca 0x69438e8ca883ab)) (q (w 0xff448440fd81fa 0xbde36f8c49034b 0x120407ec6e701fa 0x17f406185d909da) (w 0x21a4423831d000a 0xa3c0b888711006 0x83437588730f16 0x324c5ca40c38052))) (q (q (w 0x145440a87f11012 0x2c0429d8caa8b5b 0x21c4401877d00a6 0x27b22fec0ef0dd6) (w 0x1dd462584ab0e3a 0x17f4629874d0016 0x5c40778253067a 0x21cc3c5828f02de)) (q (w 0xbda2fec20d0dd6 0x1d9425547498dce 0x1d3400587751896 0x16b42fe874918a6) (w 0x21a4423831d067a 0x5bc0b880ef04a6 0x1bac439878b051e 0xe1c0e945fd841a)))) (q (q (q (w 0x1d0c3dc83d50816 0x13ac07e838798a6 0x18342fe84a90a12 0xc4418e80050186) (w 0x211c1e887eb062e 0x94c438884110d2 0xa3c0b7817101de 0x83437588730f16)) (q (w 0x315430640c38052 0x5bc0b880c3098a 0x1419e828f04a6 0x2104439878b041a) (w 0x30e01486eb10e2 0x183207ec5850ed1 0x21c442080fd0b5a 0x5ac434884710a2))) (q (q (w 0x21cc3c5816f010a 0x204443345ad8dd6 0x18c4649885b100e 0xa342d684a7015a) (w 0x5bc0b5808500f2 0x21cc63687b30f16 0x1bac434884710a2 0x2024649862a815b)) (q (w 0xa364288515102a 0x1d043d286e704f5 0x129e14b817101de 0x3f607e828d0c19) (w 0x1c7406d86870c55 0x1b9c06dc2f7061e 0x1bac43488470bb2 0xbde1c3877c851b))))) (q (q (q (q (w 0x1b9c17b813b01b5 0x12a4146860d09d6 0xc5c253808501fa 0xf443d9878b0fd6) (w 0x21cc63688711082 0x2b43758869108e 0x2b6106831d0622 0x2b406dc6810c59)) (q (w 0x1e2c10680050186 0x1bac434884710e6 0x1c7461340298052 0x18044098028815b) (w 0x30e04284808053 0xc8421d868b0c61 0x18aa07ec7c10fde 0xb44380428d8cfe))) (q (q (w 0x1b944c642d18d16 0xc86372892285ef 0x129e2cf830f0735 0x5bc09c8bf91901) (w 0x1bac439878b094e 0x1832253c28f0b3e 0x27022d6c5db0a2a 0x1b9438d855d0c7e)) (q (w 0x1b9447d45fd86be 0xf4c2fe85f70d17 0x1d1c2fec3970816 0x165c2d185ad0952) (w 0x12a63fc859f0642 0x1d742d6c6e51385 0x203425484810a12 0x1dd409e80530dce)))) (q (q (q (w 0x3bc08c80350ee2 0xc440b781710272 0x94c253820d063a 0x168c19e82cf051e) (w 0x21cc3c587eb0b2e 0x200c17b83211082 0x167c2d386eb10e2 0x12a60778034894f)) (q (w 0xe1c3a4c4eb0c19 0x1d3c3be84ab0bb2 0x15844e04387841a 0x1ac143855b1366) (w 0x1da602184268e9b 0x10ec20586fd0c61 0x1d1c3ed87ef07be 0x17f221dc28d0eae))) (q (q (w 0xe1c09d843b0dce 0x1e2c3f585970b46 0x21c417b884107a2 0x211c146859f0642) (w 0x21cc1068c6d10d2 0x5c21c3c1390dd6 0x12a41c38771810a 0xbdc3c5833d01b6)) (q (w 0x169c43488470642 0x21cc1068c6d0b3e 0x57c2fe43878dd6 0xc842d1843b0d16) (w 0xf54205443b8b3e 0x13ac0e745fd872e 0x17f43ca85d90c1a 0x13ac373843a89d7)))))) (q (q (q (q (q (w 0x21403c803501e2 0xcf41c3816f02d6 0x1e2c3f585970b46 0x21c417b884107a2) (w 0xa342cf85a70642 0x8346368869108e 0xc4418b86eb10e6 0xe1e0028029094e)) (q (w 0x1f5a21dcc190d15 0x176415b82f305ea 0x1cf43c784ab01fa 0x10ec09d800b0e9e) (w 0x12a40b880851902 0x36c1468321067a 0x3bc06d80348017 0xcf4005807f02e2))) (q (q (w 0x324306400b8642 0xa3407e875d0bb2 0x5bc03f8079010a 0xbcc17a81cc8193) (w 0xd421d80f10192 0x5bc0b580791902 0xcf41cd8c6d0016 0xc841e8878b061e)) (q (w 0x32628984828017 0xbdc25383870015 0x21a443888471082 0x165c2d386eb10e6) (w 0x14014859f0b46 0x2e37289be800b 0xd7a014c0050b3e 0x1b7c4ef40f1850a)))) (q (q (q (w 0xa6002802901fb 0x31b20e6c1010a7d 0x1ee43a5879f04b6 0x32f407e425b8f7a) (w 0x276419e81cd04b6 0x1e2c22f89951256 0x2c18b8311041a 0x21cc4348a2d1402)) (q (w 0x6441840fd8dd6 0x23fa0e6c013003a 0x25f2146c1f718a2 0x32d215bc5d5194a) (w 0xadc30442f585a6 0xa3437588711082 0x16002802901fa 0x30e2014c1cb07bd))) (q (q (w 0x1f6c014860d0a12 0x1e543a387570fde 0x21c44208869108e 0x103c1c287b31812) (w 0x1bac43987eb0822 0x3f6351871a8053 0x17dc1af874d0512 0x214345828d8dce)) (q (w 0xbbc1eb82f90532 0x1ecc14581390052 0x21cc3f5840f07a6 0x1fbc61c40298dd6) (w 0x1bac43488470e8e 0x1a2c0af828c856f 0x21415b82ef07ae 0x1e2c145802902de))))) (q (q (q (q (w 0xe141e987b31812 0x1fac20883a5081e 0x1bf42d686eb10e6 0x1fac20885a30b2e) (w 0xa6a014c6eb10e6 0xa2146c25300f2 0x158451e402985ee 0xa60148caa856f)) (q (w 0x30cc12682d70c55 0xe146048869108e 0x167c37588730f66 0x167c19e87650b42) (w 0x14cc333849885ef 0x26ec45389e718be 0x4042a0842b0dbe 0x214039807f0e7a))) (q (q (w 0x304437387d500de 0xbdc15883d7075e 0x21a4516833d1026 0x104420783851812) (w 0x21cc3d9828d0fd6 0xa42d0859f0dd6 0x1442544029800a 0x302414c816f02e2)) (q (w 0xef437288de8563 0xa5407d8249069a 0xd5c09c827502d6 0x32041f58361189a) (w 0x1bac439878b0f66 0x17fc0b542f78b4e 0xe6e6108298870f 0xebe3758c1f0535)))) (q (q (q (w 0x12660b88a3b0535 0x32aa253c80310e1 0xbde014800505ee 0x106a275c6a30c8d) (w 0x167c3b0474d8e56 0xf9c1f0886e8ecb 0x14cc19c841501d6 0x23ac4dd88a70452)) (q (w 0xd8436f893f13de 0xefc037808500fe 0x1eac423862c8eeb 0xeb4124829b0f03) (w 0x1dd40b880fb0a76 0xa400287650bfe 0xa617b85a10b3e 0xbde0fb843b1905))) (q (q (w 0x8343b047658052 0x1ccc19c8c368ec3 0x24844db889911f2 0xce45ee47759376) (w 0x1dd436f820b114e 0x7dc1058201077e 0x310c3b083bf83d2 0x21c440187650b3e)) (q (w 0x164c01486030dd6 0x180e12287688053 0x10443b2ca7d0dd5 0x1dd60af835e8ed3) (w 0x27023c6c983187d 0xf4c2ea86e701fa 0x1fac420840f0c12 0x25e4375887310e2))))))))) (q (q (q (q (q (q (q (q (w 0x1e3e01480050dca 0x1c5a3ccc4590ab9 0x175465247a38e56 0x1bac43888410c12) (w 0x205a3c7c0290f1e 0x14fc28a81010e86 0x1f16634807300fe 0x1bfa3eac4c30ea1)) (q (w 0x1f5e14d853d0c4e 0x1f76273845f0f8a 0xe1417c824d1865 0x1da4207829b0532) (w 0x27b44c387c5182a 0x18243ea84e70fba 0x2804420845f0c1e 0x1fac3c587b3145a))) (q (q (w 0x308c439886910e2 0x2d2c0b7424d8dd6 0x2143c588410b02 0x934439887108e2) (w 0x17ec0b186df0dd6 0x14e40148005067a 0x42c1d6424d8f1e 0xa6c0b8824901f6)) (q (w 0x1f5427387dd0f8a 0x210422f860f0c12 0x1e2c3d98a2d1402 0x308c439886910e2) (w 0x1e3c01480050dd6 0x1d44434424d849a 0x9341d6c4310dd6 0x2892126c0290f1e)))) (q (q (q (w 0x9d40fb820d07d6 0xbdc126478f8532 0x210c09c8a1e85ef 0x303407d813102da) (w 0x1fbe19986cc8fdb 0x287a3f8c1670a7d 0x704057884302be 0x189c38347f9981a)) (q (w 0x1fb43fc83930ea2 0x1fc414d829904ea 0x1e2c3d98a2d1402 0x1d84375887310d2) (w 0x23cc59781e912ee 0x82c106889303ee 0x1fc43eb4761875a 0x280451688730f66))) (q (q (w 0x1d841df86eb10d2 0x1412682f7075a 0xe9c3b442f78052 0x1d861eb840e877f) (w 0xbe43dc877b0281 0x30243f5840f197a 0x1ecc14c80511962 0x1e2c0b7817101de)) (q (w 0x1e8e1f887a28283 0x1123ebc6a90e25 0x1e34037824909b2 0x6d414c82951086) (w 0x18c068858d0366 0x28940f381e504ea 0x23cc606815f07fa 0x2cbc0fb81e90012))))) (q (q (q (q (w 0x1ecc105820d1126 0xbdc00286eb10e6 0x7dc21d41b3849a 0x6d43f8878e836b) (w 0x28b40d9824d0052 0x1bac43987b310d2 0x14840734029800a 0x11ac28241b381a2)) (q (w 0x17d406885210d4a 0x30ac1eb825a836b 0x20c2126c78b08be 0x30346078c4502ba) (w 0x1ae438d425b8426 0x1fc44f825b0e2e 0x175412688ff0282 0x183c30488e30a0e))) (q (q (w 0xcf42cf83bf074a 0xe4c4ca892b13b2 0x21c442088691402 0x1fac207838507a6) (w 0x8343b486eb10e6 0x1b7c4ef86e5137e 0x4e413a835e849b 0x1ecc3c5816f0532)) (q (w 0x74214425b87a6 0x21412689b085ef 0x21cc3f5840f04b6 0x25f4002820d0dd6) (w 0x131c37f40058052 0x314c6158abc849b 0x23fa12dc45f07ba 0x139c126825b0f46)))) (q (q (q (w 0x167c30786090baa 0x2c4ca892b13b2 0x21cc3c586df13be 0x21c442088691402) (w 0x1a64176400b8dd6 0x10046284385816a 0x1400581f711fe 0xd542ae40058052)) (q (w 0x30ac55f400b8e36 0x1e2c2fe845f18a6 0xa618b83110fd6 0x32f412684e70f29) (w 0x2204307860907ba 0xc5c1888029108a 0x1a8c32040298b3e 0x10ee34386d0877f))) (q (q (w 0x275c282c465077d 0x196c325888d0caa 0xf5c1d28abe8d4b 0x17f422f8c531856) (w 0x1fac3c5840f0822 0x1ae62cf8609108a 0x5ba002c6a50009 0xf4c38a46a593e6)) (q (w 0x1fb635186428f1f 0xc5c3de47f18cce 0xa1432147f98622 0x1c5a406c6a7100f) (w 0x354072481187ca 0x183455a84829027 0x20ae37289c6902f 0x3192416c0050b3e)))))) (q (q (q (q (q (w 0xa44838c0d0426 0x24e429986e5138e 0x229418789a513d2 0x3bc08c4851863a) (w 0x30040b781710d02 0x21444dc80851886 0x21143c5833d0346 0x1fe43bb883d0ffe)) (q (w 0x183c41d8a01197a 0x1c0a340c93913d2 0x280434088e9074e 0x17f2433c60f1076) (w 0x1e5450b8cbd142a 0x3ac5f68b2490df 0x1a6c176427184e2 0x9c416588b9016a))) (q (q (w 0x79c0ca80cf01a2 0xff410981e506be 0x160c2eb890702be 0x21444dc850f10de) (w 0x24e449d828b02c6 0x17544d289eb13d2 0x229418b8311061e 0x139c2838005063a)) (q (w 0x325c60a89c684e3 0x241c43e815f147e 0x24e443785d70e06 0xe9c2ea89a513d2) (w 0x176c40c87f885db 0x102c0d581c70712 0x1c1c44087eb0f2e 0x139c25286890992)))) (q (q (q (w 0x30544154389874e 0x1c0c43e8a3f1033 0x219c13888e9074e 0x2c3a138c00513ba) (w 0x31940f283330652 0x1fc45285330426 0x241c0a08c0d02be 0x20ec50089eb1276)) (q (w 0x23a420783d3074a 0x21143f58411074e 0x17641eb879492eb 0x271c65c89750bae) (w 0x26944f489390dca 0x280465e840f0baa 0x1fac20883a51076 0x310c1584a15908a))) (q (q (w 0xe9c50a89b9010a 0x1ecc3ff8411051a 0x211441e87eb0f16 0x287e4d2833d0c1e) (w 0x103c1d283d710dd 0x96c3c287e50822 0x32f43ab425b942e 0x145451f881510fa)) (q (w 0x1f1603c807f0f8a 0x103c40ac7df07bd 0x1ebc65e87e70576 0x1f1460882991102) (w 0x7941998b0e8f8b 0x27ac49d821318ca 0x2896232855c8fcf 0x4043c4877d02dd))))) (q (q (q (q (w 0xa6460187b1021e 0xa24452804700fe 0x269449c828b0fce 0x2ad613a890702be) (w 0xbbc3e283a510d9 0xd7c13a8a25156a 0x241c606815f07fa 0x27a449c825b0bae)) (q (w 0x139c28385d5134a 0x1b944e38a15143e 0xbbc3ab47c59372 0x30340af88330fce) (w 0x27a449c89070bb6 0x1f9e27385070baa 0x314c61583d7157d 0xe5c1d283d30fce))) (q (q (w 0x1e0c208840f08be 0x144465c88a50fc6 0x1b944e387c5094a 0x287c4d289e91272) (w 0x1f7441544a59372 0x28043c287ad043a 0x10443f187e5145a 0x24e425288e9074e)) (q (w 0xccc13444a5943e 0x22e416580af0d36 0x33c0688195134e 0x160c0f381e50196) (w 0x30340af83fd0426 0x27a449d8907142e 0x9a62ea89a513d6 0x20ac12d8c1d1089)))) (q (q (q (w 0x24e413485d70956 0x287c27389a513d2 0x1f8c516881884b7 0x96c47483a70822) (w 0x2142878513114a 0x27741388a1f094a 0x219c50f425b800a 0x23a41c482ec84d3)) (q (w 0x139c4f4893910a2 0x28aa138c3170622 0x175c483815f0696 0x9c44dc850f10de) (w 0x27a449c8311062e 0x9a613484e7134a 0x9a4138cb390821 0x144ee825b0726))) (q (q (w 0x3bc0c7858884b7 0x46412980da831f 0x1eec077818f0052 0x214284816f02e2) (w 0x214434089b9043a 0x1e4450183a711d2 0x24e419e87f90eee 0x21143c589a513d2)) (q (w 0x20ec5008cbd108e 0x144ee825b0c12 0x241c2fb89748053 0x24e437289c70d72) (w 0x36e30489a513d2 0x2140a086b90561 0xe9c1d280db1372 0x28040148411051a))))))) (q (q (q (q (q (q (w 0x20ec3f5878b0f66 0xcf412d8609108a 0x27744d289e91272 0x2a9c14c4029800a) (w 0x16042ab40db881e 0x261441680288233 0x192c2824029800a 0x19744dc865113ca)) (q (w 0xa6002802913ba 0x15620a0cb870aad 0x94e233818f82c2 0x22e42928441092d) (w 0x15542ac85ed00b6 0x183a12dc4671876 0xa45094269956e 0x1f942054029800a))) (q (q (w 0x2cec0b8428d8f0a 0x2fe40b08bde8563 0x1cac49d836107d6 0xd2e395881085db) (w 0x14014828b05d9 0xb4c167862a8053 0xf9438a42ed908e 0x11fa1c4c72b0662)) (q (w 0x1a8c26b4435886a 0x1a8c1c484a58cce 0x188c29e45058e56 0x14465168a010dfe) (w 0x3522c1c5611921 0x306c4c24589802a 0x14014820d03ee 0xa63a887e2800b)))) (q (q (q (w 0xac420746238816 0x30ac22f87428563 0x2cc429e468198a6 0x2f3a3bbc16f0d73) (w 0xe9c55147c58e46 0x2ba420547dd8b4e 0x204651685408fcf 0x1e061208781195d)) (q (w 0x23e240cc5f711f5 0x17dc47a482b8bee 0x20ce0af8a2a905b 0x1822428ca3b02dd) (w 0x167c30448678b26 0x21be2d3860890db 0x25d619883270595 0x1c4a40bc513102d))) (q (q (w 0x4e43cc4a158d0a 0x5c44f9860c8f33 0x287e236855893e7 0x1251dc339083d) (w 0x119c17b40058db2 0x111424f42f788c6 0x6da55ac5271547 0x115c24d4ab7832e)) (q (w 0x1e145944a6194c2 0x2ad604b8ab4957b 0x2afe24e803b0929 0x125a574c4570929) (w 0x5842ad4b0f80b6 0x1aa45734b2588ce 0x2ca605b81c095cf 0x39a597c6ab0e29))))) (q (q (q (q (w 0x1c52598c329019e 0x38259dc6ab07fe 0x17545014b4b8196 0x1f263e4831e972b) (w 0x1832064c0810191 0x142423d8bdd89da 0x300618a876097db 0x300e21786890c51)) (q (w 0x10f4607c7f510b5 0x280410e4c118d1a 0x3056643831e843b 0x1094211847b1311) (w 0x19a435186ca9833 0x2bc63448af09837 0x28ca60ec5d90c19 0x17b42aa4a338cee))) (q (q (w 0x95e16a8256983f 0x1baa4d5c6691355 0x20ec41e886b0a22 0x190457186429847) (w 0x30e61d08700986f 0x18e631c84fb08dd 0x173e2e984b10b9d 0x1be22e9c84110e1)) (q (w 0x31263398c3f8e6e 0x312e10585130c19 0x1406280806101a9 0x2b5220cc3eb0831) (w 0x1ca430c4ad58862 0x150e4128542989b 0xe22627c1530301 0x10c423f4c518d46)))) (q (q (q (w 0x315602f846e98a7 0x18ca5e5c05d1795 0x1a4c3684c5f8d26 0xd6c02e818298cb) (w 0x31b60a9855698d7 0x31ce2d383ab1405 0x2fc263ac6990e15 0x182441d8bf1945a)) (q (w 0x1c8420c4c798b3e 0xc1431f82888833 0x1c8438a463f80d6 0x31fe0a9855898fb) (w 0x155c640c4f908dd 0x24c4174c838ab2 0x25243298950990b 0x208c5de862c990f))) (q (q (w 0x494049817c9917 0x2f861848be09923 0xa225bbc43116ed 0xd645f08c9380ce) (w 0x32561f58b331786 0x326e38b854f06b1 0x1e7c4054c9d87d6 0xc9e1938416993f)) (q (w 0xa22654c7270e2d 0x14bc36842fb85f6 0x32b621885449957 0x32be1d282f50821) (w 0x32d62b3852f0c39 0x2ffa65bc7390c31 0x2fec0b54bff8402 0x31a62cf8c689973)))))) (q (q (q (q (q (w 0x2d5a65dc7350c29 0x1aac38c45438a86 0x14bc2b38614997f 0x4cc224854a9983) (w 0x331629a861a9987 0x26c46d4cc78e62 0x104406c8aa89993 0xe9c30781ab195e)) (q (w 0x267448b85a7040e 0x18b2003c4a3000e 0x159450541ab8cb6 0x2aa6253847e8947) (w 0x332e35485e90e31 0x333600e80130841 0x11fa667c1150685 0x334621184250cbe))) (q (q (w 0x6ae21182510355 0x1baa669c0a50305 0x197c6688cd5894e 0x2afa66bc08519a3) (w 0x266266cc4650a5e 0x28f44c44cdb8dce 0x2afc5744cdd9332 0x337e28f861c95d3)) (q (w 0x1562670c75b109d 0x155a671c55709f2 0x1e4c0d44ce58ac6 0x27c0be47938686) (w 0x33841a04ce78432 0x33ae440870299d3 0x27fa557c3a1155d 0x7f43044ced88d6)))) (q (q (q (w 0x33c618e840e99df 0x33ce12886510c59 0x155a10fc21f0c39 0x27f267ac55500d2) (w 0xcdc1544cf78742 0x5742ae4cf980de 0x33ee294861e82bb 0x33f621181110a81)) (q (w 0x5ba67fc6a3186d 0xe7c1a14d018102 0x34163e0831e9a07 0x125a683c5070c09) (w 0x32d2684c5230886 0x47407c4cb58bca 0x290400c4d0b828e 0x179430a4a0d941a))) (q (q (w 0x267c00c8ccc9483 0x343617e86cc999b 0x5442338d091419 0x17742c84a0d811e) (w 0x343e33a86f89a13 0x108210fc5eb043d 0xe841a04d11823e 0x34460968d109a27)) (q (w 0x14b468ac0b701d5 0x346628d86ce9a2f 0x305268dc71d1675 0x19ea48bc99d122e) (w 0x81c205499d8516 0x34762378554982b 0x336a68fc3d306bd 0x1b544d28153147a))))) (q (q (q (q (w 0xa041b7835a9a43 0x194c32f8999128a 0x34960a98be69a47 0x28b463486db1351) (w 0x2644693c6eb10d2 0x1b844c68d251a53 0x1b544d281531a46 0x2512690cd211312)) (q (w 0x11fa668c36f19a2 0x108c2128cd599aa 0x34ae5408944884b 0x99c696c2810555) (w 0x197c32989451332 0x34be047818484cf 0x3062635c14f18d5 0x19844cc4b119622))) (q (q (w 0x34c634a86329833 0x54c699cd231a4d 0x15bc4c48565131a 0x2694690856b1322) (w 0x3ec0be4d218daa 0x28b444a85410462 0x34de1408cda9a6b 0x1baa67fc66519fd)) (q (w 0x6ac4238d3990d2 0x26944a28d3b8cb6 0xd941b9836f12ba 0x31cc2e488d89a7b) (w 0x162c0f489a9199a 0x34f42a581810dba 0x13e42ea86e512ba 0x15940a985570ab2)))) (q (q (q (w 0x3442666cd21132a 0x15942ac8ccd172e 0x34844ca8d3d02a6 0x34fe1f5835c999b) (w 0x193466e4d418502 0x28b469c4cdd8cb2 0x2940d589449a73 0x10944348989108e)) (q (w 0x1b7c037895d0dd6 0x31a407d89a90306 0x108c66e8d390a82 0x34e64c68d3d02a6) (w 0x6ac4d486df12b9 0x21a4516884718d2 0x350e32c898d0dd6 0xd6c6a18d371289))) (q (q (w 0x34e42b789891a87 0x265469e8153199a 0x54c1ac4d459a42 0x20ec683849e9a8f) (w 0xa245168679014a 0x2b8c634859f08de 0x26a42ea84f9172e 0x54c36985570ab2)) (q (w 0x26946a383010ae2 0x34844ca8d3d1a8a 0x34f40a9835b131a 0x19e66668d21132a) (w 0x2b8e33c8d251321 0x2b8c33c856b1321 0x6ac1288ce88cf3 0x2f9a0d5c9450742)))))))) (q (q (q (q (q (q (q (w 0x60a571c1530ad6 0x31fa666c03b0082 0x1c3c37c4ce980be 0x2e0c1ac8557090a) (w 0x3442242c37302a6 0x341e0c0818519d2 0x25cc4ae81ab1349 0xdac1b2837306de)) (q (w 0x34ec36b89a48357 0x34963348cda9a43 0xa9c1e9830f0811 0x18b41248d3706ba) (w 0x21cc43487eb108e 0x266269bc4230dd6 0x349469b864d1502 0x34844a286d7134a))) (q (q (w 0x1b944ae4d218356 0x34864b98d211a4b 0x6040c2808d1a21 0x23d22bac5750466) (w 0x25740ad88d915c2 0x56e0978d110252 0x7a44c488171129 0x60403780a5013e)) (q (w 0x33742ea815b0306 0x15d44c885650aae 0x6ac21186d7134a 0x7a45a48a0282b7) (w 0x264411288d90b4e 0x6ac6838d210466 0x8bc05345758aca 0x60c0c08ce9090e)))) (q (q (q (w 0x34ec4ae40a7999a 0x56c4a280a7025e 0x6ac2b285590cf2 0x6ae1d08d2482b7) (w 0x25cc36b815b1349 0x25720adc5750356 0x60c07d812f0686 0x1094439806f0eb6)) (q (w 0x19e422389890dd6 0x111c4c48d230aca 0x6ac36b89a50cf2 0x2c42097c15b132a) (w 0x236444a85a70a26 0x8cc112822f1322 0x111c4c48d0703d2 0x25cc0ad89950cf2))) (q (q (w 0x26946918565025e 0x265422389890dae 0xd0a097c67902b6 0x25741d081ab81f6) (w 0x1bac439875b06ca 0x26241b789450cbe 0x19e40ad8995088e 0xdcc4d2836b12e6)) (q (w 0x71c0034233825e 0x23d417983d518e6 0x102c208899111b2 0x7a411882230432) (w 0x21cc3cb87eb0742 0x21c442088691402 0x8cc0bf40078dd6 0x20c44a800700de))))) (q (q (q (q (w 0xdbc4a2865f19a2 0x56c4ca84471312 0x25741b989a50cf2 0x4bc1b5897306ca) (w 0x1b744d440078aca 0x1152003c153000e 0x54c2b88ccd0daa 0x1082097c0070cf2)) (q (w 0x54c666848514b2 0x4be09786790afe 0x1bc0418d3510d1 0x108c69184250dd6) (w 0x1c4c6812f134a 0xa1c5c1842082b7 0x11942bd8645038f 0x246c48c815b1312))) (q (q (w 0x15bc51e42338cf2 0x19e448d8919084b 0x111c6998988888f 0x246c48c8007131a) (w 0x269411989910cf2 0x246c48c8d2b025e 0x56c4c442338cf2 0x10c69689450896)) (q (w 0x34a433c82330076 0x26241338007131a 0xec09789a50896 0x10e0a986790466) (w 0x56e09786e71349 0x4bc4d2804319b5 0x10c0ad8c188087 0x15ac6a189908087)))) (q (q (q (w 0x19e42388455199a 0x54c0218995000e 0x26420adc12f134a 0x15bc2328d3917a2) (w 0x26640a9815b1312 0x4bc4d280070dce 0x34f4021c043132a 0x56e2f487d6825f)) (q (w 0x2692119cae31321 0x8cc02183731a4e 0x4bc4ca8007131a 0x4be171826e800f) (w 0x266423281c717a5 0x197c4c4844b0caa 0x2514003865b132a 0x10c1b989a506de))) (q (q (w 0x197c4c4856f0cf2 0xdbc4d28945000e 0xd7a003c04306e6 0x335c45b404387fa) (w 0x1cac51041c7800e 0x99e1d0840a8467 0x26640e389ab1289 0x7544c442e38dce)) (q (w 0xb8e373899905c6 0x1ca4256851d15cd 0x4c00e8838888f 0x2f02225c9c50032) (w 0xe2c1ab448587ee 0xb741db8b15079e 0x7c456e43cf869a 0x12aa2bac5a115a2)))))) (q (q (q (q (q (w 0x222233cc4cf0b0a 0x2aca3ebc20f03fa 0x45c3a74817841a 0x167c3a84895820e) (w 0x6400e886091b3 0x342247ac8c70026 0x148c00c49198b62 0x29dc38a4ab38a32)) (q (w 0x2b861c582ca95bb 0x2b9e28981fb0c19 0x2c460a9856b0ab5 0xea41a082d50e0d) (w 0x344a5a4ca0114c6 0xe9c5014bc18482 0xa340b54bd18b4e 0x30662158632851b))) (q (q (w 0xac603f831d0561 0x1f625d2cba51739 0x29423ecc2410486 0x1b9c4974a5182c2) (w 0x1f62668c287199b 0x1cac38a4c219842 0x24e43338ccc99af 0x17945884cdd8db2)) (q (w 0x3426218862c9a0f 0x19846664d118482 0x21a44238d111256 0x192c66e891f0dd6) (w 0xc8619086d91272 0x206a31dc63b0511 0x333266ec11d0256 0xd8c1ad8d218502)))) (q (q (q (w 0xaaa691c6d91272 0x29da692c263006e 0x206c02d82ab04ba 0x24cc11f83551a4a) (w 0xaae07a83630642 0x348c1558d2106ad 0xaae1b186d91272 0xbf440d8263054d)) (q (w 0x9f45f1835702b2 0xbf61b18a510642 0x98c36f83cf054d 0x8fc1ad81591036) (w 0x294415583211266 0x24e469082fd06c6 0x7bc205423f8db2 0xbf62328bd28557))) (q (q (w 0x247c32a81d5125d 0x24e411f890b0cbe 0x334466e43cf8db2 0xd941ad86d91272) (w 0x102c1d386009037 0x8bc1118913119e 0x2fe4489460183d2 0x5f4300888b063a)) (q (w 0x1fac1ac83d31036 0x1ecc14b806f1812 0x1b6449c86eb10e6 0x242c1e782410486) (w 0x18060a98365047e 0x10ac2988567093d 0x24ac002862d124e 0x1fc48f888b0dc6))))) (q (q (q (q (w 0x1bc30088ad1842 0x21a43d98847052e 0x90412186eb10e6 0x242c19086d91272) (w 0x333211fc3cf047e 0x1fc0b8424388ca 0xf3e67481848643 0x30a2298c59f0a7d)) (q (w 0x144c30746018e52 0x222e1f58a849037 0x233e11f8bc1121d 0x1d32499c6a91a31) (w 0x1b6c495474d8452 0x29c45764a858cb6 0x2f4e35583b494e3 0x1c5a604c5070c19))) (q (q (w 0x334637c8c2186a2 0x233a66ec5e517ce 0x19cc48f8d1119c2 0x24ac36b89230c96) (w 0x3466369893d0daa 0x187a690c65d1a21 0x14bc54eccab153a 0xdc44858d21123e)) (q (w 0x1a1c49385690df2 0x1c0c38085930b3e 0x1d6c5de87e31102 0x248c5e087cf14c6) (w 0xe8436a892b0dae 0x24f468c823f121e 0x1d6c4674bc18da6 0x249c2cf87031102)))) (q (q (q (w 0x24f41d08bc10e6a 0x243c36b86d31246 0xdcc4564bc1847e 0x141c53947d98fb2) (w 0x1a1c20f86d103d2 0x2ef41a3862f0726 0x32b441388230eb6 0x247c2cf84310222)) (q (w 0x24f44958927115a 0x1b542b485710ada 0x1b5c37c86d31246 0x90419a867506f6) (w 0x244c39b823f121e 0x2143c042419782 0x22b448f84310cba 0x1b542b8856d1256))) (q (q (w 0x2f0448987370df2 0x244c1b682411216 0x192c3ec43479782 0x247c690884f0f66) (w 0x24ac120890b0ce6 0x243a317c3470cda 0x2e723c0c23f161a 0x1e0445687d98ae2)) (q (w 0x3484427875b0c5e 0x19cc332892b123e 0x90448583470cda 0x90436b89228483) (w 0xd1e2cf8a8c8483 0x193448f8a3d125d 0x90c48f462f8cb2 0x1bac43488471a22))))))) (q (q (q (q (q (q (w 0x156431782411272 0x24e436d892b02a6 0x90e36e89230482 0x1902317c1471479) (w 0x24bc35187130a9a 0x90c12089390dce 0x1e0636e89228487 0x8fe11f890f161a)) (q (w 0x1bac54289ab1215 0x24bc11f8a6310d2 0x24e412188ad0dce 0x28cc485423f8482) (w 0x24e432c865b123e 0x1a8c66642438482 0x8c429a861c915b 0x211c69087808463))) (q (q (w 0x24ac48f86eb10d2 0x19a433086671216 0x90449c86e7125e 0x299a11fc23f0c96) (w 0x8fc49e4781878a 0x242c32f891e847f 0x90c4958b5903aa 0x24e437586e7125e)) (q (w 0x233c53188690482 0x318211fc23f0487 0x233e0e0854b0dc2 0x242e1b583eb1a8d) (w 0x1c52487c6a308dd 0xfac1208939115a 0x2ae211fc23f1226 0x1c7411f424180de)))) (q (q (q (w 0x1cac1218912915b 0x8fe456823f127a 0x1402003c007116d 0x33f400341df83be) (w 0x140638e8a208487 0x1e02317c56f0c5d 0x1ca44c947818e66 0x15ee2bd8cc8915b)) (q (w 0x87233cc67f0cf1 0x54641421d8b52 0x244e0fc8c00916f 0x111a48fc56f1419) (w 0xd845d444478972 0x249e32e8c429247 0x96a3eec2070fb9 0x824158425b8ac2))) (q (q (w 0x29e1b580a68563 0x1f52282c4b30a09 0x16a412647d5898a 0x29e0a980a6849b) (w 0x10624d804114c1 0x24ae32a865b13ad 0x24be2ca859d0955 0x22ea49ccbc7190d)) (q (w 0x1c4a49ecb8b1576 0xd12506c6ad0bd2 0x1cc14b4a2184aa 0x1c7c3894a6184f2) (w 0x2aee3948cc4950b 0x24ba42dc80f10b5 0x8fc5768541112a 0x2e2e670862c961b))))) (q (q (q (q (w 0x276c0e64ba9868a 0x14bc2b98614839b 0x17942b582308ae7 0x232c5fa89088463) (w 0x3409b4bc192e2 0x166c29e4137802a 0x16a4585853c9803 0x602621ca01145a)) (q (w 0x2332630c147023a 0x221a102c889040a 0x81610281f103f6 0x186a643c5e50ab9) (w 0x1c0a662c5290b86 0xb9c5704cc9874a 0x29240dc81bb060e 0x55c2ab42e783ca))) (q (q (w 0x2b862328b8082af 0x1822666c71f18dd 0x2de267ec60d098a 0x8fc13b4b79847e) (w 0x1cf611f873c84ef 0x1d3a3a0c23f0e81 0x8fc3a1474f847e 0x1d2e11f874a8e87)) (q (w 0x1efa3dec23f0f79 0x8fc3dc47bf847e 0x1d1e11f87468f73 0xaea3abc23f0ead) (w 0x8fc3be42bb847e 0x1e5611f87948efb 0x32223fcc23f0ff1 0x8fc6194c89847e)))) (q (q (q (w 0x1a0611f86809867 0x12a201ac23f0069 0x8fc44a44a9847e 0x225628386d0847f) (w 0x2542688c5090f29 0x15944644d198dce 0x9fc1564d218ac6 0x15c445e4d23811a)) (q (w 0x46c09289a69a4b 0x34a633181d09a4f 0x1e52695c74b0f79 0x349218dcc8f0636) (w 0x2722692c6e91a42 0x2772696c6d70da6 0x44451c4d338dc2 0x26ec28988a69473))) (q (q (w 0x4c00c88629a6b 0x1b1a69bc9d1003a 0x12aa69cc6970a4a 0x16e447a4d3b8e9e) (w 0x81c4374d3d8b96 0x350e114841a90df 0x1b426a2c1590aad 0x2ef456546918d22)) (q (w 0x351e65684311046 0xa9a5e9cbd318f9 0x237a63ec2ad0072 0x2f8a6a4c1110212) (w 0x13c44874d4b86ca 0x9b61368632921f 0x1c6a54dc56f1535 0xe7c6674d4d94ee)))))) (q (q (q (q (q (w 0x353e2168d3a999f 0x152a6a8c59f19dd 0x15de224812d0aee 0x27ba3e9c7d310e5) (w 0x1a0c2c9859f0e16 0x355631989da9aa7 0xa6a6abc6610c85 0x1ac3204d5984a2)) (q (w 0x231a6adc6850c86 0x11b40ae4d5d824e 0x357e0a9835a82bb 0x35860a2814f0fc1) (w 0x5ba6b1c6e713c5 0x17340e04d6583e6 0x35a637389ea9acf 0xd626b5c11f0fc1))) (q (q (w 0x27ba649c3571926 0x7444db4d6d8dba 0x335e3428cd69adf 0x35841ac4d7187d6) (w 0x35ce21889da9ac3 0x313a5cfc067173d 0x1a1461b4c4f86d6 0x35d60a98184986f)) (q (w 0x1a1429a87290d8d 0xb0c19d8d778d06 0x35526bccd71058e 0x3556341842b0862) (w 0x35ee20781fd1209 0x21cc1e983fd0fd6 0x197c2a686eb0e36 0x260c1878685136e)))) (q (q (q (w 0x255434281d11ae2 0x35e44e88c3713d6 0x1536342864083a3 0x5fc092811b0851) (w 0xe9c4f74d7d8446 0x103c20883d30a02 0x54c6be88e7040e 0xa640378085118e)) (q (w 0x1bac43987eb0f66 0x9d423289b70cbe 0x15340e886431ab6 0x30dc4f58d7913a2) (w 0x260c18789370d0a 0x35c4161833b12aa 0x1e6c37541d1858e 0x27441e982070a9b))) (q (q (w 0xc3c34282310e2a 0x27ac360864b0676 0xb1c16181d10cca 0xeba3cdcd711306) (w 0xd941d7c96d04a2 0x239c6be806f174a 0xc3c49b81530f36 0x276c325833b12aa)) (q (w 0xb0c33289eb0cc2 0x11b40e88d71058e 0xc3c00283ae974b 0x179450a43af93b6) (w 0x2141d789d1186f 0x192c4aa8ba5118e 0x198433389b70d82 0x2e960e8866513d6))))) (q (q (q (w 0x231c4e284311601 0xeba6adc56b0abe 0xf244f743af810a 0x167c6a9896d11ce) (w 0x150429e8b0d020a 0x143c28484ab0e9e 0x11ec612807700fa 0x15944e2843108fe)) (q (w 0x356c4e883af118e 0x21a44388a2d1006 0x19f422c8ba50dd6 0x1b043258955133e) (w 0x19844ed8667136e 0x1f60e8866513d6 0x10c41c98d530ea1 0x1b941e989c50812))) (q (q (w 0x9444b6836506b2 0x54c3f587b3052a 0x1bac463887310d2 0x35c44c1830f075e) (w 0x2dc4521410593b6 0x1e6c2f387e111ce 0x12e42b58b111706 0x274414386c30676)) (q (w 0x1f43248275020a 0x26dc33289eb0d0a 0xb0c36086610cce 0x74432582c71ae2) (w 0x10592aa 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026920227352682521),(3,548888),(4,122608431923230),(5,130856783495335),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(20,176477790969924),(22,9887797135016103903245),(26,207993875794555023565875363844),(32,574473094970082794893888102536),(33,11141374102),(43,124824173590529663033212935),(62,1058472919381188776),(83,65289336950646552575287444),(86,16980099231),(97,99135754491495030974652441),(100,99135754568056224505602065),(109,257511175503540295367743766536),(120,127006345126038),(126,15503966398),(130,1058472917904720025),(140,74961665957367709642719382),(151,810740302977540228),(155,954862087519248519),(160,1117014767875162232),(171,122060287500435),(173,17181712591),(174,127008492478599),(199,14497136775),(210,138551283908638),(211,869298093987979421),(213,169334790389813),(217,7637744768021773295756),(218,127007485845649),(227,66525352976425),(230,1026940575633997924),(232,1058473471284486312),(234,1892553),(239,122607224676495),(258,711654512695975969),(270,1878069770868924493),(271,9445746394416664535185),(280,140752589103249),(281,15503728830),(287,15089819494550180372486),(288,339227006414595908330892869664),(289,186922681524277),(294,1711436583582441549),(297,14497161351),(299,10773389459995748507652),(300,10773348923201055662084),(301,1117009819066228856),(307,11806479192865823432736),(308,257520848017045989606123896840),(310,8707908163811694452869),(311,810742502202318980),(312,4612100385331260817440),(313,1026919682631049348),(315,2150190453584585897409895756611588),(317,1324114368627269638),(324,1035923583082487942),(326,19647332235236435579551764),(341,11806208975238779363357),(344,2398355975300804935697),(346,17247993920),(347,127007888842902),(349,1806001728584532012),(354,1135011022027219100),(360,1711436584655921197),(365,1053947328648847525),(369,991299),(371,318541185977412686956187226029941211709588),(374,1878058225996537901),(378,1711436584051941421),(379,70730204146716782342979716),(381,1035925232349929606),(382,127008962584742),(390,8781442908838572581009),(397,144294679032498808326202026140991415001134),(400,10330361346455935025169),(403,9445602264933595545775),(407,633896029395852146902847193233),(419,4612122914324513988628),(421,1053964371548799138),(450,76471494859125663271723153),(451,4464580457792821968916),(452,1071985367128088738),(461,4464580466589988864008),(470,4464580495730469937225),(474,9335106449725394895010),(475,8633927506343123763357),(476,9335106447525364908189),(479,15571148998),(487,7969822190145161576583),(488,3547423),(493,174826644299806),(494,12986944727088862855199),(497,8633945526239057166495),(498,1053948428495978658),(524,9335106449725059252384),(528,80273342496835),(530,127007083143318),(531,887298196832829572),(532,896305396087570564),(538,99135754586070623149162501),(541,1153049061915754605),(542,11953940561512800755716),(543,11953940565911115702276),(547,1135034664748851407),(549,981901280825409620),(552,954875284611965060),(553,1026932878649892996),(554,1026937276696404100),(555,1026937276964839556),(559,10330559509787811454981),(560,1468229558850871302),(567,1035941177416278150),(578,103366643671197),(588,257506036793989633953746812936),(593,14295490713),(594,1153048511958818992),(595,3088713),(596,207993875794555024665588318212),(597,15053020595190753755202),(599,923326993851793540),(602,932334193106534532),(605,986377388634980484),(607,119860593524899),(619,1153052362061488304),(629,127558852591782),(631,138553364283456),(640,16980435134),(642,1040444227354894498),(648,15385147565158326566997),(664,1531292599292960788),(673,3394583752918306299924),(678,4464580475937247068192),(697,9445746397716005167305),(698,3579091735397427044381),(699,990909029500002437),(700,136904298799288),(701,1031448023216103557),(705,127008492921033),(708,927837191354343567),(726,12147581012),(743,1135030266232471708),(745,3088737),(766,11806479192865621934111),(767,18858582120),(768,127008694321342),(769,108312969494662),(785,27808430103909514592354336),(791,127007083143315),(796,1076488417469587590),(797,633895727164379223349888606342),(799,131404995559591),(828,15053034108739421585474),(832,983009019136208714960300400665),(837,99516406202398),(838,1639370194458083372),(839,1639378441399271468),(840,9445872504003733618864),(847,1135037413527748780),(848,118760745984135),(850,1589788262325731336),(860,154487558414404),(886,141303955832982),(898,1607853793696514108),(926,1751936540138848260),(927,30527332484806378459922440),(928,1769950938648330244),(929,1787965337157812228),(930,563000535318700052),(931,1751958533056086060),(932,12986944728737727643663),(933,1823994134176776196),(934,7121298999746992775313),(935,1842008532686258180),(936,229254349103172),(937,229252201357332),(938,231453372358724),(939,1769972931565568044),(940,3514653),(941,3547445),(942,14352044320389790793794),(944,11806208967541325561887),(945,3318029),(946,21542936680),(947,1153027620096901296),(948,4464580475937112850464),(949,8412724170455587283040),(950,3514641),(951,3547409),(952,10330505466592283009044),(953,3088665),(954,12752044191),(955,27808430103891370167156744),(956,2097311),(957,3252503),(958,2435105338364073656324),(959,16979525716),(960,139101979811997),(962,3449113),(964,3514649),(965,3547417),(966,981897982156210240),(967,17181818943),(968,3318043),(969,27807507699133690547486740),(970,262470492037476332793191841836),(971,3547421),(972,14898749463),(975,3252517),(977,14899749023),(979,3252519),(980,3285287),(982,3449129),(983,3481897),(985,3547433),(986,140750373781534),(987,14794766178158820032578),(988,1783483730447679532),(989,14942340130748496445506),(990,1819512527466643500),(991,1842030525603495980),(994,16711999710),(995,138553431392286),(996,17614096554156082120596519043035627536),(997,154485410668564),(998,169882935853116),(1001,207261498900500),(1002,229253879308365),(1003,711647912471830561),(1004,1121522763401855129),(1006,563003284097843229),(1008,129202415255684),(1011,4612172442925433061408),(1013,3547457),(1014,15571148966),(1015,9445804952206936744081),(1016,15503794342),(1017,3252549),(1018,3318085),(1020,14905446628855839596585),(1023,3449161),(1024,3481929),(1025,3514697),(1027,130857454854319),(1028,3219821),(1029,14610298737421724516418),(1030,15571148975),(1031,3318097),(1032,229253879201812),(1033,4219251282054889266484086431613062),(1034,1801474489457164318),(1035,711652310518341665),(1036,122609774264350),(1037,12986944727637813362705),(1039,229254349103124),(1040,1715926989540073545),(1042,3514709),(1044,80273342496875),(1045,122608968859678),(1046,14965825566),(1047,756685010740740136),(1048,1026900988382969956),(1049,1507487),(1051,900800198816596040),(1052,954843394345042004),(1056,3514721),(1057,864771401797632064),(1059,3416421),(1060,3449189),(1061,37782658488106155097006109),(1064,1337586683192983560),(1067,1134987379439861884),(1069,2990417),(1071,1035908187637710950),(1072,684627416702812184),(1073,1008886589873487968),(1074,810728206269186100),(1075,1585388571379613728),(1077,3449209),(1078,12987070831177568526368),(1079,12987070831177568362525),(1082,657604719426961424),(1083,1387164214124421140),(1084,229256563753020),(1085,107598382910851808959569961),(1087,563009333223923732),(1089,1387164214594281513),(1093,1153027619828342944),(1094,1026930674324283433),(1098,1153051262549622865),(1099,1878056573977665577),(1110,123709823844559),(1115,1035946674974015635),(1116,1117012568181407864),(1127,544758907139040309621623595156),(1128,1878060425221546020),(1132,1878069770600489028),(1133,8449622214435878797445),(1146,981897982155882520),(1147,711649014467035166),(1157,1581209),(1159,1076475223330054278),(1161,1441187618040832017),(1163,20251647521559262446026768),(1164,139103322202266),(1166,9445804950009323200717),(1167,8634107674519286259847),(1169,9445786914167115235488),(1171,99135643833552435346219033),(1173,1035953266741813289),(1175,123314344747336099095494722),(1177,1153049061848850608),(1180,1035937876733272169),(1182,900803498021822473),(1187,1053966022829768839),(1199,1697892797807820832),(1210,1053948428160475298),(1221,8412616104406569263134),(1223,810733703222796349),(1225,1153045214430691535),(1227,8412616116501197168692),(1229,9298185943824139755625),(1230,9150634525732254580777),(1232,810732055700734004),(1233,130857454854313),(1235,1116972980930379896),(1237,1892521),(1273,29319919473846178935898120),(1274,29319919527889374464344072),(1275,828761848849604741),(1276,6936804533563372576901),(1277,6383316631413488566420),(1278,1387155418501259289),(1279,14497210566),(1280,3416445),(1281,4612122919274463854624),(1282,4612172460519766851616),(1283,633901773380122492104516804758),(1284,544759509646406076895413289100),(1285,14496817305),(1286,140752992346319),(1287,1387141674135953433),(1288,77380439978838845611835432),(1289,12147720312),(1290,17181794526),(1291,32040039506528530462162974),(1292,9445746397716005191881),(1293,14496817302),(1294,972876485625282590),(1295,127008089751687),(1296,1387164214124249093),(1297,17181761729),(1298,127008492822678),(1299,101166211129494),(1300,9445854480807251869865),(1301,12349333654),(1302,3416405),(1303,2892117),(1304,101709120864280),(1305,15503794345),(1306,864747208380514344),(1307,1445708812874547232),(1308,25692072022796618007052313),(1309,9445602263833815285905),(1310,127008090169494),(1311,3449173),(1312,1153045214430691536),(1314,1153058408301666488),(1315,8117540287063462060180),(1316,67101249760377172994998414),(1317,16711122996),(1318,1153060608197492924),(1319,131404123177122),(1320,12349415559),(1321,905332937381265540),(1322,6936804533563641110676),(1323,9445602261634255151257),(1324,136902687768711),(1325,77380034150470326601253037),(1326,1441256888481480736),(1327,101715093651496),(1328,89464348038143194538647559),(1329,3416373),(1330,1153060607593390268),(1331,1153060606586618013),(1332,1481701871268839432),(1333,2793781),(1334,382843355278901268),(1335,119307280253000),(1336,1607840598483181641),(1337,29319845709414273399390228),(1338,7969952819276588228755),(1339,128655679652002),(1340,2398346974700163596320),(1341,8560158546095726952584),(1342,3088705),(1343,77380587521269540660576461),(1344,127005942423702),(1345,999920078253432979),(1346,139104194666718),(1347,84122774044702),(1348,12349366422),(1349,7416460413525734768776),(1350,563000534983155732),(1351,563003283292266516),(1352,563003283292266521),(1353,4624934140076169162931527503552660),(1354,4612100382582011887636),(1355,1711436584387575837),(1356,7969952819276588228756),(1357,7416311777694326096017),(1358,435603969741889489191269949444902269493308),(1359,8560262138234816569353),(1360,136901613223960),(1361,70125667467949770584162437),(1362,7822068051783042080809),(1363,2629929),(1364,13909313446075121041416),(1365,8560262140434176311432),(1366,8560262144832491298952),(1367,563000535318700068),(1368,563003283292323869),(1369,8634089656273023344775),(1370,8560262140434175893637),(1371,66195625320336024197562508),(1372,257520848090832965900962103304),(1373,1013431976714305681),(1374,1265547233580154912),(1375,8560262142083443769477),(1376,4612122918174146920480),(1377,12581147876616525348872),(1378,194069977014340),(1379,139102919057565),(1380,62871706505693199774892168),(1381,13134550210372348321833),(1382,250091696365773245791533867033),(1383,89464348029142593159110694),(1384,1531277205324603421),(1385,169335864074260),(1386,4612140932572992053308),(1387,13134536684180303421481),(1388,77379886400858657276559517),(1389,8412616123095850721344),(1390,1153052362195435682),(1391,9445602264932789231649),(1392,1040455223679320265),(1393,1843353),(1394,1153052362061512877),(1395,12986944728737324982289),(1396,574473094970082798742581878982),(1397,1261090910939324424),(1398,1531279404817883209),(1399,810733700538114069),(1400,4612140932572992086084),(1401,4612100396326712680473),(1402,169880721203220),(1403,563000536660934676),(1404,4612122914324849532953),(1405,414377898519330836),(1406,9445602263833815408807),(1407,633901471222454571343560442028),(1408,99135643779503741924089881),(1409,208923115102300),(1410,67102393593621030745907350),(1411,208919893876828),(1412,8412616116498780954676),(1413,1711436584052170821),(1415,65289669010057028514799751),(1416,123709957914777),(1417,475423382946137693177195593753),(1418,8633945525140149616802),(1419,257520848017045989606124191776),(1420,136902620446792),(1421,120960977199261),(1422,1261083214357930004),(1423,12986944728738130296861),(1424,9445804952208547750093),(1425,2924841),(1426,122060287844487),(1427,10330415389651463487507),(1428,66498484090639526938181777),(1429,756683907134595081),(1430,29319845686869884097691656),(1431,17181425839),(1432,7674633752569565028492),(1433,17181819073),(1434,3394583733124747935764),(1435,154487558414356),(1436,176480005619772),(1437,17181302943),(1438,1261089811427696662),(1439,10330505466592283009046),(1440,136903425556564),(1441,15973728415),(1442,10330415389651463372805),(1443,89464237222577360865640456),(1444,1878069770264682541),(1445,53198639737299335484866695),(1446,62870636653085369849487502),(1447,7674624745369370738828),(1448,89464237222577360865640473),(1449,716158662482231443),(1450,959354142341644435),(1451,235299515310100),(1452,15504023721),(1453,1153058409375269017),(1454,136904768684216),(1455,66499000599473590939918484),(1456,68725181423645),(1457,186926976696405),(1458,9445602261634255282336),(1459,9298023808193998979227),(1460,15973728443),(1461,11806208974137992675345),(1462,136901277941812),(1463,562996686692261908),(1464,113260906135695),(1465,89464347903039054343880729),(1466,1531292598487195668),(1467,102762421323924269040902169),(1468,2150128559605231334346751075393563),(1469,227806659411078104409348145160),(1470,66497856833787026402869393),(1471,123709555335366),(1472,123709756735686),(1473,14497136787),(1474,1531279404348022804),(1475,136349576364152),(1476,1843393),(1477,1391669466240679972),(1478,8633945525139679756445),(1479,140752589406367),(1480,77379886400860857776226464),(1481,9445602261634590810272),(1482,8227810860160369786912),(1483,13356171399),(1484,8560302678878136598664),(1485,1121523315909263513),(1486,1035946673900421273),(1487,7969822193993922060423),(1488,1121523865665339576),(1489,11363757328497979400212),(1491,633896029395834128106291200157),(1492,3837377668280903565332),(1493,136904970149960),(1494,1535786853541388356),(1495,703177750965524787600768081940),(1496,633896029395852146902847193247),(1497,12349366425),(1498,1153045214162182304),(1499,9445746394416463216797),(1500,9445746396066468855965),(1501,1121524414547656776),(1502,3481957),(1503,7969822190145161576581),(1504,1134975279308193816),(1505,12953518246),(1506,123709958037654),(1507,1035937873579024425),(1508,8301863583471933505672),(1509,127558852092039),(1510,67102393539577835217404039),(1511,17181761758),(1512,4612122919272651685917),(1513,9335106449725462126754),(1514,99135754491495030840434705),(1515,127005942268039),(1516,77379886531457549583270047),(1517,67102393539577835217404049),(1518,12986944721041146568736),(1519,9445588750834836193414),(1520,16040525999),(1521,12349464726),(1522,70126220906302428157116551),(1523,15101264022),(1524,1053943479418503318),(1525,12953518230),(1526,871608923411475773052359835680),(1527,5192876282482411811793592086970527),(1528,1878069769794920477),(1529,9298194926832661831741),(1530,12148007065),(1531,9298185943824139460677),(1532,12953493654),(1533,1265562078530797588),(1534,27808430103891370167140360),(1535,3579051193653321211912),(1536,1531292598890307652),(1537,13134644787616005333065),(1538,13288783967),(1539,12986944727639021322271),(1540,1585381974309847072),(1541,87421711712403),(1542,99516473909395),(1543,2990405),(1544,32946918275626545650696196),(1545,1531274456545337369),(1546,11806353092076257116189),(1547,12953518239),(1548,1062977070777532485),(1549,1062976519612530857),(1550,12986944721041146249247),(1551,14698610886),(1552,140752388038807),(1553,13023964332519596982357),(1554,1531277205727518788),(1555,17181425823),(1556,140752992321726),(1557,10330559504839942021139),(1558,194069977014292),(1559,3579091739247865233428),(1560,1117015316960477304),(1561,307041168527758110209454997532),(1562,16980123807),(1563,17181794529),(1564,1711436585125814325),(1565,14497210569),(1566,1117015316825890936),(1567,1121523865061171384),(1568,62870636594536924620849285),(1569,229256563695693),(1570,62871559003799854209179781),(1571,139103120662718),(1572,1121515067961516216),(1573,12986944728737324933137),(1574,1013431976714764448),(1575,972883633122779284),(1576,1053969319351165090),(1577,99135754586077220420763656),(1578,1035941177416278153),(1579,896302094599389212),(1580,12987070831176964505632),(1581,15973728449),(1582,138553901154425),(1583,1044961021390258340),(1584,7969822201690503454867),(1585,972891332254359702),(1586,9445777926760882086064),(1587,1116980128896811128),(1588,1531292599292960835),(1589,972878684850651271),(1590,14899937433),(1591,17181687967),(1592,16980361375),(1593,4612122919271846379549),(1594,1153060607593250989),(1595,14899789983),(1596,37782510954692559136620573),(1597,37480722203628425615786028),(1598,8560118009301034123397),(1599,14497136793),(1600,1035950523265114246),(1601,1035946674974015622),(1602,50780529785106249844572200),(1603,15101116566),(1604,32038895664264827462058000),(1605,1535784654316535844),(1606,12433582936723997425730),(1607,262470492148165809933201719312),(1608,55616491367525793297211525),(1609,1035932380249309352),(1610,1153047961397559464),(1611,122060086517910),(1612,16980492510),(1613,140752052535480),(1614,140752052560056),(1615,10810269458237556883522),(1616,16980361406),(1617,17181688001),(1618,1818817),(1619,138548599619708),(1620,136904097407166),(1621,9445795942809799827632),(1622,12544240884268099248148),(1623,114859759342597481028755488),(1624,208915598762076),(1625,1878056576125411401),(1626,140752589496480),(1627,75263934305763913476087968),(1628,27808430103891370167156756),(1629,9187491980684071469264),(1630,1711436584052072507),(1631,140752388079791),(1632,1153045214564942025),(1633,8117540287063193264261),(1634,9445746397714998100125),(1635,9335065933273747423377),(1636,1711436584052072493),(1637,140752589545662),(1638,139103322226847),(1639,1387155418836803613),(1640,9445854489604754440343),(1641,65289410679062857111486612),(1642,4464580480335830614024),(1643,15772164286),(1644,8560329705424709820549),(1645,15436030019),(1646,1153058409375604952),(1647,77379554490087314904318097),(1648,2924853),(1649,14497210518),(1650,136904097570966),(1651,55616823417926319323906193),(1652,118757524578439),(1653,237502900961340),(1654,15503917263),(1655,12986944728738600329247),(1656,11806208975237504303121),(1657,13134545706772720951337),(1658,14899937415),(1659,11363757346092111798297),(1660,8560050449808729710601),(1661,9445746396616225038496),(1662,1585320401457225760),(1663,2040039),(1664,10330505461644010897425),(1665,1387144422915022868),(1666,14314894102872073764880),(1667,15101116569),(1668,13134550210373489336356),(1669,99516138332307),(1670,9445804952206936891567),(1671,1153058408301527209),(1672,17614238560735380151456110419145769004),(1673,1387177409069359140),(1674,62871706577752443885592712),(1675,7563957791726800871560),(1676,126455112474664),(1677,16979976351),(1678,8486502191784751857798),(1679,11141300287),(1680,119311306784792),(1681,8560118009301034016903),(1682,136903760969752),(1683,9150292209824074612856),(1684,130857387729097),(1685,262463237744553761983627837444),(1686,16711123028),(1687,65289410679057909309161607),(1688,1044961020786090148),(1689,136353737015396),(1690,9298059812248247607377),(1691,1008926177124515936),(1692,9445872507302469804233),(1693,262470492037476332790507159556),(1694,9335047910074916995096),(1695,106115221471382),(1696,1040437629144080534),(1697,77378373754336014173970577),(1698,14899937427),(1699,257522056942888122232294678548),(1700,954848886466486293),(1701,99517547618454),(1702,1071985369074204834),(1703,17614096571487847391846150224063021060),(1704,106390084249006641368277023),(1705,9445791415012325826645),(1706,8671014639922697543749),(1707,130857387729062),(1708,89464348029142593159110664),(1710,1058445428771692568),(1711,12349391001),(1712,1058450378385989764),(1713,15772467321),(1714,10330316306611169271816),(1715,41875225666782005694628608560306749580),(1716,16644923495),(1717,8670929065486759018628),(1718,15772328060),(1719,1071985919501590600),(1720,1925313),(1721,1058471262462484549),(1722,972878685320454280),(1723,129208187363473),(1725,96722736250507049266823216),(1726,4381493223491685054086858595696774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755665,get4 s2755665 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755665 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41446380850735 0x1a1403e864904ea 0x26dc3258955061e 0x74433289eb0cce) (w 0x41634289a280fb 0x4120e8cd5d11cd 0x1f603e82878cd2 0x35b21cdc12d1ad5)) (q (w 0x1f46b143af8742 0x7a40ee81ba8793 0x354430480fb120a 0x27142e6859f151a) (w 0xe842fd84bd0966 0x17544f7886f11ce 0x10243f488410dae 0x25b41e683d30742))) (q (q (w 0xb0c36c87150e26 0x260c18782c90d0a 0x1c8c36989ef1ae2 0x1be20eec3c913d6) (w 0x27442b4872506e2 0x7761e489eb03ba 0x1b0e1ca839d0f7d 0x27ba3cdc73513a1)) (q (w 0x28424e49a38da6 0x2c361288a789487 0x1e525d2ccf51a39 0x15bc5214d1d874a) (w 0x356e2188aca9487 0xc3c1e983fd1af5 0x268a6aecd711306 0x1fac6ae49a38b3e)))) (q (q (q (w 0x175438a8605108a 0x27144d186850e26 0x1c8c36385070dae 0xf244f586850d06) (w 0x77419d8d7713a2 0x7766b882c70586 0x25b26aec3731abd 0xa6c1288d6b8db2)) (q (w 0x276c18787e50f5a 0xc3c106840f010a 0x35b61e98d711306 0x1c546b68d5d118d) (w 0x77432586850cda 0x35b6106840e9abb 0x1f44f18d5d1ad1 0x35745d58d689abb))) (q (q (w 0x35760ee807d13c6 0x1f820e8c20703a1 0x19d44f54d778236 0x7746ae89550792) (w 0x1bfa6aec1dd0d82 0x1b040ee4d798b36 0x1b061fe8b8e83bb 0x30da3c7c6850f1d)) (q (w 0x7766ae89d103ba 0x2144b6811117f9 0x276c218820d000a 0x35ee0a6855a9abb) (w 0x5fa6bfc0850535 0x1baa62ac55918aa 0x1ca461b4d8190d6 0x3616035818e9b07))))) (q (q (q (q (w 0x1ac2374d878512 0xf2436c89ea9b13 0x74610681d09b17 0x15c4376870f0aad) (w 0x1bb61e489eb02a6 0x2d6a6c6c33f0821 0xf244f586ed8dda 0x363e0ee829f0542)) (q (w 0x1b4c4d18af313dd 0x1b5c2b489c513a2 0xa841e489eb0df2 0x363c46381dd053e) (w 0x362c4b68d711306 0xa8657c89ee853f 0x27bc4e28af90f35 0x231c14f86d30dae))) (q (q (w 0x260c6c5896d1b1e 0xa7e1e489eb1ae2 0x276c6ad8b23159d 0xc3c325866d1756) (w 0xf244f581dd04ea 0x29ca3cdc29f12aa 0x26dc10689a31aaa 0x141c29a853313a2)) (q (w 0x260c34186850d8e 0x35c419d83c913d6 0xa24006833d04de 0xa7c03e81dd058e) (w 0x9be088879b0586 0x1cd439782a113a1 0xf244f5898304de 0xdcc376426f9ae2)))) (q (q (q (w 0x27ac3cd826f118e 0xf244f58d6b0792 0x27142b18d8684df 0x774163829f04de) (w 0x1f61e489eb00fa 0x1f434186850d91 0x2bd41a141dd8e46 0xa7e33281dc84df)) (q (w 0x351c0888b9d118d 0x192c5d5867512aa 0x268c14f82a183ba 0x1b5c377896d138a) (w 0x231a14fc1dd0db2 0x11f4493845918fe 0x228c42680831006 0x255428385351596))) (q (q (w 0x2eac33a86cd0862 0x192c03e86830d0a 0x1bbc163c96d03ba 0x1ce436b89c50db2) (w 0xa7e0ee829f13a2 0x77414f866d13b5 0xcee0888752853f 0xf260ee867512a9)) (q (w 0x1b642b882a112d9 0x2eac4d18d5d118e 0xa7c4c183c90cca 0x19b44ed86d7138a) (w 0x1b64163429f83ba 0x271414f89d10ad2 0x77433689db0dae 0x208437f429f8e46)))))) (q (q (q (q (q (w 0x774378829e8543 0x1044553829a83bb 0xb1e032846e853f 0x2e121e4c43117f9) (w 0x30dc29b447d8222 0x260a376c4b90966 0x95c31447399ae2 0x3fc69d42578c5a)) (q (w 0x12a601884a88f37 0x30a410c1dd1ad1 0x1b2c320850708b2 0x197c03e86830d0a) (w 0x220a426c1dd13d6 0x21cc3ad89a38742 0x7744f5865f0dd6 0x2a9c002896c954f))) (q (q (w 0x200c426866113b6 0x255432f86eb10e2 0x1ce441089e3050e 0xa1e46381dd13d6) (w 0x3002426c2d11a55 0x1d1c42a4aa78862 0x2bd63a587f89597 0x145a591c7f90821)) (q (w 0x1ca44e84517991a 0x7544f14287850e 0x2d525d5c9b71042 0xa1c5d5415582aa) (w 0x274429a88a2850f 0x278a5aac20d0412 0x26dc33388219042 0x1f434186850d92)))) (q (q (q (w 0xc743c7840e9757 0x1b345aa85351146 0x1fac03e86830d0a 0x13b4405478f90e6) (w 0x183c30685970b46 0xc43a1878f13a2 0x5bc0b8805301de 0x2eac06180850906)) (q (w 0x21c43c588031082 0x267c33e86eb10e6 0x1b2432581dd13d6 0x1a143668b550a0e) (w 0x1bb2276c07d0d06 0x13b44aa86770a6a 0x1a1403e86c90d9a 0x175450a44ed8d06))) (q (q (w 0x13b44e886ed8c1a 0x2d5437588711082 0x1b24366864b0a0e 0x1f43418685050e) (w 0x7744f588c70e72 0x13b638e89ee850f 0x132c3074287850e 0x30da3c7c50f0906)) (q (w 0x21043764bab850e 0x2eac4e886eb10e2 0x1b34325850716aa 0x1a0c34282870d92) (w 0x27ac463873900fa 0x1d043e1428783ba 0x1bb618f807b00ea 0x1c0239cc5850dfd))))) (q (q (q (q (w 0xd8c1ac47c38732 0x99e1068266918f 0x316a5aac59d0c1d 0xec2a54bab8d0a) (w 0x12342438632986f 0x1ca429a86cc890f 0x27466c189d0891b 0x316e30685131145)) (q (w 0x13b2646c0af1411 0x30343f04d2b8742 0x239c451805d0126 0x83c0e8817d120a) (w 0xa1c0f481fd040e 0x257c37541d193a2 0x34ee36f89ee92bf 0xd6c1e981d112bd))) (q (q (w 0x7744f5836506b2 0x233a6a3c28702a6 0x159445182231536 0x239c4e2831d0252) (w 0x21bc2cf87690b26 0x27bc1e681fd19de 0x1c542fb871d120a 0x1a1416189550e36)) (q (w 0xf4c14381530592 0x274437588711082 0x260c0ee89eb1a8e 0x351c1b783589a8f) (w 0x351e1e9828702a6 0x20846aac5f701f9 0x27444af81fd120a 0x260c0ee89eb1a8e)))) (q (q (q (w 0x257c0fe890507fa 0x7744f5898313a2 0x6ac67348219a8e 0x83c3ad89051146) (w 0x1bac4af887303fa 0x7744f5815313a2 0x20820d5c28706de 0x15bc6694cd799ae)) (q (w 0x89458f88e699a7 0x339e4e8828703d2 0x144c3718d730905 0xa1c037809f1146) (w 0xfac66b4d4793a2 0x35044f148219042 0xde40ee89eb0dce 0x167c69d4cd7850e))) (q (q (w 0xd6c0e886091a77 0x54c3728365138a 0x228a0e8c9d1050e 0xa1c0f4820f1536) (w 0x21040e84d4193a2 0x27ac375896d10e2 0x1bac4f541d183ba 0x10946b14d5d83ba)) (q (w 0x35a60ee89eb050e 0x211c6b5c43115ad 0x27ac37588691ae3 0x27bc36d89db03ba) (w 0x20841d789c50742 0x26da6b9c95503a2 0xa1c0a98d731ad2 0x2b4c1524d699306))))))) (q (q (q (q (q (q (w 0x23403e836f04fe 0x49408d87e1050e 0x239c569c28701f6 0x1bac439875b073e) (w 0x35ce4c181dd13d6 0x360e489850d0f29 0x88c2ca89051146 0x18243068cfd0422)) (q (w 0x15bc0528d4102fe 0x2744143899f0cfa 0xa1c1b78d608cfb 0x1c3c6a98608933f) (w 0x11bc482800b03fa 0x3e4540835b0326 0x260c25c86850fc2 0x267c143836f13a2))) (q (q (w 0xa9433882728017 0x2c046827f1a46 0xdbc19e807d0586 0x88c62d400b850e) (w 0x267e4e8828703d2 0xdbc005809902f9 0x2e4db899f050e 0x2a4cfc4330a89)) (q (w 0xe741c98d730cfa 0x1fac1cf88e7072a 0x1bac438884110e6 0x74441083af138a) (w 0x35a44c181dd13d6 0x1052005c28702a6 0x210467381d187d6 0x1f41b586eb10e2)))) (q (q (q (w 0x2c4108393050e 0x34fa1d7c1dd13d6 0xa1a33ec28706d6 0x219c2a5439b8736) (w 0xe6c0c080a703d2 0xdac33e85591b0a 0x2104143856513a2 0x27ac00586eb10e2)) (q (w 0x29e1d789c503ba 0x335c0538153050d 0x2e14381530016 0x1754143856f0aad) (w 0x167c65940a78016 0x1b8c4f789db0737 0x21a405389b70dbe 0x27440ee89eb0dd6))) (q (q (w 0x175438d40a792da 0x1c6a1d7c00b0d0a 0x2c2ea868507a6 0x350467888a28cfb) (w 0x1f8404d81251afa 0x15bc6a28b250ab6 0x2c2ea8287126e 0xa1c0928d769043)) (q (w 0x2854695895e90cf 0x274400585d503fa 0x11ba49bc1dd13d6 0x15741af86c90c7a) (w 0x1a0c25c86850e12 0x76c00585d500fa 0x24c0e080e1036e 0xa1c108807d015e))))) (q (q (q (q (w 0x76e4338b530fc2 0x359a25cc20f19e1 0x2d4c3f080af03b6 0x17ec25e84b310ce) (w 0x76e143821113a2 0xd3c036846d1ac5 0x78c07081b102fa 0x76c04380cb075e)) (q (w 0x14e400585d500fa 0x24dc48282111042 0x19f425c88a3050e 0x1bac43987eb014e) (w 0x25544c181dd13d6 0x1b6c4ed406d93a2 0x1b41c983cd112e 0x21a44aa82c90586))) (q (q (w 0xcf40ee89eb0dd6 0x29c66788e7014e 0x260c37588730eb6 0x2eaa036c1dd13d6) (w 0x1b6036800b0baa 0x29e4e285650aad 0x2c2ea828700da 0x144c69d860e80db)) (q (w 0x5f40f482231146 0x26dc40188411a8e 0x35740938cd310e2 0x2744036828706ee) (w 0x144c2c9860e8363 0x30445181c1041e 0xb0c0be8099013e 0x3064e882870966)))) (q (q (q (w 0x2854307859f09d9 0x7a411188a30a26 0x274400585d5050e 0x6ac1e98d6083b7) (w 0x5f406080990726 0x2b4c66989b703b6 0x1d6c036828706de 0x1bac438884110e6)) (q (w 0x6c44b681dd13d6 0x2bb44ed40c19306 0x334c4db86cb0ce2 0x2104307850716c6) (w 0x35744348871145a 0x1f4341868506ee 0x260c103806d050e 0x274406088e70b42))) (q (q (w 0x6ae3ad8cce80fb 0x1f44b686eb10e6 0x27ac4c180c111ce 0x28b4568407d83ba) (w 0x1b466b807c8183 0x2c2ea8287014e 0x278a005c28702a6 0x255432a865f1ade)) (q (w 0x27ac005864b0d0a 0x4146b1406d83ba 0x7744f5800b0c96 0x45c3a1400b80da) (w 0x1f62f58ccc80db 0xa22053c71f0e2d 0x4160f380630606 0x6c610b804307fa)))))) (q (q (q (q (q (w 0x6c20edc0431199 0x1ca438c41b18bd6 0x1a8c2f583fd03bb 0xa6c178827a83c7) (w 0x28ac4784287852e 0x19fc61c89808587 0x9441cf83488593 0xebe664868c86ef)) (q (w 0xf3645986df1195 0x2fa2259cbf511f9 0x2c1b2835b048e 0x199c2978494897b) (w 0x18f6333849489db 0xd6a33ec3c71525 0xdac5f5468386ca 0xf9c12382ca8d0b))) (q (q (w 0x2c1ac835b07c2 0x8c017829a87cf 0x20861b288ca8fc3 0x1ee2143c7a5050d) (w 0x19841df47a58626 0xc6618c87a490cf 0x1ee23d2c3990681 0xa22451c3d507ae)) (q (w 0xf409748e780c6 0x4be1f58c46807b 0x1a32482c24706ad 0x25563838937899a) (w 0x2f0a4b6c6a31aad 0x12cc45f498386d6 0x22d45fa88f28967 0x271636d8966936f)))) (q (q (q (w 0xb2a1f2c00b07c9 0x2c50342cb8016 0xf8e00583e293a3 0xee24edc00b15fd) (w 0x2c1db43b98016 0x278e0058b14876f 0x2e9a4f5c00b1719 0x2c5d849ef8016)) (q (w 0x248e0058922940f 0x29da16dc00b05b5 0x2c5c84a158016 0x2b4e0058bee94ef) (w 0x2f621dac00b0769 0x2c5f44aff8016 0x4e0058012962b 0x62197c00b065d))) (q (q (w 0x2c00e40198016 0x251e0058946803b 0xd2a1c4c00b0711 0x2c4ba434b8016) (w 0x2d4e0058c5092eb 0x2b6220cc00b0831 0x2c17b4ad98016 0x247e005891e85ef)) (q (w 0x2aca56ec00b15b9 0x2c1734ab38016 0x2d8e0058d4c85cf 0x27b2005c00b17a5) (w 0x25b44984b8d9962 0x25925c8c247125a 0x4c43244b38966 0xca4353830c974f))))) (q (q (q (q (w 0x7442b430d850a 0x146455980130d4f 0x6442f45238a46 0x1252559c013003a) (w 0x19a4275466b8cd6 0x7400c8ba689d7 0x19c41308d309757 0x260e12389829763)) (q (w 0x2f4e009801d105d 0x1c1a57fcb3b15fd 0x643534b3b8742 0xe743de46a78026) (w 0xe9c4694bd9872a 0x22fc088896497d3 0x2fbe104888697d7 0x2bbc45481151165))) (q (q (w 0xb2c1ff8bcc988f 0x2f36183871a87ff 0x295233ec6e30cf9 0x29561fd8a15076e) (w 0x1e52628c27f0d05 0x4944314c5b87aa 0xcb416541258236 0x6541654cc98646)) (q (w 0xee40e081bb016a 0x33361eb87948377 0xfce1fc83f30595 0x27421fcc4fb0e25) (w 0x7a66bc71d0d32 0x339e009801d0032 0x2182173c19305cd 0x348e45481210262)))) (q (q (q (w 0x2972695c729179d 0x645e94d31861e 0x50e0a182e697a7 0x1d3a173c4331a9d) (w 0x50a219c101021e 0x147430d41438036 0xfcc58282ca9a77 0x31f413982a69a83)) (q (w 0x1316262847a84e7 0x351e474810b1191 0x28526a6c0f70721 0x1ca438b42dd85ba) (w 0x354e2d988b89a9f 0x206a242c4850595 0x19d45d0481b841e 0x322c5764ba18afa))) (q (q (w 0x49c1db834c9aaf 0x28be5178aec9abb 0x7259ac59f1669 0x32a26b0c5b30b86) (w 0x2af40b74ca987e2 0x331e1158cc6957b 0x29c26b1c3090771 0x170c6a94d678b26)) (q (w 0x177c2f488b89aa7 0xf0435589da9ad3 0x20444849db93d6 0x16c42e08baa9adf) (w 0x31f66648c7c9ae7 0x333a6bbcb970851 0xda469f4d8594d6 0x2b2e565868c9a7f)))))))) (q (q (q (q (q (q (q (w 0x228a1fbc3f71609 0x14943684b058e86 0x2e861bf8ba09b0f 0x2b526c5ca63199d) (w 0x27ac20f4d8f8742 0x1a1c44a4d91844a 0x91412382a6912b 0x364e3998984848b)) (q (w 0x36562d885c11171 0x105a6cbc6db13b9 0x15fc5224d9987ca 0x9442188a6c8aff) (w 0x29b61288afa948b 0xe2257dc51317a9 0x285459743898d6a 0xc821e5c3cb0772))) (q (q (w 0x108c17343218416 0xd5c57e8c9285cf 0x140434c8a148847 0x34e06982ca8d6b) (w 0x230257ec08f134d 0x196c4a04d9b8cb6 0x298c43b4d9d92ce 0x209c3c583209b3f)) (q (w 0x368e1f283569b43 0x740098019106d 0xda413e82729b4b 0x2e1f5800a84e7) (w 0x369e28383370da1 0x164257ec09b15f9 0x19443154da9833a 0x36b60ff88e09b57)))) (q (q (q (w 0x36be0378275168d 0xd626d8c3f303cd 0x82424c4db387e6 0x1f8c204449980fe) (w 0x36de2f88bd29b6b 0x187a6dcc07302dd 0x1c2a6ddc57d044e 0xee61dc82cb0d3a)) (q (w 0x68234ec24b0681 0x1dc14c4dbd8b1e 0x2b862b38ae09b7f 0x31b26e0c5ed0ab9) (w 0xd8c5404dc38aca 0x56e38f815a9503 0x1212118c7290461 0x1cac4454485876e))) (q (q (w 0xf2e38e83ca9117 0x335a52ac36314a9 0x1cac4ed4cd7857e 0x222e1b4888a93b7) (w 0x276a0a1c11b0285 0x2040b849db878a 0x2f6c6a04dc58412 0x7fc0b54bdb87e6)) (q (w 0x371e0cb81e49a83 0x22a26e4c36b0831 0x2af26e5c207041a 0x234a55ec07f0412) (w 0x6da6e6c8b10216 0x745d34dcf8326 0x251e2f485df128e 0x2e9e461810b11c9))))) (q (q (q (q (w 0x22c26e8c88d1291 0x19644a74d9b9b36 0x25a26e8c88d1ba2 0x27326e9c9670c9a) (w 0x1934461476b8ed6 0x19344714dd59182 0x24b432689309baf 0x196432689b29bb3)) (q (w 0x26c432989d69bb7 0x7447b4ddb9bb6 0x377e12387ec9bbb 0x4da6f0ca1506ad) (w 0x367c3c14137844e 0x3796042873e9bc7 0x9ea6f3cc6f11fd 0xc443ca404b8096))) (q (q (w 0x37ae11489ee9bd3 0x197c2ffc5ff02e1 0xe543fc4ded810a 0x37c63fc840e9bdf) (w 0x7026d9ca891b65 0x79a6f9c0af0266 0x17042254df581a2 0xaec40a444b8b62)) (q (w 0x37de3c58b44902b 0x114a6fcc2e10595 0x9c3164dfb89a6 0x37f60918864804f) (w 0x10426ffc123134d 0xb3e1ce8349059e 0x257a700c31d0535 0x1d041434e03841a)))) (q (q (q (w 0x1d060f4816e850f 0xa6a702c1f711e1 0x8246804d8d9b1a 0x38261e58a669c0f) (w 0x36363f587b31b19 0x16d62da85c71755 0x218a0ddc2130375 0x38a096c11f025a)) (q (w 0x13d400c45c78196 0x9443154e0b89a6 0x383636d8dd88c57 0x105a707c6e712fd) (w 0x5c2708c33506f2 0xdd420b47cb8f96 0x2044dc4375866a 0xbc46444e13914a))) (q (q (w 0x29a653484809c2b 0x2f3a670cce10691 0x14a430a4e178bbe 0x146628c86149c33) (w 0x1d9a09ac0f50269 0xcd4005876786d2 0x143c28484aa9c37 0x37261178dc89c3b)) (q (w 0x1eea70fc7bb0ff1 0x16943074e218a12 0x20c70045a58a1e 0xca619482ca9c03) (w 0x8be117836b0839 0x5f215dc2bb0fbd 0x1e45a24e23810e 0xe8c18b84109c4b)))))) (q (q (q (q (q (w 0x389e18786d08747 0x386a714c5d30dd5 0x95401347218e42 0x21046044027968a) (w 0x25fc326897c9813 0x25fc32989769c37 0x25a432989609c57 0xa7614e835e9c5b)) (q (w 0x4a155c39f0555 0x10d228dc51b0a4a 0x1964490443580f6 0x1cbc6c94e2f925a) (w 0x6ee18681ba8e5f 0x26d2186c2751a3d 0x196c4a989e11466 0x54c2124a338dce))) (q (q (w 0x17942b385549a3f 0x8ce1f582329b27 0x27b461c86e312d5 0x254a718c67f0db6) (w 0x197c4da4e339356 0x1a8c5ac8d2912a6 0x276432c8a329c6b 0x34ac4f04a339c6a)) (q (w 0x8ac30d4e358bca 0x2e342cf85ac8c37 0x21a450086df13da 0x16b671a89cf0dd6) (w 0x2804718862b13b1 0x26043758869108e 0x38cc4f082330cfe 0x278451985ad12d6)))) (q (q (q (w 0x18ae36b89c28b5b 0x21fa519c5710ab1 0x2e36088887f8b3e 0x33462b485e519a1) (w 0x16b44f48cff13c1 0x17946108be68b5b 0x1b9c2d64e318e4a 0x2f8433a8c929c67)) (q (w 0xfac3938b330df2 0x1b4c4f68af91302 0x10c45d68cac97c3 0x19fc2cf86d513b2) (w 0x1b4c4f64bad8222 0x27625d6cbad1c6b 0x2eb44da49d98daa 0x1b5c4e18be10ada))) (q (q (w 0x193c4ec4bad8c6a 0x270c5f0856d136a 0x27665d686350dae 0x155467a85790c71) (w 0x179439286f90e26 0x1b644b54bad8ad2 0x27a45d689cf13b2 0x38d24ecc5ad1c66)) (q (w 0x25ac4c0862b15f2 0x27a25f0c36706da 0x27645f08e338dce 0x38ca5f0c8c50b5a) (w 0x2f9c4e78e358ad2 0x38c47194e37939e 0x157c2aa45518aa2 0x17942a885549c63))))) (q (q (q (q (w 0x2f844e78e371c6a 0x15462d688c513b2 0x38ca4ecc3731c65 0x2eb47194be18da6) (w 0x18ae2cf862a9c6b 0x17dc48181fd1409 0x155c315867f0baa 0x1b9c4f486851302)) (q (w 0x38d44e789ed02a6 0x18ac2b88e328c57 0x16b42a889d917c2 0x16b61168cb68aa3) (w 0x7160e281cb02d5 0x30fa315c11102d5 0x1a1c61c498186da 0x28160a9835e93b3))) (q (q (w 0x2d725f0c20f0c19 0xec44ba4c3f8cea 0xec65c98a0715a6 0x3dc1c681af033d) (w 0x16c450c41d783ae 0x16440ec8b8e871b 0x11ba0ecc5b10c32 0x91c165497599ea)) (q (w 0x33d42378643101a 0x1a6435e86b30aaa 0x24640ce81af0e16 0x16c430a8619096e) (w 0xe340ec8619046e 0x16c430a853518da 0x105c1a98642835f 0xf8435f86bd0d66)))) (q (q (q (w 0x3dc0eb819f0e16 0x12dc48c8ba50aae 0x186411681d90c2a 0x67e1c681af0b62) (w 0x200c0b787990901 0x6be43988710f16 0x12ac09d813d0e9d 0x76606a80e083af)) (q (w 0xd4e10481f51111 0xb2a1c6c06b06bd 0x31d2078c3e501e2 0x1b4c49d43c38786) (w 0x1ace231855487c3 0x2145a382f10535 0x178c28c42f184a2 0x1af621886288a33))) (q (q (w 0x1aca35fc4fb0d99 0x2912359c5e30ace 0x281e6cb87998222 0x2866595893d1291) (w 0x13b2569c07f1ac9 0x4c559842705ee 0x2e3e2b38019003a 0x15525c9c5291755)) (q (w 0x178c66f4cb78852 0x35962ee819e99bf 0x1c5a352c0850d49 0x2c6a719c71b0d6e) (w 0x11ac3204b1b8b6e 0x5642134e358d5a 0xeac5074e3782c2 0x5bc011816a9c73))))))) (q (q (q (q (q (q (w 0xc5c1d2829e9c77 0x32f43dc429f841a 0x17940534e3d995e 0x22440508960814f) (w 0x1a761d4869c9c7f 0x3e218ac315191d 0x4dc5cf4e4182b2 0xd6c180828918d6)) (q (w 0xdcc2be8ba106b2 0x33fc1b98b9c826f 0x349461f81631a4a 0x27025cfc37302c6) (w 0x19d453d4ba199fe 0x1194123864494f7 0x17cc2f68baa98d7 0x39162d984be9c87))) (q (q (w 0x391e6628bb50c32 0x1922122c3350489 0xdcc5d94649848e 0xdcc391857e9767) (w 0x2ece5d9893a8aff 0x170c7224e49915e 0x392e6ef89309c8b 0xe84726c6e51221)) (q (w 0x6c00888391c9f 0x132c2624e51802e 0x1fe4334890c898b 0x132e49a891b0f76) (w 0x24a448dc5e51b85 0x394e0fe895e926b 0x1b7449f8e51126a 0x20e442184a311ee)))) (q (q (q (w 0x24d600b801b0022 0x24d4728c3d31409 0x91c7284935848e 0x23b454380429ca3) (w 0x2a12543c011048e 0x17b425f4a858bca 0xe4c38e8bcf14ce 0x11ac54289291ca6)) (q (w 0x39146264e558c92 0x24a42f2856b044e 0x1bac43888411aa2 0x11ac3258e55127e) (w 0xe9c4af4e558c92 0x24a47148b1e9caf 0x7bc72b893f150a 0x4400d8e55003e))) (q (q (w 0x132a72ac64b002e 0x32f4207860f049a 0x167c0fe85d70bb2 0x39662b58c6c8997) (w 0x280442084cb1252 0x21cc43488710fd6 0x175464c893f0dd6 0x24d47288a871caa)) (q (w 0x5c00889311086 0x1a8c725864b0036 0x199c63544cb9262 0x370c6408558926b) (w 0x11ea543c56502a6 0x1b9c2654c8188b6 0x1b6083806c9c97 0x39264578e4b1c91))))) (q (q (q (q (w 0x343a725c1070a7d 0x38c2687c37d0e6e 0x11bc2ae4e5188de 0x396e278846e9cab) (w 0x39767248983115d 0x269a72fc6df1221 0x17643024e618dce 0x397e0888e5e9cc7)) (q (w 0x2f0a732c5e51789 0x3942733c24706c2 0x10a728c4b70bba 0xfa41af4e6982be) (w 0x57c5ed4e6b82be 0x39be2b485549cdb 0x1d2a738c5f70ab9 0x39ba080c101021e))) (q (q (w 0x177467a410f8bca 0x5bc25481709cdf 0xd8c13f82a48953 0x39ce38f819e854b) (w 0xd845fc80671785 0x31460a78c509ceb 0x2daa73bc08b0b8d 0x7e42084b6b841e)) (q (w 0xbcc1ef4e79863a 0x143c2d1860e87bf 0x39f61d088789cf7 0x13de07584f701c1) (w 0x155a192c32513d5 0x28dc5b545ef8bde 0x13fc2ad4a378a26 0x1440b744ff89f6)))) (q (q (q (w 0x2140d74e7f80ea 0x2144288b469d03 0x17242db801290a3 0x2dfe2358b7e9d07) (w 0x33ea742c5dd0aad 0x3dc0db4e878b76 0x4245d140f581ea 0x3a262c681a09747)) (q (w 0x14526bfc65f1afd 0x3a2e307860909ce 0x7020a1c2110285 0x10fa5b3c1b916ce) (w 0x80c20844c38986 0xdac1e74203874e 0x2ea61288ba8879f 0x13b265dc51d1975))) (q (q (w 0x146c55f44ed88ca 0x6ae0d58844957f 0x33c2746c6d31b2d 0xdc45d64cf183f2) (w 0x2146238bfc9d1f 0x258458485930b86 0x19b433989630c2a 0x33947428bab0a52)) (q (w 0x23c41a884ff03ea 0x256c36087170e26 0x2eb41b9836d1542 0x25042f285690e4a) (w 0x1c942b48cdd1d1e 0x228c1888d6c89ff 0x17f465786810f72 0x20ec3f5878b1402)))))) (q (q (q (q (q (w 0x17dc43688f1108a 0x8344b5895d0baa 0xd442ab4e8f8b3e 0x256c74783518e2e) (w 0xdb45508a4b1282 0x13fc4b286f906e2 0x2cfa748c6d712c6 0x250235cc59f0d72)) (q (w 0xfd41aa86b918fa 0x1b5437987171612 0x4e44b089111496 0x57c43288f103ee) (w 0x25942a7816102b2 0x15b436b896309fe 0x1ae674885711166 0x1eec3ca87f90ec1))) (q (q (w 0x183c1ee850f0a12 0x1fa44228cbd195e 0x1e0c3c4878b1402 0xebc37f46f38b3e) (w 0x143c284880b154e 0x280451688590b3e 0x1d86451840e875f 0x183c42287eb195e)) (q (w 0x280465e87f9075e 0xf7470e43af8b3e 0x1d3c1d7883b0c1e 0x117c59f813d0e96) (w 0x83437986811856 0x2c2c56243af8b3e 0x9362cf824d0c1e 0x31ba379c1d512d1)))) (q (q (q (w 0x1a6c6c34b0b8e46 0x31f60a3855898df 0xbde17b84630025 0x162c27984d51755) (w 0x1a96352860c89e7 0x1be2185c30b01a9 0x15f40b187251542 0x212642486bc9b0f)) (q (w 0x15f438986390aa9 0x179439a8d87001a 0x4da2becd870ce6 0x2a844d08b9b0dae) (w 0x2ffa09bc57d02c6 0xc24165457d810a 0x2e6e26b8e428613 0x28ea6c3c4331b89))) (q (q (w 0x14745c94a3b8452 0x1b3c17483089727 0x2f12174c38b0da2 0x29c435e430982be) (w 0x29c632786d10d0e 0x29ec5de82491a11 0x324e1628c929a13 0x1c9c19c8deb082e)) (q (w 0x18226f5c3eb19fe 0x15b46244a2f945e 0x38762fb87a29893 0x1f145a986651735) (w 0x199639389110d46 0x1994145836d1929 0x1d9a5cdc96f0e4e 0xcd436a867513b6))))) (q (q (q (q (w 0x24443938b9b1282 0x2d946c84b9b92de 0x15b45144b65844a 0x208c0378d08992b) (w 0x193c4598b7717fe 0x199461f89690ae2 0x32544b389611612 0x25942d387270daa)) (q (w 0x258c5cd88d509fe 0x2ffe4b78a4b0dae 0x2c242be87d91165 0x2e6c46a86650daa) (w 0x258c2388bff1282 0x25bc27f89650dae 0x199462489608ccb 0x19964b7836d12de))) (q (q (w 0xcba3ecc6d712dd 0x280a192c9ef064a 0x1b9c4b4432f8726 0x21b25cdc66513df) (w 0x1e044b8859f1846 0x259c584857d11aa 0x23c426b81f70cc2 0x17942fb8e4312ca)) (q (w 0x199448588b30baa 0x2584351891116a6 0x1c622becb9b03aa 0x2e6c351857d07d6) (w 0x2e6e2928c648afb 0x23544c78b390405 0x19ac2208e428407 0x2682335c4650b06)))) (q (q (q (w 0x149472145778aee 0x374c6ce85830cd6 0x265a335c6e1132e 0x19ae33585610dc2) (w 0xc2a4bac975183d 0x1d43a1430b8a06 0x14bc716450380f6 0x123c370845297ff)) (q (w 0x3902247c54b09a6 0x15942e785cd0336 0x21944d0855702f2 0x13542798093010e) (w 0x30fe714860e8337 0x35ea624c5650aa9 0x7ec45988f10ade 0x1c243894c658416))) (q (q (w 0x271227ac4f309ea 0x183c41d8a2d15da 0x14dc6e4895b040e 0x155c2ae848912c2) (w 0x164c283891102a6 0x2eac2dc88d509e6 0x25942da896309aa 0x183a384c4f51ae6)) (q (w 0x22cc6238201185a 0x258c4b288d50e12 0x2eac2da8d730b72 0x13542c9850709ea) (w 0x1574244858089eb 0x28541c844898aae 0xe4c343826d0596 0x10ac38186ff101a))))))))) (q (q (q (q (q (q (q (q (w 0x308c5628a0112ce 0x12ec0fb860f1076 0x5840af815911e2 0x22cc37389690912) (w 0x13cc2c985071222 0x25944b8864b0dd2 0x13542e6858d12c6 0x2d644a0426d89ea)) (q (w 0x347c4b089970cbe 0x31b2244c6e712d2 0x122413647098ade 0x9b46958bfe84db) (w 0x2f3a136c66b09e6 0x30fa244c4f30c26 0x2f3a309c95b041a 0x22cc30989978e56))) (q (q (w 0x11b40ec49c598da 0x28541fd8dc1016a 0x38cc36281531686 0x66c1118bcf0d46) (w 0x244429b89c50b02 0x1ba427985930a0e 0x12dc2e7896504da 0x13d426a84890b9a)) (q (w 0x22446328c3e8337 0x141c0cd853308ca 0x259413684f30b26 0x370c459419b8912) (w 0x7662db88d50402 0x2244459820b187d 0x141c27885211892 0x259413684f30b26)))) (q (q (q (w 0x30fa27ac19b0912 0x66c27a8bab03b2 0x135427985930a0e 0x27bc244896504da) (w 0x263c6238af68337 0x2e4c2d785b312c6 0x19944ad81370b26 0x25940cd896f1496)) (q (w 0x76627889fe826f 0x13cc2ab848b0d71 0x9b660f819b12de 0x307c13687c51cb5) (w 0x66c4b784f319ea 0x66c2b8896e84db 0x15b458488d88913 0x22cc1068c591076))) (q (q (w 0x1b5436b89630912 0x292c09b850704da 0x66c332895b12de 0x9b436b85cc84db) (w 0x4dc2fd86fb09aa 0x4de0cd896f1496 0x4dc0cd872312dd 0x66e7218bce826f)) (q (w 0x2502136c2f70ab5 0x22cc0fb895d0d02 0x13ce05e84e28913 0x25bc27acbcf13dd) (w 0x14de38e86fb1496 0x1c7469c86a313dd 0x173e37d8a4b12de 0x390c2e7866713dd))))) (q (q (q (q (w 0x1bec525896f0a6e 0x1ae619c8d428b9f 0x1b1635485f31931 0x171a3e2c6611c69) (w 0x2e4c30a45c7810e 0x35cc2f28e73138b 0x2c7a576c71d0ad6 0x235458fc5a1158a)) (q (w 0x7f4488815313a2 0x31b42ea8a0b11e2 0x258c0058b0912b6 0x244434b86dd0e16) (w 0x173c57689650e3a 0x66c72189749727 0x1c742e78b931756 0x23c40fe8b1e9727))) (q (q (w 0x2c4ad85d50bee 0xf2c46a4b1f9222 0x390c34b870b163e 0x15944b18b090a6e) (w 0x259438e89111726 0x28ba29bc5cf15da 0x23c42e588d503e2 0x25842ea85f71c86)) (q (w 0x258c27a85930b9e 0x2bb44b285370b6a 0x292c4b789670e3a 0x13423044f58df6) (w 0x39b2230c47b0906 0x25462045378426 0x187409b8618945f 0x194030855c95db)))) (q (q (q (w 0x200c25480c880c3 0x204023895d0f12 0x2e4e0ac835a963f 0x325c07c858f05ed) (w 0x1104488857718fa 0x94a2bbc5610a96 0x30da2c7c9610ac2 0x5ce2b289a102e6)) (q (w 0x144c0fd865f187d 0x2504448896112de 0x26c47886d70b26 0x5340b980990126) (w 0xc7410141739342 0xbdc1b585c912b6 0x370c5c1858b173a 0x250408f85770b26))) (q (q (w 0x26c212886512e2 0x163c71f85cf014a 0x80e2b2891112c2 0x256c0fe898f1405) (w 0x2eac4b886850b92 0x11ac2ea858b0b6a 0x164c5438dc31706 0x109610184710aca)) (q (w 0x10ac2ac845919a9 0x219408f84250a96 0x80c335806f0aca 0x15de02f8558884b) (w 0x175455c458b8aca 0x7ec2ac855708b2 0x109404988910a26 0x1bc2b282030b16)))))) (q (q (q (q (q (w 0x246c4b242038cd6 0x159450e8203084b 0x5cc21242038fb2 0x1cb457641738406) (w 0x175c3ca42038bca 0x169c27a8970884b 0x35f446a81f10c12 0x11b44b08ae71122)) (q (w 0x1884373896908ca 0x156450e81731222 0x17545f3896519c6 0x21040a985650aae) (w 0x1b844b3417390e2 0x1baa0b9c17309eb 0x5ce3ec81730cd6 0x25022c5c1331bf9))) (q (q (w 0x3dc25d45b5866e 0x3de17b84490b22 0x80a4c7c20b1a01 0x387447842038abe) (w 0x7a4101896503ee 0x25c2101c1731166 0x28762d389a18dba 0x2045344bff91aa)) (q (w 0x141c22c88b312c2 0x185411a852f1122 0x1cb47188aed0272 0x5cc2af8be70bca) (w 0x8d610186650cd6 0x162c2a5844101ed 0x158464b858f0aaa 0x27ba07bc91108e2)))) (q (q (q (w 0xa0469f446d88da 0x30a63958c2894d3 0x265e332899713dd 0x3c2616c00f1411) (w 0x28241d983c102b2 0x3c611480b70382 0x3c44488e291895 0x1b9c4b488b31222)) (q (w 0x17542fb8e430bda 0x5cc335823512ca 0x29a44a040f18cca 0x3ec2c58ded02c2) (w 0x80c373896901e2 0x3c633281731166 0x1584220858b0a95 0x3c4101c9610b1e))) (q (q (w 0x25945ff89971c86 0x25c2078c593046a 0x80c2e788d50b4e 0x2594721859312c2) (w 0xf5c68e42358bca 0x8342fe8d6d0822 0x1fe44d589408b1f 0x183428487bb0b1e)) (q (w 0x8d42ea88711082 0x25ac2cb895d0982 0x1bac43987eb0bfa 0x17dc478866b1c86) (w 0x256c2f28965041a 0x22cc07886d712de 0x1b5c4b789ef02e6 0x1ca44e242359342))))) (q (q (q (q (w 0x271611a85930abe 0x19458085b501c9 0x15722dac45900be 0x22442da8a6982c2) (w 0x19ac0b988b30192 0x16d611a86d712de 0xe3c16583010c85 0x138c0df869b0d76)) (q (w 0x306c25c8940837f 0x6fc05b84e11122 0x380c2078393061e 0x1a8c5e780fd07a6) (w 0x155c2ae854708de 0x1fac2c580f7095a 0x25bc33586eb10e6 0x24442c982350dae))) (q (q (w 0x12c44e28965041a 0x3c44ad81731166 0xc2c15e8b62837f 0x394075821301aa) (w 0x250403780b7066e 0x263c59f816f1122 0x1e2c25681bf0272 0x19ac10186eb10e6)) (q (w 0x164c11a86d712de 0x27144b2820d1222 0x256c0b988b30962 0x35bc0d741bf81e2) (w 0x8340df85070a5a 0x1bac25889c512ca 0x256c0b988b30406 0x1b5c4b7866b01e2)))) (q (q (q (w 0x185a0dfc593046a 0x27144b246bb8456 0x268425888d50b4e 0xcdc03080e49343) (w 0x12a403780851282 0x224405b852d0b6a 0x1e2c401820d163e 0x157c439887112ca)) (q (w 0x6fc0238cf50dd6 0x259c4d081a30406 0x256c29c895d0dc2 0x8d436b896f0cd6) (w 0x5cc45980f10b26 0x1b5c236896e80c3 0x3920dfc23514d2 0x2d8c50a830b1c66))) (q (q (w 0x11412f8b670426 0xd40768865015e 0x25040378075066e 0x2cfc71d816f1122) (w 0x257409c8387131e 0x1e2c10681a31222 0x256c4b286eb10e6 0xd62101c8b312c2)) (q (w 0x11412f8a15053a 0xd40768865015e 0x22444a0806f00ea 0xe1c4c78b3f02de) (w 0x8340d1853912ba 0x256c37588730f16 0x22cc07b896101e2 0x1b5c4b7866b02e6))))))) (q (q (q (q (q (q (w 0xd64888593046a 0x202c076c5091839 0xd409d813d0e86 0x2104106896b12ba) (w 0x3c44ad86eb10e2 0x5cc45980f712c2 0x8d436b896f0cd6 0x13ec5a140358b26)) (q (w 0xd44788b1b1756 0x80c2ae8459086a 0x18429c85490a8e 0x3c437588711006) (w 0x5cc45980f712c2 0x8d436b896f0cd6 0x165c2d186fb0b26 0x2f3201ac965037e))) (q (q (w 0x84c27e80d50616 0x141c19b8a2f01ca 0x1164580847b1282 0xfc064803b1122) (w 0x152c2aa842b08a6 0x1840df858b006a 0x259437588711006 0x5cc45980f712c2)) (q (w 0x8d436b896f0cd6 0x2d8a01ac6210b26 0xd427a403f949e 0x394201ac6dd12e2) (w 0x27143948cf50336 0x3dc03080350abe 0x259201ac593046a 0x18601a88d5143a)))) (q (q (q (w 0x25c472b83d31a9d 0x1b5c4b7866b1ce6 0x22cc01a88d503fe 0x157c078895b02e6) (w 0x1844e2823500c2 0x4f451388f0806b 0x18609c895d0e86 0x1852060c0c11075)) (q (w 0x3de388870d121e 0x66e4ac837f1195 0x1baa0d1c5271ced 0x28640b641bf8cbe) (w 0x24dc60784c28407 0xce01982d50c4e 0x2c1211ac20717a1 0xc5c14ec13b027a))) (q (q (w 0x1fac3c5841102de 0x7d40df895f10e6 0x4f43a142d58cbe 0xf543a344358276) (w 0xe9c46f446d87ae 0x2aa40df44a992f2 0x2332261c0850cbe 0x53c5eb44f583ea)) (q (w 0x7461b581d089f7 0x162e44e81f911f9 0x2f4a2dac7390f29 0x1e52386c5af0b76) (w 0x102c38382f3098e 0x1ce66578cbd0822 0x39320a4c1491c45 0x1b9c498486584ce))))) (q (q (q (q (w 0x2e1449648d5926a 0x243e72f89210db6 0x1bac3258ddf1c19 0x24944878a2d10d2) (w 0x194c5c8490f8dba 0x130c486492d8cb2 0x1924218866908b2 0x24c45c88ddf0d46)) (q (w 0x186e29a861a8c93 0x263e08886e31221 0x17944d0c22b1575 0x24843738648938b) (w 0x1794723801e8c93 0x7a40ff855f0e52 0x393c432840b1252 0x6c1e98649124a))) (q (q (w 0x21cc3f580170022 0x243c49f892d0dd6 0x392448a88d51242 0x18342cb8d108c93) (w 0x23c2432ccfd0c12 0x4045c2468b8d16 0x22e2080c0750f42 0x2eca3d0c5af0b76)) (q (w 0x16f422544cb8996 0xc262f383088897 0x14622dec5c5198d 0xdec53d45198ace) (w 0x24960a98a3291ab 0x13b250cc66f1735 0x172c1dc44ed8ace 0x172e32c8c528773)))) (q (q (q (w 0xf3a174c2dd05d1 0x84c5ed43cf829e 0x9ce15e8272943b 0x2e3a1d8c73b0761) (w 0x19445d444bf897e 0x126618e8498945f 0xc52519c31d1579 0x58c10142b98572)) (q (w 0xc566718c548407 0xc6a51bc20f146d 0x32c471e42b98572 0xb5604282d48637) (w 0x1ce2527c1111021 0x48c52347399962 0x38c17f80d4948f 0x194c4f342ff81d6))) (q (q (w 0x193447f46539376 0x19344ef4a699202 0x4444b8464d93ce 0x14ec43c4a7b9196) (w 0xb840e0453b8742 0x219a01ec03d16ce 0x6400982e18852 0x1ca470b4aa9803a)) (q (w 0x2c1650a8716957b 0x2c7e1f586491429 0x369455486590399 0x2af4572851d0a52) (w 0xafc394864b0d46 0xafe1a78716839b 0xec2ef82a9055e 0x147429484510026)))))) (q (q (q (q (q (w 0x1a545d882610da2 0x73449c8ddb065a 0x248201dc7290c96 0x197c4ac41cd925a) (w 0x1b8c4b0434f9376 0x197c371894088a3 0x1964424445188a2 0x2b8422184be9093)) (q (w 0x24b631a84ed0f8a 0x1c0a49cc42918fd 0x143c5aa45858b0a 0x2fc34d84e29553) (w 0x540ac8e5489c7 0x2d561b08da295c3 0x2b620d1c0b70345 0x1ca43604b6386da))) (q (q (w 0x2e3e2f285bc8d83 0x38625cdc5e31975 0x2aca5d4c5c50bca 0x17146b28ba91326) (w 0x293c3c14ba98e62 0x4444eb8dc50862 0x26cc36f89690db6 0x157c4e0856b1186)) (q (w 0x2e3c4508ba90ace 0x2e3c5c4897e971f 0x2ea60b0835e971f 0x17c45d5c2111b8d) (w 0x2ece29486a69763 0x8b435381d90c39 0x15a42d685b30b86 0x33422d6c5e50e4a)))) (q (q (q (w 0x1c4c38b80f70916 0x1a9c2ab8b8119ea 0x15a42f2861503b2 0x18e466840f78e4a) (w 0x43c2b48be719ea 0x1c94087c5e50e26 0x232c1b98bac8917 0x2f9c0af82368c73)) (q (w 0x2e64655841301be 0x136426f85790ce6 0x122c29186150b86 0x179439285690e2e) (w 0x37e258863902c6 0x1acc4dd8b371b89 0x1b6431c816314f6 0x76430e822b114e))) (q (q (w 0x16b44e486a7130e 0x1c942b485bf0b66 0x33720ecc5930bca 0x1742209c7250ad2) (w 0x12c62b48ce51d0a 0x17943928c211759 0x3dc2f281d90962 0x186426a861c81ef)) (q (w 0x1c942f280f701be 0x19746ac40df8ad2 0x125426c8ae881ef 0x12c63cc89de83b3) (w 0x65e0cb85b30b21 0x12e2291c6b10e35 0x47442b457994fa 0x36a2c8cc510256))))) (q (q (q (q (w 0x17c438b40db863a 0x17c636a89de8b5b 0xccc05a805d01c1 0x21c42b461980c6) (w 0x7541a746398126 0xd3e4ac865513ce 0x215a392c4651485 0x125a53ec151028e)) (q (w 0x4746bb451b8a36 0x266c1d64ae98256 0x1b944e486e313be 0x15e44534bcd88e2) (w 0x25641a782230dd6 0xedc52a86e31526 0x164c2d088eb024e 0xd641e98be3127e))) (q (q (w 0x15e637289c902a6 0x210430485d518d9 0x15bc0fe86eb10e2 0x54c2c88cd29527) (w 0x16441a78a928b23 0x2f042bc8bcd1376 0xd3e4c3833d02c6 0x1eea0a4c2190291)) (q (w 0x1b644f845798bb2 0x5442b78d2e8b23 0x54c5fc834e9527 0x202a1a7c1631042) (w 0xd3c4ea48218bb2 0x15ac0a38be6869f 0x1644571834e9783 0x16462398a72869f)))) (q (q (q (w 0x145e2cd85a90a2d 0x197c32a86f312c1 0xb2c14289ee8de7 0x30cc1248383070a) (w 0x2140858aef052e 0x25c42e789611bda 0x9d43d9896b1222 0xc5c18784b91122)) (q (w 0x103c4af83930622 0x1bcc37588730fd6 0xb0a142c20d12de 0xa142cf831b0912) (w 0x1e2c3f5840f0622 0x1bac4348a0110e6 0xa2c0b183810de6 0xa164b7820d0802))) (q (q (w 0xe0414283d306b1 0xa16200828b02c6 0x25c438383970b69 0xc5c1888c990066) (w 0x2145b9878f052e 0x116431f89610986 0x1754273855d192e 0x258c01a86130c12)) (q (w 0x25744b58275050a 0x21a450088730f66 0x1bac43888411006 0x834200828b0de6) (w 0x175c405403392de 0xcc51380610d16 0x58c1c0895d12d6 0x100430984e70516)))))))) (q (q (q (q (q (q (q (w 0xc440180850f1e 0x3bc2ae84590986 0x175464b89611bda 0x1bac43888410c12) (w 0x258c09c80350cd6 0x27d2018c20d12de 0x1b5c0184033810a 0x1c8c748403192c6)) (q (w 0x25bc2b6867312de 0x138434f406192c2 0x38a4332428585d6 0x17dc70286088587) (w 0x360443e42eb8baa 0xbac4cb431b8e06 0xb0c07881731166 0x2bb2078c6650cd6))) (q (q (w 0xb0e3948e87128e 0x3162175c7290ae5 0x1a043b04383841a 0x167c01a8962870b) (w 0xb0c09c8740806b 0x152a161c55f17ce 0xccc194444f889e 0x12262ec87948653)) (q (w 0x13fc4b280351495 0x19d41b88b5c806b 0x256c7478a4a89c3 0x13fc4b286e90cca) (w 0x2e722b9c8b316da 0x13840b18cff1542 0x15ce27089410ae6 0x16d623380a11af9)))) (q (q (q (w 0x15cc63645cf8ab6 0x11c437480608c27 0x156c22c8acc80c3 0x156c09c87768ab7) (w 0x12dc2e6455b9612 0x184c459463f895a 0xd42ad89668c27 0x1f644b18085041a)) (q (w 0x1ba4332895b0ae6 0x258430984ff12ca 0x1b54270894100c2 0x2aa2270c57100c3) (w 0x22422adc21d1076 0x1a1c06483831b4e 0x28b415088011076 0x13fc4b28aa71046))) (q (q (w 0x1ba4332895b1496 0xa8603086f50dee 0x15ce284845b162d 0x2ff4077845d0ef9) (w 0xebc22f8b3f1602 0x25043c58801010a 0x2a9c15088271046 0x834525895d12d6)) (q (w 0x256c27f89651166 0x3be32786e90cca 0x1174219859117f9 0x200441f886c8543) (w 0x25041d78b010bb6 0x1edc41a82a106e2 0x156c2b980ef0956 0x158c01a89631612))))) (q (q (q (q (w 0x834030895d12d6 0x13fc4b284e11166 0x292c374866512b6 0x25a44b089670c9e) (w 0x2b141c140ef99fe 0x19d419b8a708543 0xebc41988f088bf 0x144c448845f1282)) (q (w 0x2c2439182a10a0e 0x3bc2b1803512c6 0x22cc030895d12d6 0x256c27f896509c2) (w 0x259c52586e90cca 0x1b5467f896912c2 0x12ac3468d78806b 0x15b401a40ef90ba))) (q (q (w 0x197c061403580c2 0x30e05a8b4e80c3 0xa8623585e31621 0x2cfa1d7c5350c2d) (w 0x3c44ad820d0062 0x21429c82c312ca 0x6fa018c1731166 0xd44b780310ee6)) (q (w 0x3c60ea89608063 0x6fa018c9410062 0x1cac2be41738ba6 0x256c0b98d508587) (w 0x17dc4b288f10586 0x25c407e85d50bca 0xc44b180f10a02 0x26ac4a0803512de)))) (q (q (q (w 0xc6018896282e7 0x17f412684891aa1 0x1b32161c1fd07ba 0x1c7434c870b026e) (w 0xe4c35182c312e2 0x103c205830f0622 0x21c43f58a011082 0x25744b5887310d2)) (q (w 0x3c209bc1fd059a 0xc44a08137037e 0xfac4ad83fd11e2 0x26ac0b983d3163e) (w 0x34aa018c03512de 0xc44b280f18bca 0x5bc09e84328063 0x12ac405850302e2))) (q (q (w 0xc44f741379856 0x173a018c03512de 0x3b409b40358ade 0x325a09bc3dd1552) (w 0x183a0b9c15f0bee 0x7dc09b42c38e72 0x117e05b80e6826f 0x152a244c6930d95)) (q (w 0x16fc35d44d389a6 0xb1e27e82c689c3 0xc227fc5e91a75 0x16844e4455b93c6) (w 0x15ce3988a7e8ac7 0x27aa2bec5b716bd 0xb8c4d243ed87da 0x164605780e485c7)))))) (q (q (q (q (q (w 0x25f22e7c5f31861 0x113a2e9c0310dc6 0x54450f45db8b76 0x167c060860e8c27) (w 0x2ccc182863a8ccb 0x1a141ab86f9029e 0x53e1f5872706fa 0x53a31dc6e914dd)) (q (w 0x18ec39b86f90cea 0x1b64018414f86fa 0x23541808df88c77 0xe2c17484931516) (w 0x914514841d083e 0x19cc39b837b066a 0xba60888346848b 0x1512180cda10a61))) (q (q (w 0x17dc6544347926e 0x8cc1f58c928717 0x1cdc1b68b6314ee 0xfac67f8c92883f) (w 0xdb45b18a771116 0x124e39b89210da6 0x1b4c1f58905083d 0xcf4249824506da)) (q (w 0x38e458c42458c76 0x1b5c5ba89ac883f 0x1f4441286d31376 0x1d9a20fc109083e) (w 0xcf436a827313d6 0x19d439b83351242 0x26b2139c41f11ba 0x26c220fc6d716c2)))) (q (q (q (w 0xc8436a87831b3e 0x8b411489af1132 0x26b4088841f11ba 0x91413989490dae) (w 0x44459b422d9632 0x19cc2b68980848b 0x22ea116c22d04e7 0x18ec0a7822d04e6)) (q (w 0x65e2f08196829f 0x8b62f68a8314a5 0x107e31384cd1821 0x14c2249c5ed0aad) (w 0x155e4348a2d0222 0xc22f0ca2d0a61 0x1794582466b86c2 0x146471885d08d17))) (q (q (w 0x12b425b84630bc6 0x1a4e37388e48a33 0x1f4a34fc6e71185 0x19bc65546bb8222) (w 0x1bd649180308de7 0x56471b84290929 0x1b9c42f46f782c2 0x17762ee8cc08e0f)) (q (w 0x26ca3a0c56717cd 0x179461447618dce 0x3844211476787d6 0x36cc19884148847) (w 0x1dce1b583e90296 0xc2372c6e50061 0x175c25546df8dbe 0x145442d868c8eef))))) (q (q (q (q (w 0xd3c46544c7898e 0x167c2d388de8a2b 0xdd45a982fa8f6f 0x1cac5ef4375882e) (w 0x9f41dd83e506c2 0x2f0c12389e30506 0x24141ba47d986c2 0xfac3958e751786)) (q (w 0xd8601883610fb2 0x27f23cdc10d0f35 0x2e7c45e47d9872a 0x20fe06f89d4906b) (w 0x187a42dc25111a1 0x3634402461f8a56 0x2016041820f15f6 0x25da42ec3a50f7d))) (q (q (w 0x222e4be89790f32 0xc2448c3a1112d 0x3a240db4005800a 0x222e44588b4836f) (w 0x22ce2e185b30025 0x30e42c986871539 0x1d6c3f188810e06 0x23561d0852f14c6)) (q (w 0x12478c7a515e9 0x1bdc51e491195f2 0x248e3fc8d6c9243 0x113e0098e83089d) (w 0x126c3238e0b0939 0x24de294878c8c8f 0x318a4a0ccb30ff9 0x8642e34947829a)))) (q (q (q (w 0x256e5e58be48b8f 0x25764a484311295 0x25864598d610851 0x11a62348bcb0935) (w 0x191a4b1cbe912b1 0x250a323c05b00ce 0x8ac30f496392c6 0x10de21b8af08c3f)) (q (w 0x1c4a4b2c56912f5 0x26ea4b3c6ad0be6 0x1cd446a49698ada 0x5bc07f850291ab) (w 0x25be10a8ab692d7 0x25c608887831b89 0x2e924c0c50302dd 0x17941fcc55507f2))) (q (q (w 0x187411385d0932f 0x26ae25b84ad0c2a 0x187a4f1c1ff17dd 0x337c5dc8bd30b86) (w 0x2cac5fe461f8ad2 0x37ac4a6859f0222 0x2eb44a5895d0062 0x25640f486d70db2)) (q (w 0xdb41f586d3083a 0x253c0a786730e6e 0x19b648683890cda 0x150a1dec3bd0061) (w 0x234c4f7c1150756 0x167c33688b116ca 0x1bc43778997129a 0x1cdc67f890d0712))))))) (q (q (q (q (q (q (w 0xc4369895908e2 0x1b5c4a584310db2 0xe260a786d5129e 0x37aa336c5711421) (w 0x4445fe8b2b06da 0x167c33688b103ee 0x10c41c4810f129a 0xc44a5894f11de)) (q (w 0x1b6436b86d50716 0x11c439b8401121a 0x43e3698959029e 0x1a1c37e870b12b1) (w 0x151435e83930b26 0x193c51688470676 0x1a5433d43898222 0x13c42358a5b0d9a))) (q (q (w 0x19b658186cc8717 0x345233dc1291531 0x291a377c2290672 0x2c9a378c5c90ac2) (w 0x1b744ac49f5886a 0x1bc424982f693fb 0x20bc0ac8a119706 0x24342b082531986)) (q (w 0x1b9c1198950943f 0x36da514c10f12ae 0x17e46fa4a3d8bf2 0x251e23189468bf3) (w 0x2d34070805f1cb5 0x37ca02fc2c7016a 0x161439c40e19d06 0x291e1e98ca08e73)))) (q (q (q (w 0x292e4a88cff12ad 0x187a209c6730825 0x170467d461f8456 0x15ca52dcbb517a6) (w 0x1b145e985738a52 0x343438a4a718bca 0xdcc4584a738d56 0x19cc36c86f91626)) (q (w 0x167c391810f0ada 0x20ec2ea8cee94ef 0x282c46c83f911de 0x253c458895d0ae2) (w 0x33fc36c86d51626 0x252c2cf810f1286 0x1b66391894b14ee 0x2bfa505cc9f04ad))) (q (q (w 0x1b5c36c4a778bee 0x140c5a246d992b2 0x2a0e2cf8e7c94ff 0x20ea093c1270061) (w 0x17b44ba4a8b91b2 0x165c5014975896e 0xf0e39983c2953b 0x339c35383a70f19)) (q (w 0x33ac3cb81ac9543 0xf1c0184aa78b56 0x97612e8030878f 0xc24fbc9f70061) (w 0xeec018436786ce 0xd361a680308777 0xc24fcc9f90061 0x48401841318262))))) (q (q (q (q (w 0x47608e80308243 0xc2095c12b0061 0x98c01846e38dc6 0xd8e1b1803084c7) (w 0xc21b2c3650061 0x9ac018426584ca 0xe0619e838084d7 0xc2509ca130061)) (q (w 0x2fe401843b7876e 0x2b165fa8030956f 0xc2162c33d0589 0x342c0184acd981a) (w 0x2bbe630803095db 0xc2578cd4b0061 0x12f401848c7918e 0x1a0e3418030897b))) (q (q (w 0x2faa4dbc9b70061 0xcf46234afb867a 0x2c0e69180309603 0xc2540ca810061) (w 0x19f40184485890a 0x295652a80308cfb 0xc2584cd5d0061 0xec40184b119cce)) (q (w 0x4d619e81348763 0xc2589c33d16cd 0xa940184b1798a2 0x2c6673a8030854b) (w 0x29ea01ec33d0079 0x2d54018433d867a 0xd3e1a7803094f7 0xc2574cae90061)))) (q (q (q (w 0xdd401845158a2a 0xdd60a9817c8063 0x2e844e34b2786de 0x2cce2b589749657) (w 0x2d1643481170ea5 0x2d5600c80131bb9 0x2d763ce81890e79 0x21723b8c7711371)) (q (w 0x330c6ff485d872e 0x177c2d989a096bf 0x1c16382862896c7 0xd625b3c5611875) (w 0x17941754b6d86ca 0x330c09184ae85d7 0x392449c88608247 0x2c3e587855896eb))) (q (q (w 0x1acc3d086e7097d 0xbac2d785bb0dae 0x16c42e082f685d7 0x16be10b8cc4897f) (w 0x1552389c5ed0e25 0x202a243c4870922 0x4340b2874319fa 0x2754184890882cb)) (q (w 0x1b8c00244919392 0x1964370897c8f43 0xa1a5cfccff130a 0x6dc0e04ba18f66) (w 0x2fb41ee8de8836f 0x1f8c3fe883b081e 0x133c3464ba583fa 0xe843818c390d1b)))))) (q (q (q (q (w 0xc9e3958326975b 0x144c218894117a9 0x1c5416e86c89283 0x1f0c128868c9773) (w 0x21cc3ad82b30f4a 0x108a159c8691402 0x8841d8442386d6 0xec61d587528443)) (q (w 0x1a7a346ca9f02e1 0x1b9c4e64a9f9522 0x2f3638389a69797 0x18ca034c0690719) (w 0x2bfa135c69504d6 0x23bc51e83f30a46 0x148e3958b2e871b 0x83413383df0821))) (q (q (w 0x1b846e843df8742 0xeba57fc2eb147b 0x80e0b5820303d2 0x3ec2a585db1c6d) (w 0x157c175890d0406 0x2af45e985e50272 0x1e2c2af8b7f0e1a 0x22c457f86eb10e6)) (q (w 0x80e7328d191236 0x1d3a1d7c7291995 0x144c5f0404d809a 0x1436286831e8bb7) (w 0xe841018a971299 0x2522386ca291286 0x165c3ca8a1f01da 0x1c0c16985930b46)))) (q (q (w 0x104420582f31872 0x25144a981fd0bfa 0x250c1d08203129a 0x1f8c38688d31452) (w 0x5cc51e491b9076 0x21a448d88ef0dd6 0x1894370894e9237 0xe8437583411872)) (w 0x246c5318a291286 0xc4b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1026874044844417049),(3,548888),(4,122608431923230),(5,139101174472866),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(19,881497936615941439803562860549),(20,176477790969924),(22,9887797135016103903245),(24,5192774760820905021537359510945844),(25,240188780772654411993527296020),(26,67102799309399012001628305),(29,8301989706253074374761),(30,5111711971772144704848539717632053),(31,122058274341026),(32,574473094970082794893888102536),(33,11141374102),(37,1324114368627269641),(38,15089756444153048276996),(43,124824173590529663033212935),(47,569512871704852527901645709457),(48,99136381680793537099407385),(52,13356220551),(54,14647097636781151133702),(62,16980385951),(83,16980385982),(86,16980099231),(96,1589824000480419869),(97,7674624745370176069774),(100,99135754568056224505602065),(105,6862963503626974257287),(109,257511175503508768520681955336),(111,138555177050236),(112,64382900799802073301524613),(118,12986944720490987782175),(119,67798335410197147198151780023988142124),(120,1892577),(122,6936696433976968110220),(123,89464237222577361335427080),(126,15503966398),(128,841887784256970507512711421961),(130,569519520464782982939780833430),(135,136902151045160),(140,74961665957367709642719382),(142,84122639949876),(144,86321663205428),(145,4462664967283202742408972254486662),(146,8264848494286016135264),(147,86321931657268),(149,84122639835188),(150,8265100695865148883040),(151,16980361409),(152,86321663090740),(154,5756068781163868618805),(155,7140101458947501073167453675315225),(160,1117014767875162232),(161,8191345248066774179987),(164,6789117975588439728263),(167,16711688264),(170,117108659953811),(171,122060287500435),(173,16980385999),(174,127008492478599),(178,32154218092820564943392167222132992806042644660230),(185,14295834783),(199,14497136775),(203,123709756268701),(205,9298280511169976664088),(207,9445872500154973249752),(209,61964864567030738534408327),(210,138551283908638),(211,869298093987979421),(213,1589817402068475933),(215,933473888841448434629234335752),(216,8486515676192200433814),(217,7637744768021773295756),(218,127007485845649),(219,465521675725584822268471689356),(221,626467483461782226927344582801),(223,206716306792489),(226,10330604557878645956628),(227,66525352976425),(230,109962102513769),(232,869298093987987609),(234,1892553),(235,2150158270771006118226982751887364),(236,574473095154568256077478568134),(237,747683310117044252),(238,130856985018558),(239,122607224676495),(241,15503990943),(257,1013427025422000168),(258,711654512695975969),(270,1878069770868924493),(271,9445746394416664535185),(272,8301904129063323426868),(278,66499000658041826773803140),(279,9445602264932789985425),(280,15100747921),(281,1892545),(282,563003286044024861),(287,15089819494550180372486),(288,339227006414595908330892869664),(289,186922681524277),(290,1265562078530674713),(294,14020088499304699371552),(297,14497161351),(299,881501563393400291938766487556),(300,10773348923201055662084),(301,1117009819066228856),(302,95119098552372),(305,92919806599220),(306,125905424130100),(307,96718677692073663508422681),(308,257520848017045989606123896840),(309,1044961020786090036),(310,67103426741917739748966550),(311,414377898989232148),(312,4612100385331260817440),(313,16711753921),(315,2150190453584585897409895756611588),(317,1324114368627269638),(322,138554371768461),(323,49183545467200383874201322732220628996),(324,1035923583082487942),(326,19647332235236435579551764),(334,2150098845719631791801134525636612),(335,2535558721303479567159450793091080),(336,127008694198425),(338,6494015112451869171764),(341,11806208975238309601309),(344,2398355975300804935697),(345,113954688291365544941494313),(346,17247993920),(347,127007888842902),(348,17614096561584327188257083269163991089),(349,1436706559140151340),(351,140752388038823),(353,4237620758465098451033610514185888561751359520),(354,1135011021691519029),(355,126457260597391),(356,1711473419906539573),(357,102266259734690),(359,96725429056282854917668884),(360,1711436584655921197),(362,20106723552424035064771149813984206852),(365,105015844151461),(366,105016045478050),(368,8523427175438721532036),(369,2031683),(371,262470492295739760873408970758),(372,4612122914324513988633),(373,15101239497),(374,1878058225996537901),(376,732891939054826197901163962393),(378,1711436584051941421),(379,981896882443313314),(381,1035925232349929606),(382,127008962584742),(383,515045321926098099812703469702),(384,37782510914135971355328529),(388,15101239455),(389,131402243891334),(390,10066845735),(394,69521204522088916745109652),(396,14610298719827592028177),(397,563016480854868028),(400,10330613552982870097937),(402,77378373727300121684844689),(403,869299194305118383),(404,102266460979345),(407,6973432263148254756896),(413,1878047777884643353),(414,9297843628468399939605),(419,901323111316264702221071253524),(421,122058744103074),(422,846777896022474804),(423,138548733771828),(424,140752388292793),(425,711647910324084761),(432,1581108),(433,12416524340),(434,12416393268),(435,16711622708),(442,828750302635262088),(443,93091014645392451370721300),(448,9150449853404493840437),(449,106390084249001693230407705),(450,3568500365629846266118971612470086499058311193),(451,4464580457792821968916),(452,567633526727690333954928407143962818969625),(453,42540326492024366342049848843742585000),(454,71636381858460357854822430),(461,15385147562959034818633),(465,11806208965891655467037),(470,4464580495730469937225),(471,15101190334),(472,1878069767647240212),(474,1139516821281816738),(475,851275997957562420),(476,77380587431177754084917405),(477,106115557072948),(478,106115556941876),(479,15571148998),(481,139102986444973),(483,103915459944500),(484,250091696365773224897927086088),(485,139100905816221),(486,83571205636120),(487,972883633122779271),(488,3547423),(493,174826644299806),(494,12986944727088862855199),(495,6491158440816030861591282790416409),(496,16979878008),(497,869299742987010207),(498,106115691282594),(499,106115221520534),(502,7121303503895436451997),(505,105014904504479),(507,8191196629828961018006),(508,1153047963343978696),(511,549701598839730554779156529287),(521,16711950537),(524,1139516820946174112),(527,4021714505177957179396),(528,80273342496835),(529,9445768899769209946265),(530,17614238573113873849913672600012554271),(531,887298196832829572),(532,896305396087570564),(537,15089819494548301324294),(538,14647012049144898576388),(539,563005484933226573),(541,1153049061915754605),(542,11953940561512800755716),(543,11953940565911115702276),(547,1135034664748851407),(549,1139534415615606868),(551,65894427121817113412665477),(552,8449509598051546505268),(553,1026932878649892996),(554,1026937276696404100),(555,1026937276964839556),(559,62871706577752443885592718),(560,812187197062890231090842771524),(564,8560329700475900821639),(566,14352044306644888551455),(567,1035941177416278150),(574,12544240880419003080729),(578,6420241645857945133108),(579,71335072965958511698935945),(580,8781695140107338227888),(581,16711950536),(582,1071986468787191953),(583,66498890031626076663390340),(584,1134975282261426206),(585,14698610838),(588,31434469571377318393446417),(593,14295490713),(594,1153048511958818992),(595,3088713),(596,7822284264151601283133),(597,15053020595190753755202),(599,923326993851793540),(600,623990693146725068796143673369),(601,1008859096579031064),(602,932334193106534532),(604,11806353092076256960529),(605,986377388634980484),(606,94568268873780),(607,9335065932722716860578),(609,4464440867097980248089),(610,12101532537847171063878),(611,32946918298147842523758608),(613,105564056264806),(617,8117540287063730528404),(619,1153052362061488304),(624,68010268680586249578455185),(625,8117504253867792375965),(629,127006881947814),(630,127008694149316),(631,138553364283456),(633,71334740861516989099909253),(634,5829873724570430832665),(635,7637744768020833730696),(637,127005942292615),(639,1153045214430617760),(640,16980435134),(641,14647043593583743614985),(642,1040444227354894498),(646,752696863325365213148786032680),(648,15385147565158326566997),(650,138546787024920),(651,2535563672762438451610998977085456),(652,9445867996554339098780),(653,65894427067769522454855813),(657,12953567407),(664,1531292599292960788),(667,8191129076934062088337),(669,126035128763687424691183637),(673,3394583752918306299924),(678,4464580475937247068192),(680,107),(683,13909408034862441865241),(685,869298643609600052),(689,9298113844446847803421),(697,1139534415682797773),(698,3579091735397427044381),(699,118757323251847),(700,1002763471934474052088797610015),(701,1031448023216103557),(702,66196547783641049131622548),(703,16711753881),(705,127008492921033),(706,1711436584253612092),(708,927837191354343567),(709,8264852992934283845665),(711,3568289390562598732611920067987327424508715033),(712,62870636581019528467644549),(722,12986944719391476154397),(726,140752186753183),(727,9445746397714998091933),(730,534850852836253724670417879185),(734,1139534415682314385),(739,7674561691126296838279),(741,99136381775375726545518600),(743,136354408792184),(745,105559827677236),(749,12986944728737325260817),(750,1153045214430716105),(752,1878069770600488980),(759,120411020058774),(760,138555176222820),(764,7637807818416556523665),(766,11806479192865621934111),(767,4464580457792821952520),(768,127008694321342),(769,108312969494662),(777,127008089776263),(780,6383325638612743233671),(781,9445746397716004708497),(783,77380439947287260210274344),(785,27808430103909514592354336),(786,940948076743002432931021365288),(789,10330559516384881221654),(791,127007083143315),(796,9297848144166682435708),(797,2039860),(798,8523368653936024666308),(799,1135030266232471759),(803,574474001738252496559116836999),(804,105565935394937),(806,9298194966416557285481),(809,9298194951023394496617),(818,37782510914157413711216669),(821,12953526324),(822,114857398668326583223165020),(828,15053034108739421585474),(829,7969952819276588228761),(830,544749234256599736110021771316),(832,983009019136208714960300400665),(833,91269733990452),(834,12953264278),(837,140752589258914),(838,5679649158490106868210449560838164),(839,1639378441399271468),(840,9445872504003733618864),(841,126454307168284),(846,1387177408263987241),(847,126454038732824),(848,118760745984135),(850,240188780329932554224498057238),(851,1135026966690889852),(857,15101190345),(858,139104127606946),(860,9445602264933595324561),(861,1697903792319922201),(862,13134568226422340100169),(863,9445795929614452318384),(864,1843359),(865,15089914069593136472110),(866,2072783),(876,1135044006570106920),(879,2072628),(881,1876020),(882,1744948),(886,12130544221903226470881691335905116169),(887,7674768878700193783944),(888,959379434061930643),(889,9445795941160532385968),(890,1153027618351874100),(891,70125667467947568943784068),(898,37782916828106975731023932),(899,1035908187637710969),(900,14899814553),(902,940898811355452513170728747037),(905,17181819099),(912,139101174309026),(914,8560329696077853958289),(919,141304223694912),(924,517282369375194297971451155817807286337568),(926,1751936540138848260),(927,30527332484806378459922440),(928,15101141142),(929,1787965337157812228),(930,563000535318700052),(931,1751958533056086060),(932,12986944728737727643663),(933,1823994134176776196),(934,7121298999746992775313),(935,1842008532686258180),(936,229254349103172),(937,229252201357332),(938,231453372358724),(939,1769972931565568044),(940,3514653),(941,3547445),(942,14352044320389790793794),(944,126457259958344),(945,3318029),(946,21542936680),(947,15503990977),(948,4464580475937112850464),(949,8486529217774857560160),(950,3514641),(951,3547409),(952,693321382779867144933582512148),(953,869298092914237593),(954,12752044191),(955,1010191112170186327141122588703),(956,2097311),(957,3252503),(958,2435105338364073656324),(959,16979525716),(960,139101979811997),(962,3449113),(964,3514649),(965,3547417),(966,981897982156210240),(967,871608923411475771952847912968),(968,3318043),(969,27807507699133690547486740),(970,262470492037476332793191841836),(971,3547421),(972,3726625148993387438105),(973,2150158270771006118239077379776518),(975,3252517),(976,53329803943961),(977,14899749023),(978,1387177408666705956),(979,3252519),(980,3285287),(982,3449129),(983,3481897),(985,3547433),(986,140750373781534),(987,954848891298914397),(988,1783483730447679532),(989,14942340130748496445506),(990,1819512527466643500),(991,1842030525603495980),(993,1711436585125765173),(994,15504023759),(995,138553431392286),(996,17614096554156082120596519043035627536),(997,2213847997219260760072),(998,169882935853116),(1001,207261498900500),(1002,229253879308365),(1003,711647912471830561),(1004,11363577191111498047513),(1006,563003284097843229),(1008,10920940892388331790341),(1011,4612172442925433061408),(1013,3547457),(1014,15571148966),(1015,9445804952206936744081),(1016,15503794342),(1017,3252549),(1018,3318085),(1020,14905446628855839596585),(1023,3449161),(1024,3481929),(1025,3514697),(1026,17281931519695260432695030251784413201),(1027,130857454854319),(1028,3219821),(1029,14610298737421724516418),(1030,15571148975),(1031,3318097),(1032,229253879201812),(1033,4219251282054889266484086431613062),(1034,3910993502291873857566),(1035,711652310518341665),(1036,122609774264350),(1037,12986944727637813633041),(1039,229254349103124),(1040,980480551227337207140613373983),(1042,3514709),(1044,80273342496875),(1045,122608968859678),(1046,14965825566),(1047,756685010740740136),(1048,1026900988382969956),(1049,1507487),(1050,136903425425432),(1051,900800198816596040),(1052,954843394345042004),(1055,138555176222816),(1056,3514721),(1057,864771401797632064),(1059,3416421),(1060,15532703504998760882249),(1061,37782658488106155097006109),(1062,517249969057446105599272303691146228449284),(1064,250085952787394322802864758806),(1067,1134987379439861884),(1069,15385071003414905135145),(1070,15089999660526313381934),(1071,1035908187637710950),(1072,684627416702812184),(1073,1008886589873487968),(1074,479138343962291102634094280808997119688736),(1075,15504023750),(1077,3449209),(1078,12987070831177568526368),(1079,12987070831177568362525),(1082,657604719426961424),(1083,1387164214124421140),(1084,229256563753020),(1085,107598382910851808959569961),(1087,563009333559468052),(1089,1387164214594281513),(1093,564564738362135384879714967593),(1094,1026930674324283433),(1096,15385147562956887072809),(1098,1153049059767722065),(1099,1878056573977665577),(1105,14610298723676822274079),(1110,123709823844559),(1113,1013431426018943109),(1115,1035946674974015635),(1116,1117012568181407864),(1123,104464947265588),(1127,544758907139040309621623595156),(1128,1878060425221546020),(1130,6267881131793929825746290662187061),(1132,1878069770600489028),(1133,8449622214435878797445),(1139,1035923583082487951),(1144,3434484919370786177160433809689903797452718084),(1146,981897982155882520),(1147,711649014467035166),(1154,12752191651),(1157,1581209),(1159,1139520667827249177),(1160,68913383840948187807686681),(1161,1441187618040832017),(1163,20251647521559262446026768),(1164,139103322202266),(1166,9445804950009323200717),(1167,1031448023216103559),(1168,70126220906302428157329540),(1169,8194885793540530675556662273974297),(1170,16711729305),(1171,99135643833552435346219033),(1173,1035953266741813289),(1174,127008962781385),(1175,123314344747336099095494722),(1177,1153049061848850608),(1178,15503794339),(1179,8302016732800856096832),(1180,7969723107104598835332),(1182,900803498021822473),(1184,257522057127387094765193732113),(1187,972891332455686297),(1194,940944446718610369150523506732),(1197,8560329700476370624647),(1198,7822320299544079278120),(1199,4464580475937247166496),(1200,68010231742054406217244806),(1201,9298023796647515365416),(1202,1121515617112555584),(1203,17181761743),(1204,1135044009858662472),(1205,8052809881137044388154088483897365),(1206,15504023718),(1207,66195809913877550859452556),(1208,125731421515212475276140561),(1210,126458535805128),(1216,983009018693486852242999001106),(1217,12953346201),(1221,8412616104406569263134),(1223,1031413930569965589),(1225,1153045214430691535),(1227,1153047963545305288),(1229,9298185943824139755625),(1230,9150634525732254580777),(1231,12544200348022356475909),(1232,1013431976714281105),(1233,11363757354888204820521),(1235,1116972980930379896),(1237,5192920848324896140774745310879897),(1243,864726316317130776),(1250,123709823361169),(1256,77380587570808033425727638),(1260,1711498158917820469),(1261,70126110122244747432312989),(1265,702640711069343769),(1269,869298643609600157),(1271,4612100396326914007069),(1273,29319919473846178935898120),(1274,8052809879020944493906429049200644),(1275,828757449729155124),(1276,6936804526965497307188),(1277,6383316631413488566420),(1278,117109263663144),(1279,14497210566),(1280,3416445),(1281,4612122919274463854624),(1282,12752044185),(1283,626472617706819949902139039769),(1284,544759509646406076895413289100),(1285,3969676942344038088528525418889584890446413828),(1286,140752992346319),(1287,1387141674135953433),(1288,65289853477477971783762067),(1289,8322482228),(1290,12819202210),(1291,32040039506528530462162974),(1292,1153047412447191216),(1293,14496817302),(1294,67101729398243836627697809),(1295,8117526769665026793512),(1296,1387164214124249093),(1297,17181761729),(1298,127008492822678),(1299,101166211129494),(1300,12953387048),(1301,12349333654),(1302,3416405),(1303,3800484180133484503060),(1304,101709120864280),(1305,2398355975300804952081),(1306,864747208380514344),(1307,29319845655362830996938769),(1308,25692072022796618007052313),(1309,9445602263833815261329),(1310,959376683067973737),(1311,3449173),(1312,1153045214430691536),(1313,8560226109437932413073),(1314,3726625148993387438100),(1315,16980361279),(1316,67101249760377172994998414),(1317,92367030632488),(1318,1153060608197492924),(1319,1878047778421514265),(1320,12349415559),(1321,905332937381265540),(1322,7047417433565053485108),(1323,9445602261634255151257),(1324,136902687768711),(1325,633901772974222062690248163368),(1326,1441256888481480736),(1327,101715093651496),(1328,89464348038143194538647559),(1329,3416373),(1330,1153060607593390268),(1331,1153060606586618013),(1332,8486529181490973843486),(1333,2793781),(1334,3726656680787848798228),(1335,119307280253000),(1336,9335065931074455797800),(1337,140753327751343),(1338,7969952819276588228755),(1339,140749032407199),(1340,2398346974700163596320),(1341,869289297223893044),(1342,1134991228871409788),(1343,8052809881137044388154088483864581),(1344,127004935634996),(1345,15385147560759206092853),(1346,16980492513),(1347,1035945025706598534),(1348,12349366422),(1349,1589839394448777284),(1350,563000534983155732),(1351,563003283292266516),(1352,563003283292266521),(1353,905324690909896839),(1354,4612100382582011887636),(1356,7969952819276588228756),(1357,7416311777694326096017),(1358,4612122919274396745760),(1359,69518843001056065634082845),(1360,76170370343991461681528893),(1361,70125667467949770584162437),(1362,7822068051783042080809),(1363,37782068079683264107937804),(1364,12986944723789791436832),(1365,8560262140434176311432),(1366,8560262144832491298952),(1367,563000535318700068),(1368,563003283292323869),(1369,1035947774888738918),(1370,8560262140434175893637),(1371,12953239604),(1372,257520848090832965900962103304),(1373,1013431976714305681),(1374,15503991003),(1375,8560271153680745021573),(1376,4612122918174146920480),(1377,12581147876616525348872),(1378,10671562804),(1379,139102919057565),(1380,62871706505693199774892168),(1381,32947139744644019507281964),(1382,87421711704116),(1383,89464348029142593159110694),(1384,1531277205324603421),(1385,10330361345906179227665),(1386,4612140932572992053308),(1387,13134536684180303421481),(1388,9445602261633315635357),(1389,8412616123095850721344),(1390,140753461674146),(1391,9445602264932789231649),(1392,1035949973911961747),(1393,1843353),(1394,1153052362061512877),(1395,12986944728737324982289),(1396,7342632892738548441140),(1397,1261090910939324424),(1398,84672664199220),(1399,7969822190145161551924),(1400,96217536315444),(1401,4612100396326712680473),(1402,2150098845719447346883892655210500),(1403,563000536660934676),(1404,4612122914324849532953),(1405,8264825944947502260245),(1406,9150490368207477612664),(1408,702645110458195989),(1409,5608481308422950846488),(1410,140752387932322),(1411,208919893876828),(1412,55617007907890002828402740),(1413,16711925919),(1414,30527775292244086824968224),(1415,7969930299079227113607),(1416,12953346100),(1417,5111711971772292256281481385705525),(1418,101166613807254),(1419,92919001309236),(1420,12953116724),(1421,120410818732189),(1422,1261083214357930004),(1423,12819202169),(1424,9445804952208547750093),(1425,1000352269719158943043914375200),(1426,122060287844487),(1427,761196308224704648),(1428,66498484090639526938181777),(1429,116556286443604),(1430,29319845686869884097691656),(1432,7674633752569565028492),(1433,1035951624051818649),(1434,37782510914131023553019924),(1435,154487558414356),(1436,176480005619772),(1437,14020088505352482988085),(1438,1261089811427696662),(1439,10330505466592283009046),(1440,136903425556564),(1441,15973728415),(1442,1697903792789823493),(1443,89464237222577360865640456),(1444,1878069770264682541),(1445,53198639737299335484866695),(1446,62870636653085369849487502),(1447,7674624745369370738828),(1448,89464237222577360865640473),(1449,127006546469026),(1450,981897982155931678),(1451,235299515310100),(1452,15504023721),(1453,1153058409375269017),(1454,88556251396616849887117316),(1455,5030582340612753309935096401281144),(1456,68725181423645),(1457,123709756252305),(1458,77378373727307818400456857),(1459,14295883977),(1460,15973728443),(1461,11806353092076122742801),(1462,104463873523764),(1463,562996686692261908),(1464,113260906135695),(1465,89464347903039054343880729),(1466,7969858211244323930136),(1467,102762421323924269040902169),(1468,2150128559605231334346751075393563),(1469,227806659411078104409348145160),(1470,66497856833787026402869393),(1472,123709756735686),(1473,14497136787),(1474,1531279404348022804),(1475,136349576364152),(1476,1843393),(1477,1391669466240679972),(1478,4612172460519162552345),(1479,1139537164662710374),(1480,10939580516),(1481,12349390995),(1482,8227810860160369786912),(1483,13356171399),(1484,8560302678878136598664),(1485,1121520017039098063),(1486,1035946673900421273),(1487,8523355134334606057536),(1488,71946574895017068197679018639521529860),(1489,11363757328497979400217),(1490,2550151908118542627573097806970986694574772724819879600159),(1491,8486204919017993052181),(1492,12752044167),(1493,67103463518287554891948182),(1494,114861382656080365515874348),(1495,703177750965524787600768081940),(1496,8080529675635695755414),(1497,9298172442926567243900),(1498,1153045214162182304),(1499,9445746394416463216797),(1500,9445804952208547487906),(1501,1121524414547656776),(1502,3481957),(1503,7969822190145161576581),(1504,15100747923),(1505,12953518246),(1506,123709958037654),(1507,1035937873579024425),(1508,8301863583471933505672),(1509,126458870571104),(1510,1117019161224069252),(1511,17181761758),(1513,981897982156013608),(1516,14905446628856040955950),(1518,12986944721041146568736),(1526,871608923411475773052359835680),(1528,1878069769794920477),(1529,9298194926832661831741),(1531,9298185943824139460677),(1533,1265562078530797588),(1534,27808430103891370167140360),(1536,1531292598890307652),(1537,13134644787616005333065),(1538,13288783967),(1539,12986944727639021322271),(1540,1932159145617375264),(1541,87421711712403),(1545,1531274456545337369),(1546,11806353092076257116189),(1547,12953518239),(1548,1062977070777532485),(1551,14698610886),(1553,13023964332519596982357),(1554,1531277205727518788),(1555,17181425823),(1556,127008492757182),(1557,10330559504839942021139),(1558,544759509646406076895413239941),(1559,3579091739247865233428),(1562,16980123807),(1564,1711436585125814325),(1565,14497210569),(1566,1117015316825890936),(1567,4464580493531446640672),(1569,229256563695693),(1570,62871559003799854209179781),(1573,12986944728737324933137),(1574,1013431976714764448),(1575,972883633122779284),(1579,896302094599389212),(1580,12987070831176964505632),(1581,17614096554156082120668585983056642079),(1582,138553901154425),(1583,1044961021390258340),(1587,1116980128896811128),(1588,1531292599292960835),(1589,127558852616355),(1590,14899937433),(1591,9445777913566272553133),(1592,16980361375),(1593,4612122919271846379549),(1594,1153060607593250989),(1595,14899789983),(1596,37782510954692559136620573),(1597,37480722203628425615786028),(1599,14497136793),(1600,99135754595081671299113028),(1601,1035946674974015622),(1602,50780529785106249844572200),(1603,15101116566),(1604,32038895664264827462058000),(1605,1535784654316535844),(1606,4462669903023358581927225664348293),(1607,262470492148165809933201719312),(1608,55616491367525793297211525),(1611,122060086517910),(1613,140752052535480),(1614,140752052560056),(1616,16980361406),(1617,17181688001),(1618,1818817),(1619,138548599619708),(1621,9445795942809799827632),(1622,12544240884268099248148),(1623,114859759342597481028755488),(1625,1878056576125411401),(1626,140752589496480),(1627,8191327235316793786500),(1628,27808430103891370167156756),(1629,9187491980684071469263),(1630,1711436584052072507),(1631,140752388079791),(1632,1153045214564942025),(1633,8117540287063193264261),(1634,9445746397714998100125),(1636,102266461036706),(1638,17614096554156082120668585983861948447),(1639,1387155418836803613),(1643,1139531663614910614),(1644,8560329705424709820549),(1645,15436030019),(1648,1607818055877165076),(1649,14497210518),(1651,981897982155915292),(1652,118757524578439),(1653,237502900961340),(1654,15503917263),(1656,11806208975237504294929),(1657,13134545706772720951337),(1658,14899937415),(1659,11363757346092111798297),(1660,8560050449808729710601),(1662,1585320401457225760),(1663,2040039),(1665,1387144422915022868),(1666,14314894102872073764880),(1667,15101116569),(1671,1121515067424448665),(1673,1387177409069359140),(1675,7563957791726800871560),(1676,126455112474664),(1677,16979976351),(1679,15503794329),(1680,119311306784792),(1682,136903760969752),(1683,9150292209824074612856),(1684,130857387729097),(1685,15503991006),(1686,16711123028),(1688,1441256895997812768),(1689,136353737015396),(1690,9298059812248247607377),(1691,1008926177124515936),(1694,9335047910074916995096),(1696,10330469431197724491796),(1698,14899937427),(1699,9150287705672744869909),(1700,954848886466486293),(1702,855787295843999891),(1703,15101313214),(1704,106390084249006641368277023),(1705,9150598491985956544632),(1706,15503704223),(1707,31435797966661147733557284),(1709,107598235323379624643567657),(1711,12349391001),(1712,1013431426018943123),(1713,9335128966624020021405),(1714,1153060607929049304),(1715,1607906569784827977),(1716,1117016417612955768),(1717,13134536690777708732457),(1718,11806353092076257017881),(1720,15385039467770274029609),(1722,972878685320454280),(1723,896317491789316228),(1724,1711436585126027349),(1726,4381493223491685054086858595696774),(1727,89464975092337560468619289),(1729,3568263527607189246879915393821370851401130001),(1730,1535774206540029981),(1731,8296198800007900205067312054804486),(1732,1035941177416278183),(1733,1878047778220187677),(1734,8782540869556344792471200375939080),(1735,37782658519637950900740149),(1737,15101141190),(1738,9335169517714511872120),(1739,139104864895076),(1740,77378373745326615896096930),(1741,8412471985919958523928),(1743,1878056573507805204),(1746,981897982156275784),(1748,999920078253678749),(1749,13134568225872583925796),(1750,8264843959344669401113),(1751,89466672481051857104838697),(1752,67101729398244386517729422),(1754,1873533183275270192),(1756,10330361346455935041543),(1757,77380439947315850935247001),(1758,1004404982089474194),(1759,89464347903039054343880711),(1760,14698463382),(1761,14899912857),(1762,10330505479785952739345),(1765,702645111263600673),(1766,6198808653876867432469),(1767,56825417196149820615712908),(1768,1026930677478531177),(1770,8486529178192438960152),(1771,8412417925680926089244),(1772,1035953269560516713),(1773,1035953272043544681),(1775,15571148963),(1776,101166613840034),(1777,1265567024185417748),(1778,30528070408617470642561044),(1779,1153046863831400478),(1782,4464440851152645595156),(1783,122105418783588687511167017),(1784,1000352269719158944143426002976),(1785,66498779238544706290983045),(1787,15975119076206586167301),(1789,1026935627428962436),(1792,89464347903048400192700433),(1793,36573843402994766265679897),(1795,10330505479785952755729),(1796,1153060606586405021),(1797,1076480171736342663),(1799,126456723087424),(1801,9150485859658302169097),(1802,32038895664264827327799312),(1805,8486529200182671515712),(1806,1581215),(1807,2150158270771006118245676664365097),(1808,1002763471934451529142858489922),(1810,10330415394599735599109),(1811,1153051262549884977),(1812,23690420328),(1813,8486403099393105141824),(1815,1026930677142986857),(1816,123709958037702),(1818,15571149007),(1826,1013431426018992285),(1828,12886237208),(1829,1531274456545533971),(1833,36573843402994766265679903),(1835,37783396443433098956505117),(1836,15101313177),(1837,1035942826683719814),(1838,1335320),(1840,1116972980930379879),(1841,12986944727638283509791),(1842,15101239446),(1844,1360031),(1845,12953370783),(1847,123709756735623),(1848,13288857750),(1852,11806208974137992667153),(1853,12987070831176427577376),(1855,10330505465492771381255),(1856,933473888841448434629838372889),(1857,995412629462950021),(1858,123709756735638),(1861,871611341004838065631303827472),(1862,16979525732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755665 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25244a782d110c9 0x17b45e98a990dc2 0xbcc63685d50be6 0x7f42fe84110816) (w 0x1594251812911de 0x80c4a6894512a6 0x10441698c389237 0x3b433c42d38742)) (q (w 0xe8461c870307be 0x1efc3ab87db041a 0xbcc4a2895310ca 0xb4c13383a10822) (w 0x28a44a1894d041a 0x17f441988ee87bf 0x160c68c46799286 0x33f428682b88eaf))) (q (q (w 0x1d5c2ea8a9d0c1a 0x1d1c1ef87c11292 0x104417982d30cf2 0x22c41c0820d04ce) (w 0x21c43f588411236 0x1c34469862510e6 0x254c51489430742 0x80c4a686e9128a)) (q (w 0x172459443df8dca 0x1bac25380c88a1b 0xf4c2ea80fc894f 0x250c3ee823512a2) (w 0x80c4a68a290dce 0x3a0c5c1882e8407 0x158450f825308ca 0x1bac3258e35147a)))) (q (q (q (w 0x80c46986e712a2 0x27f41ef887d10d6 0x80c36b89568407 0x171c64280ea8407) (w 0x2d41ff882e846b 0xfdc1948235015e 0x24342fb814d0286 0x8d636a89568287)) (q (w 0x1b9c4ab43df8dce 0x171e0888dc487ff 0x702312c3a10675 0x1b8a33cc0af0262) (w 0x80c4a5859f15e6 0x1d5e51489428e1b 0x24745e9491b8e1a 0x19843518abd0e52))) (q (q (w 0x27f64a6891d8f8a 0x22c436d89591236 0x114248dc3df12a2 0x144c41d8c3f1506) (w 0x255c4a4820f0bb6 0x80c4a5859f19fe 0x23bc283814288a3 0x234c6a886050446)) (q (w 0x1b8c5418b611076 0x25342cf8451111e 0x1b6c48e894312b2 0x252c1ef89511452) (w 0x256a0a1c91b0406 0x2afc41784691c16 0x119469486631706 0x11a636d895888a3))))) (q (q (q (q (w 0x11442b788b10e1a 0x28a4496894d1286 0x11461ef89510286 0x17b46e0835501f9) (w 0x50c17e846508a2 0x11a20a1c3df12a2 0x1b8c5148a3515f2 0x252c2aa856f1162)) (q (w 0x11c431a85d50406 0x50c496894d08ca 0x1a5460c853c86ab 0xf443e82cb147e) (w 0x223c111870316d2 0x20ec46980fb1036 0x2d841d087451162 0x1b8c4038af91506))) (q (q (w 0x25240a185d5121a 0x80c4a589590b3e 0x28a41aa89430d46 0x5f201ec9fd0db6) (w 0xf2043c08702a2 0x39bc237403d8cc2 0x11ea0a1c5691702 0x207a0a8c42d0a1e)) (q (w 0x1cc46604355822a 0xd60a68034885b 0x254215cc2b90b1d 0x50a01ec03d07be) (w 0x2bda0a1ccff096e 0x80c4a588d3074e 0xf7e3ab803d0b26 0x252c1ef8ae31b99)))) (q (q (q (w 0x2f4a1efc4690406 0xf42e185b30f8a 0x1b541ef89571a32 0x137c34a838c87bf) (w 0x10ac560863303fa 0x14f4124864b08ea 0x21ac51f83410dd6 0x1c0c440887d0eb6)) (q (w 0x252c4a483a1121a 0x1bec36c89570406 0xf42c983df129a 0x11a43718a291286) (w 0x17545238c14807b 0x6ac40f86090fc6 0x252c1038115073e 0x6ae51489430406))) (q (q (w 0x25421c6c6d30db1 0xf41efc6e703aa 0x139c1d08738807b 0xf601e823488a3) (w 0xe3411ac3df12ad 0x11a617b89fe87bf 0x18542e185b317a6 0x159c29785e50e52)) (q (w 0xf7e48683df129a 0x2a140538d630e15 0x288226fc5c50e3e 0x24341e5458f822e) (w 0x1c5c34c8b1e8bb7 0x2f4c2dc85ed0e16 0x1c7436285db14ce 0x25622edc38d12ae)))))) (q (q (q (q (q (w 0x1bac43485db11b2 0x25741c689571ba2 0x252c1ef803d129e 0x2bcc4ac45db8406) (w 0x89c2c985c51162 0x2f4c2f18bb51976 0x252c39a81430ad2 0x176c4a683df0406)) (q (w 0x15ac6b28a5a8b8b 0x32ca2f1c8b1044e 0xf7c4a4894b099e 0x21a401e894f0406) (w 0x13042e289570dd6 0x1bac43488470c52 0xf7c4ae85c512ae 0x130401e894f0406))) (q (q (w 0x37443278a4a899f 0x17164a4803d129e 0x1bac4ac821d10d1 0x33fc3518957150a) (w 0xf44a782031296 0x1b9c31d89568c2b 0x2534267861512a2 0x133e1ef85c50bb6)) (q (w 0x1cd45da8bb717a5 0x25342b483df0286 0xe244b846158bb6 0x80c4ae89491296) (w 0x22c431d803d129e 0x187c4478615044e 0xf7c2ed894d0e6a 0x13942e5438987fe)))) (q (q (q (w 0x297c0c343ff8906 0x40445882270ad6 0x2574423894504ae 0x3ec2ed894d005e) (w 0x28b401e894f170a 0x252c2e286eb10d2 0x1bc1ef89490406 0xe244a88cff12ae)) (q (w 0x4041ff8a0a8203 0xbc36f89591802 0x133c4ae894512a6 0x2e144388803108e) (w 0x21a4516803d129e 0x254467f89570dd6 0x80c4a585c50712 0x257431683df1292))) (q (q (w 0x211c01e894f0406 0x33fc4ab86eb10d2 0xf7c2e2838912a2 0x15ac2f28c4c8203) (w 0x1d444588593044e 0x25744a583a10676 0x253401e894f0406 0x255c37588690bb6)) (q (w 0x17141c4895119fe 0x178a0c3c10107be 0x61c4ac8731149e 0x255c37588690202) (w 0x252c1c4895119fe 0xf44a7820312ba 0xf7c2e285db129a 0x61e37e85448203))))) (q (q (q (q (w 0x18ea080c1010ead 0x4044a589630a86 0x253c101895d021e 0x2562087c6d3007a) (w 0x252c08785ab14e2 0x15a408088d30406 0x45431d410f8286 0x234c101894b021e)) (q (w 0x6ac36f410f8202 0x43c4a686d90b42 0x40446982031296 0xe34209894c821f) (w 0x6ae11a810f821e 0x1b7c4ac85ab0ea1 0x234c51489431b16 0xf44a7895d0202))) (q (q (w 0x80c4a586eb10d2 0x6ac2e2810f12ae 0x40632f8dbe807b 0xf2087c5c114c9) (w 0x193c64541ab86f2 0xd5a101ccad0862 0x196445d423594aa 0x7bc3f343799182)) (q (w 0x119445d4389874e 0x366c32c828109d6 0x197c45d438d9182 0xe345ac803d03aa) (w 0x164c336438d8d3e 0x2c0c18581c107bf 0x1ca45a680eb00b2 0x22a405a85350456)))) (q (q (q (w 0x219407684248383 0x2c0a212cc030617 0x22bc1b18a5514a2 0xc4421244cf9152) (w 0x1fac4238841081e 0x1bac439886910e2 0x109672981fd072e 0x21f445e86871091)) (q (w 0x1ca40e086e50d9a 0xf421288bf0a6a 0xf4c4628007099e 0xff445583eb116a) (w 0x1a8c1c68a15059a 0xca434f86e31182 0x22fa0e0c8af07ea 0xe243ee8687091a))) (q (q (w 0x7040ea88ba8713 0xca41c488a9076e 0xfec1f588b507a6 0xff445588af07ea) (w 0x36a0e0c69f0d46 0x9d4140803d0106 0xe263b28cf081b7 0x332412e8363054d)) (q (w 0x36c1c4803d0cd2 0x22140fc81d51176 0xfac45a83d30382 0x28541fe88ab07ea) (w 0x36e34f838d115e 0xe8472980f1117d 0x22ac1c6869f01b6 0xfac45a83d307fa))))))) (q (q (q (q (q (q (w 0x70632786bc81b7 0x120c23d80230099 0x1edc2b188ea8047 0xe263128868809b) (w 0x11fa1c6c09f164d 0xb0a212c07700aa 0x21a450088730fd6 0xf2161c8711082)) (q (w 0xcd401e42af855e 0x996132803c866b 0x269a246c153156d 0x133e2b78a9315de) (w 0x2bc2275c5131581 0x19744a0454382a6 0x23840f6889c8ac7 0x271a0f6c20511fa))) (q (q (w 0x23401e45c5906a 0x176e33a803c811b 0x33fc1be8d0f1739 0x51c45b437d8ae2) (w 0x1b320a3c57119fe 0x260c49c45e38d2a 0x1c5469884d68c2b 0x198e522803c8c3f)) (q (w 0x19b60a983651629 0xeda085c10b16dd 0xd8c482835704fa 0x230c56289008ceb) (w 0x1b9c31d89068d7b 0xa2235ec6bd158a 0x14dc0f382bd0196 0xd7c36cc3fd0bee)))) (q (q (q (w 0xd8c0af83fd1c92 0x205c4428dcb1066 0x7a40fe820f0d7a 0x4141af46bd8802) (w 0x17ac1fe815f118e 0x41635e88bf03d2 0x23d422fc52b08bd 0xc0c0ee85df0bd2)) (q (w 0xd7c17d8289060a 0x23241b3835a8a57 0x14ac1fd80db0512 0x18ec46443679152) (w 0x2b2400c452b81b6 0x674386c3af0a6a 0xedc30c82cb0722 0xd7c02e80630506))) (q (q (w 0x100472483670a56 0x22140b0819d9152 0x22ac0f783cd03f2 0x7a435e88bf020a) (w 0x2d407a81b68507 0x353a07ac2c1078e 0x285445f81b78bca 0xa0c5818e4901ea)) (q (w 0x22fc20081e9033a 0x7bc45486bd079a 0x41445581f9110a 0xb2c6a68860833b) (w 0x19d413e80f513f2 0x2c0c52a823506b2 0xa9211ac3631152 0xd5c50a832b04ba))))) (q (q (q (q (w 0xd8c11a827f0112 0x7bc0fc8885033a 0x39240f481051156 0x54c5e441058802) (w 0x8d61b288e1033b 0x8d40f7819d11f9 0x7a415e825d1612 0x3924336809f06ca)) (q (w 0x41456286bd0802 0x4ac04c8374833b 0x23da11ac36503d2 0x7b2141c87503f2) (w 0x4740c08a550ad6 0x8d41418145118e 0x2c5c1b28ac503d2 0x4142008e49033a))) (q (q (w 0xa240358d06833b 0x23f40a98af10d06 0x41456286bd03de 0x54c0824235833a) (w 0x49c68388e08507 0xa2402e806b02fa 0x8d41418af10d06 0x1af40828365033a)) (q (w 0x33c473406b83d2 0x17ac1fe81e7118e 0x7a44f188cd03b6 0x33e03581ff03ea) (w 0x177c2f4845f16a9 0xfec181830503ba 0x4160d8828905f6 0x147c06184fd190d)))) (q (q (q (w 0x26842d985c316aa 0x4141af8a150bca 0x6c4476835303d2 0x41603581f5019e) (w 0x6428f80cd169d 0x33605a85b30b86 0x3340de8dbd1341 0x28541fa83c7016a)) (q (w 0x5600a81b111da 0x1740318dc10e19 0x41400a835f00d2 0x7d40f481b106a6) (w 0x23da00ac0cf00d6 0x295413f89f70242 0x28ac544835b162a 0x33c00a8363118e))) (q (q (w 0x1b6200ac06b03ea 0x23f41fe8043118e 0x544708929113a 0x7d4106820903d2) (w 0x23f200ac06b03fe 0x54360804382be 0x176035820d03ea 0x28544e283af1165)) (q (w 0x58447b813101ea 0x1741a988ed02b2 0x8340fa80150086 0x2332021c1e900d6) (w 0x7fc00a804302be 0x78c00ac06b03ea 0x7fc0f788aa8087 0x17427a88a880bb)))))) (q (q (q (q (q (w 0x22cc356871a80bb 0x1abc0ee40638cf2 0x36c031c063076e 0x232443083cd110a) (w 0x10040fa81f91c92 0x179400a8cff03d2 0x54c02e816102b2 0x2854031406b8086)) (q (w 0x23dc1a9813101ea 0x17403588ab11da 0x54c2f2815902c2 0x10e00a81e90086) (w 0x205c47e81f5117d 0x1ae0a9815f00c7 0x7f446640438086 0x7bc47040cd840e))) (q (q (w 0x22fa067c0cd0966 0x1740f18dcb1b5a 0xe2c5aa4105802a 0x7546628333190e) (w 0x23b467f85e50d16 0xd4c3948abd0d46 0x10c0f18a8103ea 0x18020acc1e9002a)) (q (w 0x23241e680db0bca 0x41400a8cff02b2 0xff46aa8062820b 0x41600a810500c6) (w 0x1f5c44e81f90965 0x2dc42e684d5169a 0xb6c4fd863f0b1a 0x49c3728b090cfa)))) (q (q (q (w 0x2a040f480cf0dbe 0x132c5788ac502c6 0xd941ac86830802 0x10c08284bd0582) (w 0x3582067c0150c6a 0x16cc30881a1141a 0x2c2433e818113f6 0xd945628a81024e)) (q (w 0x12f416084cb15e2 0x15ac0c041598c6a 0x10c08280cf06ca 0x7bc47b419d83d2) (w 0x674095811d003e 0xd9427d80cf02b2 0x540218105158a 0x23da021c1e90802))) (q (q (w 0x162a067c86303fa 0x7d446441058fae 0x7fc4644159920e 0x1924482419d91d2) (w 0x6c60e389888343 0x43a0dec6810f71 0x1ad44e8410f8e62 0x1c740a986e71566)) (q (w 0x359c25784bb096a 0x10c408a8ce70c5a 0x12d42b788370cc6 0x94432d84af0976) (w 0x76e49c803d1062 0x76c41c85651271 0x109c49a870683b7 0x24ec39a8a4083bb))))) (q (q (q (q (w 0x109c22b84d903ba 0x7be297856705d6 0x7bc0fcc6d51cc1 0x7be213893510be) (w 0x91c4b686d51799 0x361c2554209884e 0x8d629e8c010a2e 0x16ec141c7291481)) (q (w 0x37ec22a855f08a6 0x18ea0f7c1ef0412 0x218c369885715f2 0x53c48a8e5d03de) (w 0x115441c842708e2 0x269c0ee84548413 0x24fc36e81dd8412 0x31ac6ec4209884e))) (q (q (w 0x11fa152c64b1c5e 0x130c401803d19f2 0x129c22c887110ea 0x180c21586450dd6) (w 0x7bc4318427048e 0x268c16b8c8885b7 0x35fc31887a505e2 0x1ecc3ad8847112e)) (q (w 0x129c439886904a2 0x19a401e81bf000a 0x20a449a883705b6 0x218c10488310856) (w 0x7be21382a503de 0x1c1a104c5851539 0x1b5c49d41ef83de 0x7be0ee842703de)))) (q (q (q (w 0x392416bc5650c29 0x77421381ef115e 0x2e420f7c6d503bb 0xbee4d382db8dce) (w 0x109c0ee862103de 0x24d43698bcc83bb 0xf847248857121e 0x378c19041ef90ae)) (q (w 0xfac280870686a7 0x7be42b81ef07c2 0x1c1a1b3c6dd10ad 0x215c36989a703aa) (w 0xe2e33b803c86eb 0x12bc25a83751b49 0x32da1bac1ef0976 0x4dc47b81ef0bee))) (q (q (w 0x21cc438878b1082 0x20e421088290dd6 0x11c41b381630b02 0xe4637485fb06ea) (w 0xf1e32c86db1061 0xe4642b83750722 0x215a1e6c6db10ad 0x12ec1c888f503b6)) (q (w 0xf340f784b5095e 0x7bc390885683b7 0x109e0a68e7087c3 0x144c43a82230719) (w 0x150407d81070046 0x33c0768aa90956 0x309400f842711ee 0x28b46c588031082)))))))) (q (q (q (q (q (q (q (w 0x210c375886910e2 0x20c421881db07c2 0x10a42108829079a 0xdd41e383671072) (w 0xe4447a85fb10ae 0x7bc25a84af0976 0x17945e787068047 0x215c01188630e62)) (q (w 0x8c36988b88047 0x12d425788570976 0x6c0f7402383de 0x76e2b78946819f) (w 0x68a0f7c2231921 0x1ca427f41a38426 0xdd6099844e86cf 0x1bba1c6ce4512c1))) (q (q (w 0xfbc19343918a5a 0xf1e1f78522864f 0xc92178c65d05e1 0xd9457443258452) (w 0x86e10d8772879b 0x2b2a1f0c7290d15 0x15bc2da43ef8cfe 0x114e1d08752889f)) (q (w 0x2ee222ac59f0a2d 0x19641ff44578e3a 0xc6123803087ff 0x2c52123c31d1009) (w 0xdfc01e445f9512 0xf225ec6f906ff 0xcb401e432b8656 0x97e12f803c865b)))) (q (q (q (w 0xf212ec25d0079 0x19a401e44cb8ce2 0xdc61b8803c89b3 0xf21bdc37b0079) (w 0xcdc01e436986d2 0xc8e191803c866f 0xf204fc09f0079 0x29401e40a38146)) (q (w 0x26604c803c814b 0xf204ac0950079 0x24401e40898112 0x98e131803c8123) (w 0xf21b7c36f0079 0x9f401e436386c6 0xa06140803c84fb 0xf2130c2610079))) (q (q (w 0xa8c01e409d813a 0x9fe13f803c8547 0xf2153c2a70079 0xaa401e42ad855a) (w 0xa261458288807b 0xe02054c28b0151 0x8c36f428b8516 0x165c603402390ae)) (q (w 0xb8617087068553 0xe0617086d5134d 0x191227ac3350559 0x308c62c44fb8502) (w 0x13ec42f44fd8b3e 0x10a441b838b0dce 0x5d40bb82ae89f7 0x5de0b18e5c82eb))))) (q (q (q (q (w 0x217a27fc3eb0845 0x136421486e7077e 0x20c21dfc1770e0e 0x147e32d85178dc2) (w 0x159416b8e491271 0x1dc57a42d782c6 0x10c432c8d568a47 0x924132883109f6)) (q (w 0xe4c5508127069a 0x12ec2578a5f096a 0x1bec0b1848d1c92 0x99616b88390046) (w 0x58c724847109f5 0x12bc56a8836895f 0x123416b883904ca 0x99637188310046))) (q (q (w 0x167c431856b1271 0x8c16b883904ca 0x9960b1848d1c92 0x12340b1856b16e9) (w 0x20dc2b78b74895f 0x218c37588690736 0xb5c41c865b095e 0x123413281630046)) (q (w 0x994170883084cb 0x9960b1848d1c92 0x20c40b18e5d0701 0x58c30a8e4885c3) (w 0x179465b44af8ad6 0x1852257c56b095e 0x32cc42188370ade 0x167c37588691506)))) (q (q (q (w 0xb8432d84af10c6 0x99416b88390046 0x15c44d34265877e 0x58c72e893904ca) (w 0x2be446a886284cb 0x53c339856d1086 0x20dc13288610046 0x4443cc88771cc2)) (q (w 0x20c216bc26510c2 0xe020fcc2d703f2 0x1baa16bc6211722 0x269c128865b0d76) (w 0x21840fc885f19fe 0xb5c41842e184ca 0xbea0fcc1f905c2 0xb5e31083810daa))) (q (q (w 0x20c432c82a509f5 0xa0426c87ec854b 0xbee373885f05c3 0x10a432043bf83f2) (w 0xcea257c6a31bbe 0x44421881c1030e 0x120a0c3c847145a 0x2ef403781c1112a)) (q (w 0x1ff41248823055e 0x10c40c38203195a 0x53c1bd87370c9e 0x2be42cf8843066a) (w 0x99443081110046 0xcee67f885f0bb6 0x15a4241c3710df1 0x20c419d88630e6a)))))) (q (q (q (q (q (w 0x269c0fc85db05ae 0x1b5c41c41f9877e 0x14442642d783f2 0x2d4417880f70f4a) (w 0x145c19dc08504a2 0x10846f68b3f01fe 0x28043ad87b31052 0x21cc3c58e2510d2)) (q (w 0x7e441c851f0dd6 0x218416b89a70046 0x160c38343bf84ca 0x216c37e86090baa) (w 0x20dc3708831112e 0x21a44388841077e 0x7e441c851f0dd6 0xefe16b89a70046))) (q (q (w 0x13ec1c58c6b0e0d 0xefc16b89a7106e 0xa041b4835c896b 0x1b9c47b885f07d2) (w 0x20a4210880b086a 0x12ee09c826510c2 0x12ec2848bdd0901 0x5bc3c7833f0412)) (q (w 0x21cc3c583bf0bfe 0x210440188691402 0x12d432c86eb10e2 0x218416b89a70046) (w 0x1e8a27dc25504ca 0x3b430688f70baa 0x140c104880b0a12 0x20a421080ff067e)))) (q (q (q (w 0x12d4011826510c2 0x21c442088691402 0x1c041c981a68a57 0x3b45f688f70c4e) (w 0xefc19a8a91003e 0x210440188691402 0x12d432c86eb10e2 0x218416b89a70046)) (q (w 0x69c47b458b84ca 0xcd425d81a78bae 0x18242cb84ba8b1b 0x21c442083930b1a) (w 0x218401183870dd6 0xd0c2c6c65904ca 0x2a4400f852b0b16 0x1bac439875b077e))) (q (q (w 0x269c01184b50cb2 0x954132886105ae 0x1e8c47b425589f6 0x6bc281880b01da) (w 0x165c2ea834501fe 0x20a4210860f0c1a 0x39ec12a88730eb6 0x196437588711082)) (q (w 0x269c25a826510c2 0x5ba0d7c02305ae 0x43407f85030976 0x165c1a2880b0977) (w 0x1e2c1df88290842 0x39ec12a88730eb6 0x196437588711082 0xb5c4d3826510c2))))) (q (q (q (q (w 0x12d40d785090046 0xb5c25d89a684ab 0x1084405826510c2 0x28842c643459052) (w 0x21e41c981a7068a 0x6bc28482550c12 0x1e2c3ad88411cf6 0x1bac439886910e2)) (q (w 0x8c548801f0cb2 0x99443082d7134e 0x145c25a83bf066a 0xe020d3c1f91072) (w 0xb5c4d3883105b6 0xa5c1688e14835f 0x59c43b42558536 0x1d6c50087a504aa))) (q (q (w 0x1bac43988690f66 0x20e4414851f04a2 0xb5c4d3802303f2 0x99443081a70416) (w 0x27aa0b3c843035e 0x2a241ae841504fa 0xce41b4815f07d2 0x7dc47b820b10ea)) (q (w 0x69c548801f03d2 0x2184011884302ce 0x1364257416784ca 0x8341df82fa834f) (w 0x218416b89a702ce 0xb5c5e6416784ca 0x21a444b81a6835f 0x1b8441886590dd6)))) (q (q (q (w 0x269c01183a1035e 0x218c175883705ae 0x8e0fc883902ce 0x218c01187671085) (w 0xb5c4d3870702ce 0x59e1b4841c8047 0x6be4d380230c75 0x7740fcc4ed0e0d)) (q (w 0x1b8c1524255835e 0x6bc01186eb037e 0x172c4c78830854b 0x2f1422c84291072) (w 0x5bc09c85e5190e 0x21c43c5880302e2 0x95441b82a510e6 0x9560d7826510c2))) (q (q (w 0x95404282fb035d 0x20da12ac26510c2 0x6bc0ee825503f2 0x21d41de8a3a83bb) (w 0x21840f581f3003e 0x88200fc02304ca 0x77400f88f71622 0x19aa00fc0230e76)) (q (w 0x210a00fc01f0046 0x774011801f0086 0x28042c282c2803f 0x210430784e710d2) (w 0x1e840d341dd90e2 0x8c0d786e710be 0x7c431826510c2 0x7ce0188bc2834f))))))) (q (q (q (q (q (q (w 0x194a0fcc20d0ed1 0x69a110c99b12da 0xe601c82a31726 0x317212ac36909e9) (w 0x1932132c22105fa 0x88611082650fe2 0x1572132c36f1abd 0x9fc0d342a3994e)) (q (w 0xa4c1408220854b 0x21a40b884110dd6 0x1f4453187890fc6 0x7fc3738d0313ce) (w 0x3f20ffc109073e 0x351c5d7422187fa 0xcb4157429391d2 0xcb419182ca8587))) (q (q (w 0x2e940768ccc85a3 0x7f441d865d0862 0x27a449d81bb120e 0x2d1c2918ace8377) (w 0x16540dd42d78cba 0x45447480fb0b26 0x19741288e01114a 0x9dc4f283a113e2)) (q (w 0xe541ce87ab05ae 0x291408b89e9020e 0x2ef4347887a8377 0x10c40dd853d1046) (w 0x21641ce83a10cba 0x11820ddca4500da 0x1fec0dd84a10a1e 0x1ff432e8431047e)))) (q (q (q (w 0xe743d582d704ee 0x45c4f48107072a 0xe5416b8425148a 0x41c32e843113d2) (w 0x1ff43d58a45022e 0x1f3c5de8d6a8377 0x1c0dd82510682 0x29320ddcd7102c6)) (q (w 0x29bc136423f8e5e 0x12dc256893b1372 0xb6e2cf8b3a84db 0x60c693846718fd) (w 0xdbc052856f02a6 0x2941c5849c85f7 0x16ac218870485fb 0xd0638e8e088647))) (q (q (w 0xd1614083691785 0x39a1c0c5691735 0x2a21dec0eb00b2 0x46c0d34037806e) (w 0x313c5df83cf077f 0xf3e0a9836b044a 0x105613f816106b9 0x6140c08ce9077d)) (q (w 0x59a1dfcbbf02a6 0x3a0c661416787d6 0x307c2db822c8843 0x2b62116cb670842) (w 0xfec144436b86d6 0x69c3178b9306b2 0x60c04d80a5011e 0x66407c408f82a6))))) (q (q (q (q (w 0x3e66768bca8137 0x3e469b81530925 0x344c4bd40f9917e 0x273442782330eb6) (w 0x26bc12886e715ae 0x272c37286dd13aa 0x17242a5842b0dc2 0xa0413241998252)) (q (w 0x66437389cd084b 0x3e64de88bf01f2 0xdcc2ac8b9708dd 0x6666718cff02a6) (w 0x10a60c18a590249 0x152a230c6d51395 0x1c2a226c5c9089a 0x17dc63844a189aa))) (q (q (w 0x12d639184bc895f 0x60c0c0809f0475 0x2e429680e48303 0x2c7c25dc23b0656) (w 0x23420a8065030a 0x156469b8181025a 0x370c0a985ed0be6 0x392096c40106de)) (q (w 0xab424f8b7109ba 0x149c256838b066e 0xcdc15741818476 0x12b61198bca830b) (w 0x110e221866f1555 0x249425ec4f91b11 0x137667f8c6d04ca 0x13b61288ce11ad5)))) (q (q (q (w 0x13d609582630699 0x30a27cc05b0aed 0xb0a0f0c3f303c2 0x34c0d744fb8bb6) (w 0x7940f38193032a 0x5f604f817c81a7 0x65614084d90559 0xd0a156c65b159d)) (q (w 0x1fcc21f45178732 0x147e0a28684887f 0x2d2a291c96d1395 0x2540c2452b8112) (w 0x25ec11989cc830b 0x15de370876a8a7b 0x1a5c36384570941 0x2f3c35185ed1a6e))) (q (q (w 0x1afa250c9671252 0x2c640f944f189e2 0xa220f9c3eb0cd6 0xcc46f083e700ce) (w 0xfac20b8327066a 0x156c13e8a7a8663 0x1b7c4ea43bb8776 0x17b45e78bca87cf)) (q (w 0x272c52289ae8ab7 0x273425086610cce 0x1b744de81150dce 0x16141a088e08b0b) (w 0x24a41f3855b1a6e 0x12822adc9d50d8a 0x27542ad8bcb09b2 0x17b45e78e0e8943)))))) (q (q (q (q (q (w 0x4400b80ce8b0b 0x1e3434b8b20819f 0x25fc35184d90e26 0x1c2a2c5c6c50dce) (w 0x1c4c3c6869708ae 0x383c36286a309b2 0x29b222bc0cf0b16 0x235a2c5c1150b42)) (q (w 0x1b7c4bc858b0682 0x115c2c2878d0dba 0x33c36d86c512fa 0x16161b4833088af) (w 0x1c240a9846f1b81 0x1b9c4eb446f8bda 0x16561f586b88b1b 0x10561f583690829))) (q (q (w 0x9522dac0050a29 0x246048838b04fe 0x1a8c28287130d4d 0x8cc62e4255819e) (w 0x16ee13e83568b6f 0xc9a2e6c6e10c99 0x12f46a242c5858a 0x7400f43279706)) (q (w 0x17042d880130032 0x16c663a8b04897b 0x2ccc14188ad1765 0xcb436845c18ad6) (w 0x24da265c4cb0d2a 0x15ac5998283115a 0xd561aa88ea8bbf 0x15ee2bd891f034d)))) (q (q (q (w 0x2e64222846f0ba1 0xbf4052846714a6 0x2f0429785670716 0xbdc6c94227844e) (w 0x179466085c30b66 0x12c44654445819e 0x178c4ce446f9392 0x12c628e86a90d9e)) (q (w 0x7400c8013034d 0x14a434d86cc8027 0x4400b80228033 0x264011401d8036) (w 0xb94157408d811a 0x97c152409985be 0x11f44eb42a586b6 0x1b9c4d989c11186))) (q (q (w 0x230c09b890085bf 0x11f64cc89b31382 0xd6a262c4590989 0xd8c0b0c27f02c2) (w 0x18246c48c048ba3 0xe4c385859304ca 0x1a641ac83d312be 0x5dc1b78153162a)) (q (w 0x1c7437588711082 0x77450145e38d8a 0x317437583a10b3e 0x58c00385e30bd3) (w 0x97458488e28bc7 0x5dc33685430dc6 0xe9c3b0839b14be 0xd3c2cf860903ba))))) (q (q (q (q (w 0x21c442085e30dbe 0x58c00386eb10d2 0x335c2dc8b54869f 0x1de458a80cd0682) (w 0x5dc362836f02a6 0xa8a2f1c71d03fa 0x229c3e3805f03de 0x54c58a832d11d6)) (q (w 0x2162151c17706de 0x21e212cc2590f3e 0x2a0c15146018b3e 0x178c35e86eb10d2) (w 0x7a4107820703fa 0x376a151c163069e 0x11d43aa434f8db6 0x1c0c56089b310fa))) (q (q (w 0x194c2cf83a10dce 0x11d66ed86e3069e 0x3ec450815302f9 0x194c2cf87450dce) (w 0x11d40f4820f0bc6 0xa8c6ed836f0dc6 0xa8e16489ec82fb 0x1bec067834111b9)) (q (w 0x28b436d82de8593 0x1b7c0be86eb10d2 0x28b412185e885bf 0x286a23ac6eb10d2) (w 0x160423a806300d6 0xb7e16f817d0dd2 0x11f223ac3631065 0x1e2c1b188330dce)))) (q (q (q (w 0x21c4420855110e6 0x10ac46c447d8dd6 0x5f416f847c8bc7 0x11f62ea871685bf) (w 0x194a2f4caf90d3d 0x180e2f4834f869e 0xb7c30186e31bb5 0x774304417d82fa)) (q (w 0x21044c687b70952 0x1b9c4e042df90e2 0x398a0bec17d0c07 0x5f470746118a12) (w 0x275438e84a082fb 0x5f60be8bca8c2b 0x23aa30cc36f1ae9 0xf620ffc8cb03fe))) (q (q (w 0x15cc00942bb8576 0x137c15588a887b3 0x1f434c83d31156 0x741f088cb014e) (w 0xf4c155890089bf 0x2e3c053807d11ca 0x21cc3f586e713ce 0x56c25e407d8dd6)) (q (w 0xd3c03e817c8c5b 0x1a6425e870a80fb 0x24621a7c7290d8a 0x1aac00982cb071e) (w 0x2a14362810f069e 0x170c009410f814e 0x96612c8bac869f 0x396434f83890dd5))))))))) (q (q (q (q (q (q (q (q (w 0x1f60be85e500fa 0x5f403e803b07c1 0x1b7c62e407d803a 0xebc2d68012897b) (w 0x1f425e43af8e52 0x18be0688012897b 0x18c64af83d3036d 0xd344fb8121003d)) (q (w 0x1b9c318839317e6 0x10c0d083e104ba 0x1f40be85d106c6 0xf8203ec4bd0df6) (w 0x5f403e803b039a 0x1aa41ef83668077 0x16bc0cb80130a3a 0x1f62f28729042e))) (q (q (w 0x6c0088017003d 0x383c01d8602803f 0x275461a88fc8077 0x279c00584fe82fb) (w 0x5dc01d872b0dce 0x2c5415282ae832f 0x7c423e8c788343 0x123448088e507d6)) (q (w 0x5dc0d58b6514ae 0xec373872b066a 0x5de01d84ad032e 0x232c0cbc00b0b09) (w 0x279a0d5c0cf0e56 0x33c39586e7032e 0x16142dd89ea819f 0x28c4454819787d6)))) (q (q (q (w 0xba20e6c72b0802 0x1b9c46185850726 0x7ca10bc72b003a 0x85c37389310776) (w 0xec0bb80cf0e56 0x2d840e640cf9796 0x2e2406741778356 0x60201dc6030076)) (q (w 0x10408d82f71066 0xcb40ba8261054a 0x23c58a84930716 0x741b781530c32) (w 0x33e01d856f014a 0x76c0a684930025 0x84c450411b8ade 0x17b434c8b0482eb))) (q (q (w 0x1b1469e80130e16 0x232c1a083cb0e3a 0x261c15a84568303 0x17b42dc85b08357) (w 0x1b141a083cb0026 0x279c47281db8e3a 0x1b9c10bcccf03e7 0x2b440f942a5803a)) (q (w 0x743e888250dce 0xd9e37389008683 0x1a7c57c83410549 0x33e0678bcb1c1e) (w 0xbf423184bf044d 0x14bc3948cc10c3a 0x33c2b385e5003a 0x22cc45442a58076))))) (q (q (q (q (w 0x35143598b6116ea 0xbf62b388cb164a 0xe241a0c44503fd 0x330431686eb05fa) (w 0xd0217ec5e50e52 0x17943948cc10c5a 0x375426583e08683 0x14bc00e834115e6)) (q (w 0x17943948cc10b26 0xec06782a505fa 0x26ac11340cf9c1e 0x18b42b3852f0c3a) (w 0x89e2f287291982 0x2052067c0cf0c05 0x17e400942a585e6 0xb7a10cc2191762))) (q (q (w 0xb7e4bc88df040e 0x102085c3a70215 0x15bc371808f079a 0xb0a020c363014a) (w 0x139c15c42c384ba 0x21042fe886d07ba 0x21a443887eb1886 0x167c3758c3f10e6)) (q (w 0x10c4f388c31202 0xe2c36f804108ea 0x1b9c4e689991262 0x1544067803b08e2) (w 0x33c36f42fd9c1e 0xe340c282368713 0xe2c22381d91aee 0x351412e84cb0a5e)))) (q (q (q (w 0x174423a83e106c6 0x14bc3948cc1196a 0x159c00f85e5044e 0x76601d80cf0712) (w 0x170c2d984690025 0x1ca46608567003e 0x304c475401f8bca 0xbf60ec82fc844f)) (q (w 0xbf432580410d3d 0x106067803b1cba 0x1f8c2fe84370571 0xf746a884e70a22) (w 0x26644eb8c2309fa 0x1dac326859f0dce 0x10c371855114d2 0xbf423886df08ea))) (q (q (w 0x106020803b019e 0x6c0088017034d 0x1043718e1a8023 0x5e0ec82fd019e) (w 0x180a00dc2df1391 0xcfc29f4017802e 0xabc24386328083 0x17b41a582610d2a)) (q (w 0xcd44998a190026 0x4a067c72b0716 0xfc453b85ad18de 0x6820ecc72b1266) (w 0xda4052851f02a6 0x7419a838b02ee 0x1b420bbc0170076 0x14cc05180e5050a)))))) (q (q (q (q (q (w 0x76406780d50472 0x1cac1c583351266 0x2c4f5817702c6 0x2442c285bb083a) (w 0xcd401d83eb06d2 0x2e2400e80170e56 0x5c1b08603002e 0x25f41cd8986802f)) (q (w 0xa04321401d92ee 0xb8400b403b8d46 0x2341688194802f 0xd6c1ab814507ea) (w 0x4a048c28106de 0x38d400940a38a52 0x33e351872b0e26 0x5164bd810b11c1))) (q (q (w 0x84c05a832b01d5 0x15346f7895e82ef 0x76613c81008343 0x9860e180630709) (w 0x9e61af83050511 0x2ca2142c3030511 0x1b41a142b98446 0xbf668f897685bf)) (q (w 0x1d2c16788a30341 0x1e43f5875b0e86 0x17fc439813b027a 0x1e60fb86eb070e) (w 0x10c0a98a5d06b1 0x7dc45a430586ca 0x1e8445a432b8012 0xd5e05482fe8687)))) (q (q (q (w 0x8d21c2c46b190d 0x5bc2e583ff00a6 0x14e0428431124e 0x1d0a11ac7e1133d) (w 0x228c07f8d8d00e6 0x38943f58d6d00f2 0x1bac439878b041a 0xc2a039c1f9073a)) (q (w 0xfac11743899cf6 0x2aa407687ba845f 0x76c4dd438d87ba 0x21dc21e43cb91ba) (w 0x4fc03680030a82 0x1c0e5805119fa 0x21cc3ad87f30ef6 0x21c44208869145a))) (q (q (w 0x21dc2ce843c80a3 0xc0838e4b0a82 0x21a451688730eb6 0x4fe0ea89e68007) (w 0x73c2ea83cd9942 0x1443a58277009e 0xe3443983d107a6 0x154400388711082)) (q (w 0x13c000827a809f 0x63d385510f7a 0x13e4ea85011399 0xcfc67e843d0a81) (w 0xab414a85d5049e 0x441e58001079a 0x28b443987b307a6 0xe34001819110d2))))) (q (q (q (q (w 0xf7445187f3000e 0xe7c37588711082 0x1e4400b81fd0ed2 0x15441ea83d70f7a) (w 0x2f1c28089ba8003 0x277a028c0170cbe 0x5c32d892b0a02 0x15d40ea81f2839f)) (q (w 0x1440f9c3cd0baa 0x44373804f0002 0x1b7c28a400187a6 0x1da2000c001049f) (w 0x29e213dc61503fa 0x9ec32a804f03fa 0x93c00b839d0496 0x90a000c3d30002))) (q (q (w 0x1bac0398869145a 0x13a039c0170c2a 0x1cc32a805103e6 0x13e00b85510022) (w 0x5c371800507cd 0x4fa027c04f00e7 0x13c000413f8db6 0x76c466400187a6)) (q (w 0xb1a027c71d184e 0x8840f9c4270e12 0x232c0a9821103ce 0x13c3e3890911d6) (w 0x81c3b4427b8022 0x2402156c39f0c2a 0x1440ea89e7095e 0xd621e6c0170caa)))) (q (q (q (w 0x834315828b0272 0x21cc13d878b02c6 0xf3430a86eb055a 0x5c20083d30dd2) (w 0x1cc12740018002 0x108c45440018002 0x4c0d5800b0f02 0x1b142ea85ed0aea)) (q (w 0xad400885011942 0x232c485898680e7 0x1ce15a84a100e6 0x73a1e6c6db13cd) (w 0x5c32a8051027e 0x73e0ed88e2827f 0x5c00886db1b3e 0xfd62db898687e3))) (q (q (w 0x444434857507e2 0x1e2c0e284a10dd6 0x1bac03988730222 0xf4c000813f056a) (w 0x1436d83f480e7 0x7161f38017049e 0x30d4027858b11fd 0x16dc00b80110db6)) (q (w 0x71403987b502fa 0x61e98001056a 0x7640928a9b135d 0xb7c451404f808e) (w 0x3dc13a852280e7 0x2a6c4d780770202 0x11c0278125139a 0x23840a9869d00e6))))))) (q (q (q (q (q (q (w 0x7a40fe8063020a 0x1d6c51684110486 0x21cc43487eb0f66 0xe8400b8b610dd6) (w 0x13e2a881c30002 0xe840fe859f04e1 0x5f60ea89ae824b 0x13c32a865f139a)) (q (w 0x13e0008017024a 0x4961d0859f0635 0x2f1c0ecc5f70e11 0x93e32a88c31202) (w 0x23e2138c3a104e1 0x22ac0f481051536 0x197c127806b1aaa 0x2be402783d3024a))) (q (q (w 0x9c41d08a8d01f6 0x1ae00080170b3e 0x2f2a082c5f703e5 0x23f42fb83d301fa) (w 0x15e2027c06b009e 0x31a41268d510552 0x28b450088410f7a 0x1da44348871074a)) (q (w 0x24aa035c1fd0dd6 0x75444641258dc6 0x494127c6e303e7 0xf5c0358125802e) (w 0x107a035c55107aa 0x30946bc802508ee 0xbe450b82950532 0x934304881509ce)))) (q (q (q (w 0x32f40218c3f195e 0x28b4500884118d2 0x21a443887eb0f66 0x167c00b86eb10e6) (w 0x4027806b0aa2 0x982012c04f024a 0xc1420888bf074a 0x273c4c887eb0f16)) (q (w 0x1b8c4e5406b8086 0x9c637582618cb6 0xca410980b50779 0x289444e82890a66) (w 0x2dcc14c89af00fe 0x121416082750bee 0x20540af8e6905de 0x98403588fd0966))) (q (q (w 0xe9c1d2839711c2 0x21cc3f587b30822 0x944e7804304e2 0x400b8011009e) (w 0x2d4c583841a804b 0x1ae112836a809f 0x25fc46188e50e56 0x986300886880ff)) (q (w 0xbe414a833f0a61 0x9841d483990576 0x21a451688730f66 0x7544bb42718dd6) (w 0x30ba15dc2330533 0x7dc2cf8b350396 0x197c15d807f0222 0x445b082710caa))))) (q (q (q (q (w 0xcba138c551002e 0x2082160c5d503d2 0x1a04436824d0552 0x1bd216fcc6903ee) (w 0x2c645e180310582 0x443958ca50cd6 0xb060a98b6c8063 0x210416f8031116a)) (q (w 0x21c43c58a2d1402 0x5c375887310d2 0x25fa177c5510b3e 0x195432f83610576) (w 0xf4c00b827105de 0x8cc00480fc84e3 0xa6c17c804a8637 0x1fa025c251159e))) (q (q (w 0xea41a3429b8636 0xa6c1748b8d0222 0x1ecc51686e70096 0x44375887310d2) (w 0x1f6c404859f07a6 0x9c41ed87df0f52 0x400b8b61004a 0x240470e897e8097)) (q (w 0x12c32a865f0576 0x40128271002e 0xc43d089b68097 0xf4c138804b002e) (w 0x6000859f004a 0x4025c4ad12f5 0x2b44804001804a 0x13341f7402593ce)))) (q (q (q (w 0x28044aa88d8815b 0x17dc01a42718b3e 0x230c4d988a111ca 0xd1c43f40359202) (w 0x1a8c62e429b8b3e 0x1ca405385e50e32 0xf4c0db800085f3 0xc6e2f284ee8003)) (q (w 0x35b410381fd04f5 0x10a197c615081e 0x102419783478742 0x1bac43987eb081e) (w 0x6ac4bd432f8002 0x238c2ba88fe86d7 0x2c043e982511396 0xdac00584ff0db6))) (q (q (w 0x328461385d503b6 0x71437583f50a02 0x71600b8011056a 0xcbc37380fd12fd) (w 0x1b9c2ab807e86d7 0xe5e0088b610dd6 0x12b42cf80311852 0xdae19781c506d6)) (q (w 0x25b43a782750201 0x8d4308801d01de 0x25fc17e84710736 0x210445a8e4b0dce) (w 0x155c3d98a2d1402 0x1bac439886910e2 0x25cc004859f05de 0x1bec2a8801712f6)))))) (q (q (q (q (q (w 0x4c260832f038a 0x4061b585ed0be6 0xe5a11ac6e700fd 0x210430481e9009e) (w 0x1bac43488711402 0x167c39585d50022 0x404256859f0062 0x13e19781c506d6)) (q (w 0x2b3c01a858f04ed 0x164c7258de71ab6 0x1b6c34c8bcf0e16 0x1ecc2a880110e3a) (w 0x21a44238a2d0eb6 0x10241ca80070726 0x5c37588730fd6 0x2c7c0d286df0002))) (q (q (w 0x35b425c820703fa 0x1bac43987eb081e 0x33201ac001002e 0xd40d285f703b6) (w 0x1fac207861503fa 0x400886eb10e6 0xfac0d54035809e 0x6ae15a855b0203)) (q (w 0xd60278017006a 0x1fac20783470811 0xa5215ac6eb10e6 0x25b413082750082) (w 0x54c7078a25003a 0x167c37d855701b6 0x21a451688730f66 0xb9a00ec0170dd6)))) (q (q (q (w 0xfac00e404180ee 0x1b8c56d88d8803b 0x23cc16f80db0e12 0x1e2c2a8801707fa) (w 0x21a45008a2d10e6 0xa5637588711082 0x224a00ec01d194a 0x28540fd869b0fde)) (q (w 0x4c388870f0012 0x141c1f585ed0be6 0x175400886050c12 0x167c00e8e2905bf) (w 0x401a82b50096 0x1c744ea401d809e 0x1b7c2da40358ab6 0x10241ce8042809f))) (q (q (w 0x1bac43987eb081e 0x712173c01d0002 0x167c5a441018202 0xbf637588690202) (w 0x4433680310685 0x40417e859f002e 0x7416682e70096 0xfac16f8294865f)) (q (w 0x21c4420832f0687 0x40417e859f0dd6 0x76173801d0096 0x7d4453823109bd) (w 0xe4c08781a519e2 0xf62080c40f0812 0x1794394815b033e 0xbe43b28100833f))))) (q (q (q (q (w 0x5c00e80010022 0x404021854c8203 0x40600082b50002 0x33042ef888b0dbd) (w 0x2e243168bcf0db6 0x5c18d85e50e52 0x1c643518e0e856b 0x7408085e50e52)) (q (w 0xb9e00e85e5194a 0x383a17cc3eb1c1d 0x3c417383eb0202 0xe846da401d803a) (w 0x41e681019506 0x7432a89cd1256 0xb9e00e8125002e 0x492028c1d500a1))) (q (q (w 0xb9c028817d0202 0x5c00e865f0002 0x496080821680a3 0x1b7c13585e313cd) (w 0x103c3f18a63024a 0x24ac4e6890103fa 0x195432580010022 0x26ea092c017003a)) (q (w 0x7cc10bc1d50db6 0x93a0f9c0170cbe 0x4940be81f30202 0x4402883fd142a) (w 0x5c00e865f0002 0x1ae418088a08003 0x1fc08882e90726 0xd8409f8b6111ca)))) (q (q (q (w 0xaec4bf872b07d6 0x197c32a80110a7a 0x8cc2e94051802e 0x7400080508203) (w 0x8dc04b88da8003 0x2c946a2857b034e 0x159c65a8b8907fa 0x24ac5e385e5003e)) (q (w 0x740db8729002e 0x600080f10002 0x1ef200ecbc10af5 0x9ea092c3d5071a) (w 0x4fe2a888150fb2 0x54c2b78d7d0939 0x60433780a10a66 0x49434080470796))) (q (q (w 0x229c09f88a300e6 0x101420186db11d6 0xc4418e85510022 0x21c4420878b062e) (w 0x21a45168ccf0486 0x17fa039c8730eb6 0xe3413d8111010a 0x21c442085510342)) (q (w 0x21a45168ccf0486 0x5c37588730eb6 0x7f4106827a827f 0x54c2278a428303) (w 0x9ae36d8c5c849f 0xb6c46c8cbd0159 0x79a056ca010b3e 0x17dc0a98223020a)))))))) (q (q (q (q (q (q (w 0x18840568bca820b 0x1bac43483170622 0x7f41c681a0815b 0x28b412188711082) (w 0x6920d0c6eb10d2 0xb6e1fe88cd03b6 0x5c00080ad04d5 0x311406581a6815b)) (q (w 0x2b3410985370186 0x1d240e9426b8a66 0x210443983d10bb2 0x142407741d390e2) (w 0x101c126860f1d16 0x1efc407885504e2 0x167c65e87bd0e8e 0x3be5008a2d18d2))) (q (q (w 0x57c2fb826b0231 0x17f40de41198022 0x51408c88fd037b 0x2b43714119917e) (w 0x5c0d581c4815b 0x6ae1cc8702828b 0x1fc13b8071052d 0x44408b833f00da)) (q (w 0x322442a829b04e2 0x2d8400887b90e8e 0x392c12188730f66 0x6ac00082f5145a) (w 0x5c37588691402 0x167c381406d8b3e 0x23943a6897e80e3 0x1c41c986e71142)))) (q (q (q (w 0x4187806d0626 0x21a45008b610aa2 0x1b617c80170dd6 0x188403680311c1d) (w 0xd0c05681450b3e 0x1b437588711082 0x2b40a286210b3e 0x277a038c0ad0096)) (q (w 0x1f54307407f839e 0x6440e987bb125e 0x21c4420886907ba 0x298401240ad8f22) (w 0xc3a580ad04f6 0x333c3d98181027e 0x944516858f0486 0x1fdc5ec83950806))) (q (q (w 0x21cc3ad88830d86 0x5c18886eb10d2 0x2b2012c5510002 0xb6c001c1a10006) (w 0x2f643fb8025080e 0x220c20183950d86 0x44667824300fe 0x1d6c00083110aa2)) (q (w 0x1bac4348a2d10e6 0x5c01a804f002e 0x10c745402580e2 0x8741cd87f9101e) (w 0x167c0778cbd1506 0xc5c188831d0aa2 0x21c442088691402 0x22444e540ad8dd6))))) (q (q (q (q (w 0x1ba4160811881df 0xc5c1888401061e 0x1bac439878b0fd6 0x5c18e889d1322) (w 0xa2208cc0150002 0xd941118683010e 0x6f445f8153024e 0xfec72b88fd11c2)) (q (w 0x5408c83d307fa 0x2b44c8889d01de 0x21a43f5878b004a 0xc4418b86eb10e6) (w 0x15440008017063a 0x1aec11a402580e2 0x2d8403686eb04a2 0x26da036c0170022))) (q (q (w 0xc62cf82ef0062 0x1bac43888410686 0x5c2cf806d000a 0x1c401281450096) (w 0x12e38e8690804b 0x2d842f4824f11c9 0x32f41f786fe80db 0x2402038ca011886)) (q (w 0x230c5d381bd04d6 0x1754263870910fe 0x20ec307860909ce 0xc3c00887e30f06) (w 0xc5c188899913c2 0x400b831d1142 0x1c2043c0150b3e 0x1b404340718b3e)))) (q (q (q (w 0x14cc02589e700e2 0xc7418883171142 0x24ac5e38051139a 0x192c32a865f0cb6) (w 0xc3c00b8011004a 0xf4c03940258002 0x6940c0813e8097 0x1b8c667804b0342)) (q (w 0x9400082170db6 0x1bac439875b0aa2 0x356c44f404b802e 0x129436682c90a5a) (w 0x1b1438980130d2e 0x418780170e3a 0x7544dd406d8d46 0x220c2038403027e))) (q (q (w 0x211c667806d13be 0x1d6c0258025063a 0x5c375886910e6 0xc0d240718002) (w 0x2f6436187f500e2 0x220c2018407072a 0x333c121806d13be 0xc4418e8551004a)) (q (w 0x28b4439875b0002 0x5c3758869108e 0x12c00b804f0096 0xe00b8145006a) (w 0x181400985070911 0x210407e85d50bda 0x167c33087c510e2 0x418780250d46)))))) (q (q (q (w 0x11ec2eb8040806b 0x184428386050902 0xff434a88f30d96 0xd450a82330576) (w 0x28b440188411c96 0x44375886910e2 0x15442cf86a3061e 0x5c0008003015a)) (q (w 0x9443384590cc2 0x2b401286210202 0xd600b80010006 0x17543048adf04c1) (w 0x25f439583eb1852 0x10643888410b3e 0x237445d822503a1 0xa6439586c90cce))) (q (w 0xe4c46886bb0d0e 0x1041cd889704a2 0xc3c5b086eb10d2 0xc05680250d46) (w 0x10601a80170002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,116556353413168),(1,8265096176320723615829),(2,1026874044844417049),(3,548888),(4,122608431923230),(5,139101174472866),(8,163),(9,14631420108),(10,126448199696417),(11,14228070440),(12,9445804946159421489325),(13,113950556612560633918660692),(14,125909182521497),(15,15101141149),(17,80273342496821),(18,1035951073825595477),(19,881497936615941439803562860549),(20,176477790969924),(22,9887797135016103903245),(24,35228395855646548114079511561470640152),(25,240188780772654411993527296020),(26,69219268269112190567194709),(27,7379382258549992243241),(28,747688257047805992),(29,15571148840),(30,8560081975006121230376),(31,122058274341026),(32,67707667862899222660161589),(33,4362502177),(38,1135023664799686749),(40,8265096174670382276672),(41,17075727563933681782454784433281144314121088962908804142596121),(43,124824173590529663033212935),(46,711654513232584737),(47,569512871704852527901645709457),(48,99136381680793537099407385),(49,1008893188150665249),(52,13356220551),(53,1153027618351849625),(60,164714279970289145548658712388655036702740),(62,14020538902703112429693),(63,1026909783804641308),(68,79723788034088),(70,689131016530862120),(71,972888032779903124),(72,1040420584632524840),(74,79723788017704),(76,8744801627218558124072),(77,842259452048605331),(78,110510113595432),(79,84122371432488),(81,123709689569486),(82,110511187370024),(83,16980385982),(84,7379382251952721133609),(86,309521583664748074486364250153),(96,1589824000480419869),(97,7674624745370176069774),(100,99135754568056224505602065),(102,711654509541597217),(103,127558852640961),(105,36889930966756450204000665196936855672),(109,860271100101074968),(111,138555177050236),(112,64382900799802073301524613),(118,12986944720490987782175),(119,1032510909800429530885048934441),(120,1892577),(122,428375616455404435738861903924),(123,89464237222577361335427080),(124,554662426973514314282456219672),(130,8486358045257305890961),(133,562996687027806233),(135,139103321948322),(141,112163676217497),(142,84122639949876),(144,86321663205428),(145,4462664967283202742408972254486662),(146,3925075450783577785286405647814001984174030879),(147,86321931657268),(149,84122639835188),(150,37222765409862248263638213520819494952),(151,16980361409),(152,86321663090740),(154,5756068781163868618805),(155,7140101458947501073167453675315225),(160,1117014767875162232),(161,136904298946760),(163,136902620684435),(164,6789117975588439728263),(167,16711688264),(168,99135754568062822179741766),(170,117108659953811),(171,122060287500435),(172,9150296712871999447073),(173,16980385999),(174,127008492478599),(176,12349136936),(178,32154218092820564943392167222132992806042644660230),(179,1153027619291398184),(185,14295834783),(186,8486227440868111728656),(187,62870525909568882736169000),(190,127008626180168),(194,8560118002702353473576),(195,1032479775496354295908254785561),(199,14497136775),(202,1040432680804614184),(203,77379738826906067600121896),(204,1121515067894079638),(205,9298280511169976664088),(206,9150287705672744706081),(207,16980386008),(209,7564070381167729320071),(210,138551283908638),(211,9798992004),(213,1711436584052023349),(215,80273342496888),(216,109959283499049),(217,7637744768021773295756),(218,127007485845649),(219,1843390),(221,41209171375137889150080614565105016873),(222,29233155021104650106895137564206633928396460253209),(223,206716306792489),(224,13134568225872584286281),(227,66525352976425),(230,69520355800720334634844184),(234,1892553),(235,2150158270771006118226982751887364),(236,13490184345),(237,16979869853),(238,7646777934906457516293054781685792),(239,122607224676495),(240,552184128711285470590378680465),(241,15503990943),(246,1008893188419747873),(247,6789108968389319204997),(249,1040448070477619305),(252,36573843402994766131363865),(255,76168082704487956588535861),(257,31133566511757490439618580),(258,711654512695975969),(260,14020088499305101885472),(268,61662227279252760223203473),(269,106115489849497),(270,1878069770868924493),(271,9445746394416664535185),(272,15503966367),(275,102767992528886347229470745),(278,8080646798915774202013),(279,1153027619291340945),(280,15100747921),(281,1892545),(287,9335083946570597466176),(288,339227006414595908330892869664),(290,1265562078530674713),(291,2109610781212800345787967090106385),(297,14497161351),(298,77380550654794193905918076),(299,881501563393400291938766487556),(300,7707625164622999911978964070211588),(301,1117009819066228856),(302,95118829191208),(303,95118829854760),(305,90718635196456),(306,11141324840),(307,96718677692073663508422681),(308,257520848017045989606123896840),(309,549706132459128061678348017716),(310,74961592102804981445230664),(311,414377898989232148),(313,16711753921),(315,2150190453584585897409895756611588),(316,8818579599611132952617),(318,11745419304),(319,11208286248),(320,15503515688),(321,123709823844560),(322,1035919733113798697),(323,49183545467200383874201322732220628996),(324,1035923583015108649),(325,9150449853403419287593),(326,19647332235236435579551764),(329,386601978054487695099226113023435073650719),(330,302205970262377230605632782400083999588404),(332,127006478499904),(334,2150098845719631791801134525636612),(335,2535558721303479567159450793091080),(336,127008694198425),(337,1711506409751666741),(338,3910993502292075184158),(339,8560118009300832780328),(340,12987070831177366765599),(341,11806208975238309601309),(342,554634618764838892595866632221),(343,8560118009300698333224),(344,2398355975300804935697),(345,113954688291365544941494313),(346,1013426472713396288),(347,127007888842902),(348,66498484090637877402304657),(351,140752388038823),(352,12751937588),(353,8560118007649551155240),(354,9298028309044511604789),(355,126457260597391),(357,102266259734690),(359,96725429056282854917668884),(360,102266460979240),(361,114859759342582636816474144),(362,20106723552424035064771149813984206852),(363,3300654585889090928969156612836980741860638724),(366,105016045478050),(367,12987512235618298724416),(368,1892392),(369,2031683),(372,4612122914324513988633),(373,15101239497),(374,1878058225996537901),(376,89464237222577361268318233),(379,981896882443313314),(381,9150490370406970490920),(383,515045321926098099812703469702),(386,1441235997760585776),(388,15101239455),(389,3925101313739088668212658934113614508121653279),(390,10066845735),(394,69521204522088916745109652),(396,14610298719827592028177),(400,10330613552982870097937),(401,309517654655852341340592898077),(402,9445602261633315610769),(403,1035946674974154899),(404,102266460979345),(405,8228112631572308951073),(406,11879686184),(408,9445768899769075695778),(410,12953460776),(411,11879456808),(413,284377895766299539827196684444626906325016880376594436),(414,9297843628468399939605),(416,68009493629055843518914613),(418,15503728680),(421,122058744103074),(422,846777896022474804),(423,1013431426824650909),(424,140752388292793),(425,30528955852333008231235601),(426,126039814556467958842564661),(427,283149160955990372486338690967632228679721),(433,12415565864),(434,12416393268),(435,126454441386014),(436,12953526312),(439,12416393256),(440,16711622696),(442,8043753310768690602117),(443,93091014645392451370721300),(444,8412616101108034379800),(445,136902151184424),(446,16711688345),(447,136901614051368),(448,136904298954959),(449,106390084249001693230407705),(450,127008694198422),(451,4464580457792821968916),(452,479138343962291096286975437379767795712031),(453,15638011944),(454,8215247431306696700396243467370527),(456,923344037020311688),(465,11806208965891655467037),(470,4464580495730469937225),(471,123708749889695),(472,1878069767647240212),(474,1139516821281816738),(475,851275997957562420),(476,77380587431177754084917405),(477,869298642803392552),(478,7674638256168252833927),(479,7969822190145430036630),(481,139102986444973),(483,1581231),(484,250091696365773224897927086088),(487,118760209096857),(494,12986944727088862855199),(495,114857398668333732196647037),(496,15100903586),(497,869299742987010207),(498,106115691282594),(502,7121303503895436451997),(503,4021840609816753848364),(505,105014904504479),(506,138546787590208),(507,8191196629828961018006),(508,1153047963343978696),(521,16711950537),(522,12953116712),(524,1139516820946174112),(528,7969952819826344042629),(530,15503401000),(532,41376765163407576801134841197283573856),(534,1139534415682830537),(537,15089819494548301324294),(538,14647012049144898576388),(541,1153049061915754605),(543,14647165200672710238212),(545,1031443075682607240),(549,1139534415615606868),(550,8449581680390233628820),(552,63144820480370397701593152072028954656),(553,1878069768452743188),(554,309517049787042104611669819408),(559,12349440150),(560,136904230862944),(566,14352044306644888551455),(567,623990696393653794982947364905),(577,1153058409375531048),(581,16711950536),(583,66498890031626076663390340),(584,1134975282261426206),(585,14698610838),(588,31434469571377318393446417),(593,14295490713),(595,36573843402999164714557457),(596,7822284264151601283133),(597,15053020595190753755202),(598,123158255312992),(600,5192910946315849772176278979715113),(602,1121523865060843560),(605,37222542251367660101591111394470723624),(609,4464440867097980248089),(610,12101960385860158988361),(615,614079014797106730652987752500),(617,8117540287063730528404),(619,1153052362061488304),(620,15638257704),(622,1121515067894079528),(624,68010268680586249578455185),(625,8117504253867792375965),(629,37782510945678763281874961),(630,30528513220557678989090836),(632,1153051260872089776),(633,71334740861516989099909253),(634,6936804518167793008680),(635,7637744768020833730696),(636,14496637063),(637,9187307306157555646504),(640,16980435134),(641,14647043593583743614985),(642,1040444227354894498),(646,64382863906313925882445969),(650,138546787024920),(651,1387177408666705940),(652,9445867996554339098780),(653,65894427067769522454855813),(661,53198639737299335484858408),(667,8191129076934062088337),(669,126035128763687424691183637),(670,123152148201536),(673,11745304628),(680,107),(689,30528956027997586175893521),(697,1139534415682797773),(699,8486511197329034125408),(702,66196547783641049131622548),(703,16711753881),(705,127008492921033),(706,9445768899769075515432),(708,927837191354343567),(710,126459139006564),(712,62870636581019528467644549),(714,1153027620096680081),(722,12986944719391476154397),(727,9445746397714998091933),(731,138551418126457),(733,104465954103336),(734,1139534415682314385),(736,76170813151426420260675708),(738,116556286296088),(739,84627943648315083336130577),(742,9298194958170220077161),(743,136354408792184),(744,9060122664),(749,16712015912),(750,1153045214430716105),(752,1878069770600488980),(759,120411020058774),(760,138555176222820),(766,11806479192865621934111),(767,4464580457792821952520),(769,126458065264724),(776,12986944727638216351775),(777,127008089776263),(780,972865490711019560),(781,9445746397716004708497),(783,96723511374120341687771168),(785,27808430103909514592354336),(786,15385147554160794050585),(790,16980386013),(791,981896879624298639),(796,9297848144166682435708),(797,2039860),(798,8523368653936024666308),(803,574474001738252496559116836999),(818,37782510914157413711216669),(822,94568872878132),(829,7969952819276588228761),(838,5679649158490106868210449560838164),(839,1639378441399271468),(841,126454307168284),(847,126454038732824),(848,118760745984135),(850,240188780329932554224498057238),(857,15101190345),(858,139104127606946),(860,9445602264933595324561),(866,2072783),(879,2072628),(881,1876020),(882,1744948),(886,12130544221903226470881691335905116169),(888,959379434061930643),(889,9445795941160532385968),(891,70125667467947568943784068),(900,14899814553),(914,8560329696077853958289),(919,141304223694912),(926,1751936540138848260),(927,30527332484806378459922440),(928,15101141142),(929,1787965337157812228),(930,563000535318700052),(931,1751958533056086060),(933,1823994134176776196),(935,1842008532686258180),(936,229254349103172),(937,229252201357332),(940,3514653),(941,3547445),(942,14352044320389790793794),(944,126457259958344),(945,3318029),(948,4464580475937112850464),(950,3514641),(951,3547409),(952,693321382779867144933582512148),(954,12752044191),(955,1010191112170186327141122588703),(956,2097311),(958,2435105338364073656324),(959,16979525716),(962,3449113),(964,3514649),(965,3547417),(969,27807507699133690547486740),(970,262470492037476332793191841836),(971,3547421),(972,3726625148993387438105),(973,2150158270771006118239077379776518),(975,3252517),(976,53329803943961),(978,1387177408666705956),(982,3449129),(983,3481897),(985,3547433),(988,1783483730447679532),(989,14942340130748496445506),(990,1819512527466643500),(993,1711436585125765173),(995,138553431392286),(996,17614096554156082120596519043035627536),(997,2213847997219260760072),(998,169882935853116),(1004,11363577191111498047513),(1006,563003284097843229),(1013,3547457),(1020,14905446628855839596585),(1023,3449161),(1024,3481929),(1025,3514697),(1029,14610298737421724516418),(1030,15571148975),(1032,229253879201812),(1033,4219251282054889266484086431613062),(1034,3910993502291873857566),(1036,122609774264350),(1037,12986944727637813633041),(1039,229254349103124),(1045,122608968859678),(1046,14965825566),(1049,1507487),(1055,138555176222816),(1056,3514721),(1059,3416421),(1061,37782658488106155097006109),(1064,250085952787394322802864758806),(1070,15089999660526313381934),(1075,15504023750),(1079,12987070831177568362525),(1084,229256563753020),(1089,1387164214594281513),(1093,564564738362135384879714967593),(1094,1026930674324283433),(1096,15385147562956887072809),(1099,1878056573977665577),(1105,14610298723676822274079),(1110,123709823844559),(1113,1013431426018943109),(1116,1117012568181407864),(1127,544758907139040309621623595156),(1144,3434484919370786177160433809689903797452718084),(1157,1581209),(1160,68913383840948187807686681),(1161,1441187618040832017),(1163,20251647521559262446026768),(1168,70126220906302428157329540),(1169,8194885793540530675556662273974297),(1171,99135643833552435346219033),(1173,1035953266741813289),(1182,900803498021822473),(1199,4464580475937247166496),(1202,1121515617112555584),(1204,1135044009858662472),(1205,8052809881137044388154088483897365),(1207,66195809913877550859452556),(1210,126458535805128),(1216,983009018693486852242999001106),(1221,8412616104406569263134),(1225,1153045214430691535),(1227,1153047963545305288),(1230,9150634525732254580777),(1232,1013431976714281105),(1235,1116972980930379896),(1260,1711498158917820469),(1261,70126110122244747432312989),(1269,869298643609600157),(1271,4612100396326914007069),(1273,29319919473846178935898120),(1274,8052809879020944493906429049200644),(1280,3416445),(1281,4612122919274463854624),(1282,12752044185),(1283,626472617706819949902139039769),(1284,544759509646406076895413289100),(1287,1387141674135953433),(1288,65289853477477971783762067),(1289,8322482228),(1290,12819202210),(1294,67101729398243836627697809),(1297,17181761729),(1299,101166211129494),(1302,3416405),(1303,3800484180133484503060),(1305,2398355975300804952081),(1307,29319845655362830996938769),(1308,25692072022796618007052313),(1314,3726625148993387438100),(1315,16980361279),(1316,67101249760377172994998414),(1321,905332937381265540),(1329,3416373),(1333,2793781),(1335,119307280253000),(1337,140753327751343),(1338,7969952819276588228755),(1340,2398346974700163596320),(1342,1134991228871409788),(1343,8052809881137044388154088483864581),(1345,15385147560759206092853),(1347,1035945025706598534),(1349,1589839394448777284),(1351,563003283292266516),(1352,563003283292266521),(1354,4612100382582011887636),(1356,7969952819276588228756),(1358,4612122919274396745760),(1359,69518843001056065634082845),(1361,70125667467949770584162437),(1362,7822068051783042080809),(1363,37782068079683264107937804),(1365,8560262140434176311432),(1366,8560262144832491298952),(1367,563000535318700068),(1368,563003283292323869),(1370,8560262140434175893637),(1372,257520848090832965900962103304),(1373,1013431976714305681),(1374,15503991003),(1376,4612122918174146920480),(1377,12581147876616525348872),(1378,10671562804),(1379,139102919057565),(1383,89464348029142593159110694),(1385,10330361345906179227665),(1388,9445602261633315635357),(1389,8412616123095850721344),(1390,140753461674146),(1392,1035949973911961747),(1393,1843353),(1394,1153052362061512877),(1395,12986944728737324982289),(1397,1261090910939324424),(1398,84672664199220),(1401,4612100396326712680473),(1404,4612122914324849532953),(1405,8264825944947502260245),(1406,9150490368207477612664),(1408,702645110458195989),(1410,140752387932322),(1413,16711925919),(1414,30527775292244086824968224),(1415,7969930299079227113607),(1417,5111711971772292256281481385705525),(1421,120410818732189),(1422,1261083214357930004),(1425,1000352269719158943043914375200),(1426,122060287844487),(1429,116556286443604),(1430,29319845686869884097691656),(1432,7674633752569565028492),(1435,154487558414356),(1436,176480005619772),(1438,1261089811427696662),(1439,10330505466592283009046),(1440,136903425556564),(1441,15973728415),(1442,1697903792789823493),(1448,89464237222577360865640473),(1449,127006546469026),(1451,235299515310100),(1453,1153058409375269017),(1454,88556251396616849887117316),(1455,5030582340612753309935096401281144),(1456,68725181423645),(1457,123709756252305),(1459,14295883977),(1461,11806353092076122742801),(1464,113260906135695),(1467,102762421323924269040902169),(1468,2150128559605231334346751075393563),(1469,227806659411078104409348145160),(1470,66497856833787026402869393),(1475,136349576364152),(1476,1843393),(1477,1391669466240679972),(1482,8227810860160369786912),(1483,13356171399),(1487,8523355134334606057536),(1488,71946574895017068197679018639521529860),(1489,11363757328497979400217),(1492,12752044167),(1493,67103463518287554891948182),(1494,114861382656080365515874348),(1501,1121524414547656776),(1502,3481957),(1509,126458870571104),(1511,17181761758),(1528,1878069769794920477),(1531,9298185943824139460677),(1533,1265562078530797588),(1534,27808430103891370167140360),(1537,13134644787616005333065),(1540,1932159145617375264),(1541,87421711712403),(1546,11806353092076257116189),(1547,12953518239),(1557,10330559504839942021139),(1558,544759509646406076895413239941),(1564,1711436585125814325),(1565,14497210569),(1566,1117015316825890936),(1567,4464580493531446640672),(1573,12986944728737324933137),(1579,896302094599389212),(1580,12987070831176964505632),(1581,17614096554156082120668585983056642079),(1582,138553901154425),(1583,1044961021390258340),(1587,1116980128896811128),(1593,4612122919271846379549),(1595,14899789983),(1596,37782510954692559136620573),(1597,37480722203628425615786028),(1600,99135754595081671299113028),(1601,1035946674974015622),(1603,15101116566),(1604,32038895664264827462058000),(1606,4462669903023358581927225664348293),(1607,262470492148165809933201719312),(1611,122060086517910),(1613,140752052535480),(1614,140752052560056),(1617,17181688001),(1618,1818817),(1621,9445795942809799827632),(1622,12544240884268099248148),(1623,114859759342597481028755488),(1626,140752589496480),(1628,27808430103891370167156756),(1631,140752388079791),(1632,1153045214564942025),(1634,9445746397714998100125),(1644,8560329705424709820549),(1645,15436030019),(1648,1607818055877165076),(1649,14497210518),(1653,237502900961340),(1656,11806208975237504294929),(1657,13134545706772720951337),(1658,14899937415),(1659,11363757346092111798297),(1663,2040039),(1666,14314894102872073764880),(1675,7563957791726800871560),(1677,16979976351),(1679,15503794329),(1680,119311306784792),(1682,136903760969752),(1683,9150292209824074612856),(1685,15503991006),(1686,16711123028),(1689,136353737015396),(1690,9298059812248247607377),(1696,10330469431197724491796),(1698,14899937427),(1699,9150287705672744869909),(1700,954848886466486293),(1704,106390084249006641368277023),(1705,9150598491985956544632),(1714,1153060607929049304),(1716,1117016417612955768),(1717,13134536690777708732457),(1729,3568263527607189246879915393821370851401130001),(1730,1535774206540029981),(1732,1035941177416278183),(1734,8782540869556344792471200375939080),(1735,37782658519637950900740149),(1738,9335169517714511872120),(1739,139104864895076),(1740,77378373745326615896096930),(1743,1878056573507805204),(1748,999920078253678749),(1749,13134568225872583925796),(1751,89466672481051857104838697),(1752,67101729398244386517729422),(1756,10330361346455935041543),(1757,77380439947315850935247001),(1758,1004404982089474194),(1760,14698463382),(1761,14899912857),(1762,10330505479785952739345),(1767,56825417196149820615712908),(1770,8486529178192438960152),(1771,8412417925680926089244),(1773,1035953272043544681),(1778,30528070408617470642561044),(1779,1153046863831400478),(1782,4464440851152645595156),(1784,1000352269719158944143426002976),(1785,66498779238544706290983045),(1787,15975119076206586167301),(1793,36573843402994766265679897),(1795,10330505479785952755729),(1799,126456723087424),(1801,9150485859658302169097),(1806,1581215),(1807,2150158270771006118245676664365097),(1808,1002763471934451529142858489922),(1810,10330415394599735599109),(1811,1153051262549884977),(1813,8486403099393105141824),(1816,123709958037702),(1833,36573843402994766265679903),(1837,1035942826683719814),(1842,15101239446),(1844,1360031),(1845,12953370783),(1852,11806208974137992667153),(1853,12987070831176427577376),(1855,10330505465492771381255),(1856,933473888841448434629838372889),(1858,123709756735638),(1862,16979525732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755665 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa542188a8b05bd 0xc41f5897d0532 0x2b401a8041000a 0x167c0128001002e) (w 0x1dc47840318006 0x41c29d847f051e 0x11641d08b4508a6 0x264443386e302fa)) (q (w 0x21a431a853d139e 0x21c440188730eb6 0x88c1db8b7c806b 0x1062a1866d024e) (w 0x26bc47e85f704d5 0x10445f8053037a 0x442c985ab11c2 0xc444e78991061e))) (q (q (w 0x1fac18e889d062e 0x21c44018a2d0f16 0x272c4488043043a 0x21a44398001006a) (w 0x14f400b80030dd6 0x12e01880250c6a 0x272c02583ad02f9 0x1bac0018001006a)) (q (w 0xe00b8031004a 0xc600181f30049 0x227c46085330e49 0x2abc37187a1111a) (w 0x192c0128051063a 0x400182910cb6 0x5f4018859f002e 0x5c01280030cbe)))) (q (q (q (w 0x17044d081fe8007 0x962f286db114e 0x18b41aa85b3069d 0x1ba425880250b26) (w 0x5c18e8729061e 0x4400183e10002 0x9400e8340804b 0xf4c155401d8006)) (q (w 0x277c03f80a71bce 0x17943948011003a 0x1b8c4ef401d8006 0x1fac00e40258dbe) (w 0x94375887310d2 0x26ea00ec00301e2 0x43c475801f1ad6 0x1d6c4418393073e))) (q (q (w 0x96434884710e6 0x11c40e0899d0875 0x164c11340318c42 0xc44dd801f1982) (w 0x279c45385150a6a 0x28b442380250dbe 0xc3c00886e910d2 0x400b831d0e52)) (q (w 0x1bac00185e5003a 0xc39485e5179e 0x9615a8002803b 0x7cc4f386db13ad) (w 0x9400e86550cb6 0x22cc1ab401d802e 0x186c03e80b5077a 0x9611885350456))))) (q (q (q (q (w 0x1ba444c84b111ba 0x1ca4000830f002e 0xc600185e5003a 0x1b9c450802511c9) (w 0x1ca418786e90962 0x28042f28001063a 0x5c00186eb10d2 0x1bca012c01d16c2)) (q (w 0x7c47180358d2a 0x445b083e1004a 0x743948001061e 0x42c44240258006) (w 0x42c45d404b910e 0x5c18e801d0062 0x9437140318002 0x238c03e88fe809f))) (q (q (w 0x2654460810b037a 0x945718015009e 0x21a43f5878b1402 0x7418786eb10e6) (w 0x5c00083170622 0x22a2012c0030aa2 0x164c2d588851342 0x17ec0e383ad00a6)) (q (w 0x21cc3c58001063a 0x74434821d145a 0xc37588711006 0x25c409404f802e) (w 0x35140d3821f0162 0x159c59285190096 0x13c018801f0a5e 0xf845718015057a)))) (q (q (q (w 0x1bac4348a011122 0x1bec394830f0022 0x400b831d003a 0x9400185510bca) (w 0x760788002802b 0xd41f04015802a 0x196c07889b313ae 0x4400a86550cbe)) (q (w 0x1ca4000830f002e 0x329470740018006 0x7400180010bca 0xe2fe83888003) (w 0x8a00ac0010c05 0x32c0c980eb0126 0x79405f852d0652 0x8641fb81e7143a))) (q (q (w 0x237a00ec2130296 0xff447d82ab03b6 0x4436f850107a6 0xc61ea830a804b) (w 0x23ec419801d0515 0x1c0c4d685a30062 0x1da41e9831103aa 0x4437482d312be)) (q (w 0x21a4500898d1386 0x2dac44d84010036 0x210401289c90742 0x1fac4de801510e2) (w 0x400b86eb10e6 0x22f41fe801c806b 0xd40fe820d11f6 0x441d08b6b1136)))))) (q (q (q (q (q (w 0x1fac012801b1392 0x26f4375801510e6 0xd62008001002e 0x23ec18880031359) (w 0x2b141828709059a 0x1e8402188bd0cda 0x26344e18011006a 0x21c442080251392)) (q (w 0x5437588730fd6 0xe0008017137a 0x26b433389d90d95 0x14b41eb830f0712) (w 0x4c169895f0ed2 0x17cc2f681fd0bfa 0x1a8c4c689c31032 0x21044348a01002a))) (q (q (w 0xe845b5889b10e2 0x1bac43987eb137a 0x944e48001002e 0x1bac00a88730fd6) (w 0x2a9201ac0010006 0x1e8445e83050082 0x164c00b80010022 0x175401a80430c12)) (q (w 0x2104012801b0006 0x1bac43988710fd6 0x400a89bd0802 0x331425880128007) (w 0x1ca400f822b16c6 0xb74385401b8666 0x2b7422580130032 0x1ca40ad85010d6a)))) (q (q (q (w 0x1b3200ccabd0d46 0x1a8c582833313b2 0x39e444d85350bca 0x21cc3f587290742) (w 0x5c37588691402 0x644e481e311f6 0x40088003002a 0x14d41ef89a0804b)) (q (w 0x103c44d84a9061e 0x1c641e98cf112be 0x21cc3f587290802 0x5c37588691402) (w 0x27240f188fb0d46 0x4400180150032 0x179400080250086 0x7544d640038006))) (q (q (w 0xc32a89c10cbe 0x75a001c001002e 0x1e2c59f80ed1cf6 0x21040fb82a910e6) (w 0x2146fb801790e2 0x25e200cc1f710e6 0x5400080030466 0x1574262880a8003)) (q (w 0x1572001c139086a 0x5622c847315d6 0x8a012c0810dd9 0x22404a81b90326) (w 0xcdc68b85c9016e 0x21bc2d381dc806b 0x1064388841074e 0x12e6c480670ab9))))) (q (q (q (q (w 0xbda020c2070081 0x10841168a5314ea 0x13e0088b670ac2 0x2392028c6e11bb5) (w 0x14e0278a911bae 0x158437085551baa 0x19e00086dd0b9a 0x1b600086dd18b9)) (q (w 0x257c179803106cd 0x21cc3f582d30ed2 0x39ec1d088691402 0x154437588711082) (w 0x370c0318cdb0ec2 0x105a038c06d0002 0xd2c1f583690782 0x25fc47283350e56))) (q (q (w 0x1a7c54886e70022 0x370c036807100e7 0x5d2038cbcb0002 0x26cc46188e5094e) (w 0xbc12c86270dce 0x20543d285170f86 0x1fac3ad8a0105a6 0x257c439886905e6)) (q (w 0xe8437580410ed2 0x370c03981e90386 0x79c37482e30aa2 0xff40008c77058e) (w 0x1c45e5806d02be 0x152c59e88a8805f 0x21cc2c985a70f16 0x46e186eb187e)))) (q (q (q (w 0x1cac0b340418a0e 0x31740208bca80db 0x27424f853303da 0x4e4011804f0892) (w 0x5cc67a85551a8a 0xbc1c58561192e 0xbe17080010dba 0x142020c6a91b11)) (q (w 0x46e1857700ce 0xbc325803b005e 0xfe2017c0010dca 0x157c17580f10e52) (w 0xbe000802f00a3 0x19e0428d8d1bd9 0x130c405833b087d 0x39ec10480ff0a12))) (q (q (w 0x37b47128e81002a 0x14e41d0820d167e 0x1ecc3c5865f0002 0x21a450088730eb6) (w 0xbc0df88711082 0x10d41ca87b8802b 0x11c142407185aa 0x289c10981e70442)) (q (w 0x1c448481a50efa 0x3fc69a8311062e 0x389474080670272 0x7fc1068b3f1bda) (w 0x154437489870516 0x1e2c32f88cb0362 0xbc4dd81bf10e6 0x1b742db80011b86))))))) (q (q (q (q (q (q (w 0x20cc47940678002 0x1da200ac0150032 0xaa42fe8e7b1c3e 0xe84455806301da) (w 0x6c42a888b51066 0x197c374828b00ce 0x21c442088730fd6 0x46e1802f037e)) (q (w 0x6c42a881bf002a 0x46e1828b00ce 0x1d0a00ac6e9005e 0x3fc3c584351b72) (w 0x21cc18b88a3021a 0x1bac0fc8e0300f2 0x1b844464071841a 0x1e6017800100e7))) (q (q (w 0x1e4038883311f1 0x5445d89770742 0x6c42a886e90516 0x19c01780011b86) (w 0x1b9c62b4015994a 0x317403cca9f00cf 0x15842c18555009e 0x1b746e1801508e2)) (q (w 0x389416a40158002 0x26444e788fd00c6 0x22fc0df88730f16 0xe846e1828b1066) (w 0xbc37484ad12f6 0x436e801513aa 0x26bc2c18bca80fb 0x56000801500fa)))) (q (q (q (w 0x217203ec6e50001 0x1fe43b4840f07ae 0x17f407684ab0f76 0x21cc3f5865f0552) (w 0x6fc43888411cf6 0x5600a807c80ff 0x7ac28384e111d5 0x2b4c0b78061114e)) (q (w 0x21cc438878b1006 0x232c2488085037e 0x5203ec5fb0a72 0x46e180db036e) (w 0x17408488d68103 0x185c39685bf0dca 0x1840f485070c3a 0x1e2c401816f02da))) (q (q (w 0x2140df887310e2 0x157c017807d0102 0x38c422c8e650272 0x41848dc30dba) (w 0x34ac3b0402f802a 0x400a82eb005e 0xbe36e8000802b 0x317202ec1290571)) (q (w 0x345a017c02f05c2 0x179425640618446 0xb4c185407d802a 0xf543f58a011082) (w 0x21cc434887107ae 0x2061d086eb1ca6 0x36c5d4408780c6 0xbc13f816106de))))) (q (q (q (q (w 0x440488a868127 0x21c3708378815b 0x404980ad116a 0x4c26085f70bca) (w 0x11c400a85f30bda 0x21e0038551005e 0x24e0408c7311ad 0x22ac1b781610159)) (q (w 0x542fb8001010e 0xf5c48b408788e2 0x394c3b485fd05a6 0x21cc3f583a10102) (w 0x20637588691402 0x2a7417985090f91 0x380c3b482d30c1a 0x20b400483a100c6))) (q (q (w 0x4c26085f70bca 0x154401785f30bda 0x280443987eb02c6 0x21c44208c4b10d2) (w 0x21c00a85d50dd6 0x3fc09e8164817f 0x32e0fb817102de 0x32c03d89f50a05)) (q (w 0xaa404089731016 0x1e2c4208c4b01da 0x7dc375887310e2 0x1fa41698bac8103) (w 0x21543c187891402 0x3b423c875d0196 0xe8454e86590c1a 0xf5c1f740cb83ee)))) (q (q (q (w 0x99c2fe82d31872 0x211441d87eb1402 0x1b844ca40db83ee 0x196406d80ca81d7) (w 0x32c5cf8e2a8197 0x1304040865901d6 0x262a040c4710026 0x21c04080bf0dc2)) (q (w 0x17b42fb85d50002 0xbc23880150be6 0x3e409640818aa2 0x429c88bf0aca) (w 0x21e00a85f70bca 0x3714703810d0869 0x228c23687c1063e 0x1e2c500841105a6))) (q (q (w 0x21cc43483d70fd6 0x7d41d086eb12be 0x32e37089ca817f 0x25ec04380bf0cb2) (w 0x4040899111fa 0x11c400a85f70bca 0x732040c551005e 0x1a4a043c01118e6)) (q (w 0x7a44f580871522 0x1b420b807d0b76 0xcd41a2872b015a 0x2041b4841507d6) (w 0x11c400a85d50002 0x43728011005e 0x1f6106832a805f 0x1b841c9889713bd)))))) (q (q (q (q (q (w 0x316a040c01300ba 0xab415583a30622 0x21e37588730fd6 0x2b600086dd07e9) (w 0x2044758599010d 0x7f430480ed0b26 0x27b457388a7015a 0x17942ea88cb0f8e)) (q (w 0x17b400986dd0982 0x1c00080150be6 0x1bac438884110d2 0x25f2040c02f0cbe) (w 0x1743708393112e 0x130403f80931126 0x18242c9860d0a26 0xa8c2ea88711082))) (q (q (w 0x197c37588691402 0x17b400986dd005e 0x17600080150be6 0x1fe1d087f90ed1) (w 0x1fc479805d1169 0x1d743dd88550566 0x1b7426085f70546 0x42f985ed0026)) (q (w 0x14244348a01000e 0x210430485970c1a 0xbc32f86eb10e2 0x1e04080150baa) (w 0x233c26d8a7313d5 0x1cac09482250a96 0xce4117405d8022 0x159402e888700ff)))) (q (q (q (w 0x17cc2f680130002 0x144c2838c7308e2 0x210430485930c1a 0xbc32f86eb10e2) (w 0x21e39580150baa 0x39c1de83c701a9 0xce41148093816e 0x1c04388a9110a)) (q (w 0x183463985070a26 0x17b400985f70baa 0x21c442080150be6 0x204017865f0dd6) (w 0xaf42c480c2800f 0x17240948b131412 0x224c46b852d016e 0x4c57381f103fa))) (q (q (w 0x1b8447f408783d2 0x21c00483a1112e 0x18c45a40098baa 0x172004c009010f) (w 0x1762e4812909a6 0x159402e807f0409 0x17b400985f70002 0x1cac23880150be6)) (q (w 0x14b419c809280ff 0x2b9c0f888851152 0x7a4004807f1156 0x21c44208081000e) (w 0x17942ea86eb10d2 0x1b74017865f0bee 0x542f985ed0026 0x1e00086e50002))))) (q (q (q (q (w 0x4f41288635050d 0x2143e389df18ba 0x2cfc3d984710362 0x3fc439878b1c4a) (w 0x1c3758ded0dc2 0x5436e802f0cbe 0xcec47f40098002 0xa8c004801700ff)) (q (w 0x11c40d886dd0bee 0x21a4500875b0f66 0x21cc3c58e25167e 0x1bac6f686e101fe) (w 0x54017865f000e 0x154400c40098002 0x5c481807e802f 0x1b840048401015a))) (q (q (w 0x37b459f8e2501fe 0x6c400a85f70002 0x1d6c3d9878b08e2 0x1bac4348a0110e6) (w 0x26017865f000e 0xef41ab80371859 0xce41c880b70b92 0x1f444488cd0a5a)) (q (w 0x4c0f4820103ee 0x1b84002401782c6 0x210462580170012 0x400386eb10e2) (w 0x17dc2f685f30baa 0xbc32f8471002a 0xe8436e89d4800f 0x2444b80ca8013)))) (q (q (q (w 0x1b94375886912f6 0x1c017865f0002 0x12b2004c0150bca 0x2400a85e5000e) (w 0xf5c2368d04800f 0xb4c6c1876912be 0x21cc3f583a10bfa 0x210415488691402)) (q (w 0x2ab2004c6eb10e2 0x1d8200bc38b014a 0x4c2b280170122 0x400a85f30bda) (w 0x1a7a00bc011000e 0x1104292849508ca 0x5c45d838b0ac2 0x17cc2f680130002))) (q (q (w 0x26ea00bc007002a 0x347c62e40198dba 0x400380190dba 0x9445c58882805f) (w 0x11342a589b10856 0xde1d085c90252 0x237203ec2511561 0x4c2ea803718e6)) (q (w 0x1c00a85f30bda 0x25dc03980010aca 0xde01780070002 0x1564033807d0b19) (w 0x19ec370800702a6 0x17b40098565006e 0xbc00080150be6 0x1f6232863c805f)))))))) (q (q (q (q (q (q (q (w 0xdc2208525005e 0x17cc2f680130aca 0x1a7a017c001002a 0x11042b0852500fa) (w 0x17b400980071176 0xbc00080150be6 0xbe4858017802e 0x44dd82550b99)) (q (w 0x1cac00380150be6 0x5c282869e806f 0x4c003802f1176 0x4400a85f30bda) (w 0x235c0f888f2802f 0x7f44bb402f819a 0x19ec043407f9056 0xbe017807f0ac2))) (q (q (w 0x20ac0f8805d11b9 0x17b40098565000e 0x17600080150be6 0x5fc059811f0045) (w 0x125c233855305fe 0x19ec10280a10a4e 0x42b2805d0882 0x17cc2f680130bee)) (q (w 0x8a02ec1e9002a 0xdd42ac849700b6 0x22a4293804f0de2 0x7c42b08441110a) (w 0x17445588bb03f6 0x17940008017005e 0x17cc2f680130bee 0x43728007002a)))) (q (q (q (w 0x18340048018802f 0x175437588711082 0x17cc2f680130982 0x262400a882b0002) (w 0x1d82004c007136a 0x25dc004864b0076 0xe2c24f4009800e 0x152c07d85ff00de)) (q (w 0x182430685930a0e 0x175437588711082 0x8e2208561002e 0x542f985ed0026) (w 0x48c09a402f8002 0x191c04e84d5091e 0x119415b849b092a 0xee00884410ac2))) (q (q (w 0x1b842e680530929 0xbc325803b0a4a 0x242b086dd0882 0x17cc2f680130002) (w 0x2600b8163002a 0x403883a10031 0x25dc03989b51312 0x5400b80071056)) (q (w 0x7fc4c340198002 0xadc2ac804f00f2 0x152c07d83870272 0x21c442086090b26) (w 0x58c00385d50dd6 0x110436e8561002e 0x17b400980090032 0xbe00080150be6))))) (q (q (q (q (w 0x1494370807d1255 0x642b08441005e 0x17b400980010012 0x1d82004c0150be6) (w 0x660038009068a 0x17cc2f680130046 0x315a011c001002a 0x2a4424a804f1bae)) (q (w 0x192c01b85250dc2 0x158436e84410046 0x17b400980010032 0x5c00380150be6) (w 0x288c4d940198012 0x24003872b0dce 0x2b454880668047 0xe1c09c8559009e))) (q (q (w 0x18242c9854b01f6 0x175437588711082 0x242008017000e 0x4c01184410ac2) (w 0x400a85f30bda 0x1414370892a805f 0x2400c8023005e 0x17cc2f680130002)) (q (w 0x2c3a004c011002a 0x13c54c81230a4e 0x22242b084410b92 0x82c0fb882b119a) (w 0x17b400985f70402 0x1b9200cc0110be6 0x400b80190012 0x2f2a004c007002a)))) (q (q (q (w 0x11042b0852500fa 0x17940038009135e 0x542f985ed0026 0x18bc07440078002) (w 0x1ae2004c2131a2e 0x4a00ac733078a 0xcdc68b80090a42 0x6613e83b4802f)) (q (w 0x8e4428799113d 0x34406185f51b61 0x44109815f0a42 0xdc41b788c8805f) (w 0x1e144208136806f 0x49201dc7e50fd2 0x834088803b059e 0x21143c18a6307ae))) (q (q (w 0xfcc069403b8f16 0x13e00880af016a 0x14e3f5875b059d 0x8f202dc01103b5) (w 0x3600680d50b22 0x16c47485a10efd 0x2e5c0c7405d8da6 0x34844648037150e)) (q (w 0x2444644067938e 0xbec03340718022 0x19e47488c900e2 0x34181830706bd) (w 0xcdc296809501ca 0x3c05e8a09047a 0x138c60487e8801b 0x8341e98a1504ce)))))) (q (q (q (q (q (w 0x244c3ca40718022 0x2ae43f5845b0bfa 0x18344528e13108a 0xb3427185070a5a) (w 0x9fc0d3809b0596 0x34038835f04fa 0x15242a389dd0c9e 0x27a42fd84010dc2)) (q (w 0x26e41068163134a 0x17b42e785d5120e 0x27c4008854f0be6 0x25ac146400d93ca) (w 0x3b4405800300e3 0x1ffc3c28841004e 0x1f8c3f287e9108e 0x165c2d183a104ce))) (q (q (w 0x17641204003841a 0x1e54022850908b6 0xfc16680bb04be 0x27a427988b91b52) (w 0xd7a013c011134a 0x9c5c381af0096 0x1aa435886b715c2 0xf5c1ea87170e36)) (q (w 0x2774327800307a6 0x27a437085490a8e 0x26e44f2820d134a 0x23a4033800d120e) (w 0x165c2cf89c70b4e 0x164c02e89f10b46 0x4ec53f84348007 0x2104076880b00e2)))) (q (q (q (w 0x99c3f287e90f0a 0x39a2006c20d0742 0x31dc2fb8b430082 0x1a464140278bee) (w 0x17cc1ba8b870ab2 0x1aa438d403f92ea 0xf4c01f814106ea 0x241c001800d12ea)) (q (w 0x26944f489b9004e 0x271c47485970b46 0x27c42cf85a700ce 0x2a6445c400380ba) (w 0x96c61d822d16be 0xa013c0110ac2 0x271c2c9802705c2 0x27c42d388e90b3e))) (q (q (w 0x84418a400380ba 0x23246908129029a 0xdd460581a6807f 0x5343098ce30bde) (w 0x1064648d210252 0x23ec00683d31935 0x176c1b886f91066 0x116391898d1386)) (q (w 0x1b5c4d685970b46 0x349425a404b8b3e 0x176c36b804b117a 0x120a025c59f0006) (w 0x19e2b685db0e46 0x4da025c0030096 0x44440887831076 0x140c22d880a80e3))))) (q (q (q (q (w 0x1ff4615817108f6 0x1c448440738f06 0xdc436a8bf71066 0x27244dd89ed1352) (w 0x2d6c46540718dae 0x176c39180710336 0x174001804b00ce 0x1a94712829c8007)) (q (w 0x211428485d90f16 0xf5c10680310f2a 0x29e2018c00d07aa 0xe8401883170496) (w 0x12e10689a513d2 0x241a02ec24b053d 0x58c145804b1066 0x2d44699404b8802))) (q (q (w 0x5c407f877d1cfe 0x1eb43c28e25167e 0x26e2033c085134a 0x36bc0bf404b8096) (w 0x102c1e98153140a 0xfa038c3a103fa 0x88c03889070082 0x1f8c3d58b6b114a)) (q (w 0x4a437089dd112e 0x26e402588c91a42 0x271c47480270742 0x9446708cf2807f) (w 0x21402e80308083 0x26344d688fb0cae 0xc636b8b2b1386 0x167c0e188191615)))) (q (q (q (w 0x165c01f80310dae 0xc2cf85a70b46 0x389c58640318b26 0xd4437c404b89b6) (w 0x2b742a9827880bb 0x12c2718495142a 0x1742f680130a4a 0x2eec3918c3b04a6)) (q (w 0x15b42388cff0742 0x1bec0268b410022 0x167c2c9820d0dae 0x19cc391805c80f3) (w 0xc203ec56d0bee 0x168c2cb803f00f2 0x164c001859f0b4e 0xc436b85c48063))) (q (q (w 0x169c2d18597007e 0xc600185930b3e 0xc401fc6dd13e1 0x168402d88e880f3) (w 0xc44f88079138e 0x1fe02d89f080f3 0x2062b88373077d 0x33fc01886d313cd)) (q (w 0x323453e408780f2 0x88c31c817f029a 0x51c4ba8247114e 0x15c407d8cff1376) (w 0x2060a980808123 0x34b403c40938422 0x17dc585409b8062 0xe3401d8922815b))))))) (q (q (q (q (q (q (w 0x21143c487e9041a 0x1e0c53187d90f16 0x1b4c2f8403b9212 0x127c037873e8177) (w 0x14cc05eca2f0856 0x26ec4b488a70ce6 0x232c237820d0932 0x94432886d3067a)) (q (w 0x2ee29c80bb0c42 0x164c5fb8091145d 0x1b542bf89df0ca2 0x132048c0bb0da6) (w 0x26c29c80910da6 0xc0188079010e 0x1cd42ee81428007 0x4c29482828063))) (q (q (w 0x15a403cc3810062 0x24636b89bd010f 0x1cd46dd80310145 0x164c04840318702) (w 0x7843ba409b8006 0x2cc414481a71a8a 0x4c05b8ab50346 0x44299802f0426)) (q (w 0x19cc67f815f0bde 0x18c58e849e8147 0x28c33985330f12 0x10ac4d7889d0fa2) (w 0x10427684990692 0xe8423082510ca2 0x2bec67f89cd107e 0x18c3e540a3917e)))) (q (q (q (w 0x15b44d78085015a 0x2bec41f83a10146 0x9d431b40a3917e 0x139409c84e906b6) (w 0x1cc0b58dc508aa 0x193c218878310a6 0x272c2b689af030e 0x18c1b886d50df2)) (q (w 0x176c39180ad11fa 0x20fc2d4859b0146 0x33fc4e68991139e 0x26c36988bf15f6) (w 0x1b5407740738006 0x22741d08e790fc6 0x24c47e80810446 0x137405284288103))) (q (q (w 0x2040a9837f0ae2 0xc369883f00e6 0x15a42c9807880e7 0x20fa039c07300f3) (w 0x1e447085ab0da6 0x1cc00185930122 0x1e62f2805080e7 0x1cc00189d3138e)) (q (w 0x345c0ac8b1c8103 0x8ac19b85e71ad2 0x4442e388a50b7a 0x18944f840919192) (w 0x22942e3878303b6 0x232400f89a11372 0x164c04080110bca 0x2b8c039800313a6))))) (q (q (q (q (w 0x206039800313a6 0x15cc6b289930025 0x1444e340938e62 0x23a404989f10b56) (w 0xc4e980810bca 0x28e2028c59300e6 0x16ac4f880a707a6 0xe7c028855f138e)) (q (w 0x20447488c9033a 0x146039800313a6 0x14a40098abd12e9 0x20614188ad0a5e) (w 0x1cc4e980510ad6 0x261a001c5930006 0x1be2028c97b0b3e 0x1ce39b85db06f6))) (q (q (w 0x1e0a028c05112f1 0x38a049c171030e 0x14204dc2c71cb6 0xf1c4f540a38dae) (w 0x13467f836d0662 0x1e6a026c0110e6e 0x132053c45b08ba 0x276c2c2404d8dae)) (q (w 0x1b4c02680a28177 0x24c4e5404d8006 0x24f436a81e9135e 0xdb41928ad904e6) (w 0x22fc0888cff139a 0xcd405d40938022 0x4436a8cff0bb6 0x26f42d588e10126)))) (q (q (q (w 0x1c9c369883f0dae 0x136001804d12f6 0xf1419a83691b31 0x2292049c0110786) (w 0x24c1f2801506a6 0x1cbc1e1823f13ba 0xf1446481110b26 0x1b744e385a111d2)) (q (w 0xc026898513a6 0x36f40dc40158022 0x8a46f980af0766 0x1612007c133001e) (w 0x23a439583c713d6 0x274c00a89f10b4e 0x1340018985068a 0x1b844e340938022))) (q (q (w 0x29c5d040a38b3e 0x1a9455c8845027a 0x4340fb80850c1a 0x277412889f301fe) (w 0x168c4d289e90146 0x9c4dc80850b2e 0x7dc2c9859f138e 0xc4c28e1d120e)) (q (w 0x2a2051c5a711d2 0xe4405b80e700b2 0x22941148339001e 0x173c05185070a26) (w 0x261470e8ca50baa 0x24c01389b90006 0x271c2d388e91192 0x274c00a89f10b3e)))))) (q (q (q (q (q (w 0x135a007c04d0b26 0x279435180cf16a6 0x26e4007864b0cae 0x23a404980270e56) (w 0x27c42cf85a7138e 0x1344e98985002a 0x3e00880030b26 0x5600189851712)) (q (w 0x1360018b891309 0x164c00780870029 0x168403588e8801f 0x3c4f8872f0efe) (w 0x444e98003130a 0x23a469083ce802b 0x542cf85a7138e 0x2614007816313a6))) (q (q (w 0x25e200ac04d0006 0x1b4c028404d8dae 0x3c00a837d0dae 0x16ac02640518006) (w 0xdf446b86d301be 0x3c00a80510062 0x105a001c5930006 0x57c1f4835d0032)) (q (w 0xcc2007c01106d2 0xda4200872f0016 0xda460b400b8022 0x14b405980e4802b) (w 0x25465185cf03be 0xb1411c8359170e 0x54395806d07d6 0x2e0058369066a)))) (q (q (q (w 0xcd4200872f001d 0x8e40448038801f 0xa040ca8419054e 0x4426c833506d2) (w 0x27c2005c00b001e 0x23a4084800b151e 0x2cb2005c9d31192 0x26e44528e130a26)) (q (w 0xe641d487b8801f 0x8b42e48012802b 0x442b0802716ce 0x1cac1a281968033) (w 0x146a013c01106d2 0x27422484b708c6 0x9c00540318842 0x1df407987928017))) (q (q (w 0x1e0c1d8803e804f 0x269400180268073 0x16943088776804f 0xa7460a404d8c12) (w 0x13442287eb00a6 0x1ec013813b0e9e 0xe46a081710092 0x8344d289e90006)) (q (w 0x9e4c28109073e 0x182451c85d5148d 0xe7c060820d0006 0x9c4e38af913e2) (w 0x2324005898511d2 0x183a013c9b913a6 0x1fa4422860908a2 0x1e0c3c4878b1402))))) (q (q (q (q (w 0x319c02781b28093 0x2401a80950026 0x2619b8b1b0426 0x141c48381770a6d) (w 0x182430781cb0baa 0x1f8c41d806f04ce 0x3c3a9816b02e2 0x269410680490742)) (q (w 0x2201ac0110006 0x206c30788a50a0e 0xa92004c5f70006 0x99c20881ab195e) (w 0x211441d87eb1402 0x27a400181c30012 0x76c4f883a1041a 0x72c4c040098022))) (q (q (w 0x1844154800d1016 0x83402486091cf6 0x9414e816e801b 0x99c2088caf07ae) (w 0x211441d87eb1402 0x3fc0048907001a 0x12401a80fb021a 0xc0ed89f10742)) (q (w 0x261410689a513d2 0x2600889b913a6 0x271c57c81db13e1 0x9c4e989850012) (w 0x2600888c90016 0x1bc64b8aad0b9d 0xe46a081710272 0x4244c2820d0ac2)))) (q (q (q (w 0x9413789c6804b 0x4244c2839f0006 0x69a013c38b004b 0xc41298b871422) (w 0x4401388e90ac2 0xd657c807e8063 0x23a44c28031138e 0x274c4648009004e)) (q (w 0x1f345d140098016 0x94436e89f10756 0xc47486e113ba 0x1652005c0091192) (w 0x17541a5872b0782 0x241c0fb800f0066 0x232400189b91c3a 0x44005800913a6))) (q (q (w 0x3e00589850032 0x2140b88049007d 0x8344d280031372 0x274c464800f0032) (w 0x20f2007c00b0012 0x26e4001860f00ce 0xe4c07040278386 0x1eac0238897034e)) (q (w 0x9d44288b510efa 0xbc3708e6b13ba 0x5540138513114a 0x26e407f810d134a) (w 0x9e4c282150386 0xe4c2be850d1171 0x9d45a887ab112e 0xbc3708e6b13ba))))))))) (q (q (q (q (q (q (q (q (w 0x854013820b114a 0x9e4dc898501f6 0x374062801510f1 0x2cfc0d584350632) (w 0x20ec3c5876f1402 0x434289860f108a 0x32fa00ac1f7010a 0x1ae41c989eb172a)) (q (w 0x1cac1f58015114a 0x241c0fb86dd13e2 0x27a400189b9004e 0x640088985134a) (w 0x17f4591401593a6 0x4f43f5874b004f 0xe840068b3f108a 0x241c36e89f10092))) (q (q (w 0x27a400189b91066 0xa2c00c820d134a 0x43407f80150802 0x274c464800b001e) (w 0x2cdc3b8400b8012 0x4ba007c2010222 0x367c41d86090baa 0xc4c286db13ba)) (q (w 0x2d844f882010222 0x271c00488c913a6 0x29ac1bb40158016 0x9433789dd0a7e) (w 0xc00780150802 0x271c08889d30012 0x2292007c8c90016 0x1cac08883210b2a)))) (q (q (q (w 0x27c41748393048a 0x24001898500b6 0x232400589c713a6 0x23a401a800f11d2) (w 0x232400589c7001e 0x154240400993a6 0x32243dc85130e86 0xbc407b8b5105da)) (q (w 0x298c3d788010f4a 0x94404287830f0e 0x724303400b8cba 0x1ec43b6884101ba) (w 0x29a007c51301ee 0x1204303842f0bae 0x200442082870192 0x1e943e787d10f5e))) (q (q (w 0x214289800f0632 0x197412880ff03ee 0x3e0868435027a 0xf8a00ac0110595) (w 0x441db40198022 0xbe00889ea804b 0xee2018c0111429 0x4419240338022)) (q (w 0xe60088b04806b 0x248201fc0110ded 0x441f040478022 0x14600883ec809b) (w 0xcc2029c0110cd9 0x4416840558022 0x19e00883ba80b3 0x2322008c0110039))))) (q (q (q (q (w 0x1c0c440875b141e 0x2200ec3ab0006 0x271a035c9851712 0x1e4004406d95e6) (w 0x1b6c4f8806d00f3 0x1ee03588c90006 0x23244dc8d8516ed 0x21c03c89c6810f)) (q (w 0xc474807b13ba 0x2fec048407980d6 0x1b744e381110862 0x1ac00488c90006) (w 0x157c2df8080810f 0x1b64f8806d0012 0x1e403d89dd010e 0x26e4464806b0006))) (q (q (w 0x1b7450389c680f7 0x1b403d89b91192 0x2324035800300f2 0x36542f2842c80d7) (w 0x1b6004806b0d66 0x1b44f8801d11d1 0x1b619980e4803b 0x24035801f0039)) (q (w 0x762f9826c8013 0x271a035ca4513b9 0x242c004407996c2 0x14e43bf407b930a) (w 0x186425d845e8103 0x2de2043c15306de 0x6a430583a30a12 0x1d6442087e307ae)))) (q (q (q (w 0xe7c5ab83b10fba 0x1c445724089840e 0x267429680310e1e 0xc54370823b00d2) (w 0x1304043808901f6 0x27c425185cf120e 0x13e403285d50102 0x34845438dc30ab2)) (q (w 0x58c4d289e90006 0x1ec20089b911d2 0xc64e9800902a6 0x134463d85091901) (w 0x6a40d68629031a 0x208c3cb8801177a 0x32b4218864f104e 0x1de448386db13ba))) (q (q (w 0x26e44d286fb0e3a 0xdbc22f82cd13a6 0x161c3ae406582a6 0x1e5c05581a90ebe) (w 0x143c28485130056 0x2a9c54a8c7919d6 0xb3403289f10cca 0x26944f4836f08be)) (q (w 0x45410389e5073e 0x274c01889b9138e 0x24474807b02a6 0x13b4746402b8006) (w 0x1ec1cf89b90056 0x23a401889c7022a 0xac5b089f08057 0xae4748031138e)))))) (q (q (q (q (q (w 0x22018c00915c6 0xae0158065884a 0x271c36d811500d5 0xac4dc88e90dba) (w 0x17f418682d680d3 0x1eac08181130816 0x130444b80890fc6 0x241c2ea85cf13ba)) (q (w 0xc2518dc30dc2 0xe7c4dc89e9134a 0x54c01588e9040e 0x1ec03489f10012) (w 0x1a44f8807913a6 0x194018402b91d2 0x54c732802a80d3 0x15ac0cf406b8012))) (q (q (w 0x317a03cc0090056 0x277421582490cc2 0x45442589ef152a 0xa8474289c71172) (w 0x26e4001815300d6 0xac2b588e9073e 0xc403d80690012 0x269a015c07913e2)) (q (w 0x46c0ab85251546 0xe2c2b785f70d42 0x21c45c4031814a 0x99400e849316e2) (w 0x11c4052803102a6 0x1004004802b0ade 0x280c4f8403180f6 0xc6e186dd0baa)))) (q (q (q (w 0x23a4103839f0012 0x1d1c1888ace80d3 0x62c0c4885504ee 0x6a40d682d90d1e) (w 0x1ebc5de87591b56 0x1043e787d10872 0x2774128865106ee 0x27a44d286fb0db6)) (q (w 0x1ae08a84c1073e 0x1ef40d687630059 0xf5c3ac8e790746 0x1f745ab87e307aa) (w 0x1ac4f889ef17e2 0x130403489c7022a 0x7424989071172 0x81c018815303b2))) (q (q (w 0xc4f2807b073e 0x15bc23888e913d2 0x347c4e980090056 0x1c22016c0090056) (w 0xac01680090bca 0x15741638a488057 0x22e2016c14d0326 0x207a018cc3d1756)) (q (w 0x206c422883b1b1a 0x195c041831d041e 0x346c01988b880d3 0xce362871d158e) (w 0x13c6e0852b0135 0x17dc1fb8059002e 0x144c1078ac0802f 0x27c41d08017114a))))) (q (q (q (q (w 0xfdc016808d0066 0xc108814d0bee 0x2403d89b90056 0xe840fe84ea802f) (w 0x370427b88b8805b 0x88c02f80b51a2e 0xcb401688a5013e 0x1fc0a9836f08be)) (q (w 0xac0018017120e 0x5e004807b1372 0xb60a481ef134d 0x1a445283fd0209) (w 0x26e44f2802b0006 0x5c0048565138e 0x1f8c013403380f6 0x9e1d081fd10f2))) (q (q (w 0x54413482091c41 0x117403b8a010ffe 0xe343a5883b107a 0x1d140838117004e) (w 0x241c0fe807f0742 0x271c00b86570066 0x27a44d280030aca 0x26e44f2802b0012)) (q (w 0xc74586403380f6 0x88c22688a513ba 0x54c6e183150b9e 0x27c448383a103fa) (w 0x271c36e81290946 0xcc03d802b0012 0x88c18a404f802e 0x1a407d88a502a6)))) (q (q (q (w 0x5c027807f0e8a 0xc4dc807b0066 0x274c4f2802b0012 0xac1e78984802f) (w 0xce00480170ade 0x13e01582fb0011 0x16600b81d90011 0x1044452830f00c1)) (q (w 0x277444b87e316d6 0x39e202fc3a10886 0x17c05088a51672 0x242b7802b0006) (w 0x22e202fc1fd0742 0x54c034c01d0926 0x27c402c890700be 0x15bc019804f00b6))) (q (q (w 0x244e9801708e2 0x5e0048ae30056 0x534018403380ca 0x2d4693896e8063) (w 0xc4028801902ba 0x373a00ccc3d1172 0x5ec598802d005e 0x18429680b702f2)) (q (w 0x8440da83390032 0x20340174019829a 0x158c4ee86610436 0x15944e38019114a) (w 0x26e400b80090006 0xf3c015803313a6 0x2200cc0090056 0x274c4dc80330376))))))) (q (q (q (q (q (q (w 0x1b744e38d97005b 0x42017c019130a 0x28dc45285f707fa 0x261401789f10742) (w 0xac00480030032 0x4601989d31372 0x1f8c3d5822300e1 0xe8451b8897114a)) (q (w 0x159437089f113ba 0x2400186dd0252 0x241c4e989b90056 0x66019807b0022) (w 0x9c541883b0719 0x27a44d286db13e2 0x27744e381fd1372 0xc00c89c7005a))) (q (q (w 0x44483803313a6 0x460048ae300f6 0x240088d1f002d 0x4656185448013) (w 0x5e4de8afb1959 0x1c8c1bd8c9d00e5 0x141c03780108033 0x1a1c19b86d1055e)) (q (w 0x2ef406481c11126 0x80c41182491002 0x25f456d864f195a 0x25e408883710daa) (w 0x644bb88b512fe 0x1c8c2ed86d719fe 0x25944cb897a8023 0xc39180110032)))) (q (q (q (w 0x22008c00919fe 0xd458040198dae 0x158c1b682030046 0x272c3cc89bc8047) (w 0x23ec0fb8de4804f 0x7dc0b8402b937e 0x1e6440f88ff0f06 0x2cfa015c0850056)) (q (w 0xd40fb889b001e 0x26344df88fb0016 0x4440868d4901fe 0x1544056836d0056) (w 0x53c39186d508de 0x944011400b8da6 0x230c45e86d51182 0x33fc00180190016))) (q (q (w 0x240a787230022 0x22fc36b80268017 0x53c00586d50916 0x222a005c0110012) (w 0x4400586d50dae 0x2be44dd400b8012 0x1d6c67b400f935a 0x2be44f34011904e)) (q (w 0x4ec00640199382 0xe843a9816b1076 0x112011c20d0092 0x211c5008c030412) (w 0x8c07f800d1076 0x272447d864f0742 0x64106898d137e 0x9e2a880ad19fe))))) (q (q (q (q (w 0x1bc09c84fb08bd 0x80c5fe8cb90492 0x44457c89df17ee 0x3c00c8371004e) (w 0x83467f86d50da6 0x17f43fc40278dae 0x21143a587eb1b1a 0x3fc59f800d027a)) (q (w 0x23ec0118049021a 0x214106898d1392 0x5c44d4803a801b 0x195c006811115f2) (w 0x1b4c0078019010a 0x83467f80ad0aa2 0x2400580270dae 0x4400b400d8006))) (q (q (w 0x122c4de89cb135e 0x1b5436b86d3107e 0x240058003001a 0x1b4c6c788ca801b) (w 0x22f445d86d51182 0xc005800d0dae 0x1a34303400b8012 0x17543c1883b0856)) (q (w 0xdc402e8d9f145e 0x25f4479811103ee 0x33fc001897f12f2 0x1b5436b8471029e) (w 0x19cc2b687230df2 0x36004800b00fa 0x272419e80bd13bd 0x154c1e98278801f)))) (q (q (q (w 0x1f8c24a82670c3e 0x24444df88970096 0x4c292800f0742 0xdc4129805d0bda) (w 0x33fc006820d0032 0x1be436a86d70da6 0x15b461d86730e46 0x2aaa006c0090016)) (q (w 0x5c4215801300de 0x1743c180410bda 0xe84088881f06e2 0x273423089bd00c6) (w 0xc006883f12f6 0x11c40a786d319fe 0x19cc39186f90dae 0x104c03e856d1876))) (q (q (w 0xd7a001c0090016 0x1aac55a8289007e 0x187c29283d3110a 0x1f8c009840b1cf2) (w 0x94c02e88970bda 0x23040fe83a1006e 0x22ac45f88b51196 0x30ec03e84130006)) (q (w 0x53c39186d50df2 0x11c436986730ada 0xe0048cff0016 0x15fc2b881530331) (w 0xeba001c0090006 0x17ac39483fd0b5e 0x26415f803c8013 0xe2c1968cab05ca)))))) (q (q (q (q (q (w 0xa005c7290072 0x363728003800e 0x1b8a007c0030c75 0x11c403440118006) (w 0x25c0d340138ade 0xc1a640178116 0x8e001811c8033 0x1b7a013c0030255)) (q (w 0xc509402b8006 0x960018024805b 0x12017c0031589 0xc57640058006) (w 0xce00182568063 0xd9201ac0030241 0xc09340378006 0xee00181308073))) (q (q (w 0x3d201ec003099d 0xc131403f8006 0x10e00180428083 0xd8a022c00300a5) (w 0xc12e40498006 0x13e00184f48097 0x1742028c0030585 0xc03340538006)) (q (w 0xe00182c080b3 0x271a01dc03b034d 0x1c4e9405b8002 0x17e00088c880bb) (w 0x60c0118027034d 0x1240a9856f014a 0x12c00a406180a6 0x8c0188019071e)))) (q (q (q (w 0xea00ac04f034e 0x33640234031806a 0xd629785670cce 0x1ffc255850b124d) (w 0xac43f2813d0866 0x186c4528cf11466 0x26942c9859b0b52 0x10c40148cf08077)) (q (w 0x351c2d583c88053 0x11e4748163138e 0x351c2d5843116f5 0x13e4748163138e) (w 0x18e02483fb0b75 0xe4c2cf84310c45 0x541e9805d1372 0x23240018ae300c2))) (q (q (w 0x3402d89dd0086 0xac4f8804900a6 0x5600886e700c6 0x12c0208b8708bd) (w 0x9400c40418092 0x36464740198062 0xf741c185d90992 0x1f8c41d840d1aa2)) (q (w 0x961d385e1154e 0x11c4012874100b9 0xcb42788ae08063 0x1a1c2f28c870e52) (w 0xc9c32783230b02 0x117c1e980311372 0x2e1c0d3835b06b2 0x27744d289e90086))))) (q (q (q (q (w 0x58c6a38833120e 0x6447483a7002a 0x27c402480530082 0x3402d80630056) (w 0xc600886350dce 0x9402e85e50015 0x27a40218471013a 0x351c4198907134a)) (q (w 0x23a400a816300b6 0x27c402980410032 0xc4031800d0056 0x1b9c024835907a6) (w 0x4f403a80568017 0x1d7439e80c708b6 0x62c3ce879f0f72 0xa4c0d480330312))) (q (q (w 0x208c3448797177a 0x2ddc1918827103a 0x2c4dc864f0862 0xd6c22f8275059a) (w 0x27744d289e90086 0x58c6a38833120e 0x23a42d583a7002a 0x12402980410032)) (q (w 0x16c031802b13e2 0xc401086e7001a 0x35c62c400b8022 0x2a9c3c1883b02d2) (w 0x2294026805d0bc2 0x2741c5818500a2 0x58c02d8d470086 0x6447483a7002a)))) (q (q (q (w 0x27c402480530082 0x1b9c031800d0056 0x9600581390062 0x2ef40d48b5d0065) (w 0x209c41180750f2e 0x193c2188b77009e 0x2c09c80251372 0xe9c2d580310042)) (q (w 0x10400c88e91a8e 0xac4f8801502c6 0x1244198053120e 0x16c03189a50086) (w 0x4437389dd001a 0x1c17089e48017 0x16a003c00f0016 0x1cac02a400b801a))) (q (q (w 0x26141b4834500b2 0x1c00585390002 0x3c02d4007801e 0x1402e400b801a) (w 0x5600380058022 0x8ec05c852700d9 0x8c5b8803d15fa 0x4c00e8039004e)) (q (w 0x54c022808f06b6 0x23245378037005e 0x3400089b9002a 0x1c2fe8df08027) (w 0x1d443f1883b071a 0x27a401589f10b3e 0x27742188043134a 0xf4c017890713a6)))))))) (q (q (w 0x400a88c90006 0x2614008800d0016 0xe00680010026 0x354058801700d9) (w 0x32d41448e69046e 0x1343948519057a 0x14bc0158035003e 0x2c946a281a715c6)) (w 0x1c00185670bca 0x4e00680011372 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1736825),(1,16644833472),(2,136354474565657),(3,40),(4,15100797085),(5,84),(6,213),(7,249),(8,229),(9,16644571208),(13,614087781022211184932378779689),(20,2048751176628414407002948767047697),(22,1015928),(29,105324746817812315116337806399236594965437280973094737044574560281),(31,52291945368091361784529041),(33,532513),(35,41210368126443441830722980003178553352),(38,1843372),(47,136353670168600),(219,1843390),(450,127008694198422),(1157,1581209),(1373,1013431976714305681),(1393,1843353),(1476,1843393),(1534,27808430103891370167140360),(1705,9150598491985956544632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755665 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (w 0x5600680010059 0x27744f4803b0051 0x5e00880070016 0x6c01f83851aa5) (w 0x229407d822b1576 0xf4c01d801717fa 0x11c0048907036e 0x2b8c02688c9010a)) (q (w 0x261439480150086 0x2774009843113d2 0x1c00185e50002 0x3c008800d0016) (w 0x17a001c90b0003 0x140068003001e 0x3c0008b89000e 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h58 h59 h64 h91 h107 h120 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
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
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R u1 Z3 1),(R u1 Z3 1)⟩,Z790,Z1606,Z2444⟩,⟨⟨Z159,Z3879,Z159,Z159⟩,(R u91 Z971 91),(R Z1843 u44 44),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z463,Z3974,Z463,Z463⟩,(R u85 Z1166 85),(R u101 Z1999 101),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z614,Z4073,Z614,Z614⟩,Z1446,Z2275,Z3432⟩⟩,⟨⟨⟨Z35,Z3710,Z35,Z35⟩,Z813,Z1659,Z2541⟩,⟨⟨Z185,Z3911,Z185,Z185⟩,Z1022,(R u37 Z1873 37),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z491,Z3994,Z491,Z491⟩,(R Z1206 u56 56),(R u120 Z2047 120),(R u127 Z3294 127)⟩,⟨⟨(R Z670 u69 69),Z4093,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1513,Z2342,Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 (R u1 Z836 1) 21),Z1749,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z296 u69 69),Z3932,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1062 85),Z1905,(R u120 Z2903 120)⟩,⟨⟨(R (R Z538 u27 27) u43 43),Z4017,(R (R Z538 u27 27) u43 43),(R (R Z538 u27 27) u43 43)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3319⟩,⟨⟨Z723,Z4117,Z723,Z723⟩,Z1540,Z2369,Z3545⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,Z922,(R Z1791 u43 43),(R u120 Z2674 120)⟩,⟨⟨Z400,Z3952,Z400,Z400⟩,(R u85 Z1107 85),(R u101 Z1941 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4038,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,(R u91 Z1421 91),(R u107 Z2251 107),Z3373⟩,⟨⟨Z770,Z4148,Z770,Z770⟩,(R u91 Z1580 91),Z2412,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3663,(R u1 Z10 1),(R u1 Z10 1)⟩,Z794,(R (R Z1628 u28 28) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z173,Z3897,Z173,Z173⟩,Z985,Z1849,Z2770⟩,⟨⟨Z471,Z3979,Z471,Z471⟩,(R u85 Z1170 85),Z2016,(R u122 Z3196 122)⟩,⟨⟨Z619,Z4079,Z619,Z619⟩,(R u21 Z1461 21),(R (R Z2299 u41 41) u61 61),Z3437⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R u1 Z40 1),(R u1 Z40 1)⟩,Z817,(R u101 (R u65 Z1698 65) 101),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z191,Z3918,Z191,Z191⟩,Z1038,(R u37 Z1880 37),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z498,Z4000,Z498,Z498⟩,(R u120 Z1218 120),(R u120 Z2051 120),(R u127 (R u120 Z3298 120) 127)⟩,⟨⟨Z694,Z4099,Z694,Z694⟩,Z1518,Z2346,Z3503⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3778,(R u1 Z90 1),(R u1 Z90 1)⟩,Z883,Z1753,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z323 u5 5),Z3937,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1073 85),(R u37 Z1909 37),(R u120 Z2907 120)⟩,⟨⟨Z543,Z4022,Z543,Z543⟩,(R (R Z1314 u28 28) u58 58),(R u122 Z2159 122),Z3324⟩,⟨⟨Z742,Z4122,Z742,Z742⟩,Z1545,Z2373,Z3551⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,(R u65 Z129 65),(R u65 Z129 65)⟩,Z926,Z1801,(R u120 Z2680 120)⟩,⟨⟨Z404,Z3958,Z404,Z404⟩,(R u85 Z1111 85),(R u37 Z1961 37),Z3052⟩,⟨⟨(R Z587 u44 44),Z4043,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u91 Z1425 91),(R u107 Z2255 107),Z3385⟩,⟨⟨Z777,Z4156,Z777,Z777⟩,(R u91 Z1585 91),(R u127 Z2416 127),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,(R u65 Z22 65),(R u65 Z22 65)⟩,Z804,(R (R Z1632 u28 28) u64 64),Z2473⟩,⟨⟨Z177,Z3901,Z177,Z177⟩,Z1002,Z1859,(R u120 Z2790 120)⟩,⟨⟨Z475,Z3984,Z475,Z475⟩,Z1187,Z2026,(R u127 Z3257 127)⟩,⟨⟨(R Z643 u5 5),Z4085,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R Z1496 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),Z3447⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3750,(R u1 Z44 1),(R u1 Z44 1)⟩,Z821,Z1726,(R Z2567 u58 58)⟩,⟨⟨Z285,Z3922,Z285,Z285⟩,(R u21 Z1044 21),(R u101 Z1891 101),(R u120 Z2887 120)⟩,⟨⟨Z502,Z4004,Z502,Z502⟩,(R u120 Z1223 120),Z2055,(R u120 Z3304 120)⟩,⟨⟨Z702,Z4106,Z702,Z702⟩,Z1527,Z2358,Z3514⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3784,(R u1 Z102 1),(R u1 Z102 1)⟩,Z898,Z1760,Z2651⟩,⟨⟨Z335,Z3942,Z335,Z335⟩,(R u21 Z1078 21),(R u37 Z1915 37),(R u120 Z2911 120)⟩,⟨⟨(R u107 Z547 107),Z4027,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u91 Z1373 91),(R u107 Z2205 107),Z3328⟩,⟨⟨Z747,Z4136,Z747,Z747⟩,Z1551,Z2380,Z3569⟩⟩,⟨⟨⟨Z147,Z3863,Z147,Z147⟩,Z932,Z1818,(R u120 Z2686 120)⟩,⟨⟨(R u1 Z411 1),Z3964,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1130 21),(R u101 Z1985 101),(R u122 Z3093 122)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4048,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u91 Z1429 91),(R u107 Z2259 107),Z3412⟩,⟨⟨Z781,Z4165,Z781,Z781⟩,(R u127 Z1589 127),(R u127 Z2424 127),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3692,(R u65 Z27 65),(R u65 Z27 65)⟩,Z808,Z1655,Z2484⟩,⟨⟨Z181,Z3906,Z181,Z181⟩,(R Z1014 u28 28),Z1867,(R u120 Z2794 120)⟩,⟨⟨Z484,Z3990,Z484,Z484⟩,Z1194,Z2042,(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨Z650,Z4089,Z650,Z650⟩,Z1507,Z2333,Z3460⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,Z825,Z1732,Z2626⟩,⟨⟨Z289,Z3927,Z289,Z289⟩,(R u21 Z1052 21),(R u101 Z1896 101),(R u120 Z2894 120)⟩,⟨⟨Z512,Z4011,Z512,Z512⟩,(R u120 Z1228 120),Z2117,Z3309⟩,⟨⟨Z719,Z4111,Z719,Z719⟩,Z1536,Z2365,Z3521⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R u65 Z115 65),(R u65 Z115 65)⟩,Z906,Z1765,Z2661⟩,⟨⟨Z369,Z3947,Z369,Z369⟩,(R u21 Z1086 21),(R u101 Z1936 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4032,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3337⟩,⟨⟨Z753,Z4142,Z753,Z753⟩,(R (R Z1575 u27 27) u63 63),Z2391,Z3602⟩⟩,⟨⟨⟨Z155,Z3874,Z155,Z155⟩,Z946,Z1837,Z2693⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3969,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u21 Z1140 21),(R u101 Z1995 101),(R Z3103 u123 123)⟩,⟨⟨Z606,Z4068,Z606,Z606⟩,Z1437,Z2266,Z3422⟩,⟨Z785,(R u91 Z1596 91),(R u127 Z2428 127),Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3658,(R u1 Z5 1),(R u1 Z5 1)⟩,Z791,Z1608,Z2450⟩,⟨⟨Z160,Z3881,Z160,Z160⟩,(R u91 Z979 91),(R Z1844 u44 44),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z465,Z3975,Z465,Z465⟩,(R u85 Z1167 85),(R u101 Z2000 101),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z615,Z4074,Z615,Z615⟩,Z1447,Z2276,Z3433⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,(R u1 Z37 1),(R u1 Z37 1)⟩,Z814,(R u37 (R u1 Z1666 1) 37),Z2553⟩,⟨⟨Z186,Z3913,Z186,Z186⟩,Z1029,(R u37 Z1874 37),(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z492,Z3995,Z492,Z492⟩,(R u120 Z1215 120),Z2048,(R u127 (R u120 Z3295 120) 127)⟩,⟨⟨Z671,Z4094,Z671,Z671⟩,Z1514,Z2343,Z3498⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R u1 Z842 1) 21),Z1750,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z305,Z3933,Z305,Z305⟩,(R u85 Z1064 85),(R u37 Z1906 37),(R u120 Z2904 120)⟩,⟨⟨Z539,Z4019,Z539,Z539⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R Z2142 u41 41) u58 58),Z3321⟩,⟨⟨Z724,Z4118,Z724,Z724⟩,Z1541,Z2370,Z3546⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,Z923,(R u107 Z1796 107),Z2676⟩,⟨⟨Z401,Z3953,Z401,Z401⟩,(R u85 Z1108 85),Z1957,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z565,Z4039,Z565,Z565⟩,(R u91 Z1422 91),(R u107 Z2252 107),Z3378⟩,⟨⟨Z772,Z4149,Z772,Z772⟩,Z1582,(R u107 Z2413 107),Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3665,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z795,(R (R Z1629 u28 28) u64 64),(R Z2459 u64 64)⟩,⟨⟨Z174,Z3898,Z174,Z174⟩,Z989,Z1850,Z2771⟩,⟨⟨Z472,Z3981,Z472,Z472⟩,(R u85 Z1171 85),Z2018,(R Z3208 u125 125)⟩,⟨⟨Z621,Z4080,Z621,Z621⟩,(R u85 Z1475 85),(R u101 Z2304 101),Z3439⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3745,(R u1 Z41 1),(R u1 Z41 1)⟩,Z818,Z1712,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R Z270 u5 5),Z3919,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1039,(R u37 (R Z1888 u5 5) 37),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z499,Z4001,Z499,Z499⟩,Z1220,Z2052,(R u127 (R u120 Z3299 120) 127)⟩,⟨⟨Z695,Z4100,Z695,Z695⟩,Z1519,Z2348,Z3509⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3780,(R u1 Z91 1),(R u1 Z91 1)⟩,Z894,Z1754,Z2647⟩,⟨⟨Z331,Z3938,Z331,Z331⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1910 37),(R u120 Z2908 120)⟩,⟨⟨(R u91 Z544 91),Z4023,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u122 Z1327 122),(R Z2165 u105 105),Z3325⟩,⟨⟨Z743,Z4133,Z743,Z743⟩,Z1546,Z2375,Z3564⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,Z927,(R u107 Z1808 107),Z2683⟩,⟨⟨Z405,Z3959,Z405,Z405⟩,(R u85 Z1112 85),(R u37 Z1962 37),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4044,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u91 Z1426 91),(R u107 Z2256 107),Z3386⟩,⟨⟨Z778,Z4157,Z778,Z778⟩,(R u127 (R u91 Z1586 91) 127),(R u127 Z2418 127),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R u65 Z23 65),(R u65 Z23 65)⟩,Z805,Z1638,Z2475⟩,⟨⟨Z178,Z3903,Z178,Z178⟩,Z1008,Z1862,(R u120 Z2791 120)⟩,⟨⟨Z476,Z3987,Z476,Z476⟩,Z1188,Z2029,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨Z645,Z4086,Z645,Z645⟩,Z1500,Z2329,Z3454⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3752,(R u1 Z45 1),(R u1 Z45 1)⟩,Z822,Z1727,(R Z2590 u113 113)⟩,⟨⟨Z286,Z3923,Z286,Z286⟩,(R u21 Z1046 21),(R u101 Z1892 101),(R u120 Z2888 120)⟩,⟨⟨Z503,Z4006,Z503,Z503⟩,(R u120 Z1224 120),(R u120 Z2056 120),(R u120 Z3305 120)⟩,⟨⟨Z704,Z4107,Z704,Z704⟩,Z1529,Z2359,Z3515⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3786,(R u1 Z103 1),(R u1 Z103 1)⟩,Z899,Z1761,Z2655⟩,⟨⟨Z343,Z3943,Z343,Z343⟩,(R u21 Z1080 21),(R u101 Z1932 101),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4028,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,(R u91 Z1375 91),(R u107 Z2214 107),Z3331⟩,⟨⟨Z748,Z4138,Z748,Z748⟩,Z1553,Z2381,Z3570⟩⟩,⟨⟨⟨Z149,Z3864,Z149,Z149⟩,Z934,Z1825,(R u120 Z2690 120)⟩,⟨⟨(R u1 Z417 1),Z3966,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1131 21),(R u101 Z1986 101),(R u122 Z3094 122)⟩,⟨⟨Z593,Z4065,Z593,Z593⟩,(R u91 Z1430 91),Z2260,Z3413⟩,⟨Z782,(R u91 Z1591 91),(R u127 (R u107 Z2425 107) 127),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3694,(R u65 Z31 65),(R u65 Z31 65)⟩,Z809,Z1656,Z2485⟩,⟨⟨Z182,Z3907,Z182,Z182⟩,(R Z1015 u28 28),Z1868,(R u120 Z2795 120)⟩,⟨⟨Z486,Z3991,Z486,Z486⟩,Z1196,(R u120 Z2043 120),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z651,Z4090,Z651,Z651⟩,Z1510,Z2335,Z3467⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,Z827,Z1734,Z2627⟩,⟨⟨Z290,Z3928,Z290,Z290⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1898 101),(R u120 Z2896 120)⟩,⟨⟨Z513,Z4012,Z513,Z513⟩,Z1229,Z2135,(R u120 Z3310 120)⟩,⟨⟨Z720,Z4112,Z720,Z720⟩,Z1537,Z2366,Z3522⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R u65 Z116 65),(R u65 Z116 65)⟩,Z908,Z1771,Z2662⟩,⟨⟨Z375,Z3948,Z375,Z375⟩,(R u85 Z1103 85),(R u101 Z1937 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u91 Z555 91),Z4035,(R u91 Z555 91),(R u91 Z555 91)⟩,(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u107 Z2221 107) u123 123),Z3339⟩,⟨⟨Z764,Z4143,Z764,Z764⟩,(R (R Z1576 u27 27) u63 63),(R (R Z2408 u43 43) u63 63),Z3608⟩⟩,⟨⟨⟨Z156,Z3875,Z156,Z156⟩,(R Z962 u27 27),(R Z1839 u44 44),Z2697⟩,⟨⟨Z459,Z3970,Z459,Z459⟩,(R u85 Z1156 85),(R u101 Z1996 101),Z3158⟩,⟨⟨Z611,Z4070,Z611,Z611⟩,Z1438,Z2267,Z3425⟩,⟨Z786,(R u127 (R u91 Z1597 91) 127),Z2435,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3660,(R u1 Z6 1),(R u1 Z6 1)⟩,Z792,Z1614,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z161,Z3895,Z161,Z161⟩,(R u91 Z980 91),Z1847,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z466,Z3976,Z466,Z466⟩,(R u85 Z1168 85),Z2009,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z616,Z4076,Z616,Z616⟩,(R u21 Z1449 21),(R u37 Z2278 37),Z3434⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,(R u1 Z38 1),(R u1 Z38 1)⟩,Z815,(R u37 (R u1 Z1672 1) 37),Z2554⟩,⟨⟨Z187,Z3915,Z187,Z187⟩,Z1036,(R u37 Z1875 37),(R u120 Z2838 120)⟩,⟨⟨Z496,Z3996,Z496,Z496⟩,Z1216,(R u120 Z2049 120),(R u127 Z3296 127)⟩,⟨⟨Z689,Z4097,Z689,Z689⟩,Z1515,Z2344,Z3500⟩⟩,⟨⟨⟨Z87,Z3764,Z87,Z87⟩,(R u85 (R u65 Z862 65) 85),Z1751,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z308,Z3934,Z308,Z308⟩,(R u85 Z1066 85),(R u37 Z1907 37),(R u120 Z2905 120)⟩,⟨⟨(R u91 Z541 91),Z4020,(R u91 Z541 91),(R u91 Z541 91)⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z2143 u44 44) u58 58),Z3322⟩,⟨⟨Z734,Z4119,Z734,Z734⟩,Z1542,Z2371,Z3547⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,Z924,(R u107 Z1799 107),(R u120 Z2678 120)⟩,⟨⟨Z402,Z3954,Z402,Z402⟩,(R u85 Z1109 85),(R u37 Z1959 37),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z566,Z4041,Z566,Z566⟩,(R u91 Z1423 91),(R u107 Z2253 107),Z3380⟩,⟨⟨Z773,Z4151,Z773,Z773⟩,(R u127 Z1583 127),(R u127 (R u107 Z2414 107) 127),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R u65 Z19 65),(R u65 Z19 65)⟩,Z796,(R Z1630 u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z175,Z3899,Z175,Z175⟩,Z995,Z1854,(R Z2776 u56 56)⟩,⟨⟨Z473,Z3982,Z473,Z473⟩,Z1180,Z2020,(R u127 Z3246 127)⟩,⟨⟨Z622,Z4081,Z622,Z622⟩,(R u85 Z1481 85),(R u101 Z2311 101),Z3445⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3746,(R u1 Z42 1),(R u1 Z42 1)⟩,Z819,Z1723,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R Z272 u5 5),Z3920,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1040,(R u101 Z1889 101),(R u127 Z2849 127)⟩,⟨⟨Z500,Z4002,Z500,Z500⟩,(R u120 Z1221 120),(R u120 Z2053 120),(R u127 Z3300 127)⟩,⟨⟨Z697,Z4103,Z697,Z697⟩,Z1521,Z2354,Z3510⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3782,(R u1 Z92 1),(R u1 Z92 1)⟩,Z896,Z1755,Z2649⟩,⟨⟨Z333,Z3940,Z333,Z333⟩,Z1076,(R u37 Z1911 37),(R u120 Z2909 120)⟩,⟨⟨(R u107 Z545 107),Z4025,(R u107 Z545 107),(R u107 Z545 107)⟩,(R Z1335 u89 89),(R u107 Z2201 107),Z3326⟩,⟨⟨Z745,Z4134,Z745,Z745⟩,Z1548,Z2376,Z3566⟩⟩,⟨⟨⟨Z139,Z3861,Z139,Z139⟩,Z928,(R u107 Z1811 107),(R u120 Z2684 120)⟩,⟨⟨Z406,Z3962,Z406,Z406⟩,Z1128,(R u37 Z1969 37),(R u122 Z3091 122)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4045,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u91 Z1427 91),(R u107 Z2257 107),Z3397⟩,⟨⟨Z779,Z4158,Z779,Z779⟩,Z1587,(R u127 (R u107 Z2420 107) 127),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,Z806,Z1653,Z2482⟩,⟨⟨Z179,Z3904,Z179,Z179⟩,(R Z1011 u28 28),Z1865,(R u120 Z2792 120)⟩,⟨⟨Z478,Z3988,Z478,Z478⟩,Z1190,(R Z2034 u56 56),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨Z647,Z4087,Z647,Z647⟩,Z1501,Z2330,Z3456⟩⟩,⟨⟨⟨Z61,Z3754,Z61,Z61⟩,Z823,Z1728,Z2594⟩,⟨⟨Z287,Z3925,Z287,Z287⟩,(R u21 Z1049 21),(R u101 Z1894 101),(R u120 Z2892 120)⟩,⟨⟨Z506,Z4007,Z506,Z506⟩,(R u120 Z1226 120),(R u120 Z2057 120),(R u120 Z3307 120)⟩,⟨⟨Z706,Z4108,Z706,Z706⟩,Z1530,Z2361,Z3517⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R u1 Z104 1),(R u1 Z104 1)⟩,Z903,Z1762,Z2656⟩,⟨⟨(R Z352 u69 69),Z3944,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1083 21),(R u101 Z1933 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u91 Z550 91),Z4029,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1384 91),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3333⟩,⟨⟨Z749,Z4139,Z749,Z749⟩,Z1556,Z2382,Z3598⟩⟩,⟨⟨⟨Z150,Z3866,Z150,Z150⟩,Z936,Z1830,(R u120 Z2691 120)⟩,⟨⟨(R u65 Z434 65),Z3967,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1132 21),(R u101 Z1987 101),Z3097⟩,⟨⟨Z602,Z4066,Z602,Z602⟩,Z1431,Z2262,Z3417⟩,⟨Z783,(R u127 (R u91 Z1592 91) 127),(R u107 Z2426 107),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,Z811,Z1657,Z2486⟩,⟨⟨Z183,Z3909,Z183,Z183⟩,Z1017,Z1869,Z2799⟩,⟨⟨Z488,Z3992,Z488,Z488⟩,Z1199,(R u120 Z2045 120),(R u127 (R u120 Z3292 120) 127)⟩,⟨⟨Z654,Z4091,Z654,Z654⟩,Z1511,Z2340,Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R u65 Z67 65),(R u65 Z67 65)⟩,Z828,Z1735,Z2630⟩,⟨⟨Z291,Z3929,Z291,Z291⟩,(R u85 Z1060 85),(R u101 Z1901 101),(R u120 Z2897 120)⟩,⟨⟨Z517,Z4013,Z517,Z517⟩,Z1288,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3317⟩,⟨⟨Z721,Z4115,Z721,Z721⟩,Z1538,Z2367,Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R u65 Z117 65),(R u65 Z117 65)⟩,Z920,Z1775,Z2663⟩,⟨⟨Z378,Z3949,Z378,Z378⟩,(R u85 Z1104 85),(R u101 Z1938 101),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u107 Z556 107),Z4036,(R u107 Z556 107),(R u107 Z556 107)⟩,(R (R u91 Z1392 91) u123 123),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3340⟩,⟨⟨Z766,Z4145,Z766,Z766⟩,(R (R Z1578 u27 27) u63 63),(R u107 Z2409 107),Z3609⟩⟩,⟨⟨⟨Z157,Z3876,Z157,Z157⟩,(R u91 Z967 91),Z1841,Z2700⟩,⟨⟨Z460,Z3972,Z460,Z460⟩,(R u85 Z1157 85),(R u101 Z1997 101),Z3178⟩,⟨⟨Z612,Z4071,Z612,Z612⟩,Z1439,Z2268,Z3427⟩,⟨Z787,(R u127 (R u91 Z1598 91) 127),Z2437,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3661,(R u1 Z7 1),(R u1 Z7 1)⟩,Z793,Z1620,(R Z2457 u44 44)⟩,⟨⟨Z172,Z3896,Z172,Z172⟩,(R u91 Z982 91),Z1848,Z2753⟩,⟨⟨Z469,Z3978,Z469,Z469⟩,(R u85 Z1169 85),Z2011,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z617,Z4077,Z617,Z617⟩,(R u21 Z1455 21),(R u37 Z2291 37),Z3436⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R u1 Z39 1),(R u1 Z39 1)⟩,Z816,(R u101 (R u65 Z1692 65) 101),Z2560⟩,⟨⟨Z190,Z3916,Z190,Z190⟩,Z1037,(R u37 Z1879 37),(R u120 Z2839 120)⟩,⟨⟨Z497,Z3999,Z497,Z497⟩,(R u120 Z1217 120),Z2050,(R u127 Z3297 127)⟩,⟨⟨Z693,Z4098,Z693,Z693⟩,Z1516,Z2345,Z3501⟩⟩,⟨⟨⟨Z88,Z3776,Z88,Z88⟩,(R u85 (R u65 Z868 65) 85),Z1752,(R Z2645 u123 123)⟩,⟨⟨Z320,Z3935,Z320,Z320⟩,(R u85 Z1068 85),(R u37 Z1908 37),(R u120 Z2906 120)⟩,⟨⟨(R u107 Z542 107),Z4021,(R u107 Z542 107),(R u107 Z542 107)⟩,(R (R Z1313 u25 25) u58 58),(R u122 Z2157 122),Z3323⟩,⟨⟨Z740,Z4121,Z740,Z740⟩,Z1543,Z2372,Z3550⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,(R u65 Z128 65),(R u65 Z128 65)⟩,Z925,(R u107 Z1800 107),(R u120 Z2679 120)⟩,⟨⟨Z403,Z3956,Z403,Z403⟩,(R u85 Z1110 85),(R u37 Z1960 37),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z576,Z4042,Z576,Z576⟩,(R u91 Z1424 91),(R u107 Z2254 107),Z3382⟩,⟨⟨Z775,Z4152,Z775,Z775⟩,(R u91 Z1584 91),(R u107 Z2415 107),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R u65 Z21 65),(R u65 Z21 65)⟩,Z797,(R (R Z1631 u28 28) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z176,Z3900,Z176,Z176⟩,Z1001,Z1857,(R Z2777 u56 56)⟩,⟨⟨Z474,Z3983,Z474,Z474⟩,Z1182,Z2022,(R u127 Z3247 127)⟩,⟨⟨(R Z639 u5 5),Z4082,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u85 Z1487 85),(R u101 Z2317 101),Z3446⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3747,(R u1 Z43 1),(R u1 Z43 1)⟩,Z820,Z1724,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z284,Z3921,Z284,Z284⟩,Z1041,(R u101 Z1890 101),(R u127 Z2850 127)⟩,⟨⟨Z501,Z4003,Z501,Z501⟩,Z1222,(R u120 Z2054 120),(R u120 Z3301 120)⟩,⟨⟨Z700,Z4105,Z700,Z700⟩,Z1525,Z2356,Z3512⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3783,(R u1 Z100 1),(R u1 Z100 1)⟩,Z897,Z1756,Z2650⟩,⟨⟨Z334,Z3941,Z334,Z334⟩,(R u21 Z1077 21),(R u37 Z1913 37),(R u120 Z2910 120)⟩,⟨⟨(R u91 Z546 91),Z4026,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1372 91),(R u107 Z2203 107),Z3327⟩,⟨⟨Z746,Z4135,Z746,Z746⟩,Z1550,Z2378,Z3568⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,Z930,Z1814,(R u120 Z2685 120)⟩,⟨⟨(R u1 Z408 1),Z3963,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1129,(R u37 Z1973 37),(R u122 Z3092 122)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4047,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u91 Z1428 91),(R u107 Z2258 107),Z3399⟩,⟨⟨Z780,Z4159,Z780,Z780⟩,(R u127 Z1588 127),(R u107 Z2421 107),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,(R u65 Z26 65),(R u65 Z26 65)⟩,Z807,Z1654,Z2483⟩,⟨⟨Z180,Z3905,Z180,Z180⟩,(R Z1013 u28 28),Z1866,(R u120 Z2793 120)⟩,⟨⟨Z479,Z3989,Z479,Z479⟩,Z1193,(R Z2035 u56 56),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨Z648,Z4088,Z648,Z648⟩,Z1504,Z2332,Z3458⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3755,(R u65 Z63 65),(R u65 Z63 65)⟩,Z824,Z1729,(R Z2617 u49 49)⟩,⟨⟨Z288,Z3926,Z288,Z288⟩,(R u21 Z1050 21),(R u101 Z1895 101),(R u120 Z2893 120)⟩,⟨⟨Z510,Z4008,Z510,Z510⟩,(R u120 Z1227 120),Z2059,(R u120 Z3308 120)⟩,⟨⟨Z718,Z4109,Z718,Z718⟩,Z1532,Z2362,Z3519⟩⟩,⟨⟨⟨Z113,Z3811,Z113,Z113⟩,Z904,Z1763,Z2657⟩,⟨⟨Z366,Z3946,Z366,Z366⟩,(R u21 Z1085 21),(R u101 Z1934 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u107 Z551 107),Z4031,(R u107 Z551 107),(R u107 Z551 107)⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3334⟩,⟨⟨Z751,Z4141,Z751,Z751⟩,Z1561,Z2386,Z3599⟩⟩,⟨⟨⟨Z151,Z3868,Z151,Z151⟩,Z943,Z1831,(R u120 Z2692 120)⟩,⟨⟨(R u65 Z443 65),Z3968,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1133 21),(R u101 Z1988 101),Z3098⟩,⟨⟨Z603,Z4067,Z603,Z603⟩,Z1434,Z2264,Z3418⟩,⟨Z784,(R u127 Z1595 127),(R u127 (R u107 Z2427 107) 127),Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3708,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z812,Z1658,Z2487⟩,⟨⟨Z184,Z3910,Z184,Z184⟩,Z1020,Z1870,Z2804⟩,⟨⟨Z489,Z3993,Z489,Z489⟩,(R Z1205 u56 56),Z2046,(R u127 Z3293 127)⟩,⟨⟨(R Z665 u69 69),Z4092,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1512,Z2341,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R u65 Z68 65),(R u65 Z68 65)⟩,Z830,Z1737,Z2639⟩,⟨⟨Z293,Z3931,Z293,Z293⟩,(R u85 Z1061 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2901 120)⟩,⟨⟨(R (R Z536 u27 27) u43 43),Z4014,(R (R Z536 u27 27) u43 43),(R (R Z536 u27 27) u43 43)⟩,Z1305,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3318⟩,⟨⟨Z722,Z4116,Z722,Z722⟩,Z1539,Z2368,Z3525⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3818,(R u65 Z118 65),(R u65 Z118 65)⟩,Z921,(R Z1787 u43 43),Z2667⟩,⟨⟨Z396,Z3950,Z396,Z396⟩,(R u85 Z1106 85),(R u101 Z1939 101),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4037,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u107 Z2250 107),Z3372⟩,⟨⟨Z768,Z4146,Z768,Z768⟩,(R (R Z1579 u27 27) u63 63),(R u127 Z2411 127),Z3610⟩⟩,⟨⟨⟨Z158,Z3878,Z158,Z158⟩,(R u91 Z970 91),(R Z1842 u44 44),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z462,Z3973,Z462,Z462⟩,(R u85 Z1158 85),(R u101 Z1998 101),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z613,Z4072,Z613,Z613⟩,Z1440,Z2269,Z3428⟩,⟨Z789,(R u127 Z1599 127),Z2439,Z3654⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
