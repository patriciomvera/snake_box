import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2720288 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15436611686) (lf 57349) (lf 57349)) (lf 106114751783081) (lf 12617969311018801217558) (lf 16443547829)) (node (lf 918828892453732493) (lf 1564735) (lf 123709890978005) (lf 3350935)) (node (lf 10134659209) (lf 127008023109831) (lf 106390194929469984315408416) (lf 3391845)) (node (lf 99517145063557) (lf 7449731143) (lf 139104127590605) (lf 10603487262))) (node (node (node (lf 78582687194285503361908741) (lf 125357748158536) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12550840499) (lf 48934106603593) (lf 16980599003)) (node (lf 936828446616682632) (lf 12953567420) (lf 9298167940976811344076) (lf 3244331)) (node (lf 102814874558611) (lf 99135754527527676485861384) (lf 107598382910851810972958756) (lf 3252619)) (node (lf 127005338427527) (lf 44535388905489) (lf 140203773452463) (lf 1474595))) (node (node (node (lf 10134560903) (lf 139652339056726) (lf 10134560903) (lf 10134560903)) (lf 4228177943) (lf 15101272277) (lf 1139548161054703836)) (node (lf 46731190509587) (lf 55530236715013) (lf 69825364451359) (lf 3162443)) (node (lf 103914386186381) (lf 1679555) (lf 13208337187768711561254) (lf 3408255)) (node (lf 1532077) (lf 6107603027) (lf 1007667) (lf 1376323))) (node (node (node (lf 9731907717) (lf 17046683755) (lf 9731907717) (lf 9731907717)) (lf 106115557187765) (lf 53332555817045) (lf 1148555360443678910)) (node (lf 117108525670533) (lf 1630279) (lf 140202699612319) (lf 3539287)) (node (lf 999903581552427150) (lf 100344827939109294114897932) (lf 1941739) (lf 139647641436176)) (node (lf 15906349229) (lf 102762974726246480931749908) (lf 2056371) (lf 14228553812)))) (node (node (node (node (lf 1106053) (lf 17047224446) (lf 1106053) (lf 1106053)) (lf 12953460911) (lf 119311441649815) (lf 16577781975)) (node (lf 113809185431687) (lf 106115691405471) (lf 121510733455517) (lf 3383707)) (node (lf 10067542152) (lf 8486430125394151096454) (lf 123709958095056) (lf 3408231)) (node (lf 125906229502117) (lf 14966989007) (lf 69826438291535) (lf 13087522846))) (node (node (node (lf 13221568645) (lf 138551887888456) (lf 13221568645) (lf 13221568645)) (lf 103915996881045) (lf 5973401673) (lf 16846119099)) (node (lf 1204243) (lf 565315) (lf 9298154428528259072156) (lf 3522871)) (node (lf 837756402579759250) (lf 119311039013063) (lf 130307497435301) (lf 3449251)) (node (lf 92919941079177) (lf 15101206735) (lf 15906513073) (lf 13422362659))) (node (node (node (lf 13355835527) (lf 138553498501216) (lf 13355835527) (lf 13355835527)) (lf 12819341499) (lf 1794139) (lf 9335178535360133824700)) (node (lf 10537312403) (lf 117111747322053) (lf 105785658228184424664121374) (lf 3342667)) (node (lf 990895282651873428) (lf 1794255) (lf 1071983720075411622) (lf 85771570872336)) (node (lf 1417261) (lf 14430150867) (lf 13651140117477859147826) (lf 14362673238))) (node (node (lf 110512261111941) (lf 139100906021045) (lf 51133398294557) (lf 9408965512754617893054)) (node (lf 1237015) (lf 47833655336967) (lf 140202699514015) (lf 3211615)) (node (lf 53328528793617) (lf 14027432077) (lf 1941613) (lf 12080873500)) (node (lf 7449600047) (lf 121510330671253) (lf 9224480056518695862450) (lf 15436513382)))) (node (node (node (node (lf 1597575) (lf 15302418532) (lf 1597575) (lf 1597575)) (lf 12953460909) (lf 9076798002144061571270) (lf 1693423836420964440)) (node (lf 113811198828687) (lf 140200686117023) (lf 123709890928797) (lf 3522845)) (node (lf 14496743560) (lf 57729259987013) (lf 6913040483) (lf 3178861)) (node (lf 1026919682631049348) (lf 16040714439) (lf 13503584176538449985582) (lf 123155906297886))) (node (node (node (lf 11074183301) (lf 125358553464916) (lf 11074183301) (lf 11074183301)) (lf 1098977826827436180) (lf 6510288969) (lf 114852675792889672658419804)) (node (lf 10403094675) (lf 1630403) (lf 69825498701915) (lf 3178821)) (node (lf 1286173) (lf 972891882211819716) (lf 1099004218327990436) (lf 3375485)) (node (lf 96768366002340) (lf 114912724066449) (lf 130857723101360) (lf 15301640227))) (node (node (node (lf 1122313) (lf 138553766936676) (lf 1122313) (lf 1122313)) (lf 12819325083) (lf 14832853203) (lf 70927023726655)) (node (lf 117110136283283) (lf 117111478853765) (lf 123710025162959) (lf 3424597)) (node (lf 86441664369572614550798358) (lf 1053962173398220994) (lf 7047274597) (lf 12886081552)) (node (lf 7315234829) (lf 14430134419) (lf 2007251) (lf 1376363))) (node (node (lf 13490266249) (lf 106115557073053) (lf 53332555767837) (lf 8658067553)) (node (lf 10671546515) (lf 98531217785703672605851654) (lf 1843297) (lf 3440993)) (node (lf 319523) (lf 15906611405) (lf 13429720636300764741676) (lf 116558702215196)) (node (lf 16040468655) (lf 9003002018649834406036) (lf 958549) (lf 17047126142)))) (node (node (node (node (lf 1409359877) (lf 17047249022) (lf 1409359877) (lf 1409359877)) (lf 11879653521) (lf 9076798002144061472918) (lf 8389615675)) (node (lf 1187857) (lf 1144019321196232862) (lf 139103053717709) (lf 3178789)) (node (lf 50029859676187) (lf 99135754527527676485877828) (lf 1876069) (lf 3342703)) (node (lf 10847144907794593103878) (lf 8781650092566125265038) (lf 17114718415) (lf 15771877406))) (node (node (node (lf 1105927) (lf 139652204838996) (lf 1105927) (lf 1105927)) (lf 516135) (lf 123709622509769) (lf 114852565098911132447113276)) (node (lf 12013723795) (lf 46734412161093) (lf 69825498701903) (lf 3408201)) (node (lf 51129237069845) (lf 972891882211819656) (lf 61029942616103) (lf 3506557)) (node (lf 96768365985928) (lf 15101206673) (lf 958563) (lf 16912449571))) (node (node (node (lf 110510650499207) (lf 138553901154406) (lf 110510650499207) (lf 110510650499207)) (lf 1548349) (lf 14967070875) (lf 14093889002893577404478)) (node (lf 12147925125) (lf 7822338331541218279556) (lf 123710025097375) (lf 3408215)) (node (lf 855771350710796430) (lf 7315529805) (lf 893035) (lf 123154966773776)) (node (lf 12684992677) (lf 102762974726248130400632900) (lf 2023635) (lf 1573044))) (node (node (lf 86321394720901) (lf 139100905971885) (lf 68725718556749) (lf 3227907)) (node (lf 14429642887) (lf 113812943986823) (lf 106389051217826615441096736) (lf 3228003)) (node (lf 1315075282931302404) (lf 5436465223) (lf 15906676909) (lf 126454307012636)) (node (lf 12819226767) (lf 1761367) (lf 16980549861) (lf 14228652116))))) (node (node (node (node (node (lf 155655) (lf 1572971) (lf 155655) (lf 155655)) (lf 97318524493969) (lf 12617996333166656798742) (lf 16443416757)) (node (lf 918828892453707908) (lf 8523341883) (lf 139103322218715) (lf 3375365)) (node (lf 14563860629) (lf 118211393151111) (lf 123709890961617) (lf 3457381)) (node (lf 125906229469349) (lf 7449862223) (lf 139104127590573) (lf 11275583518))) (node (node (node (lf 9463472261) (lf 126457259802696) (lf 9463472261) (lf 9463472261)) (lf 12148170899) (lf 5973401685) (lf 16980598971)) (node (lf 936845489248256140) (lf 106115624304816) (lf 8265136760400524181660) (lf 3309867)) (node (lf 120407060603027) (lf 114912455614661) (lf 107598678058756990325784612) (lf 3375481)) (node (lf 95668787273862) (lf 53331750363153) (lf 16040960209) (lf 1572899))) (node (node (node (lf 11208302727) (lf 125359358771296) (lf 11208302727) (lf 11208302727)) (lf 1396149972701069334) (lf 14564368585) (lf 1139548161054703804)) (node (lf 46731190509573) (lf 55531042086981) (lf 69825364418639) (lf 3195211)) (node (lf 121508719730843) (lf 1794253) (lf 13208364209916567142438) (lf 3441023)) (node (lf 1925293) (lf 5704933395) (lf 811091) (lf 1597608))) (node (node (node (lf 110510650499205) (lf 139654889193596) (lf 110510650499205) (lf 110510650499205)) (lf 106115557187741) (lf 68725987057755) (lf 1148555360443547838)) (node (lf 117110136348821) (lf 47834058006599) (lf 140202699579599) (lf 3391835)) (node (lf 8191210140077751713934) (lf 14027432133) (lf 1958123) (lf 86871887822876)) (node (lf 15906218125) (lf 102762974726248130400518164) (lf 1859795) (lf 14362771542)))) (node (node (node (node (lf 1204357) (lf 13423370312) (lf 1204357) (lf 1204357)) (lf 106114751766697) (lf 135804653068487) (lf 139654554501334)) (node (lf 96217938927759) (lf 140200686117051) (lf 139103053766813) (lf 3211529)) (node (lf 118757323341960) (lf 8486466157489704943750) (lf 123709958062288) (lf 3424615)) (node (lf 125906229436549) (lf 16040730831) (lf 69826438291503) (lf 109961766567966))) (node (node (node (lf 10000375941) (lf 139651399532616) (lf 10000375941) (lf 10000375941)) (lf 846776247694688404) (lf 53332287332425) (lf 9372081034554964132026)) (node (lf 1543675923) (lf 581699) (lf 9298167940976408625308) (lf 3391803)) (node (lf 981886983952629915) (lf 114912455614601) (lf 1099008066820260036) (lf 3506553)) (node (lf 97318121824393) (lf 14027448465) (lf 15973843152) (lf 14227767331))) (node (node (node (lf 11208417415) (lf 139653010145376) (lf 11208417415) (lf 11208417415)) (lf 12685107355) (lf 6376104027) (lf 1139544861982818492)) (node (lf 12147925139) (lf 125907840344261) (lf 123710025195735) (lf 3391821)) (node (lf 990895282651824268) (lf 1925327) (lf 1108012517094375590) (lf 86871082516496)) (node (lf 4094009381) (lf 14698586323) (lf 2023669) (lf 15033761888))) (node (node (lf 11342585993) (lf 106115557138605) (lf 68725718605853) (lf 8658083965)) (node (lf 5838659603) (lf 56630687948871) (lf 9371954918371161194702) (lf 3318163)) (node (lf 53328528777233) (lf 14832738501) (lf 68726792429645) (lf 12886179868)) (node (lf 11879702695) (lf 134705007206549) (lf 2007157) (lf 1474667)))) (node (node (node (node (lf 1597587) (lf 15436636262) (lf 1597587) (lf 1597587)) (lf 11879686289) (lf 8191327264458147414166) (lf 2056315)) (node (lf 783713206245908614) (lf 140200551866527) (lf 139103322218701) (lf 3440927)) (node (lf 14496727176) (lf 57729796874311) (lf 106993846205060452603936802) (lf 3211631)) (node (lf 1368103) (lf 13893165199) (lf 17114718439) (lf 125354929586206))) (node (node (node (lf 13221666949) (lf 126458065109076) (lf 13221666949) (lf 13221666949)) (lf 9002857884217955877012) (lf 123709622509781) (lf 114852675792889672658419772)) (node (lf 12013707411) (lf 1728707) (lf 53332690001999) (lf 3211591)) (node (lf 18143888236565) (lf 7969930299079227113608) (lf 9003074083391570215076) (lf 3391869)) (node (lf 792726454291169416) (lf 15101206733) (lf 15973613744) (lf 15435874339))) (node (node (node (lf 1188959098322862084) (lf 139653278580836) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 16845889723) (lf 16846135515) (lf 70927023595583)) (node (lf 10537312389) (lf 125907571875973) (lf 140202833862871) (lf 3473749)) (node (lf 86441664369572614550765582) (lf 1679437) (lf 57731273498697) (lf 13087408144)) (node (lf 11879686309) (lf 14698569875) (lf 2007219) (lf 1925288))) (node (node (lf 7379454313395251101828) (lf 139101174472877) (lf 68725987057741) (lf 3162371)) (node (lf 14429642899) (lf 98531217821735768159698950) (lf 53332690051153) (lf 3490145)) (node (lf 417827) (lf 14832738445) (lf 13429788191944845393964) (lf 117658213859356)) (node (lf 12819226791) (lf 9002984002601856041108) (lf 8389566565) (lf 1572931)))) (node (node (node (node (lf 4630585349) (lf 116561655005256) (lf 4630585349) (lf 4630585349)) (lf 12953460881) (lf 9076798001593970114710) (lf 8523833435)) (node (lf 114908697059469) (lf 106115691421873) (lf 121510330736797) (lf 3309861)) (node (lf 87421711769747) (lf 99135164195684672269221896) (lf 59930430971973) (lf 3482023)) (node (lf 96218610196615) (lf 1712209) (lf 17114718383) (lf 138549069316126))) (node (node (node (lf 4764803079) (lf 123159664394326) (lf 4764803079) (lf 4764803079)) (lf 516119) (lf 15101272279) (lf 114852675792886373586534460)) (node (lf 14161207443) (lf 55530505183301) (lf 69825498701855) (lf 3424585)) (node (lf 33537319477269) (lf 972891882211803272) (lf 61029808365639) (lf 3539325)) (node (lf 385059) (lf 8265082710607389065360) (lf 958547) (lf 17046683683))) (node (node (node (lf 11342520455) (lf 139653412798566) (lf 11342520455) (lf 11342520455)) (lf 68723570860061) (lf 14698569883) (lf 14093889002893577273406)) (node (lf 14295408773) (lf 8412634141899923931268) (lf 140202833862815) (lf 3424599)) (node (lf 999886538786652302) (lf 6241755205) (lf 909419) (lf 125353990062096)) (node (lf 11611185293) (lf 102762089264516544363790356) (lf 2023603) (lf 1474627))) (node (node (lf 112711552868493) (lf 139100905971869) (lf 51132995575837) (lf 3252619)) (node (lf 118208171532435) (lf 127008023060679) (lf 106390194929471084095537184) (lf 3309923)) (node (lf 99517413531813) (lf 6376005711) (lf 16980484301) (lf 15771861020)) (node (lf 16040583343) (lf 47834326425623) (lf 16980549845) (lf 14362869846))))) (node (node (node (node (node (lf 286727) (lf 1925312) (lf 286727) (lf 286727)) (lf 11879702697) (lf 122610110881991) (lf 17114783975)) (node (lf 1171471) (lf 8523341871) (lf 123709890977949) (lf 3416479)) (node (lf 14563860617) (lf 127008023044231) (lf 1013431976714764496) (lf 3506533)) (node (lf 125905424130181) (lf 7449731087) (lf 9298226494919463764140) (lf 12080889886))) (node (node (node (lf 10000343173) (lf 13422649416) (lf 10000343173) (lf 10000343173)) (lf 12550824083) (lf 53332287348809) (lf 17114816731)) (node (lf 936845489248256136) (lf 12953567408) (lf 9298167940976811344028) (lf 3326251)) (node (lf 102815008776339) (lf 119310502125765) (lf 107598678076773038304034852) (lf 3408249)) (node (lf 126455515504774) (lf 123709085573321) (lf 16040960177) (lf 548899))) (node (node (node (lf 13355786375) (lf 126458870415456) (lf 13355786375) (lf 13355786375)) (lf 4228358203) (lf 15101272265) (lf 1139548161054572732)) (node (lf 1243008891726479364) (lf 55531042021381) (lf 52232641437727) (lf 3244363)) (node (lf 846763051944411276) (lf 1925325) (lf 1108016365720846534) (lf 3506559)) (node (lf 1532079) (lf 6107619411) (lf 811059) (lf 13423149128))) (node (node (lf 11342520453) (lf 139101174472891) (lf 53332555816989) (lf 1148555359906676926)) (node (lf 117110136283269) (lf 56630151028807) (lf 122609976598687) (lf 3440987)) (node (lf 18144022470673) (lf 14832771277) (lf 1925347) (lf 10469269532)) (node (lf 1433647) (lf 121510599237829) (lf 1859763) (lf 15033860192)))) (node (node (node (node (lf 1597573) (lf 14228676692) (lf 1597573) (lf 1597573)) (lf 11879686313) (lf 122609976533143) (lf 1056873)) (node (lf 96217938911367) (lf 106115691307167) (lf 123709890928845) (lf 3178773)) (node (lf 14496743572) (lf 1646665) (lf 123709823844560) (lf 3457383)) (node (lf 810742502202318980) (lf 14027448463) (lf 69826438094895) (lf 116558836432926))) (node (node (node (lf 11074117765) (lf 117661971955796) (lf 11074117765) (lf 11074117765)) (lf 1098981675319574692) (lf 6510288981) (lf 2072701)) (node (lf 1812111379) (lf 811075) (lf 1826911) (lf 3178813)) (node (lf 981886983818403986) (lf 119310502125705) (lf 1099008066820260004) (lf 3187075)) (node (lf 97318121808009) (lf 123709085556937) (lf 15973843120) (lf 14362001443))) (node (node (node (lf 13355901063) (lf 126459138850916) (lf 13355901063) (lf 13355901063)) (lf 16845873339) (lf 104576584825608357357961242) (lf 2089087)) (node (lf 14295408787) (lf 112713432342661) (lf 140202833862875) (lf 3375445)) (node (lf 1302559) (lf 1794243) (lf 1108016365720617126) (lf 11275468816)) (node (lf 7315234853) (lf 14295916691) (lf 2056437) (lf 15302197348))) (node (node (lf 13490069641) (lf 106115557138589) (lf 53332555767885) (lf 70927023841377)) (node (lf 5838725143) (lf 56630687883271) (lf 8265145767599913156766) (lf 3375457)) (node (lf 1297054836638056464) (lf 15906480325) (lf 68726792429613) (lf 13087506460)) (node (lf 12819243183) (lf 9003002018649834406084) (lf 1024117) (lf 1925300)))) (node (node (node (node (lf 106662426886276) (lf 1925187) (lf 106662426886276) (lf 106662426886276)) (lf 106114751733905) (lf 9076798002144061571222) (lf 8523849851)) (node (lf 927837190414786694) (lf 140200551768223) (lf 123709890863261) (lf 3522847)) (node (lf 1269787) (lf 57729259986953) (lf 15504023779) (lf 3244399)) (node (lf 6912598055) (lf 16040845519) (lf 16040911055) (lf 126454441230366))) (node (node (node (lf 13221798021) (lf 15772319828) (lf 13221798021) (lf 13221798021)) (lf 1098981675319459988) (lf 119311441764553) (lf 114852675792889672658288700)) (node (lf 14161191059) (lf 1859779) (lf 69825498701911) (lf 3227975)) (node (lf 33537319477275) (lf 936859236700815496) (lf 1099008066820014244) (lf 3416479)) (node (lf 92919873962120) (lf 15101206729) (lf 15839396016) (lf 876579))) (node (node (node (lf 9731907719) (lf 15435915366) (lf 9731907719) (lf 9731907719)) (lf 16845856923) (lf 14832853147) (lf 69826438225983)) (node (lf 12147990677) (lf 125908377247941) (lf 123710025162911) (lf 3490133)) (node (lf 122606218076303) (lf 5436448837) (lf 7047274569) (lf 109960827043856)) (node (lf 12685025453) (lf 1744981) (lf 2056439) (lf 16912810108))) (node (node (lf 24740957921293) (lf 139101174472861) (lf 53332555702301) (lf 3187075)) (node (lf 10671546503) (lf 118211393167559) (lf 70925010329693) (lf 3514795)) (node (lf 811043) (lf 15906480269) (lf 16980484325) (lf 123155772080156)) (node (lf 11745419407) (lf 9003002017000365523092) (lf 8389566549) (lf 1597632)))) (node (node (node (node (lf 2483200005) (lf 117661166649416) (lf 2483200005) (lf 2483200005)) (lf 483379) (lf 1777753) (lf 8523833403)) (node (lf 114908697059465) (lf 106115624304816) (lf 139103053717661) (lf 3309863)) (node (lf 102815008792731) (lf 99135754527523827993837576) (lf 107598678076773038304280644) (lf 3359091)) (node (lf 127005338443943) (lf 53331750412361) (lf 16040714415) (lf 139648580960286))) (node (node (node (lf 4764917767) (lf 15772336214) (lf 4764917767) (lf 4764917767)) (lf 319511) (lf 14564384969) (lf 139104664527069)) (node (lf 7748434236364146507923) (lf 55531042054213) (lf 69825364451415) (lf 3457353)) (node (lf 51129505521685) (lf 12175328519692063703106) (lf 13208364209916567371846) (lf 3359103)) (node (lf 10994736881380318609442) (lf 1728595) (lf 1007715) (lf 1474728))) (node (node (node (lf 13490004103) (lf 16912449643) (lf 13490004103) (lf 13490004103)) (lf 68723570745373) (lf 9224371956933029675162) (lf 14093889002892771967038)) (node (lf 14295670933) (lf 8412670170696942895236) (lf 140202699612375) (lf 3473751)) (node (lf 999903581552459926) (lf 7315497029) (lf 876643) (lf 126453501706256)) (node (lf 15906218149) (lf 102762974726248130400632852) (lf 2056419) (lf 1597620))) (node (node (lf 95118293049477) (lf 9298023808194401632412) (lf 68725718556701) (lf 3293443)) (node (lf 118208171532423) (lf 118210990497927) (lf 106390194929471084095471648) (lf 3342691)) (node (lf 95119098552453) (lf 7449747535) (lf 16980484269) (lf 138548935098396)) (node (lf 16040452239) (lf 12617996333166656897094) (lf 16980549813) (lf 15033958496))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16913006716) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106114751783057) (lf 135804653084887) (lf 17114783959)) (node (lf 87420906365063) (lf 8523341855) (lf 139103053766869) (lf 3547567)) (node (lf 14563844233) (lf 7896134315035445444742) (lf 123709958095064) (lf 3359079)) (node (lf 99517413499013) (lf 14027448519) (lf 1957999) (lf 12886196254))) (node (node (node (lf 11074084997) (lf 15772221512) (lf 11074084997) (lf 11074084997)) (lf 103915996995749) (lf 6510288983) (lf 17114816699)) (node (lf 936845489248239752) (lf 12953551024) (lf 9298167940976811278492) (lf 3506487)) (node (lf 120407194820755) (lf 110514274869385) (lf 125909316706469) (lf 3424633)) (node (lf 97318121824421) (lf 14027448521) (lf 16040730801) (lf 1597475))) (node (node (node (lf 11208351879) (lf 15772418144) (lf 11208351879) (lf 11208351879)) (lf 94905178124558541550665754) (lf 1008925627905638600) (lf 1139548160517701820)) (node (lf 1243039678521843730) (lf 97926681079912863791333380) (lf 69825364418591) (lf 3293515)) (node (lf 990878240020267148) (lf 1695939) (lf 1108016365720846502) (lf 3539327)) (node (lf 128655344124076) (lf 5839151123) (lf 679987) (lf 14228455508))) (node (node (lf 13490004101) (lf 103916399665309) (lf 68725718605909) (lf 1148553160883421374)) (node (lf 7822230220957683957892) (lf 56630687899719) (lf 140202699579551) (lf 3490139)) (node (lf 53328528793629) (lf 15906513101) (lf 2056427) (lf 11275567132)) (node (lf 7449468967) (lf 134705007206597) (lf 1728691) (lf 15302295652)))) (node (node (node (node (lf 1204359) (lf 15033983072) (lf 1204359) (lf 1204359)) (lf 106114751766673) (lf 135804116066455) (lf 860249)) (node (lf 113810124955783) (lf 140200686117039) (lf 139103322218709) (lf 3227925)) (node (lf 118757323341960) (lf 44535120453701) (lf 1859683) (lf 3506535)) (node (lf 1026915284316102788) (lf 14966972615) (lf 13503516619794991923246) (lf 117658348077086))) (node (node (node (lf 13221601413) (lf 123159530176596) (lf 13221601413) (lf 13221601413)) (lf 1098981675319574676) (lf 5973385289) (lf 70926889492573)) (node (lf 10134659219) (lf 1614019) (lf 53332690034775) (lf 3547567)) (node (lf 981886983952621714) (lf 114912455598217) (lf 1062975421309026468) (lf 3219847)) (node (lf 792726454291169416) (lf 14027432137) (lf 130857723101360) (lf 15033172003))) (node (node (node (lf 13356032135) (lf 15772450916) (lf 13356032135) (lf 13356032135)) (lf 12819325107) (lf 14967087323) (lf 70927023726687)) (node (lf 117108525670547) (lf 125908377215173) (lf 123710025195679) (lf 3391829)) (node (lf 34636831121435) (lf 1925339) (lf 9076870067985174806694) (lf 12080775184)) (node (lf 7315365933) (lf 14698602707) (lf 2007267) (lf 15436415078))) (node (node (lf 110512261177481) (lf 139101174472885) (lf 68725987057749) (lf 8658083937)) (node (lf 5838659591) (lf 98530627489893313900199942) (lf 9371950412022486253726) (lf 3408225)) (node (lf 303139) (lf 13758931085) (lf 68726792233005) (lf 109961632350236)) (node (lf 11879702671) (lf 8117540287063797563540) (lf 958565) (lf 16912908412)))) (node (node (node (node (lf 1089541) (lf 16913031292) (lf 1089541) (lf 1089541)) (lf 12953460905) (lf 9076770979996205891734) (lf 8389615707)) (node (lf 927837191354310790) (lf 864796144299262110) (lf 139103322218653) (lf 3211553)) (node (lf 17044376608787) (lf 57729796874309) (lf 1053968771944571074) (lf 3309935)) (node (lf 6912532487) (lf 16040714383) (lf 16040911023) (lf 10604077086))) (node (node (node (lf 7231862348606289805445) (lf 138552693194836) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 417815) (lf 14564384981) (lf 114852675792889672121417788)) (node (lf 10403111059) (lf 1613893) (lf 53332690001951) (lf 3375433)) (node (lf 33537051025429) (lf 972888033719779464) (lf 1892455) (lf 3441021)) (node (lf 96768366002312) (lf 14027399313) (lf 1007733) (lf 1925155))) (node (node (node (lf 92918464454791) (lf 15772467302) (lf 92918464454791) (lf 92918464454791)) (lf 9224227824150620029082) (lf 16846151899) (lf 14093889002893577404510)) (node (lf 14295474325) (lf 125908377182341) (lf 140202833862863) (lf 3359063)) (node (lf 105014031999119) (lf 6241787981) (lf 7047258185) (lf 116557896908816)) (node (lf 15906250925) (lf 51132995510293) (lf 2023651) (lf 17047027838))) (node (node (lf 42333143965709) (lf 103915996946589) (lf 68725987057693) (lf 3195139)) (node (lf 14429708439) (lf 127007486189767) (lf 106390194929471084095537232) (lf 3539297)) (node (lf 1351717) (lf 1695823) (lf 15906676941) (lf 125354795368476)) (node (lf 16040452263) (lf 9003002018649834291348) (lf 7852564565) (lf 13423345736)))) (node (node (node (node (lf 4630683653) (lf 123158724870216) (lf 4630683653) (lf 4630683653)) (lf 417811) (lf 53332287348821) (lf 17114833147)) (node (lf 792713258540826760) (lf 106115624304816) (lf 139103053652125) (lf 3162411)) (node (lf 120407194837147) (lf 99135754527527676485877768) (lf 107598678076773038304280612) (lf 3391859)) (node (lf 127004935774343) (lf 53331750395977) (lf 140203773452495) (lf 1376291))) (node (node (node (lf 9597689991) (lf 138552827412566) (lf 9597689991) (lf 9597689991)) (lf 4228276247) (lf 123709622493385) (lf 139104127525053)) (node (lf 1220629) (lf 46734143692805) (lf 52232909938719) (lf 3490121)) (node (lf 85837127663781805736280076) (lf 1695949) (lf 13208364209916567371814) (lf 3383707)) (node (lf 1433773) (lf 5839167571) (lf 1007699) (lf 1573032))) (node (node (node (lf 110512261111943) (lf 16913358972) (lf 110512261111943) (lf 110512261111943)) (lf 1423171021246398492) (lf 1810525) (lf 1148555360443678942)) (node (lf 99516339626117) (lf 8412670172895966150788) (lf 122610245099679) (lf 3490135)) (node (lf 999903581552459918) (lf 7315628109) (lf 1007723) (lf 138548129792016)) (node (lf 12684992653) (lf 102762974708232082422267924) (lf 2056403) (lf 13423247432))) (node (node (lf 918828891648401540) (lf 9298010295745849426076) (lf 68725718491165) (lf 3326211)) (node (lf 963857191810515078) (lf 127007083520135) (lf 106390194929471083827036192) (lf 3375461)) (node (lf 125905692598437) (lf 6375989319) (lf 15906480301) (lf 139648446742556)) (node (lf 8781505959783715618958) (lf 12617996333166656897046) (lf 16443547861) (lf 15302393956))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2196218842d1035 0x219e173842507f9 0x21a63fd84270ff9 0xbae17584b307f9) (w 0x21ae4168427105d 0x21ac21684231075 0x8ac2e9823490d7 0x37e06f81810457)) (q (w 0xa1c436c6150cb5 0x21c61df83fe90df 0x21ce0ec81db0289 0x21d631885bf07b1) (w 0x21de145828f038d 0x1c0243cc5bf0cb5 0x1734323487b8e6a 0x9b411746478c96))) (q (q (w 0x181c27184108c97 0x21fe39f86d690fb 0x220625d866d10dd 0x1bbc441c7350e65) (w 0x13ec443c631110b 0x14bc2e785349113 0x14d60d5829c8a5f 0x151a445c1fd0129)) (q (w 0x197a446c5db0bca 0xb6a447c5d90bbe 0xfb41f885750066 0xf2c2fd86210c82) (w 0x136426783509123 0x22562e383fe9127 0xfbe1fb85d107dd 0xfde2fd861f0c81)))) (q (q (q (w 0x225e1df842107b9 0x3dc44cc6070829 0x227639f873c9137 0xefc21080ed0801) (w 0x104c2ec8418913f 0x106626882f50827 0xfca450c5cb045d 0x229607288a385a2)) (q (w 0x229e3f785750fcd 0x71a454c5d50c81 0x14f2455c289051a 0x110c3f048ad8a22) (w 0x1cfc39148af8fbe 0x187c32248b18e7a 0x22d606e83f09167 0x22de36b873f0d99))) (q (q (w 0x141245cc72f0d85 0x11043e548bb876a 0x17f445948bd8f8e 0x1bb2460c26f117f) (w 0x231639e88c38e7e 0x108c1fe88b707bd 0x1722463c3bf0be2 0x71a38ec6890e3a)) (q (w 0x110c41748c9852a 0x110440d48cb903e 0x2262465c8cb088a 0x1f843f883c909ce) (w 0x20ea466c7e30f0a 0x2072467c81f087a 0x233e467843b088a 0x1c34468c71b0db9))))) (q (q (q (q (w 0x23562e1852291a7 0x1bbc46bc7350d9d 0x1fdc22187f891b3 0x230e46186d691b7) (w 0x1bd437948dd87fa 0x237e17d84168de7 0x1052368c7290da1 0xb241f648e189aa)) (q (w 0x1fdc22287fc91c7 0x239e30f864291cb 0x71a45ac6031169 0x213e0bd8183109e) (w 0x71a474c2fd0825 0x3743b848eb82f6 0x82c0e348ed8ed2 0x23c616483ee91df))) (q (q (w 0x1432479c217054d 0x11143ba48f5876a 0x15a432448f78ede 0x1f1c06e87bc91f3) (w 0x206c06e87de91f7 0x23fe2fd87e091fb 0x24063f880dd1071 0x1b1a47fc5fd11fd)) (q (w 0x6f419e86a30dd6 0x158c2cd81c69207 0x241e1328273120b 0x24260688223045d) (w 0x52485c217053d 0x5ec115490d85fa 0xf6c2dd83e2921f 0xf8e05880e687b7)))) (q (q (q (w 0x1a92488c2910549 0x105a352c1bd0d02 0xf241f849138ba2 0x245e02781b4922b) (w 0x246613d85fd0c89 0x226a48dc623038d 0x2314437489b89ce 0x35c3f044fd89fa)) (q (w 0xce2476c8ed01aa 0x71a48ec33706c6 0x15ec323491f83a6 0xfba491c49f1243) (w 0x33e164849b019e 0x243236ac6f50da9 0x85c0dc490d8562 0x1c9a493c183124b))) (q (q (w 0x235c39249298e52 0x135626a84129257 0x196a383c73f0e0d 0x188422e492d8c36) (w 0x24c62498504925f 0x142a351c6a30379 0x67c0db493389b6 0x125e24b8918926b)) (q (w 0xd4249bc36d0b55 0x14341c7844f06d6 0x48c22e49398a16 0x24ac308412387a6) (w 0x82c0bd81b89277 0x24fe10b82a4927b 0x1cf44a0c87907fd 0x13fc37686890dae)))))) (q (q (q (q (q (w 0x3540894689884e 0x1e263c480148e7b 0x250e0dc81dd0b59 0x6da344c4b50d11) (w 0x9d41534945842e 0x25263948736928f 0x18d24a5c4530bd1 0x34c089494d88be)) (q (w 0x18a631485e8929f 0x1c4a4a8c3af0675 0x163c45cc33d1172 0x255639486da92a7) (w 0x1ca435d49578e86 0xc7c4acc6f10d77 0x187c32f495b89fe 0x257e390867892bb))) (q (q (w 0x25861348279038d 0xcf4003895f0d89 0x221e44384f692bf 0x258e34287330c69) (w 0x1404442c8850c69 0x23ae475823092cb 0x259e36787350d71 0x122c22e49698632)) (q (w 0x8840e3411f823e 0x2316462865a92d7 0x2f233fc6810cfd 0x170c28e46818446) (w 0x1a14367870107b2 0x1d1437984f68e03 0x1b7a4b6c8810976 0x1a9e353896f8dea)))) (q (q (q (w 0x25c614086130cb5 0x18d24b9c6210bd1 0x237427d49758c2a 0x1ffc15e87f692ef) (w 0x25ee1df83fc92f3 0x16b41c3857f06a1 0x13ea2bfc2b10b66 0x75c2d54885910a)) (q (w 0x16ac2c2897d8b66 0x260631381c692ff 0xf6235fc6f50d7d 0x1b4439b4983857a) (w 0x19ec33c80068da3 0x7cc0f5829e8cf3 0x16cc1b385848cf7 0xaf43f349858b5a))) (q (q (w 0xd7431849878fbe 0xb7601a82dc9313 0x71a343c6870d51 0x15a431846a9833a) (w 0x1a8635081bc9317 0x71a362c6c50679 0x5dc115498d84c2 0x99c0e3498f8a46)) (q (w 0x20143b5827784ee 0x178412688ea9323 0x16fc31a424d8ace 0x1a14367873307b2) (w 0x1b3e2e1898e8d0b 0x1ae2399c5750a59 0xd942d548eb90f6 0x264e0ec822e931f))))) (q (q (q (q (w 0x52a4cac71b0d79 0x160c296499780f2 0x266e23683d89333 0x19ce33a8673000d) (w 0x19d63be847107b9 0x26024cec47109f5 0x187c33049818ace 0x268616b8530933f)) (q (w 0x1f5a03ec07d0295 0x2f24d1c7c9096a 0xa4c33449a58236 0x26a603580a4934f) (w 0xf724d5c49d07e1 0x14408449ad817e 0x189c4d349af81d2 0x26c60fa8094934f))) (q (q (w 0x10024d9c0710225 0x2632353c2430d4e 0x76413e498d84d6 0x26a610c89a883b3) (w 0x1bfa4dac3c907e5 0xd9c2d649b78e7e 0x74c0c749b98b66 0xa84103898c9377)) (q (w 0x74c11649bd854a 0x26fe0eb86430bc2 0xa344e0c2090549 0x2440af428d931a) (w 0x270e04580a48123 0xcca4e2c47d07b9 0x1d0a4e3c439076a 0x259c19049c98e52)))) (q (q (q (w 0xf3c265841092cf 0xa9c0e9822a9397 0x21c445b83dc939b 0x9bc42f898c939f) (w 0x98c13881c693a3 0x274e10882a684c7 0x25e44eac5f707bd 0x234c20049d78ffe)) (q (w 0x63c11649d98a86 0x10020e0c1c10442 0x240a35ec6bd11a2 0x15022c4c5890b16) (w 0xed419d48d18b86 0x277601a818e93b7 0xefc4bc86bd0639 0x14542a346bd861a))) (q (q (w 0x2786021811093bf 0x108444b88b70801 0x1af244bc3bf05ce 0x9c11846bd8842) (w 0x21ba4f1c0d90226 0x22ac4e049e5898e 0x1bd4387854093cf 0x26322e2c6df0b8a)) (q (w 0x1b7e15282a10412 0x171620085c50d4d 0x1432353c26b13a5 0x18e2387c493075a) (w 0x1c2a368c3e10da2 0x224c3c2470b9392 0x22aa3f6c7dd0fda 0x224e15082a70422))))))) (q (q (q (q (q (q (w 0xf7a386c71b0e19 0xc341df89870842 0x274e1d4850a9393 0x27a61d484d10a15) (w 0x27ae26584850a0d 0x1e6a4a7c067129d 0x27b641f8863098e 0x1bfc1ec862f0a49)) (q (w 0x1c6c38149ef8d9a 0x444012810c8e07 0x8bc12481d88e37 0x35411541d98462) (w 0x27ce0f582a493e3 0x27d6135898d1156 0xa84153820f1155 0x81c04581fe93ef))) (q (q (w 0x9ac4c689f51156 0x178411749f593ee 0x117c05f89f98c8a 0x98a4fdc3d907be) (w 0x252439349fd8412 0x19ac393c6110c6a 0x10024a4c5ed0c2a 0x21fc39149ff91a2)) (q (w 0xb9c30884031403 0x11f44a44a038852 0x1842503c423140b 0x28041ff48b19162) (w 0x108c1df8a018c22 0x255e4ab88709413 0x282e33588b110d9 0x283601280270455)))) (q (q (q (w 0x24ae308892b07b9 0x7cc507c04b0345 0x284e2ba86429423 0x100429189b70dad) (w 0x26de28882e7057a 0xa9c48fc1ed123d 0x8bc11a8a158442 0x131c4ab89e4846b)) (q (w 0x1142a5495781da 0x94e1298a12942f 0xfca50cc98d0541 0x17743304a1b81ba) (w 0x270250ec6050a9e 0x179411649c190ee 0x164c32f4a1f8b9e 0x173c2f282309443))) (q (q (w 0x28960fd89849447 0x289e30183c91435 0x16ca514ca230a61 0xdd40414a2b876a) (w 0x19fe33f8006945b 0x152a517c4cb0825 0x2632518c5150c12 0xb9c2e24a25944a)) (q (w 0x28ce04380a48b8b 0x28d6300818b0461 0xf6451bc13902a1 0x1ca4366869307be) (w 0xffc36b86db0e7e 0x17dc1df8421057a 0x1b5e288853e8d27 0xefc211893b1389))))) (q (q (q (q (w 0x264c11846db8be2 0x1cfe26988988e53 0x264e005800901fd 0x150251cc2e71001) (w 0x28f61738a3b8a22 0x63a51fc9810cc1 0x290611883f3059e 0xa92521c3b50671)) (q (w 0xefc4e24a459156 0x28224e2c5ed0846 0x9940e34a098be2 0x17b45054a4784e6) (w 0x6fc0e2827e9417 0x292e28a85449493 0xfca4e7c3bf139d 0x293e0898a4d8052))) (q (q (w 0x1a52528c2e707f9 0x166c4c046958d5e 0xd42529c6670cc6 0x1774312854f1026) (w 0x294a52ac65f0ace 0x18142c989a71192 0x295e076879a9193 0x26040e382930cc5)) (q (w 0x17842b0864294b3 0x9bc150822f046a 0x19942ea8666846b 0x20a415e88508ccb) (w 0x296e11180fe8ccf 0x76e01681db031d 0x26c21cbc3971115 0x159c315488b808e)))) (q (q (q (w 0xc2e158830a8c57 0x145a184c2b10611 0xac41834517856a 0xb7e15782de860f) (w 0xb6a16cc2af05b1 0x10e420c42db855e 0x16162b085848833 0x289a16ec2af05b9)) (q (w 0x35432549b1886e 0x15ce2ac85728c97 0x22822b8c5590ae1 0x5c40cc48a18bb6) (w 0xb1e15482c68333 0xbca177c2ab05dd 0xaac17842f38556 0x5e60b781788557))) (q (q (w 0x163a178c55b0b21 0x1574289458f8ab6 0x164602f89348a27 0x26824ccc5f91331) (w 0x180c50d49a18bfe 0x289e2a98a3c9437 0x250a4dfc279137d 0xabc49c4943841a)) (q (w 0x70e0e1857e9273 0x9322bfc66d12d9 0xd34448424d8b9a 0x16262ad85889123) (w 0x27ea4b6c5f713dd 0x19f400349ef8bfa 0x1e33b80068cfb 0x6f2010c6830041)))))) (q (q (q (q (q (w 0x1aac12341bd8d3e 0x19de360833c848f 0xcf2341c6c30679 0x1b2419e469f8d8e) (w 0xd863658360867b 0x1132355c6e30899 0x1b9422646c18dce 0x1b0e37c8512889b)) (q (w 0x144a363c6fd0a25 0x1c7c2e445138df6 0x91e39a82468b93 0x1aaa1b0c73506c1) (w 0x1cd42e446ab8e6a 0x1b0637a86c08b93 0x6f2348c6af0d21 0x1cb433b41bd8e5a))) (q (q (w 0x1e39780068cef 0x1a3a341c72f0d05 0x1c8435a468f8e42 0x1ad639086c28d5f) (w 0x1a7a33ec6eb0cf9 0xd1c00a469f8dd6 0xace1598014868f 0x52157c2af0029)) (q (w 0xac400a46c38f4e 0xad615a80148563 0x521a0c3410029 0x1f0c00a434d869a) (w 0x1b2e40880148d93 0x52371c80b0029 0x1fd400a46e5901a 0x1bae40b80148dcf)))) (q (q (q (w 0x5237ac8190029 0x203c00a46f99026 0x1bf63ee80148df7 0x5238fc7530029) (w 0x4c1a840158eda 0x3600683508027 0x1b1a008c01106a1 0x5d4289435182ea)) (q (w 0x1ad60ba86b48a27 0x2242363c5fd137d 0x19bc34447218686 0x1cb62aa8a028d13) (w 0xcea397c553136d 0x9c0c74735859e 0x9f23a9c2310e52 0x8c429682210af2))) (q (q (w 0x60c3008a230456 0x133426b80108edb 0x6d40e981908f4f 0x8ba0e9c19f0b22) (w 0x1784313872904fa 0x60c11182308f87 0x108c214881a8fbb 0x17c42f788308feb)) (q (w 0x1f7c17387e89017 0x203e2c985ac901b 0x257433181fb052d 0xe841b048118c3e) (w 0x15ac23f82bb00ee 0x20ac2ab885280ef 0x1e4c2ab878a86c3 0x20c42ab881a8743))))) (q (q (q (q (w 0x204e211887088ff 0x1f0a40bc42312ad 0x17bc42847c38b9a 0xea428248198bda) (w 0xaba4dbc4d71123 0x17bc3f349bf879a 0x1f7c2ab87e693f7 0x21442ab88289407)) (q (w 0x15e40ce8980947b 0x164c40786610a8e 0x8b252ec5150c0a 0x7041108a5f8062) (w 0x1b1c0f681c70383 0x298611a82a70542 0x76e11581db0295 0xf6c1ec80bf0d9d))) (q (q (w 0x1b3e46b887b0bee 0x191c32281d71235 0x246e30f866283af 0x298613785fd14c1) (w 0x70611081c1045d 0x298e1078207038d 0x24b2532c2810539 0x177c20b492d8962)) (q (w 0x161c256865e94cf 0x137c1e7811e94d3 0x3ec05e411f8c42 0x11841ec4a6b87a2) (w 0x29b625884fa88c3 0x1912537c6071235 0x11945364a718c46 0xdbc107808288cb)))) (q (q (q (w 0x29b61b78082841f 0x29ce14384bb0cb9 0x238a53ac2f510f9 0x4c3734a778932) (w 0x28ca53cc00d0022 0x147c3d8405980b2 0x23a2519c16f02ea 0x1ab412f40fd81fa)) (q (w 0x1ab62af863084bf 0x104a474c43507e1 0x186431a4a7b89ca 0x180c452461984b6) (w 0x29f622784a6914b 0x156433b87110ae5 0x182417d841094ff 0xf2421a84149503))) (q (q (w 0x158c0fb89609507 0x1ab62ac86ac950b 0x2a1e2b582c30e01 0x2a26137826d0ef9) (w 0x1472545c5930b65 0xf244744a8d8a22 0x157c2ad865691d3 0x2a3e1af851c8abf)) (q (w 0x164c548c2fb0a89 0x2a561ce831e9527 0x63a54bc035055d 0x10d446f4a998afa) (w 0x1afc3954a9b8792 0xf2407183f4953b 0x29e64028a78953f 0x2a861aa83590e01)))))))) (q (q (q (q (q (q (q (w 0x1d82551c671100d 0x157428e4aa58436 0x187432c4aa78ab2 0xfcc1b584a69553) (w 0x2ab62be88e69557 0xac2557c5fd04f2 0x8441514ab18026 0x163a151c29114a6)) (q (w 0x15a42da47198e32 0x2ad62c985469567 0xc8255bc27b117d 0x29024acc4ff12b2) (w 0x180c11180d10e52 0x21dc5294ab9914a 0x82443b8a3e9577 0x1c5c2c74a3f8422))) (q (q (w 0x10d41e48a808e2f 0x1a8e14286a29503 0xce255ec2e10825 0xdac16d4abf85f6) (w 0x344560c3f107e6 0x188c3214ac38016 0xf6428d8630958b 0x2962563c8d71106)) (q (w 0x2abc537895d03f6 0x1e6c25d88629593 0x2b362be86429597 0xc72567c1c712c2) (w 0x18544424ad1856e 0x2b5625d866d15a7 0xb6a56bc011152d 0xfc41f9836b001a)))) (q (q (q (w 0x197c2ee854495b3 0x2b7614a8a5295b7 0x2b7e25c84b10d3d 0x1182290c5b90a41) (w 0x7ec4c644618782 0x16e64fb89f5137a 0x26f61088209038d 0x8c24facaaf10ed)) (q (w 0x26f414f49f78bc2 0x21dc2d0866495c3 0x1a12571c26b131a 0x1d5a572c6cf04b2) (w 0x20d641a878d0b72 0x2ac2573c21b054d 0xac2558c2f505fa 0xf244524ae981a2))) (q (q (w 0x247416f833695d7 0x15140fb81a295db 0x23641ed41a38a96 0x145e2b2851695df) (w 0x159619c80290661 0xf72578c2df0661 0x8ba46cc4fb11b2 0x1041994a5f94be)) (q (w 0xb341d8833295e7 0xf44159406380c6 0x2bd630a86568763 0xfda57bc59912fd) (w 0x198257cc57b0932 0x8ba57dc59b052a 0x2b8257ec0e304ee 0x2a6411641c18382))))) (q (q (q (q (w 0x17542ed864314be 0xaec2b5851c9533 0xdb416d42bb8be6 0x15ac161887495c3) (w 0x21d644188d70be6 0xde61be83790a79 0x2b9257fc71305e1 0x164c2d74ae58be6)) (q (w 0x2c0e2b4863a9603 0x1512582c4dd0821 0x181c5494b078b26 0x2c262f889ce9527) (w 0x1842393c5bf0e4d 0x13ec585c6f11252 0x2c3e1c88308961b 0x1341c7840d060d))) (q (q (w 0x278e4f186c8881b 0x1292588c0f101ea 0x1e0a252c4ab0686 0x110c52044ab896e) (w 0x1ca43e687c5146a 0x172c30885510aaa 0x2c4e06e85db0bb2 0x13ec58ac6f30e55)) (q (w 0x1c442b84b139626 0x10b44ce4b17837a 0x2c6606a822e933b 0x5740ad81f90129) (w 0x108c1df892a812b 0x1f4c53087bc9257 0x32c02e86c89637 0x71a58ec10d0222)))) (q (q (q (w 0xa9c0f686c704a6 0x94e2fc87d304de 0x1b1e3df8b1b0f7a 0x2c7e03380d90225) (w 0x1a9c43b4b1d963a 0x108c4e784c70fae 0x1b2423e80f90f92 0x23ec06a80cb0ece)) (q (w 0x3a42f687d3017e 0x11143de8b1f163a 0x21dc13589cc939f 0x2c863358816939b) (w 0x1f243e389cd0fae 0x1b2405d80f31572 0x1efc4e7811300ba 0x1f543de8b1f163a))) (q (q (w 0x1e0c22287d30d8e 0x8d62fe82348177 0x1f4c3df86df0f79 0x3d436440bb8176) (w 0x1ef458f8b1d01e2 0x190205dc4450176 0x155430846c78aea 0x22f447d810c8dbf)) (q (w 0x2c8e2fc86c6939f 0x94c1504b258c42 0x1f4c137825394c2 0x2ca63df87bd164f) (w 0x1b462de85c30da1 0x16fc38286d507c1 0x17cc36886390a3a 0x18e6217861087c3)))))) (q (q (q (q (q (w 0x235c4e280f90f91 0x36439287670d92 0x17d43de86110e7a 0x1f142178b290faa) (w 0x44405780bf0176 0x1c164f3898c8da3 0x1efc3e9828d0f79 0x205e40b8782851b)) (q (w 0x2ca43ea860d051a 0x279c449881693cf 0x183459487d50fa6 0xe1c18348178f7e) (w 0x28fc2a285b3009a 0x205c3eb86050b26 0x42421d88bd0f92 0x145427887d30226))) (q (q (w 0x155c3e685550f9e 0x279e05d87c50f7e 0x28fc2a38a110549 0x2cae3e986050b26) (w 0xc401985a30a5d 0x13420682b10a16 0x2bc28a854b0a8e 0x1f2459088fa8b47)) (q (w 0xa343c185a30c12 0x2ec15282a71422 0x1f5c0818b290faa 0xa363df85151656) (w 0x18243e4881711f5 0x1f3428a8b2b0fae 0x1f142aa87cf0aae 0x168a40bc7bf0176)))) (q (q (q (w 0xa341048817141e 0x1f342aa87cf0206 0x2ec3e287bf0aae 0x1a9c3828892851b) (w 0x1f4c4ab87bd0f06 0xa942bc88768b47 0x181451f47058b5a 0x168c3eb85930e0a)) (q (w 0x44421d88bd0f92 0x1f3c3e689e7051a 0x183c2aa85570c1a 0x2ec3e284f10fa6) (w 0xa363df8b290faa 0x183e3028593147d 0xa84382c98d0f79 0x1efc10489bd0516))) (q (q (w 0xa3c382428b8fa6 0xa2c40bc2a5054e 0x1b42145c7bf0fa6 0xa3459487d50cd6) (w 0x23ec089828b0fae 0x19ac2d1428d8226 0x10ec45e87c90da3 0xa2c3eb828d083a)) (q (w 0x1efc59487d509e2 0x1f5436887be851b 0x2ec3e284211652 0x253612c894c8da3) (w 0x238621d80f711c1 0x252423e89fd0ecd 0x1f4c15082a504b2 0x255e2178a0b0502))))) (q (q (q (q (w 0x1c6c05a803f0565 0x3dc4708161021a 0xa0421d82870f06 0x150c07b8abc816b) (w 0x1f3c14382390f06 0xa3432a80b50c12 0x19da2a1c4ad0876 0x15c43c187110982)) (q (w 0x73c15c82bd1126 0x2524318832104b2 0x141c285845f0736 0x18543e887c10fa6) (w 0x1cac35f87251106 0x17d4217866b0c22 0x150c32c8383095a 0x1c8c383889d12ae))) (q (q (w 0x10ec335842f0c22 0x2ec3e286d10f92 0x17d414680510f7e 0x130659487d50c2a) (w 0x284429785a90549 0x1cc15b871b004e 0x151c17080450636 0xe6c28a80510a8a)) (q (w 0x1d0412c89628a87 0x161c2d38659054e 0x15a429745718c2a 0x220c01380290c62) (w 0x150c02286b900e6 0x117c1dc85710a8a 0x1f14283850b016a 0x182421d85150c2a)))) (q (q (q (w 0x440068072816b 0x285a2a1c3b90766 0x15dc29745718086 0x19560138029001a) (w 0x4c368c5770b69 0x195403986c90436 0x2d426585430ae2 0x1f4c21d860913d2)) (q (w 0x168c3e440738a2a 0x18343e787cd00e6 0x130421785550aae 0xa343df80bb0f8a) (w 0x1ce59487d50bea 0x1f5a05ac7d3102d 0x1e0a039c0730516 0x27943de89cf1622))) (q (q (w 0x19ac2788073117a 0x2ca43ea828b0fae 0x2532260c5db0b96 0x1d0445a822f1106) (w 0x176c26087bd11f6 0x22f43e385cb0bb2 0x18542f684f100e6 0x1f5414587d70cd6)) (q (w 0xc1a260c7c91652 0x14540d1840d13a6 0x15542ab87cf0f9a 0xa450d45438f8a) (w 0x2c4407885e70d92 0x1c8c44e89e50f06 0x180c02085430c22 0x1f1c14687bd139e))))))) (q (q (q (q (q (q (w 0x17b42788073117a 0x1f5c59487d50cd6 0x1f143e484290516 0x1b2205dc4c10176) (w 0x26c402080f30052 0xa3405d87bd139e 0x1ce27880730f8e 0x100c2e1823d0a81)) (q (w 0x2ee43f870707fa 0x8f627d88c307fd 0x44a146c4ab0f91 0x8ec32d44c180c2) (w 0x150e43f889d07fe 0x63a2d1c05d0565 0x2dc32588730c02 0x283411586c90446))) (q (q (w 0x1cf4136810d0082 0x10543e440b781aa 0x1efa306c4ad096e 0x1b2232ac7bd016e) (w 0x44c07880f500c2 0x3d4088473d821a 0x32c364481780aa 0x21ce40b873d01b2)) (q (w 0x27d447385750381 0x1f5c3ea85fd04de 0x22f633786710383 0x21dc15048c38fa6) (w 0x26724b1c6a712af 0x1f4c4b149cf9616 0x263410480b493cf 0x1d324f3c7d313ce)))) (q (q (q (w 0x59c0b5878310e6 0x1f2425b881290e7 0x3c407989fd8f06 0x3b44094a0d81d2) (w 0x14b412c8b029027 0x28d40c585e50456 0x3e44fe4a0f8c02 0x1f3a4fec0e901ea)) (q (w 0x432508c7c50aaa 0x1c6c3644a178196 0x3645074a35942e 0x3c4079828c941f) (w 0x9bc4ba87d4851b 0x18243e7497584b2 0x1f1420b8555147f 0x1f240888b1d008a))) (q (q (w 0xf7430883bd077e 0x1bbc37888d71252 0x2fc2f8842d133a 0x230c4398a35021a) (w 0x1140884abd88e2 0x2af425689a30826 0xefc11e4a35946a 0x1f3a55ec7c91346)) (q (w 0x297c0c98539111a 0x161c2e085fd0486 0x29cc32d86110faa 0x227449489751102) (w 0x1bb437886871106 0xa1c4ce86f70dde 0x3dc36487830976 0x3a455e80f901e6))))) (q (q (q (q (w 0x17c414587d7146a 0x230c3e38471085a 0x19543b388730f7e 0xa2e03987cb0f7a) (w 0x14e63de826f0f7d 0x286c0ee852913b9 0x8ac2f085e70c86 0x180c06e8539045e)) (q (w 0x43229cc7bd0516 0x2ec25b878301ea 0x109417383190d6e 0xadc06e80730f96) (w 0x17063de828b1436 0x1ca42f48527031d 0x1cb43e745278462 0x1f243c1854b096e))) (q (q (w 0x3e407a804d0096 0xe8c2e0465581d2 0x1f243e7874d0aaa 0x43c20a857100aa) (w 0x63c16787c50caa 0x286c06e80730f96 0x1f542f6828b0f7a 0x15c63de81890a72)) (q (w 0x170608680410225 0x195644285bf0479 0x22142aa8a3f1345 0x19c43eb86151292) (w 0x12aa446c4310bda 0x1f3c0f88b131222 0x181443b86650f92 0x21cc227888d0c0e)))) (q (q (q (w 0x2dc4c68767094e 0x19c42f684310f7e 0x96401a8a410f8a 0x8c4394845f06d6) (w 0x176c50d88b5045e 0x1cc3e587d30bb2 0x1ef4145860301ba 0x14f2255c5390faa)) (q (w 0x21ce173886714d2 0x197c20880f9161d 0x226c3c184ad0c1a 0x1efc05b87668c1b) (w 0x2c34461c167111b 0xf2444d87830c1a 0x184c2de88730f92 0x220c43f87070c6a))) (q (q (w 0x1c9c30887250e46 0x17b433887cf0aaa 0x14b2306c431061a 0x18ec2938569044e) (w 0x1f344418a0f0a2a 0x22142ab86ef0c26 0x17b43388b0d09f6 0x1efa293c2590862)) (q (w 0x149c439c4ad15c6 0x26c444d87831186 0x180c06e87d30792 0x1f5425582590c1a) (w 0x1f2c3de828b0a72 0x1f4c439452780e6 0x103450e48738f7a 0x24442d0810d03d6)))))) (q (q (q (q (q (w 0x1efc4c68ae30522 0x1ef414580dd0fa6 0x14541708544881b 0x1f3443f83fd0b26) (w 0x22142ab86ed0b7e 0x1e0c4618b0d09f6 0x149c3e48873081a 0x1f542f686710c1a)) (q (w 0x12ac218830d0a72 0x1cc3e587bd0516 0x230c442440d84b2 0x432293c6150976) (w 0x13dc4d1860d81ee 0x1e0c39e874d0746 0x18d439c86f30a4e 0x96420687d70c2a))) (q (q (w 0x1f542f6867101ba 0x1ef414584310a72 0x15c2206c0730f96 0x19c41b582db14fa) (w 0x14e43ea80730f96 0x286c54b80350bca 0x2dc111822b0bce 0x12ac06e822f0f7e)) (q (w 0x22d43de828b0c06 0x180c06e822f0bce 0x223205bc7bd0516 0x1f5403987cb08ee) (w 0x2da255c7bd0a72 0x2de255830d081a 0x1b24206c05d0225 0xa2c06e88a51572)))) (q (q (q (w 0x12ae05b87c50f7a 0x179c1e6840d13c5 0x180c05b87c50956 0x2de3de828b01ba) (w 0x1f4c4c682091221 0x1f2425b87830f7e 0x10f403987cb1346 0x1efc14882a1016e)) (q (w 0x1f2c4d184b70f06 0x2dc21e87c900e6 0x10363e989568517 0x1f52255c615158d) (w 0x19bc50484ab14c2 0x17c43e9840d0fae 0x1f341df83ff0db2 0x1f520c3c22b030e))) (q (q (w 0x61c12c826f0c76 0xf6444187cd0a36 0x17c41ff86d911ae 0x28a20c3ca09077e) (w 0xadc0c386010316 0xffc36c88d707b2 0x1efc45e83bf0be2 0x1f4c08480e90516)) (q (w 0x1f1c20e80730f96 0x2dc21e87c90886 0x7043df418780ce 0x7063e9866f0ce2) (w 0x9ec115818b03b5 0x11bc23887d50ece 0x1cc3e5818708be 0x61e05b84430f8e))))) (q (q (q (q (w 0x17f4145c27b13f1 0x11bc23887d50ece 0x2dc22187c708be 0xcd2206c0730f96) (w 0xf6427b82b70736 0x21fc25b88d70dda 0x1344fe87830db2 0x17c402e810901ea)) (q (w 0x16e43a64527877e 0x8f40b3816b0f06 0x14e60e083bf0fa6 0xd7433986b1058d) (w 0x1a141ee863b0186 0x13ec37788d71106 0x424036874d02d6 0x1e7c29c80e901de))) (q (q (w 0xefc2f8830d0f82 0x9bc3ea82590382 0x1b41cb8664858f 0x21dc3c1810902c2) (w 0x12b44d184b7051a 0x192c3948767058e 0x1f4c28c8601045e 0x149c36482230152)) (q (w 0x1f1c21e87c90382 0xb1e3e5841d0886 0x172c2e683970cd1 0xa44036875302c2) (w 0x12dc14687830212 0x88c3e484ad1346 0xbac30b895e851b 0x2b9443f871d058a)))) (q (q (q (w 0x1c8c077823710ea 0x14443088a090e4a 0xb161df85f10aa2 0x1f5a0d1c32d0345) (w 0x282436c84ab1656 0x68c08480e9141a 0x17f43ea82c50f9e 0x1f043cf85cb0b9e)) (q (w 0x2a41df85f10fa2 0x1b24163828d0f9a 0x7042068527030e 0x107422187c70f92) (w 0x1cc3e580b7087a 0x8c4394818e8347 0x1b2411182c70346 0x1f240e0840d0a4e))) (q (q (w 0x107422187c7087a 0x61c03987cb016e 0x83c05041878f7e 0x1e0c19a8087014a) (w 0x5ac0b3839b0e9a 0xff427d84f705c2 0x23450c418f8ece 0x12dc3c1829102c2)) (q (w 0x1efc0c784ad1346 0x1b3446b887f0dde 0x1d9c364847107ba 0x41c06c80d50196) (w 0x7040c380bf0206 0x107403987cb0fa6 0x110c3e383bf0be2 0x1ef405b843d0f92))))))))) (q (q (q (q (q (q (q (q (w 0x18442db865a811b 0x184458a84f68207 0x180c1174187896e 0x68e4688866831f) (w 0x181c55d82110169 0x82438240b58fa6 0x12dc3c189111126 0x1f2c3e980b50f92)) (q (w 0x14b205ac4ad00e6 0x224a0c4c5790312 0x70625d87830fa6 0x1f343e7860913bd) (w 0x155c2aa81f503fa 0x22ac237894902c2 0x9bc135898d0faa 0x3dc3de81c104b2))) (q (q (w 0x12ec21b87830f8e 0x12b405a87d71346 0x107403987cb0fa6 0x2d604687c5016e) (w 0x22ac045840502c1 0x165c3c1874d0a8a 0x59c0b586090a2a 0x155444287cd0f9e)) (q (w 0x10dc3e385f10aae 0x19b423b841d0fa6 0x16ec2a141c18c2a 0x5ac27b88850dda) (w 0x185433684770746 0x2c04180a2841f 0x13ac096833f0712 0x22c0b0815908b2)))) (q (q (q (w 0x22120acc2071156 0x3b40b3823d0b76 0x83c3a681590f06 0x19b430a81c10f92) (w 0x2dc20e87d30fae 0x11dc05a808d0f8a 0x56603987cb0ece 0x21dc0e0c9bd0549)) (q (w 0xe6c05242078fa6 0x1e0c3a684f70116 0x59c0b582090de6 0x17b44ba88850e72) (w 0x5643368615020a 0x2dc20e82070fae 0x26341358259016a 0x1f5423b82610fa6))) (q (q (w 0x1f2c136876704de 0x10744a4415980e6 0x1f5423b8259016e 0x1f2c136876704de) (w 0x1f4c0e0420780e6 0x56410387d710ee 0x1ef43e9826b04c2 0xe8c573874c82b3)) (q (w 0x21b412987d48383 0x1bb444e82a10502 0x1f4c0e0866f09ee 0x1f1420e80730f96) (w 0x56405b80b5011a 0x2b8205ac9e70fae 0x19241fa80350a52 0x8ac11785e10bce))))) (q (q (q (q (w 0x7062fe87c711f6 0x1784238864b0ecd 0x117c2fe86450382 0x8bc50a82a08383) (w 0x1f1c47d86030456 0x2d40e087d508de 0x23403987cb0fa6 0x260a039c7bd02b2)) (q (w 0x1454296408d8bee 0x1ce03987be816b 0x16c20acc3c9082d 0x231427d41c18736) (w 0x148c0e68a7e840f 0x234c29e420f8a3a 0xadc1f642118806 0xa361e483ec84a7))) (q (q (w 0x16d2162c8c10fa9 0x1c2c32c42c7876a 0x10ac15e83da85d7 0xd761da850a865b) (w 0x94448f440d8872 0xfc2215c2a70542 0x2a5a255c3ed0066 0x13ae115822f0446)) (q (w 0x582293c59b0cc9 0x8f2294c66503fa 0x3b429cc4b702ce 0x16e622088b48ae3) (w 0x19261da84390a09 0x38607082d107dd 0x18142cf82f70a89 0x167e0c1822a85ef)))) (q (q (q (w 0x2a42358c6051441 0x2a7418e47058c12 0x166426b86648e17 0x1d362fc8a128e7b) (w 0x1f72215c42b0455 0x182420b47838c02 0x21d613a864690e7 0x43a446c2171221)) (q (w 0x182446f48a580e2 0x230e16783f2917b 0x23162cc84e90cc9 0x15ec468c56515e1) (w 0xb1e16383b50872 0x17e430f82730c85 0x187c57d45838b06 0x23ee035810891bf))) (q (q (w 0x255e1f8836b07e5 0xfc24afc219036d 0x19408949759556 0x198a05bc0b71307) (w 0x254212ac25504a2 0x13420a42cd859a 0xc0c20949518822 0x268e02584168607)) (q (w 0x6da4eec3b30a19 0x17fc46149df80b6 0x278e2fd8a769187 0x26aa4f3c3c9086a) (w 0xf2421b85fb01ae 0x27e6455829c9357 0xfc24fec05d0221 0x42222dc45b08aa)))))) (q (q (q (q (q (w 0x110c4d94a0d81ba 0x2856136859e9427 0x23ca50cc2170b69 0x51c3b64a1d84de) (w 0x15d416c80d9005e 0x60c298852d06da 0xf4405e4a218c02 0x28d607980cb0446)) (q (w 0x6e40da82050349 0x6c40f982a4947f 0x23cc4c68a41840a 0x297e40a87c10306) (w 0x1fca530c5751589 0x9bc5124a5f94be 0x85c47986a7054a 0x297c3f987c1102a))) (q (q (w 0x20560f685b08f83 0x1344181c0f90605 0x297e1e688c2944b 0x1172534c5150a61) (w 0x199253bc4cd0c4a 0x25253ec3890716 0x42c01f838d013a 0xbec2a6403f82b6)) (q (w 0x1f043ed409d8c12 0x2a461e789508f83 0x1d4a54ec3d11179 0x187c3a64aab80e2) (w 0x2b1e1d385b2957b 0xbd41d382cf0661 0x2b9e53e85b095c3 0x6d2578c0d50291)))) (q (q (q (w 0x24ec1ec4b03833e 0x37421b89149617 0xa36167828c922b 0x14aa587c3cf0829) (w 0x32c3ee4b118bc6 0x33452f4b138c02 0x18e62f8863894bf 0x1b1a58ec5790a5d)) (q (w 0xcea363c5f90c3e 0x17ec1f64b2980e2 0xcc0874b2b891e 0x1c40884b2d8052) (w 0x43a598c445165f 0x15e42964aab9556 0xcfc1d48af69667 0x32c06c86e495ef))) (q (q (w 0x105418283b0966b 0x8b21d8c6090826 0x23ba59bc1830442 0x8140db48ef8402) (w 0xfa416f4b39833a 0x18142a242df8066 0x2a6e3048a9a9677 0x2cf62c986050a99)) (q (w 0x240e14182851205 0x1daa0c6c0350319 0x11bc3424b3f84f6 0xf3406886808d0b) (w 0x1a06128812c81a3 0x7845a0c249038d 0x6ba5a1c6450c82 0x6ba011c02d0046))))) (q (q (q (q (w 0xa32016c031004a 0xf3c582428d8bfe 0x1a040ad4b058c0e 0x2d1606683f28d03) (w 0x13fa5a3c6a50e31 0x111a5a4c3a302d2 0x2d2e084810d00da 0x173c471c48d11c5)) (q (w 0x1f743614b4d8bc6 0x1cba3eec05b00ca 0x234c201472f877e 0x13ea469c2e7144e) (w 0x286c3d54b4f8976 0x5bc29182b7057a 0x10d45754b5182ea 0x2d4e15e852295d7))) (q (q (w 0x1b0a5aac17502de 0x28c25abc0cb01b2 0x15ec4734b5985f6 0x1e7c50e87a296b7) (w 0xf2421a88c296bb 0x3e407986c296bf 0x1ea454d8b6195d6 0x10b421887ad0f56)) (q (w 0x8841174a9b884e 0x2ce449e8b57038e 0x85c3db80710b22 0x1ea406e88a496c7) (w 0x107421684310f56 0x2d843d44b658f3e 0x10c45b287ad0f56 0x2d863088427085a)))) (q (q (q (w 0x8ac117817b12d5 0x150c376496b8f6e 0x2d9e1b682d896cb 0x5cc2fa83bf0b91) (w 0x12d432b4b6982ea 0x1943614b6b8c2a 0x10ec086811301e6 0x10244c186c296db)) (q (w 0x10261828b5701e6 0x18e25b7cb570219 0xaf42ab8ae50e4a 0x6d40ce898c95cb) (w 0x18042cf81830fba 0x1eac2378ae50f62 0x2a6c2048b6f086e 0x1edc5b687af0ce2))) (q (q (w 0x1ea43d18b5d0f72 0x1e7c1828b5705f6 0x14c42bb82d88813 0x14540c18a0f0a5a) (w 0x2d5423787b10c02 0x2d743dc85ed0f56 0x1c94441887b061a 0x129c50a87b09537)) (q (w 0x24544ab8b51089e 0x2a6c30180dd086e 0x1e8c5ae87b90bda 0x13c4392887b0f3e) (w 0x11bc50787b0942b 0x10dc36187ab16aa 0x106c20880f901e6 0x2d743dc85ed142a))))))) (q (q (q (q (q (q (w 0x220c43d86090812 0x21bc3dd4a0f8e4a 0x10443c084ad09a6 0x2d743dc843b11c2) (w 0x238450787ae91c3 0x1c8c44e84090c12 0x134c571896291c3 0x19ac33887bb0f5e)) (q (w 0x1e8c5ae87b90f6e 0x37407c8b6c941f 0x10c43d584170f5e 0x23843088639083a) (w 0x283c5ae87b90bda 0x238630484090f3e 0x67c3eecb570fb9 0x28c430081830372))) (q (q (w 0x23842ab87b1042e 0x102620487a30f3e 0x3e40798b1f0d85 0x10243d4843d117a) (w 0x24741ca80108813 0x2d5c07c805d0826 0x152c0fb898d045e 0x1e8c30487b70a8a)) (q (w 0xf3c2f185e70ba2 0x1b0e17d843d0812 0x6c4118819f16ad 0x1ec43cf82170306) (w 0x1b0c3d4842f15ca 0x192c3d5876508fa 0x10242e885e70792 0x1e8c5ae87b9141e)))) (q (q (q (w 0x263459b81c68813 0x14b40ce85790d87 0x180428a81830362 0x155c3d8879f042e) (w 0x1b0a470c7a30f6e 0x85c2bc81b1033a 0x60c29687a30f6e 0x284a361c5150c02)) (q (w 0x108c3d5891d81ba 0x2d8c59c898c941f 0x28563d187b700e2 0x3543d589c50ec9) (w 0x2d743dc80bf01ba 0x28c61e68ab88ecb 0x1e8c3db898d12d5 0x165c2d6496b8f3e))) (q (q (w 0x15a43d5860312d6 0x1ee42f68a3316aa 0x1e8c10b88e116ba 0x25ae3cf86c30f62) (w 0x1eec2c986a71309 0x2d743dc87b70cd6 0x1e7c36187a3042e 0x21ec3b2896a9537)) (q (w 0x2a6c308872511ae 0x1ee42f6842911c2 0x1d9620487ad16ba 0x1e02470c5931309) (w 0x23843dd8b2113f2 0x2ce4301898d0f56 0x1edc50a82170d86 0x10243d68b5d0f72))))) (q (q (q (q (w 0x1d943d48071127a 0x2cda204c79f0f46 0x1f72361c60104c2 0x23bc0dc860100b6) (w 0x1e8c3db81830d86 0x27044c647658f3e 0x2d823c0c9630d4e 0x2d743dc85ed0ce2)) (q (w 0x1ecc3b287b10aa2 0x10a43d447dd8812 0x1edc3c04963941e 0x258c3cf47a38f46) (w 0x1e8c3dd866b0c22 0x1ecc3b287b10aa2 0x2d743dc85ed0812 0x44c07c8b568f6f))) (q (q (w 0x19ac308841d0222 0x1ec42a887a30f76 0x17b420487b30eca 0x1edc3d68b5d0f72) (w 0x16c5ab8b6c8f47 0x1ebc3db87ad0f46 0x17223cfc79f0fba 0x1acc34186170782)) (q (w 0x26c43d582bd05de 0x1e94002817307f2 0xadc519856b0f6a 0x5bc392887b0a46) (w 0xe045ae87b90bda 0x1c8c38385410a7e 0x1ec42a881750f3e 0x5c420487b30eca)))) (q (q (q (w 0x185c45c82f0800b 0x1ed43d281bb0c2a 0x1c9443d8a330ad6 0xe045ae87b90bda) (w 0x1c8c38385410a7e 0x1ec42a881750f3e 0x5c420487b30eca 0x1eac2218a1a8377)) (q (w 0x6ec2e48b69077a 0x143d682e70f52 0x1c1c2918541056e 0x1e7c392872310f6) (w 0x1ecc3b287b10aa2 0x2d743dc85ed0812 0x5d40b7817302e2 0x166456340058f42))) (q (q (w 0x5c622288f482df 0x111a0b9c4451365 0x5d6086810900e2 0x291a0ddc4db0a0d) (w 0x80c4e142ef8b36 0x14fe1c4850c8813 0x16d22a0c0f31539 0x142a2b5c57b0766)) (q (w 0x9d449146b38772 0x144e15685128ecb 0xd4235ac2ad0d69 0xdac16f4351855a) (w 0x1e7e06e8b3485bf 0x297a146c4350519 0x180c48a47a18886 0x1e9621f8b4c8f47)))))) (q (q (q (q (q (w 0x2a7a2a0c43d0a81 0x154451d47a98c06 0x1eb62fc8a608f57 0x2b823d7c26d15e1) (w 0x180459b47b1886a 0x1c8624387208f67 0x2b0a3dac61f0f85 0xd2c57b47b78c06)) (q (w 0x1ee63368b6a8697 0x74a397c4210e5d 0x17dc38041d38012 0x1eee2fa8a868e03) (w 0x2bf23e1c5f71541 0x17b449d47dd8c06 0x1c9e2dd87269173 0x2b3a47ac5cb1531))) (q (q (w 0x17b458649158bfa 0x258e2178ae49277 0x15262a485d70a99 0x1cba2a6c3cd0f6d) (w 0x17c0e9472f8bee 0x1ede23c87ba83a7 0x24aa3ddc3570f85 0x108c58447c38be2)) (q (w 0x25ae3038ac89257 0x2bb24d9c6711275 0x2b5a4e0c3370066 0x38c14549c38026) (w 0x1ad2071c5fb093a 0x7a412286a10b12 0x18c44368657039e 0x172435587450d5a)))) (q (q (q (w 0x21c436c896f1106 0x1f0410f80eb015a 0x2b600283bf0bea 0x73c0f482450d41) (w 0x1ab4318886d0cae 0x1b644b788830e8a 0x19cc17480ef0802 0x143e0868d0d1e)) (q (w 0x73c12286a28517 0x1d14356863110da 0x1436c896f1106 0x18c40e786a08d1f) (w 0x1c743a087310abe 0x8fc12282850b92 0x4dc36046a1800a 0x220c356833d018a))) (q (q (w 0x1a8432d87410e8a 0xff417182e706a2 0x19e433e867f0d1e 0x1414587c101de) (w 0x9141428b16826f 0x1ab4318886d039e 0x1b644b788830e8a 0x17d4056813710e2)) (q (w 0xafc15e8421077e 0x1c72056c0050572 0x3ac11f867f06a2 0xffc43682e905ce) (w 0x1f0443f889d07fa 0x2b41ee4137800a 0x4dc39886cd0c6a 0x10842fa82bd057e))))) (q (q (q (q (w 0x73c5a340ad877e 0xb8c1738245050a 0x195c2af86310c6a 0x227439c83fd10da) (w 0xf6436686d510fe 0xefc21085f5015a 0x259c1ec40ad800a 0x4de1df8421057a)) (q (w 0x84e2be82130b69 0xa2e310848b1231 0x191a1a8c5170bd1 0x16c159436d86da) (w 0x10862f380270ea6 0x14f628882e70a79 0x157e421866f10a5 0x1a3e2be82790c8d))) (q (q (w 0x1a861da843f0a09 0x1a8e07c80f30de9 0x1ab63088b150a01 0x1ad6007800901cd) (w 0x132634186e90991 0x2ba2360c2e70801 0xc941f846e981ca 0x106a192c6e907ea)) (q (w 0xf62374c607079e 0x220c46b84791312 0x19cc34680c48ea7 0x3cc50b4673800a) (w 0x259e22081129233 0x1e2c2f9847715a9 0x20a43b7882b1042 0x283e1d186ac9313)))) (q (q (q (w 0x6ba50ac29b0371 0x158c4c688ef03ee 0x8ac50a893e942f 0x285606e80650302) (w 0xd3415784a707e9 0x85c0d74a338682 0x179c1118a330096 0x9b413786030462)) (q (w 0x297e16d83f49477 0x1e04315834308a6 0x98413786030ace 0x12ec25b88408acf) (w 0x1e3c25a879c8c57 0x85c4ef478f8c56 0x2132543c04b14c3 0x155c2aa884f033a))) (q (q (w 0x1e040b38988909f 0x213c413876f1313 0x9bc12c83a1036e 0x1e2a427c26d04c2) (w 0x964413876f1312 0x1e024c4c26d04de 0x18ae31584b7107a 0x26343968b390ef1)) (q (w 0x1dce136877b0ee6 0x1dcc0b384771365 0x1e72315c6710c56 0x1e6423b87811292) (w 0x9b412c862b0ec6 0x2ce430583508c57 0x9bc42f89d10f02 0x2064427862a86a3)))))))) (q (q (q (q (q (q (q (w 0x159c1a8898904de 0x2a1c51980f1042e 0x9bc21b841d0c06 0x28ec11380e904da) (w 0x37450a8443020a 0xf3454382b2844f 0x1cb2113ca15044e 0x215c338878f0bda)) (q (w 0x27443308827107a 0x153c100829b11de 0x3d4025804d035e 0x17842f38a171466) (w 0x60c1188a230bb6 0x3a408282271626 0x110c50a80dd0c06 0x9b4130826f086e))) (q (q (w 0x28cc02d8108844f 0x60c11885e706a3 0x285406e86031626 0x159e113826d04de) (w 0x8c42f3822306a1 0x9bc50a80dd0c06 0x1084084435184da 0xb6c25383f5079a)) (q (w 0x3743018345069e 0xd16136826f0886 0x4ac1a1845514bd 0x28321a1c3cd01a2) (w 0x180c1a1460b844e 0x180c2108a328687 0x29141a1442181ba 0x23bc305805b0842)))) (q (q (q (w 0x89c2b38351068a 0x9ac137826104da 0x23cc2218a1501ba 0x131c1438940844f) (w 0x23bc153434381da 0x374301822f0442 0x282a1a2c227108e 0x6ba1a8c4c7050e)) (q (w 0x60c42145678336 0x212c1a885570362 0x1074152887703e6 0x10dc41d8443103e) (w 0x9bc424898d04d6 0x211c1a2826111de 0x2912305c2270f22 0x182c13088ef04d6))) (q (q (w 0x89e1138847068a 0xd1607a80f10df5 0x1082305cb130a99 0x9bc50a81b713be) (w 0x44a210c18304da 0x1c42a6462b835a 0x18ac0c181b70842 0x71a210c0dd044e)) (q (w 0xd3c02d88ef0ace 0x179c11189751466 0x9ac137826104da 0x374301822b0462) (w 0x44a1a7c227142a 0xd3c11380dd0352 0xfcc53082ae8353 0x180c11785e70446))))) (q (q (q (q (w 0x6a41138a1501ba 0x18ae2138a00844f 0xd3c0d48421044d 0x1d2c0b587628353) (w 0x59c0b48748844f 0x14fc2834227844e 0x3ac0778672869f 0xecc24a85088843)) (q (w 0x1d262198b2a8a7f 0x2d02048c2950121 0x51c0a481f903be 0x104a0a3c15d02b6) (w 0x104a3b9c04b009e 0x272a020c041008a 0xfd23bdc60905f6 0x13ea3ccc5cf0bc6))) (q (q (w 0x16221abc4ff06ae 0x140034589800a 0x19fe002867e800f 0x19f233cc0050cf1) (w 0x14352467d800a 0x6f600281bc8d4b 0x1c52002c0051205 0x36c15847158cf2)) (q (w 0x20a41d1875e904f 0x15ec1d785aa907b 0x213e33f833c908f 0x128a1b6c36b06d9) (w 0x215e32186470c42 0x6c2177c2ef133d 0xff242fc1b7004e 0x10ec28649038852)))) (q (q (q (w 0x262635485489283 0x26ce07c80410215 0x272e1d883090825 0x240e26182e31205) (w 0x18240cf83050a95 0x2ae05586729403 0x1fd440e842f1059 0x20b615c884e903b)) (q (w 0xb6401480330225 0x36c22183ee941b 0x85c3e94a1585a2 0x285e02283068fa7) (w 0x8bc27585e71435 0x28ce30180dd0b82 0xaae36286af0555 0x2b251dc6710f85))) (q (q (w 0x44a056c615096a 0x18c252fc111015e 0x1c62530c6150cd6 0x34c08447198d4a) (w 0x2a6606682b0950f 0x43a4f0c04b13c1 0x201254dc0f3019a 0x2c415847d38fa6)) (q (w 0x32415840b18066 0x1d22402c10b01a6 0xf2425547498792 0x147a54ec48f0bf6) (w 0x6d20e5c1cb039e 0x68a54fc0650302 0x3bc4ff41a385ce 0x3dc20942ed85da)))))) (q (q (q (q (q (w 0x172c2ed822c93ff 0x268e02789a29543 0x68e43f87070345 0x16b255cc6150c65) (w 0x15863e985610ac6 0x13da2b1c4630b11 0x23ac18c47d3896a 0x12418448eb8a3a)) (q (w 0x2b0e23789628093 0x23a2388c1bd0e21 0xefc3a948e98bf6 0x2b1e01483ee8ea7) (w 0x5d2564c0711485 0x1945434acf81aa 0x2b5e03680a4950f 0x43a176c19705d9))) (q (q (w 0x10f44524ae181b6 0x2b960b5899c95c7 0xf6246ac2bd11a9 0x29e2547c2c3151e) (w 0x9bc59f4ae989b2 0x2bde3358af495e3 0xa8e151827114a5 0x130c30a87530679)) (q (w 0xed41984a53897a 0x20240dd878695fb 0x9b40ed41bb91ca 0x15d42da41db81aa) (w 0xafc171884e9613 0x19144b882a0961b 0x11a423d884e92e3 0xc84472484f8186)))) (q (q (q (w 0x1ff428485070736 0x2c5e15c833c962b 0x196a59ac66b100d 0x2cea59bc61d048a) (w 0x144a59fc5930a2a 0x144e17182e70d3e 0xf620ddc1bb0ff9 0x2a9c4274b17962e)) (q (w 0x2122553c2bd011a 0x2d0642587e51182 0x2a9e1df82e3154d 0x1b1e40386c70ffd) (w 0x2c3615c82e91619 0x10021aec44506b9 0x145455a4b4781d6 0x3044274b4d8c0a))) (q (q (w 0x18142d0895c909f 0x2304459880112c2 0xa825a8c5610bfa 0x14aa5aac561139a) (w 0x229c2fc8b578a2a 0x21da5aec7e70fd2 0x15840e348778ac2 0x24e62b08938838f)) (q (w 0x2612455c5611155 0x158413b49858ac2 0x26362b0898c84ef 0x25fa131c56104c5) (w 0x1584449497f8ac2 0x23262b088c89127 0x291248fc561123d 0x15845234a458ac2))))) (q (q (q (q (w 0x25862b08960948f 0x3252cc56114b1 0x15840eb400d8ac2 0x298e2b08a6283af) (w 0x4a008c5610021 0x15843d340138ac2 0x25ae2b0896a8f4f 0x2b6248ac5611229)) (q (w 0x158455d4ad98ac2 0x1f762b087dc9577 0x26f24e6c5611399 0x15843c049bd8ac2) (w 0x27d62b089f48f03 0x2ac2307c5610c1d 0x15842154ab18ac2 0x2d0e2b08b428857))) (q (q (w 0x51a477c56111dd 0x15844fc41478ac2 0x270e2b089c293f3 0x2622470c56111c1) (w 0x158435449898ac2 0xbbe2b082ee8d53 0x17c423786711615 0xa940f8898c8ac3)) (q (w 0x7c64e6866516aa 0x42447280e90d81 0xc7c47249cd8226 0x2c2e084810d00a2) (w 0x1bf251dc46f1475 0xd744c34b55801a 0x1ff40ed877496c3 0x6f412f41db8fca)))) (q (q (q (w 0x2d8e13682a084bf 0x1b9a5a0cb410ff9 0x166c4c64b698196 0x2d8e1488b6296d7) (w 0x2db6403879b0efa 0x1e125b7c26d11e5 0x1cc5b8c2171222 0x2025bac78116e7)) (q (w 0xebc1db820504ee 0xcd411581b903be 0x1b9c1708181006e 0x3a407880f50802) (w 0xefc1fc83d502ea 0x1c405f84f10f0e 0x17c4308872310fe 0x25e43ec87bf0846))) (q (q (w 0x2a8c2b08a3b056e 0x201c28c8423077e 0x164c29e88008103 0x176c39445618b0e) (w 0x8ac126865f0b96 0xa5414981c702f6 0x1b3438385610cca 0xefc0b987f7011a)) (q (w 0x1f64126c7bf0846 0x1e1c3fe84ad017e 0x1b9c02d81b88e53 0x9340bd80cb01b2) (w 0xa4c0e3820d0fb2 0x1fdc2b08665052a 0xf74366870706ba 0x1e1c04087fd0e52))))))) (q (q (q (q (q (q (w 0x17c41df8b750f7e 0x2912040c4ad0846 0x1f5c394c2170d4e 0x2043ce88090fe2) (w 0x26145b5829e8103 0x85c038893d10ee 0xa9c13588769477 0x21dc1504b6b854a)) (q (w 0x2dac100820b131a 0xa9c138887696d7 0x2dde10b8b75854a 0x22dc3604b798eea) (w 0x1f7c3f483d901da 0x108c2f883bf16c2 0x21dc0f0880f116f 0xa9415382170a32))) (q (q (w 0x2fc0b987e5042e 0x15a44074b7b8fca 0x2d8445b83e116fb 0xf7436a87390a32) (w 0x9641df84230be2 0x2dec10b835d054e 0x1fbc25b84ad0fca 0xf86040878100e6)) (q (w 0xa944c681fb1309 0x146410b88f30d4e 0xf843f886d58fae 0x1ce603889da87c3) (w 0xf643fb88e5056e 0x2cf245bc7fd011a 0x225c1708801033e 0x2cf63fb80ed113e)))) (q (q (q (w 0xb84400860515b5 0x1584076889f0d82 0x22dc366887f0e0e 0x17c41df81730fee) (w 0x227e3fe87bf0846 0x1b3443f835d1679 0x32c06c83dd0dce 0x17c41df889f017e)) (q (w 0x1f643fe87bf0846 0x20425b83e11012 0x18045144081895a 0x445aa43e18306) (w 0x21da514c013113f 0x2b6e15082a70416 0xf82599c17f1665 0xe5c3304b3d856e))) (q (q (w 0x57c12b80f50bb6 0x23bc4c0811d02ba 0xa7410082150416 0x16c0d242578522) (w 0x15e40dc81b1101e 0x85c3f3887702fe 0x5fc58e428f851e 0x60c520898c872f)) (q (w 0x85c15387f1163b 0xa3c1524b6190a6 0x2d845bdcb6b042e 0x197a5b0c08100e6) (w 0x9dc2ed85e10b36 0x18042cf876d0462 0x1940dc4b7f8306 0x16942964b8185b2))))) (q (q (q (q (w 0x92433186650bae 0x8340e389810f66 0x16c0da81b90336 0x18045bf80d90dce) (w 0x1f645bfcb130306 0x2d843df87ff1012 0xa72040c4ad0102 0x23ba5b0c8ab11de)) (q (w 0x1e144888adb04ca 0x9bc4fa890a9223 0x1b225b9cb731707 0xa92364c00d0026) (w 0x9cc132887711de 0x2040398b8595b6 0x1f5c50e87f0970f 0x29625c3c081170e))) (q (q (w 0xa542934afb95f6 0x8bc5c4c9610a4f 0x187c5578afb0bb6 0x1f644048b8b8bfa) (w 0x144428f4b8d817e 0x1d342b481770ffe 0x17f430f88e71542 0x232457d88011712)) (q (w 0x1b4c38187d9155e 0x17c41df8b8d07ba 0x1e1c404861f0846 0x232614a81c68a3f) (w 0x20425684b70a3d 0x8844084aa1970e 0x237c52c4afb8bb6 0x8ac2ed8afb02f6)))) (q (q (q (w 0x1ffa46fc5fd045e 0x60c0748b8d8e5e 0x8c4400816102ee 0x19942ed860503fa) (w 0x2e3e2fe82951236 0x5dc0c18b8d1001 0x204407682310c0a 0x25845c7878715f6)) (q (w 0x5cc3fb88df04d2 0x1ff43df84ad0bfa 0x5825c6c7d9017e 0x23e07a808f0d02) (w 0x1ffc292835d12f1 0x2bec11681770306 0x15a453c86e7011e 0x120c24980cb01b2))) (q (q (w 0x17c432288df11ce 0x187c24b85fd0f7e 0x4b424181ba811f 0x57c07480f1112e) (w 0x18140fe880102c2 0x53414a891b0cca 0x42096c7fd1012 0x141c37383a50906)) (q (w 0x1c3c58f8a5f0a16 0xb9c3fb88e500e2 0x3b430284011002 0x258409687871022) (w 0x12b424b808f04d2 0x21fc3fe861f0f7e 0xf7436987030d9a 0x2e1c4048aa1171a)))))) (q (q (q (q (q (w 0xefc21185f10102 0x19a2040cb870fb2 0x23e2f08221120a 0x14ba096c4451591) (w 0xba420041bb8aea 0xe96222873883fb 0x176c57d82951235 0x17f42cf823112c2)) (q (w 0xa5429444978306 0x7f607781fc8a53 0x1bac06f826d100d 0x1df40ba80f101ea) (w 0x2fc1fc879b0faa 0x230455b876a8d03 0x117c1ea86810e1f 0x11c423784b709e2))) (q (q (w 0x222c01146818102 0xa54048815f03de 0xdc13b814100f2 0x1bac032818101be) (w 0x3540ba80f101ea 0x1c3c3cd87d50efa 0x235c1df83df056e 0x12b4278846f0e4a)) (q (w 0x17c430883d507f2 0x108c22f84b709ea 0x22fa011c08108e2 0x1a0401140379712) (w 0x1e63878b6c8047 0x1f5442481731051 0x132423c80788123 0x1f04040844b08be)))) (q (q (q (w 0x9b412b41418046 0x7be3e587910ffa 0x1e2a12bc1f10f7d 0x1ffa14ac7f716c6) (w 0x1e0400e852516fe 0x100430884210c5e 0x1afc43d887f0e56 0xf5c18c86b90d6e)) (q (w 0x95c0b982950c5a 0x17c421181ef01aa 0x9b421543d7877e 0x2c2a210c0d50f5e) (w 0x21fc35f840101d2 0x275a27ac7230e56 0x10845bf897912d2 0x95c0b9829507ae))) (q (q (w 0x108c1df80d503de 0x1daa0f7c62d08be 0x7bc3b3825796d6 0xa560ba87ca83df) (w 0xdec1bf84ad03dd 0x20422f814100f2 0x1efa03cc7c10046 0xaf45bd4141858a)) (q (w 0x265404888070632 0x1ffa0f7c4230dba 0x23045a88497115a 0x50436e870d03de) (w 0x7c60f8880683df 0x19143c3852912c1 0x7c430f85fd1182 0xefc0f7840101d2))))) (q (q (w 0x2dac40341ef8846 0x258407a852883e3 0x230432287870dce 0x3640f8861f0bfa) (w 0xe0c0a081ef0196 0x11ec264837f06f6 0x117c256807908fa 0x1f0401180810896)) (w 0x1f2c5bc87fc80f3 0x50423e8b408283 0x506011808108be 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,314468809833471633322033012780),(3,1769950938648330244),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(16,124521868339641412000743429),(17,631404128577929436437452349525),(22,792726454291046533),(27,9408979010358152175775),(31,67103352923391505353326740),(32,999917878961578119),(36,1035941177416278159),(44,7674750854955969683591),(49,7969916788280344584325),(57,168),(59,126035128835749417312296977),(60,5172462621310471761797101877108766),(62,8117414164280441471109),(64,4649047933169030586453),(70,102762421323925919114084425),(71,77078097798420458015973548),(72,1134988478280106056),(74,67102983763327300746215558),(78,1071983719337238694),(85,2435096331165020241924),(86,316951038063953033025089609801),(88,896324638145159302),(90,1099008066954502308),(91,14496727173),(93,124825428261900238447108166),(103,7969952819276588228755),(104,959366236768223379),(111,846776247090651269),(112,8117540287063193264261),(113,139102516584605),(126,8191327264457543114887),(129,945899833764012802368588152894),(143,1139531116677685405),(145,9224371956933029240979),(150,123708548628649),(155,2353017036080536666313911580565512),(160,631417126559731224849223966805),(163,67103500272163014149587092),(172,9076770979996407218326),(183,140201625723056),(184,15101296841),(185,123708548391060),(186,8265105231901711581332),(188,160531650748420),(195,2596435662792178415199233025638431),(196,1099004218327867565),(198,887308094182588581),(199,959370086871089300),(204,1324114368627269638),(209,1022569908321500267456127115302),(212,1008923427472842921),(221,139103590449316),(222,1751958533056086060),(224,130857722839121),(225,1071976571437711533),(227,12483674284),(229,107598678058756990325727277),(233,8523422693281852891271),(235,9335151500565008490670),(236,623995531359238162279860240532),(237,8412724224885640658972),(248,1148556455592665212),(254,12617969311018801242119),(259,2596462902913208890840510437507104),(263,484582695882368074248633490742018696577090),(264,2231322579063310946033274303594518),(265,139102180974737),(275,711654512695975969),(277,103366241058964),(282,139101174407316),(286,2596388618048186536256528225402902),(291,126035017979635242799349786),(294,2843651303832854849020592194053415212392570965),(297,9003002018649834405957),(298,1148553159809392795),(299,1148517422124466204),(303,3910984495092619116572),(305,106115557081245),(315,103915996954781),(325,139102919237789),(326,1031445275377049801),(327,9408708777335395262564),(330,8265105231900436496480),(337,77078097798422107887231133),(341,2150187984958800258232302042628102),(343,108311694327940),(344,109411205955716),(345,116008275722372),(346,124804368744580),(349,107599010100150317097787465),(355,626466576952123676612821041328),(358,972890232943870085),(364,954875284611965060),(365,1026932878649892996),(366,1026937276696404133),(367,125359158239381),(373,13245338775502938030142),(374,108211478896886720471162887),(375,9408979023550479843517),(376,1648386740299874350),(377,12027736550504854511622),(379,1148544913740783817),(385,999917878962151559),(387,963883583378350214),(388,1035941177416278150),(389,1035945575865442438),(402,604181237950603220591672991878),(406,102762421346446116274118676),(414,15053020595190753755202),(416,112709740839044),(417,115465033922674080715825183),(418,1008893737839919200),(419,113809252466820),(421,1148556458747240655),(422,120406322233476),(423,123709823844559),(424,4686036001856158359583),(427,106390194929471083827011616),(430,15101313225),(432,1144039663100477545),(438,139101979844796),(444,13208337187768711651407),(459,125907236135081),(464,1026930676807311390),(466,123708548612265),(472,8523395679932774531204),(493,12544200349672429617172),(496,1031432078955454612),(497,7822230220958086635652),(503,990910679573102740),(507,1148557009039884501),(516,7674633757517367353480),(518,123709958054089),(521,999917878962077846),(524,1013428127551529110),(528,120959232549021),(533,869298094323490964),(550,126941712488478997090025498),(557,9002997515050206584980),(560,102762974748767778006278212),(562,871548477969045275582340005917),(575,1026937276695650388),(587,631425893043243255935368765588),(594,1135030266232471708),(597,9003002018649834406021),(608,118757189099653),(618,8302007728899599098006),(629,9002898420463094104198),(634,62643763890469748873267074070343188550),(638,2596462903819903255551481781420063),(649,2150183035919168982243682177048642),(651,15436906723),(655,5131999333134403715534429599997982),(656,107598714970261185723138084),(659,140202632143007),(660,1148539962515513494),(663,129757741613220),(666,7121298999746523095177),(668,2596388617443576047990272132620310),(670,108202919607636520111628361),(671,123709957972125),(672,127008023060627),(673,1022577162761974260759985315922),(676,130857387475110),(678,8412688192242479177875),(687,1144039664711114852),(688,886442145967741124980664623177),(689,21104030009139818081447655068085469228),(690,972891882211819653),(691,6494042136800291520647),(693,139103322087600),(696,316941969902780279295687516189),(697,1639378441399271468),(703,38388006895682650980876319),(705,1148557008569901229),(706,1135037413527748780),(708,314470321470415540720478142508),(711,1648378493358686254),(712,1040442026653720711),(719,1031427680908943508),(721,950370032092782724),(732,1013430876733325493),(736,14496727175),(738,2109625641027444646753116438708246),(740,15385134060406556999730),(773,7969952816526467080339),(774,118761685508244),(775,140203236270257),(780,114852675792886372512522269),(788,74357940935341590908985522),(789,316947712743185842798569603094),(796,1693423835615502409),(803,139104060407996),(804,1013431976714756297),(805,1098984424098644125),(810,174245343403954335408128412159541938225174),(818,140203706269886),(819,9298185943824139460677),(825,2435096330065307287556),(826,56497301374353818056886856690868830228),(827,14352044320389790793794),(828,1787965337157812228),(829,106115489980583),(830,1823994134176776196),(831,1842008532686258180),(833,14499618272979467206722),(834,8458081755156015568616188358983740),(835,3547447),(836,38386973832971928157290518),(839,139102986346669),(840,3547421),(841,16783410208714565355257269412828520470),(842,3547423),(847,14942340130748496445506),(848,1013431976714739913),(849,1144032512986611838),(850,1842030525603495980),(851,12953493677),(852,1040433780048076967),(853,126035018123768025208995866),(854,316947712743185841699125067808),(855,3252551),(856,140204511650014),(857,123709958062225),(858,954862087519248519),(861,3449161),(862,4624864790042947868980823759962120),(863,3514697),(864,103366958002694580072947734),(865,1031430430090764457),(866,14610298737421724516418),(867,1148538864144449636),(868,981897982156013702),(869,1026900988382969956),(871,8458230324885248585012813404741700),(872,125908041703600),(874,9372081002665569402981),(875,13208364209916567396390),(877,38690238382108756685332500),(879,13872528067960473583689),(881,900800198816596040),(882,954843394345042004),(883,105562915258500),(884,9408839397120100843670),(885,1134987379439861884),(889,3514721),(890,1143994578694602878),(892,1035908187637710950),(893,1008886589873487968),(894,98965845491844),(896,1032474637598514425730978979908),(897,3481957),(898,1071983720075550921),(899,3383655),(901,113945095817803035383988232),(902,3481959),(903,1148557007965823004),(904,1643872141999194156),(906,1652857348336697348),(907,1819515279198765102),(908,33551602663459632861003820),(909,14496743557),(910,15237560107816880586802),(911,657604719426961424),(912,1139531116745236680),(915,38690238382111505666170940),(916,106115020169375),(918,38689906336215678711308310),(919,31133566489239492302766102),(921,1139544861513105572),(922,8449581680390435315848),(926,140202833731774),(927,9408852906269715611798),(932,1139534415213011140),(934,139105000005820),(937,8458081755156237015113465927999565),(946,139101979811997),(950,76170776109298042581254292),(953,999917878961823879),(957,8523409192380991725769),(960,17114341557),(961,1031423831812767891),(964,711649014467035166),(967,1144031963700273247),(972,1022438075987951764),(975,99515802632276),(976,125908377215123),(977,120960709206197),(978,1022440824767094985),(979,1148541615004549255),(980,8117535783463230546077),(981,1612345298226036774),(982,139103590383803),(984,1031442526463713481),(985,1031427681311695017),(986,9408969986663605567636),(987,126035128849273411341033549),(988,14093884498193632993367),(989,126034354072504369630814285),(992,67),(993,4722834907814265790484),(1001,871548477969045276132096270416),(1006,959366238379032733),(1014,1013432525396541470),(1018,116561655046231),(1026,7969889742490103251078),(1029,15302557813),(1030,1035937877538299975),(1031,140203572125872),(1032,77078356160941473930887326),(1033,1540282755446382623),(1034,1071986467646464175),(1035,118757927297159),(1036,16913301621),(1038,117661972889689),(1043,959376132037296262),(1046,17614096571487847391846150224063021060),(1050,7822288781492372094992),(1054,9298059812248247607377),(1059,139104194502857),(1063,262471398990104467994314973190),(1067,626471413061271037147977580700),(1071,96768366002309),(1074,116561655111769),(1075,103366958043230825345597513),(1076,123159665180761),(1077,123159665344601),(1078,14093889002893778599998),(1079,14093889002893778599967),(1080,12617996333166656921622),(1081,8523368657784919343254),(1082,1139540462862344349),(1083,140200686117036),(1084,14093889002891698135102),(1085,3416421),(1086,9408812373322977894598),(1087,3383639),(1088,1720444885033295903),(1089,3416445),(1090,21270183535851542438757256940415844384),(1091,21270183535851542844599138460688384080),(1092,21270183535851542844599138460688384032),(1093,113260906021007),(1094,140200685936799),(1095,140203706269907),(1096,1013431976714764495),(1097,12953551007),(1098,12617996333166656643094),(1100,9408839395470833500310),(1101,1148536666665402527),(1102,3383679),(1103,981897982156112018),(1104,135802303979668),(1105,73752444949314405024301189),(1106,972888031773245588),(1107,130304208502884),(1108,1139546511787262172),(1109,106115691282591),(1110,13208364209916567396422),(1111,119309091897416),(1112,1724949033812557912),(1113,1148557009576755388),(1114,990910679573217461),(1115,56496084461961621573035254133130174546),(1116,1535797850066976856),(1117,1013431976714764489),(1118,8523368657784919367830),(1119,1148557007965880501),(1120,1148557007965921461),(1121,8449581680390569533588),(1122,140201625632927),(1123,3468379745758919294996),(1124,1148522920823586975),(1125,119303454752840),(1126,65288635762665729982890014),(1127,119303454769224),(1128,68916741666351189388239046),(1129,255046176938117856474140295190),(1130,881448370657337257603008897060),(1131,3416405),(1132,21270000932261458332952081026183856148),(1133,119309897203784),(1134,13023824702788267032646),(1136,9408974511706863960236),(1137,73752777004220180550230217),(1138,119309897302088),(1139,1148557009576886460),(1140,9335043411426850447508),(1141,19275996696640531701773554442528407620),(1142,9999908892),(1143,106115355779241),(1144,8117540287063462060180),(1145,12953551017),(1146,9335165015761937146024),(1147,977366887489404956),(1148,9335178535359059820653),(1149,92918800089233),(1150,109961162686536),(1151,16980549716),(1152,139647976980564),(1153,12618144951404268740681),(1155,1148557009240989885),(1156,1098995419684708499),(1157,106115624304809),(1158,968384434159108228),(1159,846776247359185044),(1160,9408978994412549120030),(1161,9076901584935490994326),(1162,1139548157161939118),(1163,896309245586243719),(1164,118761685688467),(1165,1148557009710989502),(1166,117111478722729),(1167,105015844151461),(1168,139102986543292),(1169,139101979771037),(1170,106114214822024),(1171,1031430429688012936),(1172,3449209),(1173,3468402264857574031380),(1174,14093889002891899527230),(1175,9335052421375286984858),(1176,9335065933273479381197),(1177,1148541614534819999),(1178,1040428282288341127),(1179,130855844028613),(1180,1013428677374435525),(1181,316950432826279975714548285472),(1182,869294245496037512),(1183,12953567401),(1184,123709823836368),(1185,130853494923400),(1186,106114214838408),(1187,139101174366365),(1188,4686036001856426803260),(1189,74357940935342691024781490),(1190,114856107175521057925709940),(1191,118760745967749),(1192,9076798002144061571207),(1193,274854729019115366590001463342),(1194,3449175),(1195,9002984002601856114836),(1196,21269757543346214365297005674463756296),(1197,21269757543346214365297005674597974024),(1198,1148557009711120606),(1199,92919873806472),(1200,139100905971886),(1201,54708616267050324733894729),(1202,21270183535851542438748247541600976928),(1203,123709353525384),(1205,9408979010357816631455),(1206,68457858523278484139324468274462752804),(1207,3514711),(1208,7748506940007408937549851574394974),(1209,76473634987712128990462130),(1210,5111771402567281864138860839272596),(1211,2596388618048186536256528225714208),(1212,1026930679088848965),(1213,12617996333166656921670),(1214,15973613741),(1215,1135037963283595468),(1216,140204578291884),(1217,118758598410373),(1218,1135037963283333292),(1219,1026930678283542597),(1220,8781690619463803961513),(1221,114856697196610189892943964),(1222,106115557138606),(1223,130857723207885),(1224,864795044452089884),(1225,117658348609669),(1226,3481929),(1227,8117414155483744444549),(1228,1139536614974136484),(1229,841834289141892124979080306756),(1230,106390194929471083625316381),(1231,1148557009711120574),(1232,1031448573777313925),(1233,9076770979996205637767),(1234,63475173286816934754680979),(1235,9408947493956987871391),(1236,114360551874702),(1237,139102651064477),(1238,102764192319445585512538194),(1239,9932300297),(1240,118211795779765),(1241,999917878961668231),(1242,9002984003701568995476),(1243,1148541614803321039),(1244,15973589168),(1245,1026918033095172228),(1246,12953534641),(1247,959382732328190084),(1248,68916741666347340694462600),(1249,981897982156251301),(1250,12544348967910376710164),(1251,8302003217603390636168),(1252,841868142127126952721036943380),(1253,549710667369995835210221011076),(1254,6937059498159230175068393749274706),(1255,2596435662792178424206432145768477),(1256,869298644079460476),(1257,123709958062287),(1258,102762421305909871135719444),(1259,841868142865338989790855053332),(1260,2231322579062941979623303044972566),(1261,1013428676904648840),(1262,123709823844557),(1263,96768366002311),(1264,14496882823),(1265,9335025395928628043977),(1266,14093889002893778542623),(1267,1139528917520589001),(1268,123709555400911),(1269,1013430327178879133),(1270,9372081014208897974367),(1271,6896645719727638112269359454502980),(1272,103366241058973),(1273,106115624198311),(1274,1148557006153965749),(1275,1130537659036631188),(1276,869298093988085919),(1277,15302295669),(1278,118760745910407),(1279,999917878962077855),(1280,1040455773166313607),(1281,125357748813929),(1282,38388006927205649147723805),(1283,38388006927205099391909917),(1284,4722834908913777418262),(1285,4686036001856561020990),(1286,972894081436418245),(1287,2596435662792178415199232085721105),(1288,126457260343401),(1289,117111478624404),(1290,120960574890117),(1291,963883583378350217),(1292,129756332302505),(1293,972894631594852533),(1294,139101174407337),(1295,124807187701924),(1296,4645231414632731918085523145826458),(1297,124806717800596),(1298,1013428677844263047),(1299,13208332683068834390054),(1300,119860593524916),(1301,130856984846512),(1302,1067447680156934276),(1303,8302021240249378193558),(1304,7969952817076222886035),(1305,118761551528117),(1306,118209647952019),(1307,5801001907481576239178095651897365),(1308,1035933473250549831),(1309,77078319186376988414091433),(1310,1135032463845720169),(1311,1035920834034729094),(1312,106114617516196),(1313,1013428676904665224),(1314,106114684649631),(1315,139101174472878),(1316,1135011022027219100),(1317,1108016365720871110),(1318,73752444949314401467441285),(1319,9002984002601855647877),(1320,103366958029716727928602697),(1321,4650260735986674004680959797062793231340314690),(1322,5172623587369781914494649096257638),(1323,1134993975838171159),(1324,9408947485157673500831),(1325,7896021713497137275014),(1326,9408879935012627415209),(1327,14496718984),(1328,14020097521899197530204),(1329,106115355779217),(1330,106115489988671),(1331,9261373529272213880982),(1332,1099005318040944804),(1333,7932901679850289528979),(1334,887303695062114436),(1335,1148557008100319422),(1336,1139544860908814523),(1337,14093889002892771991583),(1338,9408812373322977894601),(1339,9408852908469007302810),(1340,119860593524928),(1341,7969961827575153287318),(1342,140201759989950),(1343,37480722203628425615786028),(1344,1040453574143418569),(1345,9076798001594171465878),(1346,1139542110049312935),(1347,92919269867653),(1348,869298644079050780),(1349,140203236393136),(1350,107598678076773038438522948),(1351,59157542118927522824365464420080042061),(1352,9076798003793396162695),(1353,1148544913740849353),(1354,812120101421584151194838286344),(1355,108312969494662),(1356,959376132037197956),(1357,972895731307405448),(1358,9335065929974877429893),(1359,99517145071749),(1361,138551351058529),(1362,1144020420103487504),(1363,2182528078995098944770356322290675126259443511240436105222),(1364,14093889002892771704891),(1365,604183655912882370899107561620),(1366,1148557009576493229),(1367,140204712566957),(1368,8043748802220925706372),(1369,13960085613),(1370,1148553160413692070),(1371,1148557007965823133),(1372,114852675801898521180602428),(1373,1148553159809441964),(1374,140204712960188),(1375,8523368657784785150088),(1376,604183655912936430039030988932),(1377,54708616267050325069439049),(1378,1139544861982556347),(1379,8117540287059636330629),(1381,9372080983420290474079),(1382,1139548161054310573),(1383,67707742059745419619180694),(1384,99139185693987378546917384),(1385,21270224108098389977810386484313161760),(1386,2576175539736011340464119670374431),(1387,936859235224002702),(1388,4949472509843348838667799039115412),(1389,140200686092457),(1390,9408947485157740609695),(1391,122408425186410819356295234),(1392,972894627567829125),(1393,968384432145875092),(1394,106390194929471083625291793),(1395,9408911464059450671280),(1396,8302039255746661056671),(1397,968391031363379333),(1398,68916741666347340694356100),(1399,13023815695588877959188),(1400,139100905971740),(1401,65289669010057028514799751),(1402,14093889002893778731102),(1403,1720444885033402462),(1404,140204712829133),(1405,77078356052838589461323934),(1406,1013428676904665284),(1407,1765480330611507246),(1408,1148547662855405744),(1409,1040424433662099591),(1410,1148538315999994054),(1411,1148553160413692102),(1412,139103590547632),(1414,2150158273491421285300415744196626),(1415,9076798003793396162710),(1416,1099008066820137156),(1417,125906229469331),(1418,6653180061873194704852806420430856),(1419,4549814823795215699291035257717621498978050114),(1420,1098981675319574685),(1421,139103523315880),(1422,1031430430224982185),(1423,118760746164357),(1424,572025877991956511),(1425,139105000005852),(1426,139103590645979),(1427,139101174407336),(1428,972891882211803305),(1429,9335065929974743187652),(1430,118760477474949),(1431,118760746066070),(1432,123708548391062),(1433,1099004218327802025),(1434,138551351058559),(1435,14093889002891697954875),(1436,127005338443912),(1437,1148548762367180998),(1438,1031423831812767813),(1439,140203236565190),(1441,9335178535359059845294),(1442,9002984002601856041107),(1443,12617969311018801217555),(1444,871548476862227118710610714641),(1445,8265105231900436496529),(1446,140203236565158),(1447,871548477969045276132095819807),(1448,9408979010358152175718),(1449,881448370657337264749968695332),(1450,8043708269822869651590),(1451,1099008066954502340),(1452,1040457422434017446),(1453,1148557009576632508),(1454,9334935305788366569572),(1455,1031442526463664276),(1456,7121289991447958069407),(1458,874024358047728627772090409042),(1459,1067469673342738564),(1460,864790644257767556),(1461,140200686035113),(1463,106115020169373),(1464,1148524019932536862),(1465,1148557006153785374),(1466,140200685994141),(1467,140200685936797),(1470,140203236130925),(1471,77078319190892132846444713),(1472,64080595611985658938466468),(1473,1148557006153883817),(1474,140204712665257),(1477,9408979010355534749844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720288,get4 s2720288 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720288 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7be300818314d1 0x1b9a162c2b712f2 0x264c0548a550096 0x19cc29f83a90b26) (w 0x2c5402880190212 0x200430282c507be 0x1afc17082e905ce 0x1c9439584f511ae)) (q (w 0x108c2f883bf07f2 0x14241cd87f70f82 0xdfe21080d502e6 0x2004173851111d5) (w 0x25e453c86250d62 0x2dfc29f83a90ffe 0xe6c1bf86110c5e 0x108c2f887f70a12))) (q (q (w 0x117c210847d0c5a 0x8c03980d502e6 0x1e40a084ad029a 0x11f403982570102) (w 0x7b453e42578102 0x1fdc47288ba86ff 0x8c43ff81770e5e 0xe0e2fe8b51092e)) (q (w 0xdfe53c837f035d 0xf5e2108ab7100d 0xf5c3be88c10ed5 0xdfa225c45f07af) (w 0x4a43738a770336 0x36411481070bb2 0x25841c188110196 0x1424283836704d2)))) (q (q (q (w 0x17f432088b315f6 0x4c45b588070c3e 0x95c07680730896 0x12b403c814d0282) (w 0x8e011808108be 0x1e60bd820d035d 0x41e3de8b770fb1 0x8c040847d0ed2)) (q (w 0x1fbc5c287d88253 0x8e01187bd0252 0x4a6102820d038d 0x2cbc3fb41418366) (w 0x10843f841b391ca 0x11f43bf845f1012 0x2022040c0230102 0x60c0dd4257943a))) (q (q (w 0x218c12b87d686ff 0x8c3f880230102 0x1fdc03883348047 0xe6c15b82e1061e) (w 0x1f0c05f81748103 0xc3e27883f907aa 0x246c4cf839509d9 0xe562458a788707)) (q (w 0xc3e50480e9061d 0x1fbc1f08a3b0ccd 0xf645c282b70ce2 0x24ac36c80bf11ae) (w 0x108c2f883bf10e2 0x223452b4421861e 0x10840768b730ce2 0x2dac3f74421861e))))) (q (q (q (q (w 0x8c210846f170a 0x20427b442180e6 0x21fc37983d907fa 0x1c94391872b11ae) (w 0x108c2f883bf0c22 0x29e4094816e8103 0xa2c58c89230442 0x5be2fe876b15e2)) (q (w 0x2a7c4238a850455 0x13843738a790302 0x2e2c27480f101ea 0x4a42cd85b28517) (w 0x296c117826912c2 0x13e41cd8335009a 0x424145878702ce 0xf844bc807102de))) (q (q (w 0x1bb42fe83d9056e 0x21fc05f87d911ae 0xfe4438892b0db2 0x2a8c21185f1077e) (w 0x2b3c3b5416f8102 0x13842748a788517 0x2a8c3c3851f0897 0x8c0b780ed0102)) (q (w 0x16c20b7c0730842 0x9a44b081290b36 0x15ec320864306ca 0x2a8c0b785fd0c3e) (w 0x108401180730102 0x1f62040c4210fb2 0x11bc23888070e1e 0x206210808108be)))) (q (q (q (w 0x28220b7c8b70ffd 0xf844bc442181d2 0x13263fe82b702e6 0xf6415b83e102dd) (w 0x14cc2c08a7882df 0x125c51184d7099a 0x5ba1f0c5fd0306 0x1b6405f88d716d6)) (q (w 0x17c41df88711256 0xb1451c44e98846 0x235c43f83d907fa 0x17c41df87250e46) (w 0x1ffa27ac30d0846 0x16c3738b13049a 0x93626d810900ca 0x18140cf807914b1))) (q (q (w 0x21fc1fe82e71002 0xf7437386cd00b6 0x93405f80cb01b2 0x1e1c26d81b30a52) (w 0x3a407687810ffa 0x108c2f883bf09d2 0x18142d0899e80f3 0x14440a888010502)) (q (w 0x201c1ef851d0272 0x6742a3413988fa 0x8ac40082770c0a 0x14740bb850f0a22) (w 0x17c41df856112da 0x4bc510424d8846 0x288c13384db099a 0x60c589859f16fe)))))) (q (q (q (q (q (w 0x1dac264824d0ffe 0xf54316847d0c5e 0x1ff40b987f708be 0xadc1f08978825f) (w 0x1e1c26d8b50849b 0x15a428e81390a22 0x17f432289610c82 0xf7c09e845f0c3e)) (q (w 0x135c2668a788273 0x4e43ff84970b02 0x187c2fe8641049a 0x5cc097880707ae) (w 0x1ff422f85f1077e 0x1a5443f8a0916d6 0x1b6443d88d70dc2 0x108c43886dd0e1a))) (q (q (w 0x66c10281ae825f 0x191409cc9610452 0x16c403861f0bfa 0x3643b586e708fa) (w 0x117c09780d50196 0x8c040807916d6 0x93608d8146825f 0x275c1fe8aa70ed6)) (q (w 0x1adc46b887b10fe 0x1ffc4bc8b150d72 0x19402d86e71626 0x17c41df810900a2) (w 0x6cc18687c10846 0x17f44b0864487af 0x1dac23e88070c3e 0x136c29483d701aa)))) (q (q (q (w 0x3b407580ef0f0e 0x2dac3fe812f01d2 0x204039807908be 0x5cc4c340798046) (w 0x235c05f851907b2 0xa9436c892b051e 0x2dc410b881301da 0x2ddc3f7876908fa)) (q (w 0x1e43ec87e5170a 0x108c2f883bf00e6 0x1aaa03cc0810046 0x2c4c38f40818c2e) (w 0x16c03580650eb6 0x16c08d86fc825f 0x51e084814700ca 0xf863c5808d0f25))) (q (q (w 0x1fda24bc2b7072d 0x4436444c9825a 0x11bc338830e89b7 0xf6459e885289d3) (w 0x271423e86d5017e 0x1b645b788d70efe 0x108c2f883bf10e2 0x1e7228fc8630fae)) (q (w 0x95c28f80ed0e52 0x20243eb80230fe2 0x4745b0402380f2 0x291212bc14900f3) (w 0x9c613182710402 0x1fa28fc0af0df9 0x51414e8373042a 0x1e603c88ab04ae))))) (q (q (q (q (w 0x2c3438e853b0555 0xf41c080eb047e 0xf7c1fe86570552 0x119c46b887f113a) (w 0x2824392872308f2 0x185450586110f86 0x108c2f883bf0cd6 0xd143c8407f8046)) (q (w 0x2dbc3b1423f852a 0x5cc39483e108fa 0x8ac2cf8181047e 0x235c1df83f907aa) (w 0x108c2f886110e4a 0x281c3948762847f 0x19ac11f825904da 0x8fe01184b5098e))) (q (q (w 0xfe450e872913d9 0x8fc14ac0230c9a 0x213c33f8b168557 0xaae05f82aa868b) (w 0x87c20085130e39 0xafc15e867f01d6 0x3d41ef811111ee 0x294c43f803900b6)) (q (w 0x11e400a876311ae 0x32c06c87250e46 0x8fc30887c301aa 0xefc33586150db6) (w 0x12d43e084230be2 0xaac01184bd098e 0x151a11fc073052a 0x196408e85870d52)))) (q (q (q (w 0x1dac00288010292 0x11f42b6850f0a22 0x234292852308be 0x5dc0bd87ff12f2) (w 0x1f0411588a10b3e 0x42208ec7f70c2a 0x9320a4c05b01ea 0x2ce4400424d81e2)) (q (w 0x9343738065139a 0x1dac4c8845f0292 0x47412c8a071292 0x12f425683bf02e6) (w 0x235c3fe87870986 0x1854392875310f6 0x1844391889d10fe 0x131c33584230be2))) (q (q (w 0x1daa08ec023096a 0x47405f80d50db6 0x1b9a08ec0230cd6 0x8ac11781810446) (w 0x30c0608344849b 0x1b9c03289cc852b 0x275c1628b131002 0x21fc0fe829507be)) (q (w 0xefc392872311ae 0x1fdc3e084230be2 0x149214ac7fd02e6 0xe6c38185b50ad2) (w 0xefc0b781370da6 0x1af209bc4230be2 0x4dc42780ef05d2 0x25e4118805102ee))))))) (q (q (q (q (q (q (w 0x2c4c11181090ffe 0x5cc3fb87c101e2 0x25842618af1040a 0x12d43fe8149049a) (w 0x17f401184c70f0e 0x1712155c11d100e 0x6bc07488010326 0x1940c081091672)) (q (w 0x117c58a4345840a 0x5dc3698137132a 0x25e411889d700a2 0x88c15581090ffe) (w 0xd1437380f11626 0xa543088653040a 0x1fdc126896115e2 0x17c41df81730292))) (q (q (w 0x130c25e84ad0846 0x12d43fe84c70f0e 0x47440385fd0046 0x200407586c08557) (w 0xf7c15f82c50cfe 0x11ec46b887f067a 0x18443e187250e46 0x12f421185f1077e)) (q (w 0xb1618680230986 0xdfe15b837f12f1 0x2ce43218623038d 0x14f429288010ad2) (w 0x5dc0bd81830ffe 0x4a42b343e18bfa 0x8b42f08221122a 0x1c0c09c85fd07c2)))) (q (q (q (w 0xf7c36686d30e0e 0xc34162864f06fe 0xe402d80f50366 0x32c06c876b0dce) (w 0x201c15580bf01aa 0xefc11f8787023a 0x1f0403984230be2 0x47601184c7096a)) (q (w 0x11f43b4807d04ad 0x1724289808d08be 0x1bf400b867f043e 0x17c407480f10802) (w 0x7f446b81490f82 0x1da200bc3bf0846 0xf64061845f028e 0x2a433c82bf07be))) (q (q (w 0x5c08480650dfa 0x108c2f883bf03fa 0x5e46b81490f82 0x1da203ec5130b91) (w 0x5c12c8a0704e2 0x294c3a9887f0d8a 0x185430887250e46 0x1f0421185f10cd6)) (q (w 0x1f6426184bd095a 0x5cc3ef84c70f0a 0x8c25a80730fca 0x82c4554017823a) (w 0x2912061c2a1054e 0x30c139826511de 0x87c03e84008273 0xafc15e867f01d6))))) (q (q (q (q (w 0x3d408884450fbe 0x32437e803900b6 0x21fc3b483df01a6 0x1b6c46b8a530ea6) (w 0x184405f87250e46 0x1fbc3358615002e 0x1f943ec87850272 0x12d426384bd023a)) (q (w 0x8c21185f1077e 0x204a00bc7c100e6 0x17f44b8407d90fe 0x2a2444e8acf0efa) (w 0x117c238872301d2 0xc3c27486111412 0xfe41ea84f10cde 0x47601184230be2))) (q (q (w 0x51e11581ad0539 0x23dc23382e712a5 0x9641368a071292 0x2bdc1c081e9028e) (w 0x2274084810d07fa 0x1c8c074875310fe 0x184450482810e4a 0xefc33586151416)) (q (w 0x1f0401184230be2 0x51e0398017023a 0x60c42c872f10a1 0x6ce0d78b3902ee) (w 0x21440328b130dd5 0x16c3af81650d26 0x1e6c52b81b300d6 0xa94522828103e6)))) (q (q (q (w 0x9844e8809111de 0x23cc1378a8904d6 0x1cc00b811d028e 0x66c02d81ae8123) (w 0x274411486eb11de 0x1fc479826f04c2 0x24405f80cb01b2 0xa2a048c01700e6)) (q (w 0xc3c504847101d2 0xfe41ea87fd0cde 0x19bc238830e823b 0x6ce0768a08828f) (w 0x7f615b83a506fd 0xa1c0b78a3707bd 0x1b8436c869511ae 0x108c2f883bf10e2))) (q (q (w 0x1b32105c7fd03fa 0x1c5a03ec9ef00fa 0x2bdc34f82e703d2 0x227423383fd1206) (w 0x1c8c27a875310fe 0x185450586110e4a 0x108c2f883bf0cd6 0x4740b987f70f82)) (q (w 0x2440398023002e 0x52403e8786843f 0xefc2cf824d12f2 0x1f62fe84230be2) (w 0x11a40a489030529 0x1c8c27a878710fe 0x17c41df86110366 0x27620d9c0230846)))))) (q (q (q (q (q (w 0x194411c880105ce 0x8fe03283451672 0x14435e82e9154d 0x3c458981090ffe) (w 0x1e1c0a4823f0dce 0xf7c060813d0416 0x1b6446b887b02de 0x108c2f883bf10e2)) (q (w 0x133c57440c18f82 0x4dc2b5845f07ae 0x88c3ff823102ee 0x19402d86e71626) (w 0x3ac084878700a2 0x30407480ed01de 0x25840d981fd0252 0x17f403e826915e2))) (q (q (w 0x5cc3fb821f100e 0x5c048811d09e2 0x2b1203ec02300e6 0x25840db81290b4a) (w 0x20040cf8b390a92 0xb8409687f705ce 0x16c2fe81fd118e 0x36403f86e7100e)) (q (w 0x47403e80bf0196 0x5c03980230122 0x5d4337842080fb 0x2461fc83d50fca) (w 0xa042c385350a91 0x1e12060ca0b15ee 0x3ae3f7813901da 0x119c4a940c18182)))) (q (q (q (w 0x2bdc4a4875303d2 0x1c943e086151416 0xb9c0118903113a 0x1844391887f07fa) (w 0x5c1df84230be2 0x2034060825901d6 0x227408483fd05c2 0x282439180e910fe)) (q (w 0x108c2f883bf0c22 0x2440b987df0fb2 0x1f40118073002e 0x3ae45385ac8183) (w 0x234349813d1391 0x1b6446b80eb0a32 0xa040fd80ed1026 0xa9c1528769148e))) (q (q (w 0x4e410b8785128e 0x1f7c060866b0fde 0x17c41df809102e6 0x5c03e87d90846) (w 0x1e12048c02300e6 0x1da413a80ed0186 0x1f9433781471412 0x1fbc01180730fb2)) (q (w 0x5c04880bf00fe 0xaf4075402380fa 0xa943ef8a4703f6 0x85c0b883df054e) (w 0x24ac36c845f11ae 0x4e43c280ed10e2 0x2fc03f87ef0046 0x5c03e87d90122))))) (q (q (q (q (w 0x108c2f883bf00e6 0x8e15f882c802f 0x28a203ec1e90b1d 0x2f203fc4cf09b2) (w 0xe943fb40918242 0x3be1cd84fe8183 0xd0c3cb87291005 0x1844391887f113a)) (q (w 0x200c50e885c823b 0x108c2f8811d0cd6 0x5c3f580170fa2 0x4de06a8172823b) (w 0x1fac3e88b6b1005 0x5e00b811d10c2 0x7a408ec1cf04bd 0x51e0bf8998827b))) (q (q (w 0x1e20b7c06f12bd 0x1e613680df121e 0x299206fc5970a8d 0x16742d841b3842e) (w 0x82e13d89f083fb 0x4b210fc999038d 0x87a11fc071122e 0x7ac4b087b3143e)) (q (w 0x2b210fc1b50372 0x16c37a40ad88de 0x19402d86ea849b 0x97e5b3852c84af) (w 0x9c606a82770455 0x2d9a10fc183043d 0xce298852d0066 0xa2e2eb85db0462)))) (q (q (q (w 0x71a14ac05f1605 0x8bc115822102f6 0x1bf215fc2770557 0x85c3ec42c581e2) (w 0x121424a8012861f 0x1da413a87d8868b 0x253c52f86fc86ff 0xf7e0c282d887af)) (q (w 0x24e21f0cadd14b1 0x10861d2812d076a 0x1ccc032805b0569 0x87e0c18b13043e) (w 0x14ba234c9931659 0x16ca23cc5770596 0x113c251447b840a 0x167c50f80328987))) (q (q (w 0x12141a2889e899f 0x71c35480de868b 0x120c2498a2889b3 0xcec1c3830a89d3) (w 0xb4c29744f5866e 0x3c437a450f830a 0xbac36b452981ea 0x14be0f581a485d7)) (q (w 0x2b2299c2590539 0x98c15340ad8cda 0x14ee2be81c68a6b 0x251c13a820103ad) (w 0x3c407a86e684eb 0xe5624f83948ac3 0x1d422b3c58310ed 0x1745b445819692)))))))) (q (q (q (q (q (q (q (w 0x2c7c2b08111021a 0x8e15480228b07 0x22aa154c57d10ed 0x163e321829f0afa) (w 0x63416c827306d9 0x15d4295852d006a 0x4220c6c5150bf2 0x287459345c580ba)) (q (w 0x18be038893c8c2f 0x62c1b6c36d05b1 0x270c1d385b48c9f 0x14ac31089bd0596) (w 0x17e439946518a5a 0x19ce47781b68ca7 0x1d343d685dd0ca1 0x151a328c5750bf2))) (q (q (w 0x193c3ef45a18b42 0x15d4328852d0a56 0xf5458d85f90a2a 0x19e413787bc8cf3) (w 0x6c2340c8f30cf3 0x51c349c8ef0d52 0x51e28a86c30306 0x1aa43ef80710ce5)) (q (w 0x1a04139826504de 0x28743e746798cf2 0x6da33cc6790fd2 0x9bc327468180e2) (w 0x15d40c6852d0a56 0x28443e685f90a2a 0x6141b6852a831b 0x17e428a87330aea)))) (q (q (q (w 0x155c479818c86db 0xc1a327c3d5061a 0x16cc4c4838713be 0x1aa410b8a470b2e) (w 0xfe4355c26504e6 0x634327826f0fd2 0xf5433c830d0aae 0x614534418d802e)) (q (w 0x19443e6464f85a6 0x19443c946798f8a 0x23cc33c46b78f16 0x19e60c680170aa2) (w 0x16b235cc1fb0549 0x291c477867303ee 0x1f7c3de88a700e2 0x19e413782650c5a))) (q (q (w 0x19ce0c680170aa2 0x19cc33cc555002d 0xed4584418d831a 0x16b42cb8a468ce7) (w 0x1fa4453821706da 0x1eb44de436d9406 0x133e0c184ce8d7b 0x1682360c18d0fb1)) (q (w 0x168630281c70d52 0x169c0eb82df0669 0xbfc0cf85910a92 0xaac06c80cb0dce) (w 0x1efc2fe80711672 0x1b042a888010a32 0x63400b85570fee 0x16cc1958b3883af))))) (q (q (q (q (w 0x9e42cb82051312 0x1b040eb896104d2 0x20042ab87f70f7e 0x75e0c680170aa2) (w 0x16d4542832f0281 0x155410287f70b5a 0x1d34400896104d2 0x6ec29685dd0a2a)) (q (w 0x1ffc2ba87bf0306 0x17f40c6801703ae 0x7ac2d641418d82 0x6ee1d38a28831b) (w 0x6320ebc59d0b55 0xa4c464418d83ee 0x16ae069899684f3 0x1dea017c02f14d9))) (q (q (w 0x137437446c18872 0x1b4e2198a9c8d93 0x298236ac4371535 0x139c4b546d78bda) (w 0x2ae3e080aa8db7 0x108236ec62d16b9 0x17d43424421888a 0xc9630183248d0b)) (q (w 0x23a156c2ad0a25 0x172c145408f8bb6 0x133e30084ce8517 0x2b0a163c673058d) (w 0x17dc54745138ce2 0xa8e14882a28ce7 0x87a29ec5530a79 0x1574156421f8bf2)))) (q (q (q (w 0x154e15e89d4855b 0x191432386230a75 0xe9c2ce85b28a77 0x17602e83388abb) (w 0x2d5223dc47b0555 0x135c26687a70026 0xaae4b082aa8b3b 0x1682311c2ff0561)) (q (w 0x216a094c1290386 0x1fa20e1c8530aa2 0xaaa2d0c7e70aa2 0x1c459c82ab8bfa) (w 0x258453881c68dd3 0x154441147038bfa 0x1554426470d8aae 0x2622386c70d1042))) (q (q (w 0x7142cb8b39142e 0x4c00682b48e1f 0x3d416247178022 0x1c761e689a4858b) (w 0x2b42394c6210c81 0x126426d472f85c2 0x298c0514733890e 0x217c0ee81908147)) (q (w 0x7b40e341dd8362 0x14540c289a08e73 0xf1430d844c8ea7 0x4c157444d897a) (w 0xb5616b82d50022 0x28a2077c6ed01dd 0x28225ec4870932 0xabc59540a1810e)))))) (q (q (q (q (q (w 0x4400680130566 0x14341a787210766 0x1c86220848f02e2 0x2d23adc2db1655) (w 0x7cc52340b58bf2 0x1c40db82a5054e 0x2c44461475f842e 0x1d8e2fd8575059e)) (q (w 0x17ec24383cb07d9 0x239c154829e8ecf 0x22cc48386648553 0x17ec26d873309c2) (w 0x136e14888c515f2 0x13e2154c2170551 0x70622f863f0382 0x121c31f8ae709d9))) (q (q (w 0x1c44a244ed8cca 0x16b42ba81dc89f3 0x19bc40441dd8d52 0xb0616087148e67) (w 0x1a54042823902a5 0x100c0c986e103fe 0x21607682e711a6 0x7fe1378b850f79)) (q (w 0x17ec0ff82a90f79 0x8e45c188f48473 0x187c3a688770706 0x239c2be88b3090e) (w 0x17ec1fc84f103fe 0x1f5c27881a883ff 0x19bc0ff82398fe2 0x176446d88b48553)))) (q (q (q (w 0xfe44cf84ed010a 0x1efc102859b0282 0x1472042c9610f0e 0x45c2b482f10582) (w 0x54c0a883f7070a 0x1bb437f86950382 0x84405d81970dc2 0x12dc17388d30806)) (q (w 0x2ee28880ed02ce 0x7cc05d86810fed 0x1efc10280850502 0x1fcc27885ef0aa2) (w 0x38c3b58167096e 0x25842cd81e50f0e 0x8143df40858fb2 0x2ee2cd83f909da))) (q (q (w 0x15d405d81ed0b59 0x18b404287ff0d8e 0x1f644b0859b09e2 0x2ce4038870e810b) (w 0x1ac43df8989071e 0x25842cd80851002 0x187c55783f904d2 0x37445040858fb2)) (q (w 0xe2406e847a8177 0x17ec3df80bb12ba 0x22fc2438a790b32 0x2160428af90fb2) (w 0x19bc21382a90e66 0x71c27085268177 0x9bc13982651452 0x136a08bc291118a))))) (q (q (q (q (w 0x22cc2438a291706 0x17ec57c88c5022e 0x5ec11641178522 0x242c2c788ab0bc2) (w 0x1fc43eb826f042e 0x2ec33785fb022e 0x29e414988c482a3 0x149c2438153922a)) (q (w 0x187c57c844b006e 0x2ec0a887d90e66 0x9cc43b82ee8177 0x65e4de8a4482a3) (w 0x1ac20e0c429103d 0x291c29d41ed899a 0x9961e28a508423 0x1cc0d480bb0fc9))) (q (q (w 0x2ee39080bb0ffa 0x123c2fd84ab0eb5 0xa4e22189e284e7 0x1fe40a08a1d0fc1) (w 0x2ee03981410176 0x7fa154c68f0e05 0x109c0e04117822e 0x7fe12088788383)) (q (w 0xb061cf84750a01 0x2304042844b006d 0x149c0a9403795f2 0xdc04284870896) (w 0xde08b8af90c3e 0xdfa02ec44300b9 0x1f432b415395e2 0x16cc2cb821080fb)))) (q (q (q (w 0x219c0ff872c8423 0x7fe44e887f0346 0x13ec1cd845f0421 0x45c11c421189fe) (w 0x21604288088473 0x23ea177c06b0811 0x1f643a8856101ba 0x5ac3548a9f0f0e)) (q (w 0x1dac0df81c51002 0x37407182ab03fe 0x2ec3ff87d90bde 0xb3c59440e380e6) (w 0x15d450c87f711b6 0xb3c2218b2883ff 0xd0c11c808485e3 0x16ec3088723113a))) (q (q (w 0x2ec0a680ed07fe 0x4e43c24085884e 0xbbc155414d8352 0x1f643c3875101ba) (w 0x6a43ff4239829a 0xbbe4fd85ef0557 0x13fc1cd83a30471 0x1cac43f86f3010a)) (q (w 0x2ec17786110e46 0x8e6039842709e2 0x38c3ec80371011 0x21fc11c8085029a) (w 0x1cc17786110e46 0xde05d842709e2 0x1f6443f80ef1431 0x2ec2ba821f010a))))))) (q (q (q (q (q (q (w 0x38e01b8073084e 0x3be10f814d0fb1 0xdc03984f101c6 0x1da424e827481c7) (w 0x23b40a9859f0fb2 0x50407785fb02ce 0xdc071807309e2 0x3742b0810e806f)) (q (w 0x1e1c3ec8071142a 0x1bf2071c7f711b6 0x28540888a5f01ea 0x1f7c3c288af00e2) (w 0x117c04280e30352 0x1cac43f86f309f6 0x13c405d81410e46 0x21601b8073084e))) (q (q (w 0x38e3ef81a90fed 0xe6c17088dd09fd 0x110c03882f1066e 0x16ec17780e3059e) (w 0x13c405d80850c22 0x21601b8073084e 0x83a077c4431149 0x18aa107c3ed056e)) (q (w 0x3d43c2423981d2 0x36c47686fd02ce 0x284c0888a5f01ba 0x38c13ac44300e2) (w 0x50401b808509e2 0x24443f8403780e6 0x3745c540858352 0x2143ec88090f0e)))) (q (q (q (w 0x12d4256807309e2 0x215201bc037096e 0x2bfa042c55b0a7a 0x14f4513868303ce) (w 0xf1c5a34085810a 0x6c029868b000e 0xb9c1768319063e 0xb3c19a40078f82)) (q (w 0x16841cd81fe8037 0x50414380ed0d12 0xdc2aa853700e6 0x1c40c6894480a7) (w 0x1adc3c58575148e 0x1cc09c80530f26 0x1fc401b85550aa2 0x1d9c0084053822e))) (q (q (w 0x36c1d383af0dce 0x1d8c0ff87a1059e 0x14c46d87ff0fee 0x15542a880730282) (w 0xd0c0a64053806e 0x1cc21384f10176 0x1bb443f889d0fe2 0x4e43c787e90422)) (q (w 0x17ec05d83f9042e 0xcda0a6c073084e 0x1c43d082cf0c46 0x5320f3c7530886) (w 0x1ffa029c053022e 0x14c3ec41178aae 0x53610f82aa80a7 0xdc2a8807309e2))))) (q (q (q (q (w 0x2002108c05303ff 0x374374421f8352 0x155c10f82ab81c6 0xdc03984f1029a) (w 0x1ffa029c21100a6 0xda108c8010aa2 0x155407142e78b42 0x38e01b807309e2)) (q (w 0xa4c3b383a714f1 0xb3c22182f10ebe 0x38c167852b0bc6 0xb9c2ba85fb0fd2) (w 0x7fc10f40e380e6 0x38e03984f101c6 0x7fe3ff85570fed 0x50413a8a03006d))) (q (q (w 0xaaa029c05300e6 0x536278814d0aae 0x1f6410b86ab054d 0x5341fc805303ce) (w 0xde0718073006e 0x1fda029c5570eed 0x1f7a071c8010aaa 0xcc20a6c7e90aaa)) (q (w 0x1f9210fc33b008a 0x1cc01b87fd0352 0x33412640378e42 0xe9c1d7800c849b) (w 0xa4e10a829c84eb 0x15142a3804f060d 0xaa60e282a88557 0x196a173c05b0df5)))) (q (q (q (w 0x1282176c61d0506 0x5141b2850308aa 0x9d2177c0a70296 0x19c570431f960a) (w 0xe0e2ca8a4a86ff 0xaba1c2c5d10821 0x65417543c78aca 0x9844de4195850a)) (q (w 0x1a9c4498a4505d7 0x10260f989f287ef 0x1f8a23ac4830a0d 0x16c223dc7e10282) (w 0x2ac457e449d8722 0x44009800d055e 0x178c2a744db8872 0x2572270c6090822))) (q (q (w 0xecc51444ed8c0e 0xc2451780128a03 0x77435a80e70202 0x287421d8721036e) (w 0x251c20481c5037e 0x1cc10082a503f6 0x149e2e588a883bb 0x124c29dc3b31281)) (q (w 0x3cc37e41dd83ba 0x77408685c10a7b 0x7760398a1d0876 0x10240ee802d1305) (w 0xb6039843b0402 0x23ca0eec4cb08e9 0xb6039802d148e 0xb21c2c5cb0709)))))) (q (q (q (q (q (w 0x6ba016c43b13d2 0x108403944758402 0x1f82016c02d0a9f 0x175453345618be2) (w 0x149c48986408b1f 0x163e2bd85278b1e 0x16b631b85b70c75 0x16ee3f1801711d9)) (q (w 0x17663a7806d0fbd 0x188e59f804f1699 0x18ae2e985e712ad 0x18de2ed85e70821) (w 0x11dc37287a90029 0x1fea31dc45f08de 0x1941734681802e 0x50401b882e85cf))) (q (q (w 0x138c26e8a288d13 0xcc44d183c68d17 0xbec3048541087a 0x1f8c01b847a878f) (w 0x2d62ba80b488f7 0x1cb2347c43b0a15 0xb9418c42418482 0xe4c0ad42e586f2)) (q (w 0x106a04ac413012a 0x19942ef85990612 0xc221bcc6070cc6 0x1c9c1ee4695870e) (w 0x1a3e269868e8d4f 0x2aa2355caef09ed 0x12441f746b78506 0x132c24085068d8f)))) (q (q (q (w 0x1a9e2f886a68dc3 0x135621d80f709a9 0x1ba6150891f054d 0x2542363c4410d8d) (w 0x132c4a846ff89a2 0x189c0948b3a8e07 0x1ac42c985dd0c4a 0x189e06d83f28253)) (q (w 0x258a0c7c0dd031d 0x11bc431471588fa 0x23541ec47218282 0x17de2fb88d710f6) (w 0xe0a02bc0571269 0x137c58743838602 0x444126810c8eb7 0x9c089424d8a52))) (q (q (w 0x432126c24d01b6 0x10dc1f980350d46 0x20e42ff89010792 0x113c1c782d48a53) (w 0x18241e483b1082e 0x126c244800c871f 0x2b0430187f08763 0x1a8c01a83c915c6)) (q (w 0x1f5c4808437006a 0x277201ac8390a52 0x19c43564529891a 0xd44d887f08d47) (w 0x11dc50740359072 0x6a43f8475f8bda 0x1d9e01889828ec7 0x4342e0854d01fd))))) (q (q (q (q (w 0x1fc4480891d0306 0x20e43b18441049a 0xd63eb8809006a 0x936338816b0ebd) (w 0x17e405a83df16ad 0xf7e17d8afc816b 0x1b1a3afc2d10c4d 0x2c7426746c781ae)) (q (w 0xfc401489be8ec7 0x124436385c10226 0x1b1e07984168923 0x1dee33684b515a5) (w 0x1e5e55882f50019 0x113c1c483651451 0x6460df81908713 0x14f23d3c4811451))) (q (q (w 0x7ec0e3453d81f2 0x1eb607b87848f53 0x1394514849f0b1d 0x28a208fc11f0826) (w 0x7744f484e913ba 0x14061d48500893f 0x27a429f83450a0d 0x14342658500868b)) (q (w 0x7843d4453f8a0e 0x163e12485b50b66 0x14fc4f485290f4d 0xefc46c47a78866) (w 0x1da23d4c46f0bea 0xebc36847af82ce 0x82452386bc8f67 0x936218824c8413)))) (q (q (q (w 0x17a22ddc5bb0211 0x2bc059841508ae 0xe3c05c85e8815f 0x2bc1f883f308a6) (w 0x145430485ff0792 0x2ce3048382815f 0xb541c1c57716ad 0x2bc0598a29071f)) (q (w 0x1ef450087530dfa 0x2be2ff814d0a2a 0x1a402f851f0825 0x17e19883370712) (w 0x61428785a90371 0xcac51487a1069a 0x17c17e87b1075e 0xbc41678b5f051a))) (q (q (w 0x2afa02fc0af0f7a 0x285429e40af80e2 0x22f40578389051b 0x280c2d087bd1502) (w 0x17e21b83c900be 0x1bf4182853d082d 0x1a2c44c40af8c12 0x2c14548830885e3)) (q (w 0x1f8c00b87e08657 0x1ef222bc43b0882 0x13b43f7450f80d6 0x147e33786710fe2) (w 0x190c2be88ab0fb1 0x106c0a185df0ba2 0xe2407b815b02c2 0x1d3a2bbc38d070e))))))))) (q (q (q (q (q (q (q (q (w 0x15dc3c281690756 0xd243f283650946 0xf2421b84108aef 0xe1c1c485770b53) (w 0x1e1421e89fe8aef 0x1b4c29e45df82d2 0x10bc20987e50fc2 0x190e23d841d0862)) (q (w 0x11ec24fc503093d 0x5a4260874e8d7b 0x1306069839b0d5a 0x53450186091495) (w 0x59c26087688da7 0x190c22f839b0d5a 0x147c1d386d30fbe 0x14f41c586bd0fca))) (q (q (w 0xe1c20980f70f0a 0x189a260c47b0712 0x27ec2b082d70792 0x104c1c2853d0982) (w 0xb5e1c3847b0712 0x128c0a18acd1155 0x3dc21b815b02c2 0xe341a4836505ae)) (q (w 0x17542e5838909e2 0x1ab42bb87d908f6 0x1f7c321845f0736 0x13c41c383a70da6) (w 0xe2423d838b0a3e 0x128c24f87e48947 0xa1c32d449f88f6 0x227449486110b6e)))) (q (q (q (w 0x12ec27b86ed0de2 0x1f7c321845f0736 0x147c1c383a70da6 0x11ec1c586bd0fca) (w 0x13b43f844a38712 0xe2423d838b0946 0x158421b82d68947 0x11ec2518785093e)) (q (w 0x172c2be885685af 0xaf436e449f8836 0x1a5418c8537056e 0xedc170839b0fbe) (w 0x22c4558a47093e 0x3dc0ad815d010e 0x1e143a787d90d7e 0x18440b3816b0e56))) (q (q (w 0xe2422f839b0d5a 0x1584228845508f6 0xd94514848b0ed2 0x1f9425e87e1085a) (w 0xa9a045c2d709d2 0x1f642d3860702a2 0xe24337851f0fe2 0xb5c27487e508f6)) (q (w 0xbec0c285a0893f 0x10f420a84110a7a 0x6942ba818c8947 0x1dcc25186090b42) (w 0x85c03884f90372 0x1f6423d843d0f7a 0xd9451484510712 0x63624f808b05ae))))) (q (q (q (q (w 0x280c2ba80b50f79 0x127c045818d029a 0x22e16b84bd06ca 0x21c400f803d0155) (w 0x21fc1ee83d907fa 0x13dc37786ed11ae 0x71a00fc3bf096a 0xe5c06480bd044a)) (q (w 0x1ef454382d90dfa 0x7e41dd8a03010e 0xe2422a815d02b6 0x4c400f87e301ee) (w 0x15fc3c285ed0ce2 0x10b422f87ef0736 0x12841a484510fca 0x22c25287e106ca))) (q (q (w 0x3f41db8094807b 0x1e1407b803d087a 0xe6c00f857f0fc6 0x19c42f6838908be) (w 0x11543f2842d0fde 0x12941b284a10262 0xc1a00fc7e10116 0x280c01ecb3f0c46)) (q (w 0x41c3f84095829a 0x22c252801f0157 0x9241cb827e803f 0x85c1538a0d054a) (w 0x121405ac7d90f7a 0x22c1b28a030a02 0x7c1da801f0a06 0x41e2408500803f)))) (q (q (q (w 0xa240af418d803e 0x1bf43ec87850236 0x26243f8819f0afe 0xe1c1c68b3f0a92) (w 0xe6c51484a70716 0x1fbc1b2838908be 0x6343f284270116 0x17fc599805f0fc6)) (q (w 0x7c3de87530a2a 0x1f6208dca03029a 0x196c12c82810526 0x1bb4441889d0c6a) (w 0x185425a84f70dde 0xd2404a83bb0fe2 0x117c1cd87bd0236 0x1fbc33885ed06ca))) (q (q (w 0x6343f284270116 0x25600f805f0fc6 0xcdc08dc0cd104d 0xf54457807107e6) (w 0x44a0afc3cb061a 0xc34457815f07d6 0x1fc213fc07107aa 0x17a43c286050afe)) (q (w 0x2a5c07780b901e2 0x6e413f83e907ce 0xf2c3ec821700e2 0x1f94213845f08a6) (w 0xcbc1f481128173 0x57c00f809507ca 0x79c0e980b90b9e 0x22c3f7839b012a)))))) (q (q (q (q (q (w 0x7c02f87e3031a 0x13c19b40b98f7a 0x22bc038815f09f2 0x17fc167830d07aa) (w 0x2e42d087d90f7a 0x2540dd8095003e 0x2d44c3401f86ca 0xb8439586bf0632)) (q (w 0x19ac30484110c22 0x5c21787f10fc6 0x121422887e10d62 0x14043ef848108a6) (w 0xe241cd8503076a 0x22c3f785ed06ca 0x1ac43f84095803e 0x3dc3c2857f0173))) (q (q (w 0x34c1a6415f961e 0xc1404d81450192 0x1e1407b841b02b6 0x1cac37984f70976) (w 0x17b44a4861104b2 0x114422a86090ce2 0xe243f7801f0fca 0xd241dd839b08be)) (q (w 0x22c25283650942 0x128422980b9012a 0xe240458365012a 0x1d3c2ef86ac8173) (w 0xe6c05c83b705f6 0x7c2f6838908be 0x1fbc04a87e50ce2 0x10dc0af40b98116)))) (q (q (q (w 0x34e304845f08a6 0x34c51483870b51 0x1f941b283890736 0x182404587ef012a) (w 0x114c35840b98172 0x129c15187d881a7 0x12d43f8860501a6 0x1e1439586f309ee)) (q (w 0x2e43f181870c22 0xd941c4845f0736 0x1f94338801f0bda 0x2e604587ef012a) (w 0x1f8c3ef8a810fc1 0x2e42138431085a 0x2561c480950fca 0x1ef205cc3650375))) (q (q (w 0x2aec0df81a509f2 0x1fc425d84fc81a7 0x3dc3c287d901a6 0x34e17e8671081e) (w 0xfcc06680db0699 0xc8c0698a830b96 0xe2422f839b05fa 0x1d3c0b583c9012a)) (q (w 0x12243b487ef076e 0x14f205cc08b0172 0x2e420983850ebe 0x1f8c3ef87e10792) (w 0xe242138431085a 0x41c3f240b9883a 0x1f7a0afc0b901a7 0x5c21787e3081a))))) (q (q (q (q (w 0x2e43f2815f0fc2 0x1f6205cc01f0712 0x1eac0c987bd09f2 0x1b5c2b4852b0fce) (w 0x1c9439188830e0e 0x172c2eb866b0c22 0x17b41788b0f0fe2 0x5a4351415f887a)) (q (w 0xedc1da874f0fca 0x3dc3c285ed0736 0xc8c228815f031b 0xe2422f82e10f2e) (w 0x7c04587ef06ca 0x57e05c80950fd2 0x10f40af818d0825 0x22c3f7838908be))) (q (q (w 0x56a0afc0b9003e 0x21e34a804d010e 0x1a0c05f82b907b5 0x26c25c826305de) (w 0x57420987f103f2 0x21c34b86c902b6 0x1f6c3c2816d01ee 0x2541c4845f0fd6)) (q (w 0x143c04c87df0172 0x1154224815f0116 0x26624487e10262 0x26425d8b750fe1) (w 0x86c1b283ab1452 0x3dc04384128133 0x12940b384370f0a 0x25404583890ed2)))) (q (q (q (w 0x1f62043c4f102be 0x28a422a80870132 0x1c9446b83650756 0x184439586f309ee) (w 0x1fbc2f6801f0d5a 0x2e422f839b0116 0x3dc21b8412810f 0xd241c387850942)) (q (w 0x21c3a783bb02d2 0x117c1cd84f10d5a 0x1fbc2f683650712 0x57c05c801f0116) (w 0x1a5435a803e810f 0x26ca01fc4d501ee 0x2d43f340998d6a 0x196412e85890f6e))) (q (q (w 0x1fc430a8949050e 0x1e1404c8695160a 0x57c1b287db007e 0x11542248723113a) (w 0x18643d387e10a02 0xe2428183450ed2 0x1c9444180870fca 0x1fa405c801f0c22)) (q (w 0x22c3f785ed012a 0x1c0c34a403f88be 0x14043038b0508a2 0x19ac3f287f10a06) (w 0x22c3f7803f0ce2 0x21f201fc15f012a 0x169c1524087911e 0x1e143ec82910cca))))))) (q (q (q (q (q (q (w 0x41c3f28671030e 0x17b41c4845f0736 0x1f8405c808b0fde 0x7c01f87e3002e) (w 0x1bcc3e980d2812b 0x1fc433586110e56 0x1f8c00b87e1012a 0x17b400f80b9007e)) (q (w 0x117c1cd808b0fde 0xe2c1c38086803f 0x21e45c86a6807f 0x12b425d87ad0825) (w 0xfb419781108117 0x7c14684170b96 0xce404ac4350792 0xbc053409980e2))) (q (q (w 0xe6c22f81c907da 0xb0427f84fb0b12 0x1d3c0b3821900d6 0xbb44968b490ed2) (w 0x227437989ab14e6 0x282c391872b0fde 0x2643ef84310c22 0x1f6c2e584070816)) (q (w 0xa1c3f4805f0792 0x117c107402f93f6 0x13fc27d835706fa 0xf2402f876902ce) (w 0x1f6c21b85fb1356 0x1fbc23d89fb0fce 0x15cc2c687108137 0x147429181cd14fe)))) (q (q (q (w 0x1f843a487e4816b 0xd6c1aa82c309ee 0x2e615b87ef08f6 0x34e1cd8b290f79) (w 0xccc29e82fd1009 0x1d3c2ec85ab076e 0x11c40b4876902a6 0x34c27b84ff08be)) (q (w 0x1bcc3f7847b087a 0x34e43786110e56 0x1f943de830f1455 0x161c4c382bd01a6) (w 0xadc28c82870cba 0x1d2404d87e481a7 0x196c30d85bd0cba 0x21bc3f7847b050e))) (q (q (w 0x1cac379872510f6 0x26c06987e08137 0x2d428c8611056e 0x197417687eb0fb6) (w 0xa1c32d861b0b7a 0x21bc308872510f6 0x1f9424786408137 0x15a41ac835f09ee)) (q (w 0x2e43f088ff0a3a 0x1fbc43c809b0ce6 0xa1c32d85bd0c26 0x1bcc392887b11ae) (w 0x26e43786110e56 0xcdc54b89250fb1 0xbec21e80710a82 0x2c8c3de81d308f6))))) (q (q (q (q (w 0x291c32840b58c42 0x7c05a82748173 0x10f4038833915da 0x11ec17d87bd00be) (w 0x2c9451440b58b42 0x1ecc2da855d003e 0x2d42ba82090172 0x139451440b58fb2)) (q (w 0x3ec37e40d389be 0x41e10487d881f7 0x1574514801f0e51 0x1f6405c87b30b6a) (w 0x2e62fc8575020e 0x168a083ca97066d 0xb423d415b80ce 0x3dc069841282bf))) (q (q (w 0x61e3d784fa82db 0x23a40c6c0cd0df9 0x12f425541bb942a 0x10e427485048393) (w 0x74e23d87e5076a 0x1f82058c0b1125d 0x6ee23d842d0376 0x279c1f680b10f2d)) (q (w 0xbf43f088ff0792 0x4e43de40b188f6 0x12f43f041e78fb2 0xbf417a842d0376) (w 0x2c4474420988f6 0x13ec3f0845f086a 0x227404d40b1933a 0x83e33786110e46)))) (q (q (q (w 0x1f9c4fd80b50412 0x12b40f387850172 0x57e0af87d884eb 0x1f6213ac2750fca) (w 0x1ef42bd83af1432 0x9d43f8827f8d16 0x12ec107427588f6 0x172c2be8abb0fe2)) (q (w 0x188424586450c8e 0x4c40a987650f2e 0x2e43f389fb016a 0x74c10481e70f0a) (w 0x1f6423d82f504ea 0x1fc425d80b082a7 0x1bcc456858709da 0x1844391872b0e0e))) (q (q (w 0x2e44fd87e7016a 0x82417d87e905c2 0xbd413a81d302d2 0x1d3c0f3878508f6) (w 0x1ef2058c1530ed2 0x15f4323801f1432 0x1fc43038abb02a2 0x74c3ec80b10cde)) (q (w 0x2c623d82f504ea 0x1fc430382131575 0x2c41db866f0fb2 0x54e23d82f503a6) (w 0x2c41db821b0b65 0x1c8c38388ad0b0e 0x8244fd81530c22 0x2e43f382f503a6)))))) (q (q (q (q (q (w 0xbec3f480b505c2 0x2a320a9c7d908f6 0x1eac384887b1566 0x8641db816f0326) (w 0x2d4037833b056e 0xb8405c89fb0fce 0x2c41db82fb0fd2 0x1ef423d8153080a)) (q (w 0x1bc096807280df 0x56c19940b18fca 0x104451483d106d6 0x11ec303806f160a) (w 0x4b623d843d003e 0x4b45a1843d0709 0x13b453781fb00de 0x9fc3f8861f08f6))) (q (q (w 0x22a096c47b0fe2 0x3f407d4153887a 0x1ef207dc4df0826 0x1740dd40fd8132) (w 0x10b43f084bd012a 0x176058806f08f6 0x1c8c44e809b0fcd 0x2c4337805d0c22)) (q (w 0x4b405c89fb016a 0x149c2bd80d28137 0x5be037847b0826 0x26c3c280f708f5) (w 0x26740b5874e8377 0x47c069876900c6 0x1bc23d81bb0826 0x174308872b0de6)))) (q (q (q (w 0x27ec05a80b10cde 0x26c3c2812d0172 0x23fc1e481c880c7 0x18e23d80630fc2) (w 0x42c19982df02dd 0x26740b585d901ee 0x279c3b287e10ed2 0x18c07d8a29075e)) (q (w 0xc3423d809b0f0a 0x1cac37987d900de 0x2c4337805d0c22 0x4b405c89fb016a) (w 0x4b40a9847b087a 0x17623d806f0162 0x1bc3de809911a1 0x2e421e83a7067e))) (q (q (w 0x13b202ec47b00ba 0x266a031c59909c6 0x21d43ec406f8572 0x117c23887690133) (w 0x29fc25c839d09ee 0x1743ef84310fb6 0x26e2b4862d0cde 0xec33e869b02f1)) (q (w 0xf6c1908319003a 0x19cc23687bb0786 0x2d4c28e81cd0136 0x1bcc35f887b0fb6) (w 0x1c9446b84610e56 0x10c42ab866f0c22 0x196a01dc05d0fbe 0xbcc18c84f300fa))))) (q (q (q (q (w 0x1abc38980c50006 0x19dc36286830d1a 0x195c1c083188007 0xc7203ec4b9073a) (w 0x1abc000801905e6 0x11c403e86c50006 0x1444037808d0aa6 0x118401d85bd0b86)) (q (w 0xfe43f587db130e 0x227439288d708f6 0x184439586bf0e46 0x27ec3f385570cde) (w 0x602e87df0862 0x1e143a780550141 0x29fc232816702d6 0x2a341728523039a))) (q (q (w 0xd8c1b787e90a22 0xb6c05786fd06a6 0x12ac06688ed056e 0x10dc25e83f107da) (w 0x43f088ff0792 0x21ec38386bf0de6 0x184439287230e56 0x155c3ed84310cde)) (q (w 0x11ec3f3805d0fbe 0x1f62001c62d13f6 0x11ec00187e5005a 0x191c0a887d88007) (w 0x181c01dc57b0033 0x15f400c406f88f6 0x181c4978255038e 0x166c5378b430ba2)))) (q (q (q (w 0x6630f847b09da 0x181c00c803b1451 0x1bc345401988f6 0x1ef200cc47b0032) (w 0x181c3ec815115b6 0xe00187f108f6 0xee25c839d09ed 0x2274318813d15ed)) (q (w 0x1c9439182451106 0x18543088a0b1292 0x27840a6845680df 0x12c0cf87e51662) (w 0x26e10b853480fb 0xa9c1b481df0105 0x1d3c10a80a5013e 0x10dc23d87ef049a))) (q (q (w 0x3c04d876901ce 0x1f4023819b0012 0x1f7c025805b0212 0x1a041c19f029a) (w 0x21fc38386bf0736 0x1c8c3958215014a 0x17b412686110e9e 0x1f8c23d814d0fde)) (q (w 0xf5421b8443115e 0x24007813101ce 0x1f40cf87e9008e 0x1074025805b0212) (w 0xbc3f8409f93c2 0x534126402f8c0e 0x1d3400140a18fbe 0x1fc40318a470c3e)))))))) (q (q (q (q (q (q (w 0x27c338866f0fde 0x90a04fc07d0336 0x221434382590366 0x13ec2e385bf0dee) (w 0x17b433884770a72 0x11ec25b80ed0fde 0x64c0b3809f0fc6 0x110c073409f80fa)) (q (w 0x3c0a481110106 0x26025805b0012 0x268c00d8671005d 0xf2404a84ad0fde) (w 0x1f7c3f0877300ba 0x109c218842d0fc6 0x243c2809f083a 0x13c0cf805b0262))) (q (q (w 0x26c3b4400980fa 0x16c4a2819b0012 0x142c00f85068013 0xc03187f0801f) (w 0x181c55d40038cde 0x6c0a88aac8037 0x544322402f8c0e 0x20e182887280fb)) (q (w 0x2a0c05e84590f2d 0xfbc164828d0d8e 0x10d41f885d30b96 0xbf407e40958792) (w 0x1ef204dc7df086a 0x334086409f80e2 0x36c52640a58dfa 0x2c621b800e815f)))) (q (q (q (w 0x10dc29e8101158d 0x2e606d8ac6816b 0x28a424680b5014a 0x10dc05884d10996) (w 0x2d602d80728163 0x1943de40b18162 0x126c0c340c58a7a 0x1fc444c82f1095a)) (q (w 0x1cac44e86f31102 0x17b433886110e46 0x39e22f805f0792 0x1bc444e89290205) (w 0x19bc14384fb0dda 0xbc40b387f10976 0x1fbc4d584990ed2 0x17c21b83c901ce))) (q (q (w 0x10405240e788be 0x17ec25e80af09ca 0x10dc06287850792 0xadc5a286fc81f7) (w 0xb842e5831d015e 0x34c0b68041082a 0x34e02884370792 0x2f409281550145)) (q (w 0x272c37e80cd0c56 0x1f643a7805500c2 0x126c1b98769049a 0x1cac35f80d3067e) (w 0xf2418684310c22 0x19bc3c2801f00be 0xf541fc80c5119a 0x3ec3f785ed086e))))) (q (q (q (q (w 0x27e04f87de8147 0x10c404f40bd8146 0x27e06280bd01ce 0x19c37e80cd012a) (w 0x292033c7df0136 0x19bc4ac4095886e 0x181c1f687f1056e 0xe8c0b4809f0b96)) (q (w 0x1043a78417095a 0x10dc1e48055008a 0x19c218805f00a2 0x12b4338895a80ab) (w 0x105c20a87ef05c2 0x172c2fd83a302d2 0x25403080af0e9e 0xf24033843100aa))) (q (q (w 0x15602f8051086e 0x15602a80b10fc9 0x105c30882e10e15 0xfbc2e585eb056e) (w 0x2562030c3c907e2 0xe8c0b585cb04a6 0x1143a784170116 0x23b406686fd102e)) (q (w 0x10c405180b900c2 0x2c43f280670cde 0x17c02a8785119a 0x10dc1e483d507f2) (w 0x44a022c0c500a2 0x10dc022853d01b6 0x36c00486fc80ab 0x1b5408787bd0fb2)))) (q (q (q (w 0x11602a8045086e 0x2ae202ac12514d5 0x7ec4ae405f8bda 0x18630f86631686) (w 0x7e404b40678bf6 0x1f7c06a876e8117 0x150417d8106812b 0x3dc088409b887a)) (q (w 0x9240ea8738813f 0x173c2e58ab48147 0x21629b8084814b 0x257a058c5570c21) (w 0xf4c4a540b980d6 0x3161e98628817b 0x25ca069c6010311 0x119c04040db879e))) (q (q (w 0x110c1bf40e78782 0xac4157833681f7 0x40e122811c81fb 0x1db42a3819d04ed) (w 0x60c019828b0b3e 0x1efa083c5150c02 0xf4437e410b8252 0x47e3018908823b)) (q (w 0x238a02ac22500a9 0xf3c3814125887e 0x4b621c83de8253 0x17a01fc4e3007d) (w 0x28c2c7405f8cd6 0x40e2ac81028147 0x1ea209ec55b0e31 0xaf42fb4149883e)))))) (w 0x2a7 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9335079420976643711061),(1,9335079440221654229089),(2,314468809833471633322033012780),(3,59489890207579535826675440385354440720),(4,106114953060487),(6,119860593524869),(7,123709958062260),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(11,6980034645),(12,1148557007966027956),(13,1148539965200146604),(15,14832771252),(16,124521868339641412000743429),(17,262470492295739760873408970758),(22,139103322169537),(23,9408979022452914577601),(25,73752924623208216073109653),(26,139649050722388),(27,16980287575),(29,871548477969045276132096204873),(30,9408879935014238273736),(31,1148536666665394383),(32,999917878961578119),(34,14430150836),(36,1035941177416278159),(41,1026906483994468380),(42,968376734893375635),(43,1040428282288414855),(44,7674750854955969683591),(46,16980189364),(47,1711437685778645052),(48,9408979023553902657756),(49,140204712845519),(51,9408979023552426246357),(55,21270224108098390309896816907139088412),(57,168),(59,126035128835749417312296977),(60,7121258456903845126292),(62,77078356178969070069842113),(63,1013432525396541599),(64,126035128804232467466305562),(65,8523368657784918950023),(66,59485508650031222213458178638443257922),(67,316950432826257454417406558228),(69,927846537203146886),(70,102762421323925919114084425),(71,9408839381174900383916),(72,63475505413778654446649491),(74,109961162588188),(76,1139540462862237853),(77,8523364146485690171526),(78,1071983719337238694),(79,118761685508232),(80,69520614136187320279474193),(81,13960208573),(82,140204176105638),(85,12080881790),(86,4686035998007800537161),(87,9002984002601855557765),(88,13872528067960339365961),(89,127008962699471),(90,1122439),(91,14496727173),(92,11342758033),(93,16979599447),(94,74357940935342691024519315),(96,1013417681184170056),(97,106115489931423),(98,74357940935341589365407891),(103,7969952819276588228755),(104,959366236768223379),(105,125909249466541),(109,76473634987712128990503090),(111,1108012517094187174),(112,8117540287063193264261),(113,126457260540009),(115,15385147559110341468186),(117,1071955679172853860),(119,959377232891134100),(125,117111478468741),(126,7969898743641104498820),(129,490926998093676572),(131,5111756549402836434249238172836009),(133,140203236507840),(139,125357211328585),(141,117111344242822),(142,968389930442080388),(143,117110606307475),(145,9224371956933029240979),(146,9003024534998502449353),(148,9076811514592278274183),(150,1040455223410761924),(151,815244450481340432),(155,1013420429225042077),(156,139101174309023),(158,4095636594410358423596),(160,16979255381),(163,9335092958717990576297),(164,316950432568012044034971533332),(166,126457260441705),(168,1148557009710751933),(169,1032473428561973812063675949092),(172,9076770979996407218326),(173,116011966808201),(175,16980385972),(184,15101296841),(185,123708548391060),(186,8265105231901711581332),(188,160531650748420),(198,959365686676734084),(199,117110606307506),(200,1026919682832375940),(202,316951037953331121976131756079),(203,106115355738271),(204,1324114368627269638),(209,1022569908321500267456127115302),(212,1008923427472842921),(222,1751958533056086060),(224,123158724812887),(225,1144040764491153513),(227,12483674284),(229,107598678058756990325727277),(235,129756332417199),(236,623995531359238162279860240532),(237,8412724224885640658972),(238,1139534415481471191),(246,1148555359436939483),(247,1040457421158785193),(248,1148556455592665212),(254,1062963875161702575),(255,125357748912233),(259,2596462902913208890840510437507104),(261,139100368961693),(264,126459139588201),(271,972891882211803271),(275,711654512695975969),(277,103366241058964),(282,139101174407316),(284,373896581770525563947611512914),(286,2596388618048186536256528225402902),(287,1013420428419694727),(288,316947712706278840003038011431),(291,126035017979635242799349786),(294,4612154446119847567377),(298,1148553159809392795),(299,1135000024628928636),(303,604183958513321706073128992900),(305,106115557081245),(306,103366958029718377263194185),(312,99517480599709),(313,626466576952128180762808254664),(315,103915996954781),(316,140200551743647),(325,9113723013288842141860),(327,9408708777335395262564),(330,1040442026183917703),(340,139102986395829),(341,74357719596934553090506952),(342,30226798351064124178899015),(343,108311694327940),(344,109411205955716),(345,116008275722372),(346,124804368744580),(349,107599010100150317097787465),(351,9002826355171669549204),(352,871548476862200091065532547101),(354,98966718046340),(355,76472860093848946206097584),(358,972890232943870085),(362,1031444175731146949),(365,1026932878649892996),(366,1026937276696404133),(371,1008899235062554720),(373,106115557138609),(379,1148544913740783817),(385,999917878962151559),(388,1035941177416278150),(389,1035945575865442438),(399,77076990962261284754079877),(402,66498779337646440900370566),(405,5172623584951930333818784113606856),(406,102762421346446116274118676),(414,15053020595190753755202),(416,112709740839044),(417,115465033922674080715825183),(419,113809252466820),(421,1148556458747240655),(423,123709823844559),(424,4686036001856158359583),(430,15101313225),(432,1144039663100477545),(438,42041135732768291661250333965200179300),(444,631418941461494533986939224198),(449,1099005318041018564),(450,1103503968993730758),(455,73752998423698609201070285),(458,1139532215585603741),(459,125907236135081),(464,1026930676807311390),(466,123708548612265),(472,995412629462950021),(483,8523364151436378710183),(491,7969898762334211473542),(493,12544200349672429617172),(496,1148553159809269919),(497,7822230220958086635652),(507,12953493663),(516,12953444519),(521,999917878962077846),(524,1013428127551529110),(528,15101141161),(533,869298094323490964),(549,1148540514217754783),(550,15495837029652341907482),(557,9002997515050206584980),(562,871548477969045275582340005917),(564,972895180477939845),(570,7121231435306550722696),(572,125907840344228),(573,16980295860),(575,1026937276695650388),(584,9003024536647970824340),(587,125905692598341),(590,1062963875161890992),(609,8265145769249046364316),(612,1013418780695797832),(615,8449563658843757912233),(618,123709488152735),(620,9076838540036319576233),(621,8302016736099391078601),(624,71939609662750368669941926),(629,9002898420463094104198),(634,69521204585161854402232454),(636,110513871986854),(640,123709689569460),(649,6678284360168126455881),(651,15436906723),(656,107598714970261185723138084),(660,123709555384525),(663,126455716831366),(665,106115624206397),(666,106114684666013),(668,2596388617443576047990272132620310),(669,123709823836365),(670,118209580818564),(671,1013430876934693044),(672,127008023060627),(673,1022577162761974260759985315922),(676,130857387475110),(678,8412688192242479177875),(679,1843401),(687,1144039664711114852),(688,14228553845),(689,21104030009139818081447655068085469228),(690,972891882211819653),(691,1148557008569901247),(693,139103322087600),(696,316941969902780279295687516189),(703,38388006895682650980876319),(704,7139883592986525884765360458637343),(705,972888033317003423),(706,1135037413527748780),(708,314470321470415540720478142508),(712,1040442026653720711),(718,1148541615004549300),(719,1031427680908943508),(726,14020102025498287898684),(732,1013430876733325493),(733,7896017193953114521628),(736,14496727175),(738,110510986133639),(740,15385134060406556999730),(748,98965241004048),(773,7969952816526467080339),(774,118761685508244),(775,140203236270257),(779,16980123829),(791,905329640121671849),(795,999917878962077875),(796,1693423835615502409),(797,4361203391989789400602839052197981),(804,1013431976714756297),(805,1098984424098644125),(807,9003051565391755419781),(809,139103590695076),(810,174245343403954335408128412159541938225174),(819,9298185943824139460677),(826,56497301374353818056886856690868830228),(827,14352044320389790793794),(828,56630687998025),(829,106115489980583),(831,1842008532686258180),(832,117660629925973),(834,1032480683002357733374919475260),(835,3547447),(836,139103254085719),(837,1148540514956050612),(839,140202833797328),(840,3547421),(841,8523265059048020844708),(847,14942340130748496445506),(848,1013431976714739913),(850,1842030525603495980),(852,1040433780048076967),(853,2596388618048186536255428579852308),(854,316947712743185841699125067808),(857,123709958062225),(859,1720445434923434043),(860,131404592971951),(861,3449161),(863,3514697),(864,1040455223679312073),(865,1031430430090764457),(868,1148538315932745878),(869,1026900988382969956),(871,8458230324885248585012813404741700),(872,125908041703600),(875,1711437685778645084),(877,1148557007630278815),(879,13872528067960473583689),(880,1013430327178879189),(881,900800198816596040),(882,954843394345042004),(883,105562915258500),(884,106115490070693),(885,1134987379439861884),(889,3514721),(890,1143994578694602878),(892,1035908187637710950),(893,1008886589873487968),(894,98965845491844),(895,74357239914028594649227399),(896,1032474637598514425730978979908),(898,1071983720075550921),(899,3383655),(902,126459139653737),(903,69823362217059868673933481),(906,54708616267050324264034333),(907,124809201172684),(909,14496743557),(910,64381867651527906635710611),(911,657604719426961424),(912,9371513496330056687701),(915,38690238382111505666170940),(918,38689906336215678711308310),(919,99139259899807235830259720),(921,139650862686305),(922,8449581680390435315848),(926,140202833731774),(927,9408852906269715611798),(932,1139534415213011140),(937,1040457422299537541),(941,9076784491345179041942),(945,8449563658844093456553),(947,118758598549637),(950,76170776109298042581254292),(957,2576175539736011340464121482543136),(960,17114341557),(961,1031423831812767891),(964,711649014467035166),(967,1144031963700273247),(971,981902929958609095),(972,1022438075987951764),(975,99515802632276),(976,125908377215123),(977,120960709206197),(978,1022440824767094985),(986,9408969986663605567636),(988,14093884498193632993367),(992,67),(1001,871548477969045276132096270416),(1006,959366238379032733),(1014,1013432525396541470),(1018,116561655046231),(1029,15302557813),(1031,140203572125872),(1032,77078356160941473930887326),(1033,1540282755446382623),(1034,1071986467646464175),(1035,118757927297159),(1036,16913301621),(1038,117661972889689),(1050,7822288781492372094992),(1054,9298059812248247607377),(1071,96768366002309),(1074,116561655111769),(1076,123159665180761),(1077,123159665344601),(1078,14093889002893778599998),(1080,12617996333166656921622),(1083,140200686117036),(1085,3416421),(1087,3383639),(1088,1720444885033295903),(1089,3416445),(1090,21270183535851542438757256940415844384),(1091,21270183535851542844599138460688384080),(1092,21270183535851542844599138460688384032),(1093,113260906021007),(1095,140203706269907),(1096,1013431976714764495),(1097,12953551007),(1098,12617996333166656643094),(1100,9408839395470833500310),(1101,1148536666665402527),(1102,3383679),(1104,135802303979668),(1105,73752444949314405024301189),(1109,106115691282591),(1111,119309091897416),(1112,1724949033812557912),(1119,1148557007965880501),(1125,119303454752840),(1127,119303454769224),(1128,68916741666351189388239046),(1131,3416405),(1133,119309897203784),(1136,9408974511706863960236),(1138,119309897302088),(1139,1148557009576886460),(1142,9999908892),(1143,106115355779241),(1144,8117540287063462060180),(1145,12953551017),(1148,9335178535359059820653),(1149,92918800089233),(1150,109961162686536),(1158,968384434159108228),(1164,118761685688467),(1168,139102986543292),(1170,106114214822024),(1171,1031430429688012936),(1172,3449209),(1176,9335065933273479381197),(1177,1148541614534819999),(1179,130855844028613),(1181,316950432826279975714548285472),(1182,869294245496037512),(1183,12953567401),(1185,130853494923400),(1186,106114214838408),(1188,4686036001856426803260),(1190,114856107175521057925709940),(1191,118760745967749),(1192,9076798002144061571207),(1193,274854729019115366590001463342),(1194,3449175),(1195,9002984002601856114836),(1200,139100905971886),(1201,54708616267050324733894729),(1202,21270183535851542438748247541600976928),(1203,123709353525384),(1207,3514711),(1210,5111771402567281864138860839272596),(1211,2596388618048186536256528225714208),(1212,1026930679088848965),(1213,12617996333166656921670),(1214,15973613741),(1215,1135037963283595468),(1216,140204578291884),(1217,118758598410373),(1218,1135037963283333292),(1219,1026930678283542597),(1221,114856697196610189892943964),(1222,106115557138606),(1223,130857723207885),(1230,106390194929471083625316381),(1235,9408947493956987871391),(1236,114360551874702),(1238,102764192319445585512538194),(1239,9932300297),(1240,118211795779765),(1242,9002984003701568995476),(1243,1148541614803321039),(1244,15973589168),(1245,1026918033095172228),(1248,68916741666347340694462600),(1251,8302003217603390636168),(1255,2596435662792178424206432145768477),(1256,869298644079460476),(1257,123709958062287),(1261,1013428676904648840),(1263,96768366002311),(1264,14496882823),(1266,14093889002893778542623),(1268,123709555400911),(1269,1013430327178879133),(1274,1148557006153965749),(1275,1130537659036631188),(1276,869298093988085919),(1278,118760745910407),(1281,125357748813929),(1282,38388006927205649147723805),(1285,4686036001856561020990),(1288,126457260343401),(1290,120960574890117),(1293,972894631594852533),(1294,139101174407337),(1295,124807187701924),(1297,124806717800596),(1298,1013428677844263047),(1300,119860593524916),(1302,1067447680156934276),(1303,8302021240249378193558),(1304,7969952817076222886035),(1305,118761551528117),(1306,118209647952019),(1310,1135032463845720169),(1311,1035920834034729094),(1312,106114617516196),(1313,1013428676904665224),(1314,106114684649631),(1315,139101174472878),(1316,1135011022027219100),(1319,9002984002601855647877),(1323,1134993975838171159),(1326,9408879935012627415209),(1327,14496718984),(1330,106115489988671),(1335,1148557008100319422),(1338,9408812373322977894601),(1340,119860593524928),(1341,7969961827575153287318),(1344,1040453574143418569),(1348,869298644079050780),(1349,140203236393136),(1353,1148544913740849353),(1354,812120101421584151194838286344),(1355,108312969494662),(1356,959376132037197956),(1361,138551351058529),(1362,1144020420103487504),(1365,604183655912882370899107561620),(1367,140204712566957),(1374,140204712960188),(1375,8523368657784785150088),(1376,604183655912936430039030988932),(1381,9372080983420290474079),(1386,2576175539736011340464119670374431),(1387,936859235224002702),(1388,4949472509843348838667799039115412),(1391,122408425186410819356295234),(1393,968384432145875092),(1394,106390194929471083625291793),(1397,968391031363379333),(1398,68916741666347340694356100),(1401,65289669010057028514799751),(1402,14093889002893778731102),(1403,1720444885033402462),(1404,140204712829133),(1405,77078356052838589461323934),(1406,1013428676904665284),(1408,1148547662855405744),(1410,1148538315999994054),(1411,1148553160413692102),(1415,9076798003793396162710),(1417,125906229469331),(1422,1031430430224982185),(1423,118760746164357),(1424,572025877991956511),(1430,118760477474949),(1433,1099004218327802025),(1434,138551351058559),(1435,14093889002891697954875),(1436,127005338443912),(1445,8265105231900436496529),(1447,871548477969045276132095819807),(1452,1040457422434017446),(1453,1148557009576632508),(1458,874024358047728627772090409042),(1461,140200686035113),(1463,106115020169373),(1464,1148524019932536862),(1466,140200685994141),(1467,140200685936797),(1470,140203236130925),(1472,64080595611985658938466468),(1474,140204712665257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720288 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21620aac1bf0e1d 0x1db20b6c8290aaa 0x41c0198597057e 0x193c07e416f8a2a) (w 0x62611f81a4830f 0x6ce3ca85510f25 0x6ee42c855110a1 0x20020dfc3b51515)) (q (w 0x18043fb855502de 0xa540c3416f8306 0x6e40da81eb0312 0x60c0b78071088a) (w 0x4420b7cb130c02 0x1b3443f840101d2 0x4dc3b5847d07b2 0x239415b82e1064e))) (q (q (w 0x155c06084c90fee 0x201c3ec816f0ffe 0x50400b83d509e2 0x1cc21183bf0be2) (w 0x5544c68a028183 0xa9415380a30752 0x1cc2a7870d042e 0x5fc5c08396826f)) (q (w 0x5fe0aa814c82df 0xea41d9816f038e 0xa9415380a30492 0x1d8c09b8073042e) (w 0x304210813700e6 0x5c1ea83f900e6 0x60c36186928183 0xe0a09bc51501a6)))) (q (q (q (w 0x18940f641878596 0xd7422781708313 0x72649b897e82e3 0x17744c081eb0a8d) (w 0xea41cc41d38c0a 0x7bc0c1825e83ab 0x6e20efc5150c02 0x41c29680290b4a)) (q (w 0x18040f7818303be 0x136a083c1370a2a 0x4b405986c10596 0x1fe406087fa825b) (w 0x7a41be813c83bf 0x282c57b84f70b12 0x5ac3aa41e78ce2 0x7ae169853083d3))) (q (q (w 0x1f1a0f6c4d11121 0x20fa0f7c7d5006e 0x10ec0fcc8370182 0xd9428542098882) (w 0x199c190420f8a0e 0xcc41b588d08427 0x1b0c47781b0842b 0x24640fc423f8306)) (q (w 0x82403882570c16 0x1c449387ee83f3 0x5c0b681bb0faa 0x295c2388538848b) (w 0x14d4061877d0f36 0x28f40388b3913a2 0x1fbc3ea8137042e 0x5c20f83bf048a))))) (q (q (q (q (w 0x201c06088490cde 0x60c0dd40c390c6 0x95c37581b9033e 0x9163f780d90196) (w 0x217c37580cb0fdd 0x91600b824513be 0x9161228217100d 0x19ea0c2c1850371)) (q (w 0x12c0d28b751492 0x1c427c8927042e 0x21da0ddc16d0376 0x85c4078a5d0af2) (w 0x30c40381bb04a7 0x250c470425f802e 0x28f410b859300e2 0x30c00b81bb04be))) (q (q (w 0xfe41228175100e 0x30e3ea80c107aa 0x6ee05f80d50ce9 0x218a104c2090219) (w 0x512122c66f0f02 0x3cc37541458242 0x12042dc425f81f2 0x7e408942758796)) (q (w 0x374424844100e6 0x1cc0d4880683f3 0x5b20fcc1f909e2 0x41e0fc8a3d020e) (w 0xbf403881831381 0x20fc21e80cb0dd6 0x3640fc88370186 0x6e42d3870482db)))) (q (q (q (w 0x28fa13fca3f0aca 0x604511827f05f6 0x10f457180f904be 0x7e441b80c3107e) (w 0x2a8c355427f80e2 0x11c410b839b056e 0x6e419c8337085a 0x2fc0388a431092)) (q (w 0x104c25680d50efa 0x10f406586eb05fa 0x30c41f80d904be 0x9fc0b681f9106e) (w 0x9fe2e689f682db 0x20fc089891904ad 0xa260fc88370186 0x2a8a146c66f0c71))) (q (q (w 0x7c44314245848a 0x20f4589821283e3 0x41c028806b04ae 0x20dc0b68829085e) (w 0x59c4ce421383f2 0x1e6c56588071512 0x1bcc109810901ee 0x1934146872b0d7e)) (q (w 0x30c41f824503e2 0x41c41481f9106e 0xa2421d884902da 0x20dc061883f0456) (w 0x1cac30841f183f2 0x91408482130d7e 0x20a421781070be2 0x30c41f825f02da)))))) (q (q (q (q (q (w 0x7c40c081f9106e 0x84c10488488427 0x20fc0f8818104be 0x7c60fc88370186) (w 0x8a104c781100d 0xf6c01d83c10786 0x1cac46b86f30376 0x824431828d0e4a)) (q (w 0x11c412285f1020e 0x44420e843b1092 0x97c12b86eb0072 0x35406c80cb0efa) (w 0x5b441481f1017e 0x20dc061883f10ba 0x27f2011c07303f2 0x1cfa01cc0f9087a))) (q (q (w 0xee21d80f307a2 0x41e0f183750b09 0x21ec2b681cb00bd 0x4d4037405f9106) (w 0x118c22684fb1292 0x109c39586f31252 0x1143f1406f896a 0x4d621684270fc2)) (q (w 0x1a2a03ec61f00f9 0x54401788e706e2 0xbe303807d0c0e 0x176421e803907ad) (w 0x1f63ef81670ed2 0x5b6294859d001d 0x6ee16483a500e5 0x25fa0e5c2e31529)))) (q (q (q (w 0xb3437e41f18722 0xf440ad82fd0f2e 0x7e620a8413161e 0x17b436b81030c69) (w 0x1b7a081c66b0c2a 0x13fa104c5f1085e 0x18c00c4213873a 0xf6c24b87e68033)) (q (w 0x5b2122c135065a 0xd64318416d8882 0x63212bc47309ee 0x162077c0ef01f6) (w 0x61202cc21b076e 0x17e4017406980d2 0x3ee3b382c4805f 0x1a1c4aa88950485))) (q (q (w 0xa1c0c2c7470e86 0x3a407d87851102 0x13e407781b90326 0x85c2c888af00e2) (w 0x1fbc18681350fb2 0x1f8c25a83d500ba 0x3be3de87e5008a 0x69416882cf0321)) (q (w 0x2427c81b909ea 0xf5418688af042e 0x1ef407780fb80e2 0xb12077c0450fb2) (w 0x5d43f3821700d2 0xf741ec80bf0a36 0x4d439886cd0dae 0xefc1fc846f0bda))))) (q (q (q (q (w 0x1f645908785002e 0x1fbc3de80ef0fc2 0x12d42a187e500ba 0x18543378135077e) (w 0x1fbc3f280ef0fc2 0x5a403e406980ba 0xa1c25d820700fb 0x1c421e809f0f0a)) (q (w 0xc3433787bd026a 0x3bc3f0846f0c2a 0x1f8c02e87ef0fca 0x24fc3de406980d2) (w 0x3be3ec8281013f 0x146452381fb01d5 0x1f943f78001054e 0x3ae3de87d9042e))) (q (q (w 0xc8415b8397130d 0x23ec028874f0746 0x22ac12280bf0212 0x3ac440878501ee) (w 0x235c44e86bf013e 0x184439287230e56 0x1f9433787bd026a 0x15843f080690fbe)) (q (w 0x1b4204fc7d9008a 0x85c1cb816f06c6 0xe8c4d4874e81d7 0x7142bf80970736) (w 0x3ac45584d90f0a 0x1a43ef87e5026a 0x25e28a87bd0012 0x1d0418b85330d09)))) (q (q (q (w 0xf8a075c8810afe 0x23ec13181b90062 0x151c445819d00d6 0x12b42c3816102ba) (w 0x1cc444e886d0cb2 0x3dc14e82590c6a 0x185404b80eb0f0a 0x1f7c3f2866f026a)) (q (w 0x3bc02285610fc2 0x18243de87d9042e 0x280c0a685150166 0x1fba018c069013e) (w 0x155c2aa803106da 0x1f7c3de87d9013e 0x1fba018c04500d2 0x11bc23887690132))) (q (q (w 0x1f94018845f0fc2 0x15d40004097808a 0x1f8404b846f0fde 0x602287e50062) (w 0x16ea018c2410345 0x72c02887d308ee 0xb8c20180e90d7e 0x95c037803112a6)) (q (w 0x1cac37987251106 0xa1444e87b90c2a 0x1f7c3f587db1416 0x1844391887f00d2) (w 0x11ec3f785ed0cde 0x4d400087e3096a 0xc44a9839d0fca 0x227437982570f72))))))) (q (q (q (q (q (q (w 0x1cac03782851106 0x184450587250e46 0x19bc09a87db0fd6 0x18542f684b50fbe) (w 0x43f1847b0fde 0x100a018c7e500d2 0x262a04bc9550476 0x161c4a985af08c6)) (q (w 0x25c39b87430f72 0x17b425a866f050a 0x33408440998c2a 0x1ac20186fd01d2) (w 0x21b43a1895500ae 0xe74189874f0132 0x1fac1cd83a3073e 0x12d433781350fb6))) (q (q (w 0x1d4c2aa87d9042e 0x1fbc05687e11406 0x1f9400087e308f6 0xc40a687bd0fbe) (w 0x26bc201405780d2 0xfec2e440998636 0x2440e3409f846e 0x152c0f281050bb6)) (q (w 0x90c0c98199128a 0x1a7c34e809f112a 0xb8417182e9055a 0x1da41f882b70132) (w 0x11dc06683cd07ea 0x1f4c37e845f08c6 0x1aec379800904ae 0x1d14343888312aa)))) (q (q (q (w 0x21b43a387410e86 0x19bc09a87db0fd6 0x1f6430a85ed096a 0x2ccc3a985550aae) (w 0x17fc3de814d0a2a 0x2b43f080311406 0x1f8c23d87ef0fbe 0x15c3f280690002)) (q (w 0x19fc06380208123 0x11dc0e681d10d1a 0x18cc0028677067a 0x220c37982570c6a) (w 0x1fac3a08745113a 0x17b433781350fb6 0x15bc44340058c2a 0x1ee44a9813d08e6))) (q (q (w 0x4d43ed87eb000a 0x18542f684b50cde 0x13da002c2850506 0x1423183c516ca) (w 0x2412c86fd0152 0x12d4337813513f2 0x15543ec82170c2a 0x53428a8b330ea6)) (q (w 0x1f8450185ff0f7a 0x1f9423d87ef015a 0x244143878500ae 0x43f182e905c6) (w 0x1f7c01883150622 0x554131400580d2 0x1da41bb821713f2 0x1ee4231847712a6))))) (q (q (q (q (w 0x1bc43a187d304ae 0x1e1400280970e6e 0x15c0488287050a 0x15542ff85151666) (w 0x1f640188a03029a 0x17b430a80ad0fc2 0x1f8c23d84b50fde 0x19bc03487df0002)) (q (w 0x1f9409a87db0fd6 0x1da405580018f7a 0x1fbc3f28477000b 0x2222010c3f908f6) (w 0x1cb42df87e916fa 0x3b425b853902ce 0x85c5bb8b710ed2 0x43f887bd026a))) (q (q (w 0x11ec3f786710bda 0x1f6401087e507f2 0x1ef45b887d88063 0x3ea02bc0010fe2) (w 0x22243f08569101e 0x14e40b385bf077e 0x4d410b8b770ed2 0x17b400087f10f7a)) (q (w 0xfe423d87ef0ce2 0x3b401887df0042 0x1f643f28057096e 0x1f8c03e87e48043) (w 0x26b457140318042 0x1e1444d80f7077a 0x235c37984fb0062 0x1ef409a87250e56)))) (q (q (q (w 0xc342b080010fe2 0x1fbc2378671087a 0x1143f087e500ba 0x692018c0210fc6) (w 0x2ddc4a2829f1492 0x1fa42a8828f042e 0x158430880010fe2 0x2401087e3008a)) (q (w 0x1f9433881350fb2 0x6e202bc7bd0fde 0x2402b809b0c1e 0x17403880310fb2) (w 0x1f8c00087f10f7a 0x94c3ec40318042 0x1fc43de8a03029a 0x1da2018c0310002))) (q (q (w 0x11bc27d816716ee 0x1fc43de8b850fde 0x1cac37987e10002 0x1f9409a80310c22) (w 0x843f180450ac2 0x1ef43ec8b710fb2 0xa018c0010fe2 0x19c43ec87ef005e)) (q (w 0x43f887e50062 0x28a2017c0210fc6 0x181c58784130726 0x43f880210fc6) (w 0x106a018c02f095a 0x181c1c98089023a 0xbc25680010fe2 0x15e01087e30a7a)))))) (q (q (q (q (q (w 0x1b2202ec1e31459 0xc4514843d0092 0x843f180010fe2 0x1ec00d87d88063) (w 0x15c02e8b010062 0xbc25680010fe2 0x843f180050262 0x1ac10c80a71352)) (q (w 0xac08440318f7a 0x86403580a70062 0x10f40fc402b8f7a 0x1fc401087e30c0e) (w 0xc601784ad0002 0x1ab2024c2171515 0x5343f785670006 0xe8c02480a106f2))) (q (q (w 0x12b409a802b0e9e 0x142388561005e 0x843f180450fc2 0x1f643de80090fca) (w 0xc43ef80010fe2 0x280c129814c8007 0x643f786710d5a 0xc4001839b003e)) (q (w 0x43f887bd026a 0x1f8400284710ac2 0x1f9401087e3008a 0x5f40dc40038fb2) (w 0x6c001853d00ca 0x1fc43de87d9042e 0x12b401087e30002 0x59c5b84003805e)))) (q (q (q (w 0x1ef43f28b770ed2 0x1f6400180010fe2 0x3a001c16d0003 0x3043f184d30876) (w 0xe00080030fc2 0x1f8a002c15f0001 0x110421d87e10182 0xd443f740098002)) (q (w 0x132c3f687e308f6 0x5fc14c40198002 0x1404214807f0032 0x14341a787e30766) (w 0x220c31a845f0a7e 0x1f7c12c865b0e82 0x108415382810492 0x19ac0398217127e))) (q (q (w 0x1fbc25685ed0c2a 0xc002800f0fe2 0x600087d90012 0xe15082eb0549) (w 0x2612002c6b91309 0x7ec1358217163a 0x185c479898d054a 0x135c4e94009842e)) (q (w 0x663c08000801f 0x1fea00fcb6b0001 0x263400040218032 0x450e87c88057) (w 0x19ac017c7fb107e 0x2010c0211082 0x19c441b403184de 0xdc01140458176))))) (q (q (q (q (w 0x4a437f80108093 0x17628a80d280af 0x91a034c4330dc1 0x1ee30e821d0506) (w 0x29e203ec471106d 0x184203fc5ff071e 0x3e404140898852 0x2463da80008107)) (q (w 0x25e41f80c3106d 0x52204cc46f07b9 0x243204dc66d096a 0x27e31284dd0246) (w 0xcc2050c48d11e1 0x12dc40940a985f2 0x32c0798ae28157 0x31e21689ce8167))) (q (q (w 0x1612075c071124d 0x30441c40ef86e2 0x10fc05040fb9082 0x79c0a780e68143) (w 0x282c59b84fb04ae 0x1c8c44e86150976 0x1b5c0e7872b0de6 0x17c430887251106)) (q (w 0x25a073c46f085a 0x31a024c83f0092 0x95c0f340978be2 0x1bc441889d0de6) (w 0x96c39287230e56 0x109c4a4861104ba 0x11dc30a85ed0cde 0x11bc23b877080df)))) (q (q (q (w 0x4760128346818f 0x158a091c6891075 0x314009412988e6 0x9bc56a8022818b) (w 0xc042a4413184b2 0x107c04c41358b2a 0x50406185f5077e 0x4f60ce80de8133)) (q (w 0x29e20a4c1e10b09 0x3dc53d414d8766 0xa1c0b38206829f 0x96434241558976) (w 0x57e00682b282bb 0x5863fc81410ff5 0x3120afc01102bd 0x11bc1ec40c5844a))) (q (q (w 0x20b6c3bf083e 0x28cc000416f84da 0x11bc073894882fb 0x53a073c42d0cde) (w 0x5c0f7414f85ea 0x6361d9893082ff 0x6462cd88150cc1 0x20ccc4e707c1)) (q (w 0x137419540d581aa 0x88c00041a38692 0x202c0a3817e834b 0x2ec31680890ac2) (w 0x2e140bf4089806e 0x4e40bf41478c5a 0x20e41a1878d0c5a 0x1c8c43f889d028e)))))))) (q (q (q (q (q (q (q (w 0xdc21480bb0112 0x108440e4089802e 0xfc347413990d6 0x51e0bd8000807f) (w 0x20bdc64b0001 0x8c4000417f845a 0x72e1178000838b 0x20e7c2610001)) (q (w 0x37400041d184d6 0x786119800081bb 0x20f1c22b0001 0x36400040cb8196) (w 0x396072800081b3 0x20f3c5fd0001 0x180400041ef8c06 0x6060c0800083f3))) (q (q (w 0x210dc2210001 0x9a4000421d84ce 0x60e0c180008443 0x20c5c18b0001) (w 0x9ec00042238452 0x8a649e8000844b 0x2115c2770001 0x26c4000422d9436)) (q (w 0x7660ec8000845f 0x2118c9610001 0x288c0004233943e 0x8d611a8000846f) (w 0x2120c6cf0001 0x2abc00042438f06 0x91e36d8000848b 0x2129c8bf0001)))) (q (q (q (w 0x28c400042578a9a 0x9763ee800084b7 0x212fc8350001 0x27d40004261963e) (w 0x99e2cf800084c7 0x2134c4eb0001 0x28d4000426b8856 0x9be3cf800084db)) (q (w 0x213bcaab0001 0x2bac00040d181a2 0xa163d1800084f7 0x2144c8a10001) (w 0x6a4000428f864a 0xa4648c80008353 0x2149c9630001 0x2bec00042958a26))) (q (q (w 0x23e04780008533 0x214fc9270001 0x4bc00042a396de 0x1e603c8000825f) (w 0x2138c2710001 0x82c000428b8516 0xa962c180008417 0x2156c4cf0001)) (q (w 0xaa4000418f831e 0xace1fb80008553 0x215cc63b0001 0x4dc000411f823e) (w 0x34e0698000826f 0x213ac2750001 0x9fc00040238046 0xaf638a800084ff))))) (q (q (q (q (w 0x215fc6170001 0x2400040038006 0x12602480008013 0x2059c0b30001) (w 0x3ac00042c38c5e 0x4c6098800081d7 0x202ec05d0001 0x10ec0d14001847e)) (q (w 0x22e0ab808a8347 0x21a0abc51503d5 0x243e4408788fa 0x19ac4588af48013) (w 0x8fe21c8abe83d7 0x78610d821d03c1 0x14c2095c4550255 0x1104248421d846e))) (q (q (w 0xf2421a8a74858b 0xbf457981588597 0xb4650a8a98859b 0xb3450a80cd0681) (w 0xb241e481250b96 0x2860508439075a 0x10e420c8a2f0021 0x4044e3412585fa)) (q (w 0x15c16882af02b2 0x285405083c90872 0x3e40924057819a 0x15c2e583ed055e) (w 0xf2421c8a15019a 0x7bc1f840578142 0x15e21c83c900ae 0x120400980f30831)))) (q (q (q (w 0x472050c057091a 0x1061f483330082 0xf2402088a3068d 0x134418182f5070a) (w 0xed405080570872 0xac415783308083 0xed40208011001a 0x15c240848d0142)) (q (w 0x124c3cb40418872 0x17bc05840578906 0x189426e865e8143 0x50406140b18c0e) (w 0x12342408a788187 0xd24254834e819b 0xd942834101867e 0x2b0208ec4d30d1e))) (q (q (w 0x86c3744125879a 0x5660d2871c8283 0x1fea166c1a50395 0x41c05342d18012) (w 0x56c2218734814f 0xe1c0af42d78f42 0x17fc295833706ce 0xf2c2f18443059e)) (q (w 0x8b416b87a102b6 0x20220adc2cf0886 0xe9c054415f966a 0xebc10f40a98022) (w 0x19ac42540a98152 0x19c4431421f9092 0x8c210fc21f0cde 0x12d403741d783ae)))))) (q (q (q (q (q (w 0xb3e0b38b4e80df 0x11fa16bc4931241 0x72a156c073055a 0x78a16cc1e70062) (w 0x15ec2d842df8302 0x2b406142e38b0e 0x9601289b4815b 0x282a172c4290141)) (q (w 0x8ca174c4bb0862 0x1f43be42eb84b2 0x134c085407d818e 0xbbe21d898285db) (w 0x5bc0e7812b04d9 0xa140f78269055e 0x37421b860d045e 0x10dc06e85c08257))) (q (q (w 0xbc60d4807284d3 0x9a409580af12ce 0x7bc06e84370792 0x6e403940af8012) (w 0x9a606c81128257 0x2c13482e700e5 0x9fc0fb86608017 0x6040328201035e)) (q (w 0x74401588770f96 0x1f2a0d7c60701b2 0x6be06c81af05be 0xc40fbc2df00e5) (w 0x117c0ed426981b2 0x62c4218293057a 0x76e06c81e305be 0x62c03282010371)))) (q (q (q (w 0x1dd415e884300e6 0x87c0ed816f0056 0x233c0d782690046 0x2bc004882f0016) (w 0x2c17780728017 0x1b2a005c00901b2 0x155c37c8073026e 0x281400a41378aaa)) (q (w 0x10bc47982a304b2 0xb40118073026e 0x62e21d82910dca 0x1bd40c5854f0dc5) (w 0x62e21d82910032 0x155c03982431085 0x76e0b781e2835f 0x1bec065826b04d9))) (q (q (w 0x24057800b0316 0x252400c884a8403 0x5bc134c77508fa 0x233c0d7820104b2) (w 0xb640118291083a 0x20bc37d80cb034a 0x2bc004800b0316 0x173c2f281ca8017)) (q (w 0x6be05a81088317 0x684039805b08e9 0x6bc150802b0446 0x9a401141a181f2) (w 0x10bc12c803102de 0x80610b8072835f 0x21142aa81af053a 0x20bc01c881f0342))))) (q (q (q (q (w 0x6be47980728343 0x1ca134c18300e5 0xac14d81f313be 0x2bc00481a1035e) (w 0x2d408840af8016 0x2bc21d80f90343 0x20e2005c0090016 0x1d2a057c78d1102)) (q (w 0x76a0f9c7611102 0x6940e241db81aa 0x39c415426b8196 0x11c4167427f8f16) (w 0x157c42987770f26 0x1dba14dc42d09e2 0x2bb2150c78b059e 0x249414f8181121a))) (q (q (w 0x2ce059843d00e2 0x214c41c808d1055 0x604492408d8e4e 0x2364a4808c8547) (w 0x20aa167c92500e5 0xa4c14d42a18542 0x27e415080af0ce2 0x2274379808d04b2)) (q (w 0x1c94391872b11ae 0x17b433888650c22 0x51c0c1808d818e 0x6a40598217059e) (w 0x1cc00c800909e2 0x14c3b740af8016 0x73c4fc83a102aa 0x1c341b086a90c2a)))) (q (q (q (w 0x8a40dc81b70306 0x85c00c80c7015e 0x6a400480b310ca 0x2c33884f100e6) (w 0x1b2c14986e480a7 0x3cc07c82b90dc6 0x76c133810905ba 0xa8c02980d502de)) (q (w 0x13c40d480b30ce2 0x14e00480730016 0x14c057c2bf0045 0x23426c870c80a7) (w 0x62c14e814704a2 0x2cc10b828903c6 0x90c13684f10352 0x4c41b042298196))) (q (q (w 0x8a40e8808d0742 0x6a40598865042e 0x32c12185ed09e2 0x1e2409b80e68263) (w 0x39e37a86e50dc6 0x3bc2c283750295 0x1c34356839b0b5e 0x51c0e384d903f6)) (q (w 0x4842e585cf053a 0x4c40bd816f03b6 0x32c0d2826d0486 0x219410b87c101ce) (w 0x19402d81a90166 0x87c004807300a6 0x17b400584f10032 0x35403c40ef8046))))))) (q (q (q (q (q (q (w 0x155c1d1812e80f3 0x1adc03a86a48263 0x1d544a9833d027e 0x227409888250ede) (w 0x1cc41bd84b10d22 0x259444283530e76 0x4d430a87170c6a 0x14dc30486a9027a)) (q (w 0x2340f2870d06c2 0x49c12c81d10056 0x90c02a8229022a 0x219410b87c104da) (w 0x87c03581a90166 0x1e401185ed09e2 0x1c7c09b824c80ab 0x15203ac0150dc6))) (q (q (w 0x3bc03c80750196 0x13c40d480b30032 0x19402d80090016 0x8c039805300d6) (w 0x1ddc0b5812e80ab 0xa4c0f4876e81df 0x744046847f01de 0x1d406582430452)) (q (w 0x6a4059821700f2 0x1ac032805b09e2 0x23613f881a80eb 0x54c0f981690f25) (w 0x20e4174878c81df 0x1c8c44e808d01de 0xa0438686110e4a 0xa740bb814709b2)))) (q (q (q (w 0x76c09082890316 0x32c136824302de 0x15403a80e7044e 0x1f04011821f0bda) (w 0x6a40598865042e 0x1ac032805b09e2 0x2c039801900a6 0xba2029c2bf0012)) (q (w 0x206c3c6829d0502 0x5bc03c8839055a 0xafc011807d08de 0x2410b80b300a6) (w 0x2c27880730352 0x11c43b740098032 0x32c166400b9036 0x1560b680c280a7))) (q (q (w 0x63a03ac0e910e1 0x3d42e240798282 0x51c10b89f8811b 0x72a059c07303c6) (w 0x1e32077c5cd0bc2 0x1e3208ac82f096e 0x30407d82ad06a2 0x63c3fa800907f2)) (q (w 0x8d401180190012 0xfe403c84468243 0x1bea03cc00903c6 0x2c841d040e781ce) (w 0xd42097c01706c2 0xd43c6813188fe 0x39c02981f9025e 0x70403c817d0b82))))) (q (q (q (q (w 0x8c00c80090f82 0x78c0138893057e 0x44c1788446804f 0x9e00483f9004e) (w 0x1e630a866d040d 0x2c8403981a9105d 0x39e004884b0f22 0x220414380ed0309)) (q (w 0x1d40ba412f8f1a 0xfe432d874312aa 0x4bc532866d0c2a 0x13e410b81a90326) (w 0x39c00483f90f1e 0x1cc00c80270166 0x1341c9808a80eb 0x1b414e833515ae))) (q (q (w 0x2a9415b839b1696 0x5a40b684f703e6 0x8f446b86ed0e8a 0xefc36c887f12de) (w 0x17b407680ab07aa 0xd43ce8721043e 0xfe4073878f00ea 0x9c059800903c6)) (q (w 0x21aa013c62d0032 0x241fc802705e2 0x9844dd4027815e 0x72c09081f9088a) (w 0x1ba415388f30436 0x9e0f180270566 0x6401ac10109dd 0x241fc80ff04b6)))) (q (q (q (w 0xd74222816f0062 0x9c08682b302e2 0x13622281730b82 0xaa036c0c10011) (w 0xc40c181ad000a 0x2904015400583a2 0x9c0398113000a 0x1e340008130800b)) (q (w 0xac4778a450812 0x1420e84411072 0x73c0e8800900da 0x13401380310046) (w 0x6039801f00e6 0x1d62002c1370dc5 0x89c3c8877502ca 0x102405c8072803f))) (q (q (w 0x65a015c0270056 0x13601381cf03a2 0x9643bd82f1018d 0xc401185ed02de) (w 0x1952036c009084e 0x1dfc3ce847701da 0xfe43c7842700da 0x17b40b782590012)) (q (w 0x39c018821f0046 0x7c00c80310046 0x5bc000802b009a 0x5c401a4001804e) (w 0x1cb447e88cb06ba 0xacc3c680ed098e 0x3541fc864d0cd6 0xafc01185ed09e2)))))) (q (q (q (q (q (w 0x406e80090182 0x7c00c80fa803f 0x2400080dd07f2 0x9e0b5809a803f) (w 0x1f42a881671275 0x1e3408a80450046 0x20bc15f88310272 0x35400483f911da)) (q (w 0x27e4075801f01ba 0x403889250446 0xae03982c3042e 0x640d98b210385) (w 0x27e401580c3002e 0xb0c10b89250446 0x1c429b80010012 0x1e2015c07301d6))) (q (q (w 0x97c0b580030502 0x1f430a866d02aa 0x35425a82bf0046 0xac47e842511da) (w 0x374004801f105e 0x6441c40038002 0xe00080dd0006 0x1c34508805b053d)) (q (w 0x36400486e3002e 0xac29b80010196 0x2400186790006 0x60c0cf884c8007) (w 0xc10b8925036e 0x155c09b807300b6 0x7e00080cb01b2 0x643ae802710b5)))) (q (q (q (w 0x19c42b8879500b2 0x21143bc8823018e 0x406e80d5017e 0x108c1df80c30006) (w 0x13e2013c0090182 0x9c015c073033e 0x3d40d04027803e 0x2c33885710f16)) (q (w 0x9c2238095103e 0x406e80d507f2 0x7c21180c3077e 0x27e2005c0090182) (w 0xb0c03881b90446 0x15c43c48073042e 0x5400280c70ce2 0x304211800b0df6))) (q (q (w 0x32c06e80d501b2 0x2406183bf0002 0x3ea002c009002e 0xacc00c878d06a2) (w 0x22401183f9103a 0x20cc47e8009003e 0xc00080dd000a 0x20e44f2878c8017)) (q (w 0x1c8c00c8817113a 0x19c412686110eae 0x17b40058447105e 0x207400f80890046) (w 0x2447683f911fa 0x37413780031066 0x20cc01580050002 0x406e800504de))))) (q (q (q (q (w 0x125429d40018006 0x1623482da8007 0x1ca004c0d70589 0x121c008400b836a) (w 0x150407e40158932 0x10ec01f4017887a 0x7e06481448033 0x30a013c43d029d)) (q (w 0x10ec08e402b9642 0xd630381a28063 0x7aa01fc6070331 0x7e410e40458bda) (w 0x16602082c6809b 0x65202dc0010549 0x17bc02f406d8b16 0x1d631f81d680bf))) (q (q (w 0x1ca03ec20d00e5 0x8640394089828e 0x2560d380728117 0x1ca04dc20500e5) (w 0x6ac03940ab8406 0x1ae0358072815f 0x1ca038c07100e5 0x604039406580ca)) (q (w 0x2e60cd80728167 0x1ca063c19d00e5 0x6c403940c9833e 0x1ce0db807281af) (w 0xcda073c0010dcd 0x2c1a075c43d00e2 0xac42a240fb8c0a 0x181437a82b50b26)))) (q (q (q (w 0x10fc57e40fd8dea 0x8fa07fc34b0616 0x1f40954101876a 0x1f404d81c6822b) (w 0x476038833880fb 0x382090c0b501cd 0x122404f40e18762 0x27e16580e1160a)) (q (w 0x3d4078c0f101cd 0xbfc064854881eb 0x4c6045812a825f 0x72a09ac0010ff9) (w 0x4de0f783f1129a 0x9209cc0d903ed 0x9a40e240258052 0xa60f78257034a))) (q (q (w 0x4f6095852f0015 0x54209fc3870939 0xd940c841418c0e 0x15ec5ad86410462) (w 0x145a0a2c1e70c3e 0x20442f48249157a 0xf3c26e8a6f0532 0x29e42cd80b0828f)) (q (w 0x18c30381450462 0x53e55e814b8282 0x54618480f30d91 0x54421e80f31131) (w 0x54629b83d109ba 0x181c0a8814514f1 0x15ec4c7415180c6 0x20042c980b114f2))))))))) (q (q (q (q (q (q (q (w 0x546073806302a2 0xa5a0b2c6070289 0x11742cd8255024e 0x29e426e80b114de) (w 0x181c30f815102ca 0x49e07383d100c6 0x49e0938141035d 0x137406d801b0531)) (q (w 0x79c1228145001a 0x18c3038517048e 0x2ec0108127029e 0x2c40b2800c8037) (w 0x18c093801b0b26 0x4200dc0bb0042 0x18c2c980b102ca 0x13741318a6e824f))) (q (q (w 0x6c03181650022 0x20420a0c0bb0042 0x130c06d8a6f049e 0x15ec31e803f0022) (w 0xfe03186070afa 0x5403084dd0021 0x18c30385fb15f2 0x239c1ca803e802b)) (q (w 0x540f3814b04a6 0x6c09385170282 0x2ec0108063029e 0x543388022802b) (w 0x164c0974015826a 0x71c044812a8037 0x202201fc0b90086 0x19bc00a80438002)))) (q (q (q (w 0x31c06f4015826a 0x4400980e680c3 0x124c241800d801a 0x13840fa80928023) (w 0x10ec359830309aa 0x4e268830103aa 0x1432049c2bf0ff1 0xb40ee89e9029a)) (q (w 0x5405d80210876 0x4e402986e6805b 0xc0c0f3807501b7 0x441d484d10876) (w 0x5405d8021005a 0x16540094021857e 0xb5429482728027 0x10424783c903da))) (q (q (w 0xb621981dd0e92 0xd44e9820f14f1 0x57c00a84d30876 0x2a5c09e40758042) (w 0x47403882fd13b6 0x1d401d83b50872 0xee00a802102be 0x29e203ac01503be)) (q (w 0x26dc28283b304ea 0x8400a844102be 0x9a405181e28177 0x8b206fc07501ba) (w 0x24cc44780df000a 0x12341d4873d0b32 0x11040af80bb019a 0xec0108075002a))))) (q (q (q (q (w 0x13342948a78800b 0x54220800509ae 0x1603a802102be 0x57c350834b0199) (w 0x84002807502b6 0x2a407f40bb802a 0x29e4164815b087e 0x1405d84d7099a)) (q (w 0x57c00a80750076 0x11041f640058042 0xaac0e485cf0bc6 0xee01e86050b26) (w 0x5401ec2ed03bd 0x1d6010815f000a 0x164c545897d03a5 0x14085815e8153))) (q (q (w 0x33401d40bb8042 0x29e41d984d300ea 0x140c480bb09ae 0xee010801502be) (w 0x1e9419d80af0a8d 0x1fc53c843f0392 0x197c26984d703be 0xec1da81bf0152)) (q (w 0x140c485930c0a 0x16010801502be 0xc400c80350019 0x160008004802b) (w 0x142200cc03f01ad 0x32010c481099a 0x2a2c4dc80318752 0xd62c981890402)))) (q (q (q (w 0x27a403485290019 0xc006403b8866 0x39a001c9e913d6 0x1a605a803f80ca) (w 0x1fe203ac8650269 0x51c006407f8d02 0x18c0f38247028a 0x572054c6070c3e)) (q (w 0x9a402681e3056e 0x6401f812a809b 0x35413881e10136 0xfe13481f904d6) (w 0x20042aa80a900fd 0xbac04340a98fee 0x1343b580bf0066 0x1ffc13481f9007e))) (q (q (w 0x1c942aa8075052a 0x1fe400288010412 0x1ff405488070fee 0x13400a81de809b) (w 0x10b409a40158002 0x1d605980e6809b 0x21e07c80f3027a 0x442054c0890229)) (q (w 0x54038843d010e 0x5fa057c07f010f 0x1f40b1808f0496 0x4ac0258279008e) (w 0x4f422580a90016 0x142b8878700e2 0x11e401f876b077e 0x844237826903f2)))))) (q (q (q (q (q (w 0x5843fd87fd100e 0x21c0578015009a 0x563fc808703be 0x11e005804f0279) (w 0x5a00ac0010029 0xbec03880eb05a6 0x5a025cb590192 0x1c421e83c7063e)) (q (w 0xbec2c9809d0036 0x3200bca930bc6 0x13e03181450162 0xcc0e3821b0389) (w 0x17413481f900c2 0x13c01140338a2a 0x1ffa027c6050b26 0x5c3fb8033052a))) (q (q (w 0x5e00a8605009e 0x13e04d80c700e5 0x1fea00bc0170ff9 0x3f2043c0170186) (w 0x18417b81c7018a 0x9a40fc818702ae 0x1814326851500ba 0xcc08b405d8036)) (q (w 0x269c3c340618fee 0x16ba047c4ad096e 0x1dac194801f020e 0xb844bb813b0226) (w 0x3f405280fb012a 0x4e406d81e30316 0x146c05f85ad04b2 0x235c44180550132)))) (q (q (q (w 0xefc237862d0c9a 0x23c03887ff0036 0xaba00fc6050b26 0x42419a80d90196) (w 0x13dc17080e90736 0x1b64377897b07fe 0x13c0e3808f003e 0x164c30280710152)) (q (w 0x17400d83bf08de 0x21c3fd807f00c2 0x17c400a8605000a 0x409a8017009a) (w 0x5c01e8014802f 0x5600a8017006a 0x5400bc0010ff1 0x6e00087fe802b))) (q (q (w 0x19c00fc4870019 0xd63038af900c6 0xa407380250225 0x181c21b80dd12a2) (w 0x9600a81ef0792 0x27c48680cf0f2d 0xf6165843501c2 0xa3c0d280bd12e9)) (q (w 0x145c486811b007a 0x56c13d89510822 0xd41e48607086a 0x9600a802503de) (w 0x37401480b701cd 0x2a041e484370106 0x5401d8025002a 0x10dc06e8956804b))))) (q (q (q (q (w 0x34014c1ef0792 0x5401284e309ba 0x1dac0b38786804b 0xe452f80e6806b) (w 0x3201cc071129e 0xee0c681dd03da 0x1fe43fe846f100d 0xe21d8002807b)) (q (w 0x15624d84890019 0x16202ec75b0019 0x10e40ee856b0f2e 0x15e02b821480b3) (w 0x472030ca4f1581 0x18e21e83a705ea 0x202033c43b1449 0x39a03fc4bf0232))) (q (q (w 0x12cc0424081824a 0x10c409a4083895e 0x23e0498836810f 0x151c2a4872f0f31) (w 0x10cc247803a8127 0xc61d98030812b 0x119456f82130d3d 0x126400f40998582)) (q (w 0x30401b808e803f 0x20e2017c123005e 0x1c4080409d802a 0xe621e8038813f) (w 0x2963fc80ad0fed 0x10f407b802700b9 0x14a4010800c804f 0x3e22083b9001e)))) (q (q (q (w 0x37413482370ca5 0x34c13e40218046 0x78c0e2821b007e 0x3740008269046e) (w 0x86010862d03f2 0x1761e2846b00fd 0x4f200cc09b0031 0x12c038800b13c2)) (q (w 0x4f2025c43d04d2 0x1d4203fc0e700ca 0x1fc12680b50262 0x9ac3fb80e30ed6) (w 0xcc0fc8001007e 0x8c01082690516 0x88400c807e815b 0x194c119826b0462))) (q (q (w 0x12c1458033015a 0xb44134802103f2 0x1bb457287508033 0x1dac09585430116) (w 0x14134803f00e2 0x185425a83bf084e 0x30c00a8809014a 0x6401080010ff2)) (q (w 0xfe01080168033 0x2d4005843b13c1 0x9a40fc826b00fe 0x84000813503be) (w 0x4d2005c5370032 0x8401940198032 0x2c400812d0c12 0x30416880190002))))))) (q (q (q (q (q (q (w 0x1e1a005c03f0032 0x71a00cc79b057e 0x18c03040218436 0xce06e83c903de) (w 0x7e0058285003e 0xa1402a84370065 0x243431b40338016 0x220c3fb813704f6)) (q (w 0x22040aa8741010e 0x1e1c3b5826d0bde 0x25d422d844f0ffe 0x7bc01186150066) (w 0x3741e4864d0e66 0x2c142845f086e 0x1ff43fd8437003e 0x176c13b401f8ff2))) (q (q (w 0x3dc5968ac1004e 0x3741178029086e 0x9e00583c903de 0x1fea019c44300b5) (w 0x1492013c7f9004e 0x9c00f403f8a42 0x39405981c4803f 0x24344e0402783de)) (q (w 0x1c408780cb01b2 0xfa025c00b087a 0x3bc0bb845f11f2 0x354112820b0482) (w 0x42201fc1e710f6 0xfc011405580d2 0x25e414682950e4a 0x1ff401c81ff0fee)))) (q (q (q (w 0x7c005804d0ffe 0xd602d80348073 0x84417d89c10225 0xfe0058071087a) (w 0x104c06580d91219 0x12ec3c380f7021e 0xd401f8097095a 0x1ff41ea843d00e2)) (q (w 0x1ea01ac76b000a 0x1a6c0de80990266 0x8c40bc81e50d32 0xcb400e81cd04b2) (w 0x54c38082410de6 0x1c94395802311ae 0x1fdc4bc828d052a 0x200c3ff803503fe))) (q (q (w 0x1dac238804d000a 0x1f0401c800b0ffa 0x39a00ec7fb003e 0x7e08f80dd03ee) (w 0x1ffa00ec0010039 0xdc00e40358016 0x741fc81608073 0x3201cc0230072)) (q (w 0x4a4081403f83e2 0x1c94141888300be 0x282c037804500da 0x200c43482110c22) (w 0x7433784b507f2 0x185428885370f82 0xd401c800b0be6 0x2a4010825c806b))))) (q (q (q (q (w 0x5643c34021809e 0x39c0ff810506a2 0x19405a80710102 0x2c06e81ef0042) (w 0x7fc0198786808b 0x1dac23b806f02aa 0x109c4018801008a 0x19bc00586150f82)) (q (w 0x2cc0784033803a 0x354138808d0212 0x8ec11e404580e2 0x13621384b500f2) (w 0x22c1db80a70b69 0x1dac026816b0ea2 0xac0278787008a 0x1fe401e8071077e))) (q (q (w 0x18b400e80a51002 0xe433780330016 0xdc403401d806a 0xce2f38ac08057) (w 0x1ca00ec0010039 0x7409a40358156 0xed402b8648803b 0xe600580950872)) (q (w 0x1f426880110551 0x1d201cc0590072 0x12c17e804701e6 0x1041da811d00e2) (w 0x19407a403d8876 0x6a020c10d0226 0x19c073401b8016 0xb5c09c8053001a)))) (q (q (q (w 0x11621d81dd03ce 0xa44088871b0241 0x32023c43b01ee 0x1642b5870d0026) (w 0x1140ee82310136 0xf2009c00b0876 0xea40fe403d813e 0x4611880110c7e)) (q (w 0xb8a025c0030039 0x12b4006865d0766 0x4444e803b03da 0x8c431c809b0e46) (w 0xb402281dd011e 0xafc14387f70876 0x7401180190072 0x1f409f400d800a))) (q (q (w 0x13440a4821b0c6e 0x2b0456c8139004e 0xf2406e82750052 0x1fdc15e87f903de) (w 0x421d803d0ed6 0x46005862d000a 0x6c025801d001a 0x36168801d008e)) (q (w 0x7400980110045 0x3400d801d0006 0x374020400385a2 0xbc024400d8882) (w 0x1e1a008c3f909e2 0x43b540138002 0x6e01b80228033 0x9d40dd803f0239)))))) (q (q (q (q (q (w 0x8e005843f076a 0x6e00e801b0c5a 0x7fc009842906a1 0x74000800d0fee) (w 0x74008801b0016 0xc00e80c1002e 0x63c09c80328007 0x20c13240118016)) (q (w 0x2200bc39d010a 0x56402a400983de 0xe84049401b81aa 0x31c00d81430f16) (w 0x39c115810501a2 0x19405a801f0102 0x7bc2c9802100a2 0x2c302801501ba))) (q (q (w 0x19840518010803b 0xdc2c980310046 0x110406e81ef0c0a 0x2e401a401184ea) (w 0x22405981c701ce 0x10a00fc21b034a 0x236c08940238006 0x2743fb807101ba)) (q (w 0x1602013c0010006 0x8400e806b096e 0x762188005061a 0x3a4076801b0025) (w 0x144415d80830e5a 0x2064002801d1002 0x1ffc01282d1006e 0x2c001830d03fe)))) (q (q (q (w 0x21ec168802b0f82 0x1afc39187070e4a 0x1ffc050872b0de6 0x8c01280050862) (w 0xaec00b40138016 0x1e0018511000e 0x1c9c06884ad0471 0x76412c824b0cd2)) (q (w 0x2cc00f80db01ce 0x1cc09581c70192 0x13c30285930152 0x1ac04880071002) (w 0x10c400281ef01ba 0x9416880371032 0x11dc18681ff0ffe 0x2c3a8808b0ed6))) (q (q (w 0x1afc009876b049a 0x1cac43d887f0e0e 0x7fc05087250e46 0xc343e087ff0056) (w 0x941688431000a 0x9c000800b0046 0x1cb2003c003013a 0x1744008085098a)) (q (w 0x1e1c008807701da 0x3400c80910ea2 0x1c1c06e800f0012 0xac17287250e46) (w 0x143e087fd0ffe 0x9416880371032 0x400580030046 0xc003809d004e))))) (q (w 0x41ea80148003 0x46 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h60 h76 h80 h81 h91 h116 h120 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u26 := (R u60 (R u28 (R u27 Z1398 27) 28) 60)
  have u32 := (R u60 (R u28 (R u27 Z1401 27) 28) 60)
  have u20 := (R u60 (R u28 (R u27 Z1403 27) 28) 60)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720288 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4072 u32 32),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1213,(R Z2194 u59 59),(R u121 Z2981 121)⟩,⟨(R Z297 u69 69),Z1553,Z2356,Z3328⟩,⟨(R u76 Z593 76),Z1808,Z2461,Z3776⟩,⟨Z923,(R u37 Z1970 37),Z2796,Z3961⟩⟩,⟨⟨⟨Z61,Z4106,Z61,Z61⟩,(R u121 Z1268 121),Z2225,(R u121 Z3137 121)⟩,⟨(R Z401 u80 80),(R (R (R Z1655 u80 80) u92 92) u128 128),Z2376,Z3521⟩,⟨Z650,Z1844,Z2564,Z3854⟩,⟨Z981,Z2024,Z2850,(R Z3983 u26 26)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4132,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u27 Z1358 27),(R u76 Z2262 76),(R Z3205 u128 128)⟩,⟨Z466,Z1728,Z2398,Z3661⟩,⟨Z705,(R u101 Z1890 101),(R Z2618 u59 59),Z3882⟩,⟨(R u85 Z1062 85),(R u57 Z2070 57),(R u57 Z2925 57),(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4160,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1527,Z2330,(R Z3259 u128 128)⟩,⟨Z503,Z1765,Z2424,Z3724⟩,⟨(R Z775 u80 80),Z1931,(R u101 (R u85 Z2736 85) 101),Z3917⟩,⟨(R u85 Z1111 85),Z2142,(R u121 Z2941 121),(R Z4039 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4078 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u120 Z1217 120),Z2205,(R u121 Z3039 121)⟩,⟨Z333,Z1582,Z2362,Z3341⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z1814,(R (R Z2485 u80 80) u128 128),Z3786⟩,⟨Z927,(R u101 Z1986 101),Z2823,Z3968⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4112,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1331,(R u60 Z2231 60),(R u121 Z3150 121)⟩,⟨Z406,(R u37 (R u1 Z1666 1) 37),Z2380,Z3579⟩,⟨(R Z665 u69 69),Z1849,Z2586,Z3861⟩,⟨Z1018,(R u120 Z2045 120),(R u120 Z2901 120),Z3993⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4139,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1475 85),Z2276,Z3209⟩,⟨(R u76 Z486 76),Z1749,Z2406,Z3670⟩,⟨(R Z720 u80 80),(R u101 Z1895 101),(R Z2643 u116 116),Z3896⟩,⟨Z1076,(R u121 Z2093 121),(R (R u57 Z2929 57) u59 59),(R Z4024 u20 20)⟩⟩,⟨⟨Z183,Z1533,Z2336,Z3263⟩,⟨Z512,Z1774,Z2428,Z3752⟩,⟨Z786,(R u101 Z1935 101),Z2753,(R Z3944 u26 26)⟩,⟨(R u21 Z1144 21),Z2161,(R u121 Z2945 121),(R Z4043 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4088,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u120 Z1223 120),Z2217,(R u60 (R Z3073 u59 59) 60)⟩,⟨Z346,Z1589,Z2368,Z3458⟩,⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z1821,(R u57 Z2490 57),Z3810⟩,⟨(R Z934 u81 81),(R u101 Z1996 101),(R Z2830 u56 56),Z3972⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4116,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1338 u92 92),(R u60 Z2240 60),Z3179⟩,⟨(R u65 Z437 65),(R u101 (R u65 Z1698 65) 101),Z2385,Z3632⟩,⟨Z671,(R Z1865 u116 116),(R Z2591 u116 116),Z3873⟩,⟨(R (R Z1037 u92 92) u116 116),Z2050,(R (R u120 Z2909 120) u128 128),Z4001⟩⟩,⟨⟨⟨Z141,Z4146,Z141,Z141⟩,(R u85 Z1487 85),(R u101 Z2307 101),Z3220⟩,⟨Z495,Z1753,Z2413,Z3710⟩,⟨Z747,(R u101 (R Z1904 u69 69) 101),(R u60 Z2649 60),(R Z3903 u32 32)⟩,⟨(R u21 Z1086 21),(R u121 Z2106 121),(R u121 Z2933 121),(R Z4028 u20 20)⟩⟩,⟨⟨(R u76 Z187 76),Z1540,Z2342,(R u60 Z3276 60)⟩,⟨(R u76 Z539 76),Z1788,Z2435,Z3760⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1939 101),(R Z2776 u56 56),Z3950⟩,⟨(R u85 Z1159 85),Z2166,(R u60 (R u57 Z2949 57) 60),(R Z4049 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4102,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u120 Z1227 120),Z2221,(R u57 Z3112 57)⟩,⟨Z353,(R Z1605 u91 91),Z2372,Z3488⟩,⟨Z622,Z1839,Z2541,Z3825⟩,⟨(R Z959 u20 20),Z2009,(R u120 Z2840 120),Z3976⟩⟩,⟨⟨⟨Z88,Z4123,Z88,Z88⟩,(R u28 (R u27 Z1346 27) 28),Z2254,Z3183⟩,⟨(R u65 Z446 65),Z1723,Z2390,Z3653⟩,⟨Z678,(R Z1869 u116 116),Z2601,Z3878⟩,⟨(R (R Z1041 u92 92) u116 116),(R u120 Z2057 120),(R u57 Z2916 57),Z4013⟩⟩,⟨⟨⟨Z174,Z4152,Z174,Z174⟩,Z1500,(R u101 Z2317 101),(R Z3233 u59 59)⟩,⟨(R u76 Z499 76),Z1760,Z2417,Z3718⟩,⟨(R Z771 u80 80),(R u37 Z1908 37),(R u37 (R u21 Z2710 21) 37),Z3909⟩,⟨(R u85 Z1107 85),Z2138,(R u121 Z2937 121),(R (R Z4035 u26 26) u32 32)⟩⟩,⟨⟨Z284,Z1544,Z2346,Z3321⟩,⟨(R u76 Z547 76),Z1798,Z2457,Z3769⟩,⟨(R (R Z904 u20 20) u26 26),(R u37 Z1959 37),(R u120 Z2792 120),Z3954⟩,⟨(R u85 Z1169 85),Z2170,(R u121 Z2977 121),(R Z4068 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4073 u32 32),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1214,(R Z2195 u59 59),(R u121 Z2982 121)⟩,⟨(R Z298 u69 69),(R u27 Z1566 27),Z2358,Z3329⟩,⟨(R u76 Z595 76),Z1809,Z2472,Z3780⟩,⟨Z924,(R u37 Z1972 37),Z2797,(R Z3963 u20 20)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4107,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u121 Z1271 121),(R u60 Z2226 60),(R u121 Z3138 121)⟩,⟨(R Z403 u80 80),(R (R Z1656 u80 80) u128 128),Z2377,Z3524⟩,⟨Z651,Z1845,Z2565,Z3858⟩,⟨(R (R Z983 u81 81) u91 91),Z2029,(R u120 Z2888 120),(R Z3987 u32 32)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4133,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R u27 Z1367 27) u59 59),(R u76 Z2264 76),(R Z3206 u128 128)⟩,⟨Z477,Z1729,Z2399,Z3663⟩,⟨Z707,(R u101 Z1891 101),(R Z2619 u59 59),Z3883⟩,⟨(R u85 Z1064 85),(R u57 Z2074 57),(R u57 Z2926 57),(R Z4021 u20 20)⟩⟩,⟨⟨⟨Z180,Z4167,Z180,Z180⟩,Z1529,Z2332,(R Z3260 u128 128)⟩,⟨Z504,Z1770,Z2425,Z3735⟩,⟨Z776,(R u101 Z1932 101),(R u101 (R u85 Z2742 85) 101),Z3940⟩,⟨(R u85 Z1112 85),Z2143,(R u121 Z2942 121),(R Z4040 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4080,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1219,Z2213,(R (R Z3050 u91 91) u124 124)⟩,⟨Z334,Z1583,Z2365,Z3352⟩,⟨(R (R u76 Z613 76) u80 80),Z1817,(R (R Z2486 u80 80) u128 128),Z3787⟩,⟨Z929,(R u101 Z1987 101),Z2824,Z3969⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4113,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1335 u92 92),Z2234,Z3155⟩,⟨(R u1 Z408 1),(R u37 (R u1 Z1672 1) 37),Z2381,Z3591⟩,⟨(R Z668 u69 69),Z1851,(R Z2588 u116 116),Z3863⟩,⟨Z1021,(R u120 Z2047 120),(R (R u120 (R Z2906 u116 116) 120) u128 128),Z3995⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4140,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1481 85),(R u37 Z2278 37),(R Z3210 u128 128)⟩,⟨(R u76 Z488 76),Z1750,Z2409,Z3672⟩,⟨(R Z723 u80 80),(R u101 Z1896 101),(R Z2644 u116 116),Z3897⟩,⟨(R u21 Z1081 21),(R u121 Z2096 121),(R u121 Z2930 121),(R Z4025 u20 20)⟩⟩,⟨⟨(R u76 Z184 76),Z1537,Z2339,(R u60 Z3265 60)⟩,⟨(R u27 Z528 27),Z1782,Z2429,Z3756⟩,⟨Z792,(R u101 Z1936 101),Z2770,(R Z3946 u32 32)⟩,⟨(R u85 Z1156 85),Z2162,Z2946,(R Z4044 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4090,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u120 Z1224 120),Z2218,Z3105⟩,⟨(R Z347 u69 69),Z1595,Z2369,Z3463⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z1824,Z2511,Z3820⟩,⟨Z936,(R u101 Z1997 101),(R u120 Z2837 120),Z3973⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4117,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1339,Z2250,Z3180⟩,⟨(R u65 Z440 65),(R u101 (R u65 Z1703 65) 101),Z2387,Z3644⟩,⟨Z672,Z1866,Z2592,Z3874⟩,⟨(R Z1038 u116 116),(R u120 Z2051 120),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z4003⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4147,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u85 Z1488 85),(R u101 Z2310 101),Z3221⟩,⟨(R u76 Z496 76),Z1754,Z2414,Z3712⟩,⟨Z749,Z1905,Z2650,Z3905⟩,⟨(R u85 Z1103 85),(R u121 Z2109 121),(R u121 Z2934 121),(R Z4029 u20 20)⟩⟩,⟨⟨Z190,Z1541,Z2343,Z3317⟩,⟨(R u76 Z542 76),Z1791,Z2437,Z3762⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1940 101),(R Z2777 u56 56),Z3951⟩,⟨(R u85 Z1166 85),Z2167,(R u57 Z2951 57),(R Z4065 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4103,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u120 Z1228 120),Z2222,(R u57 Z3117 57)⟩,⟨Z383,Z1634,Z2373,Z3495⟩,⟨Z645,Z1840,Z2553,Z3830⟩,⟨Z968,Z2011,(R u120 Z2841 120),Z3979⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4124,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u28 (R u27 Z1347 27) 28),(R u76 Z2256 76),Z3184⟩,⟨(R u65 Z447 65),Z1724,Z2392,Z3654⟩,⟨Z683,(R Z1870 u116 116),Z2606,Z3879⟩,⟨(R u21 Z1049 21),Z2059,(R u57 Z2917 57),Z4015⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4153,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1510,(R u101 Z2320 101),(R Z3234 u59 59)⟩,⟨(R u76 Z500 76),Z1761,Z2418,Z3719⟩,⟨(R Z772 u80 80),(R u37 Z1910 37),(R u37 (R u21 Z2716 21) 37),Z3910⟩,⟨(R u85 Z1108 85),Z2139,(R u121 Z2938 121),(R Z4036 u26 26)⟩⟩,⟨⟨Z289,Z1545,Z2347,Z3322⟩,⟨Z551,Z1799,Z2458,Z3773⟩,⟨Z920,(R u37 Z1960 37),(R u120 Z2793 120),Z3956⟩,⟨(R u85 Z1170 85),Z2185,(R u121 Z2978 121),(R Z4069 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4074 u32 32),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u120 Z1215 120),Z2201,(R u121 Z3036 121)⟩,⟨Z300,(R u27 Z1571 27),Z2359,Z3331⟩,⟨(R u76 Z600 76),Z1811,(R Z2482 u128 128),Z3782⟩,⟨Z925,(R u37 Z1974 37),Z2804,(R Z3964 u26 26)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4108,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1280 121),Z2228,(R u121 Z3143 121)⟩,⟨(R Z404 u80 80),(R (R (R Z1657 u80 80) u92 92) u128 128),Z2378,Z3525⟩,⟨Z656,Z1846,Z2567,Z3859⟩,⟨(R (R Z988 u81 81) u91 91),Z2042,(R u120 Z2889 120),Z3989⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4134,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1449 21),(R u76 Z2267 76),(R Z3207 u128 128)⟩,⟨(R (R Z480 u12 12) u26 26),Z1732,Z2400,Z3665⟩,⟨(R Z718 u80 80),(R u101 Z1892 101),(R Z2641 u116 116),Z3885⟩,⟨(R u85 Z1066 85),(R u57 Z2076 57),(R u57 Z2927 57),(R Z4022 u20 20)⟩⟩,⟨⟨(R u76 Z181 76),Z1530,Z2333,(R Z3261 u128 128)⟩,⟨Z505,Z1771,Z2426,Z3737⟩,⟨Z779,(R u101 Z1933 101),(R u101 (R u85 Z2745 85) 101),Z3941⟩,⟨Z1129,Z2154,(R u121 Z2943 121),(R Z4041 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4082,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u120 Z1221 120),Z2214,(R u60 (R u28 Z3070 28) 60)⟩,⟨Z343,Z1587,Z2366,Z3412⟩,⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z1818,(R (R Z2487 u80 80) u128 128),Z3789⟩,⟨(R Z930 u81 81),(R u101 Z1988 101),Z2826,Z3970⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4114,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1336 u92 92),(R u60 Z2235 60),Z3158⟩,⟨(R u1 Z411 1),(R u37 (R u1 Z1678 1) 37),Z2382,Z3598⟩,⟨(R Z669 u69 69),Z1853,(R Z2589 u116 116),Z3866⟩,⟨Z1027,Z2048,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z3997⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4141,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1482 85),Z2299,Z3211⟩,⟨(R u76 Z489 76),Z1751,Z2411,Z3707⟩,⟨Z724,(R u101 Z1898 101),(R Z2645 u116 116),(R Z3900 u20 20)⟩,⟨(R u21 Z1083 21),(R u121 Z2100 121),(R u121 Z2931 121),(R Z4026 u20 20)⟩⟩,⟨⟨(R u76 Z185 76),Z1538,Z2340,Z3267⟩,⟨(R u27 Z531 27),Z1785,Z2430,Z3758⟩,⟨(R (R Z798 u12 12) u32 32),(R u101 Z1937 101),Z2771,Z3948⟩,⟨(R u85 Z1157 85),Z2164,(R u60 (R u57 Z2947 57) 60),(R Z4045 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4092,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1225,Z2219,(R u57 Z3106 57)⟩,⟨(R Z349 u69 69),Z1599,Z2370,Z3467⟩,⟨Z618,Z1828,(R u121 Z2516 121),Z3821⟩,⟨(R u27 Z954 27),(R u101 Z1998 101),(R u120 Z2838 120),Z3974⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4119,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1340 u92 92),Z2251,Z3181⟩,⟨(R u65 Z441 65),(R u101 (R u65 Z1704 65) 101),Z2388,Z3645⟩,⟨Z674,(R Z1867 u116 116),(R Z2593 u116 116),Z3875⟩,⟨(R (R Z1039 u92 92) u116 116),(R u120 Z2054 120),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4005⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4148,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1493 85),(R u101 Z2311 101),Z3231⟩,⟨(R u76 Z497 76),Z1755,Z2415,Z3713⟩,⟨Z765,(R u37 Z1906 37),(R u60 Z2655 60),Z3906⟩,⟨(R u85 Z1104 85),Z2117,(R u121 Z2935 121),(R Z4032 u20 20)⟩⟩,⟨⟨Z261,Z1542,Z2344,Z3318⟩,⟨(R u76 Z543 76),Z1796,Z2438,Z3763⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1941 101),(R u120 Z2790 120),Z3952⟩,⟨(R u85 Z1167 85),Z2168,(R u57 Z2952 57),(R Z4066 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4104,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u57 (R u27 Z1248 27) 57),Z2223,(R u57 Z3118 57)⟩,⟨Z386,(R (R Z1653 u80 80) u92 92),Z2374,Z3505⟩,⟨Z647,Z1842,Z2562,Z3833⟩,⟨Z969,Z2016,(R u120 Z2842 120),Z3980⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4128,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u28 (R u27 Z1349 27) 28),(R u76 Z2258 76),Z3201⟩,⟨Z455,Z1726,Z2394,Z3656⟩,⟨Z684,(R u37 (R Z1888 u5 5) 37),(R Z2615 u59 59),Z3880⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2064,(R u57 Z2923 57),(R (R Z4017 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4158,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1520,Z2325,(R Z3236 u59 59)⟩,⟨(R u76 Z501 76),Z1762,Z2420,Z3721⟩,⟨(R Z773 u80 80),(R u37 Z1911 37),(R u37 (R u21 Z2719 21) 37),Z3911⟩,⟨(R u85 Z1109 85),Z2140,(R u121 Z2939 121),(R Z4037 u26 26)⟩⟩,⟨⟨Z290,Z1550,Z2348,Z3325⟩,⟨Z556,Z1800,Z2459,Z3774⟩,⟨Z921,(R u37 Z1961 37),(R u120 Z2794 120),Z3959⟩,⟨(R u85 Z1171 85),(R Z2191 u59 59),(R u121 Z2979 121),(R Z4070 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4077 u32 32),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1216,Z2202,(R u121 Z3037 121)⟩,⟨Z331,(R u27 Z1572 27),Z2361,Z3339⟩,⟨(R u76 Z606 76),Z1813,(R (R Z2484 u80 80) u128 128),Z3784⟩,⟨Z926,(R u101 Z1985 101),Z2806,(R Z3966 u32 32)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4109,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1319,(R u60 Z2229 60),(R u121 Z3144 121)⟩,⟨(R Z405 u80 80),(R (R (R Z1658 u80 80) u92 92) u128 128),Z2379,Z3578⟩,⟨Z657,Z1848,Z2577,Z3860⟩,⟨Z1016,(R u120 Z2043 120),(R u120 Z2895 120),Z3990⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4136,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1470,(R Z2270 u124 124),(R Z3208 u128 128)⟩,⟨(R (R Z482 u12 12) u26 26),Z1735,Z2401,Z3668⟩,⟨(R Z719 u80 80),(R u101 Z1894 101),(R Z2642 u116 116),Z3886⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u57 Z2080 57),(R u57 Z2928 57),(R Z4023 u20 20)⟩⟩,⟨⟨(R u76 Z182 76),Z1532,Z2335,(R Z3262 u128 128)⟩,⟨Z510,Z1773,Z2427,Z3739⟩,⟨Z781,(R u101 Z1934 101),(R u101 (R u85 Z2746 85) 101),(R Z3943 u20 20)⟩,⟨(R u21 Z1142 21),Z2160,(R u121 Z2944 121),(R Z4042 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4086,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1222,Z2216,(R u60 (R u28 Z3072 28) 60)⟩,⟨Z344,Z1588,Z2367,Z3415⟩,⟨(R (R u76 Z615 76) u92 92),Z1819,Z2488,Z3791⟩,⟨(R Z932 u81 81),(R u101 Z1995 101),(R Z2829 u56 56),Z3971⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4115,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1337 u92 92),(R u60 Z2237 60),Z3172⟩,⟨(R u65 Z434 65),(R u101 (R u65 Z1692 65) 101),Z2383,Z3620⟩,⟨(R Z670 u69 69),Z1857,(R Z2590 u116 116),Z3868⟩,⟨(R Z1036 u92 92),(R u120 Z2049 120),(R u120 (R Z2908 u116 116) 120),Z3999⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4143,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1484 85),(R u101 Z2304 101),Z3219⟩,⟨Z492,Z1752,Z2412,Z3708⟩,⟨Z727,(R u101 Z1901 101),Z2646,(R Z3901 u26 26)⟩,⟨(R u21 Z1085 21),(R u121 Z2102 121),(R u121 Z2932 121),(R Z4027 u20 20)⟩⟩,⟨⟨Z186,Z1539,Z2341,(R u60 Z3270 60)⟩,⟨(R u27 Z532 27),Z1787,Z2434,Z3759⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1938 101),Z2773,Z3949⟩,⟨(R u85 Z1158 85),Z2165,(R u60 (R u57 Z2948 57) 60),(R Z4048 u26 26)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4100,Z35,Z35⟩,(R u120 Z1226 120),Z2220,(R u57 Z3111 57)⟩,⟨(R Z352 u69 69),(R Z1600 u91 91),Z2371,Z3470⟩,⟨Z619,Z1830,(R Z2537 u81 81),Z3824⟩,⟨(R u27 Z956 27),(R u101 Z2000 101),(R u120 Z2839 120),Z3975⟩⟩,⟨⟨⟨Z87,Z4122,Z87,Z87⟩,(R u28 (R u27 Z1344 27) 28),(R u76 Z2253 76),Z3182⟩,⟨(R u65 Z443 65),Z1712,Z2389,Z3652⟩,⟨Z677,(R Z1868 u116 116),Z2594,Z3876⟩,⟨(R (R Z1040 u92 92) u116 116),(R u120 Z2056 120),(R u57 Z2915 57),Z4006⟩⟩,⟨⟨⟨Z173,Z4149,Z173,Z173⟩,Z1496,(R u101 Z2316 101),(R Z3232 u59 59)⟩,⟨(R u76 Z498 76),Z1758,Z2416,Z3716⟩,⟨Z767,(R u37 Z1907 37),(R u60 Z2661 60),Z3907⟩,⟨(R u85 Z1106 85),Z2135,(R u121 Z2936 121),(R Z4033 u20 20)⟩⟩,⟨⟨Z262,Z1543,Z2345,Z3319⟩,⟨(R u76 Z545 76),Z1797,Z2456,Z3764⟩,⟨Z883,Z1958,(R u120 Z2791 120),Z3953⟩,⟨(R u85 Z1168 85),Z2169,(R u57 Z2954 57),(R Z4067 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4105,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u57 (R u27 Z1251 27) 57),Z2224,(R u121 Z3132 121)⟩,⟨(R Z400 u80 80),(R (R Z1654 u92 92) u128 128),Z2375,Z3517⟩,⟨Z648,Z1843,Z2563,Z3835⟩,⟨Z972,Z2022,Z2849,(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4131,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u27 Z1353 27),Z2260,Z3204⟩,⟨Z459,Z1727,Z2395,Z3658⟩,⟨Z695,(R u101 Z1889 101),(R Z2616 u59 59),Z3881⟩,⟨(R u85 Z1060 85),(R u57 Z2067 57),(R u57 Z2924 57),(R (R Z4019 u20 20) u32 32)⟩⟩,⟨⟨⟨Z177,Z4159,Z177,Z177⟩,(R (R Z1521 u26 26) u32 32),Z2329,(R Z3258 u128 128)⟩,⟨Z502,Z1763,Z2421,Z3722⟩,⟨(R Z774 u80 80),(R u37 Z1913 37),(R u37 (R u21 Z2720 21) 37),Z3916⟩,⟨(R u85 Z1110 85),Z2141,(R u121 Z2940 121),(R Z4038 u26 26)⟩⟩,⟨⟨(R Z296 u69 69),Z1551,Z2349,Z3327⟩,⟨(R Z564 u91 91),Z1801,Z2460,Z3775⟩,⟨Z922,(R u37 Z1969 37),(R u120 Z2795 120),Z3960⟩,⟨Z1180,(R Z2193 u59 59),(R u121 Z2980 121),(R Z4071 u32 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
