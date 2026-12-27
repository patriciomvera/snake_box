import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 92368640737296) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226791) (lf 6107619411) (lf 140203773452463)) (node (node (lf 25840603766799) (lf 139649252048936) (lf 25840603766799) (lf 25840603766799)) (lf 12819325083) (lf 16711885001) (lf 16712122584)) (node (node (lf 17044376608787) (lf 123159664394326) (lf 17044376608787) (lf 17044376608787)) (lf 55530505183301) (lf 140202833862815) (lf 3547567)) (node (lf 1026915284316102788) (lf 1695949) (lf 8781695141208057757862) (lf 3424597))) (node (node (node (lf 10000343173) (lf 116558702215196) (lf 10000343173) (lf 10000343173)) (lf 106114751766697) (lf 121510599237829) (lf 974965)) (node (node (lf 82814444134824463330082835) (lf 109964048269376) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 139100906021021) (lf 68725987057749) (lf 70926889607277)) (node (node (lf 51129237069845) (lf 15772450916) (lf 51129237069845) (lf 51129237069845)) (lf 8412670170696942895236) (lf 70925010329681) (lf 3522845)) (node (lf 2751782921) (lf 7315496973) (lf 136904835915977) (lf 3408225))) (node (node (node (lf 13355835527) (lf 117658348077086) (lf 13355835527) (lf 13355835527)) (lf 1482805) (lf 122609976631447) (lf 2023635)) (node (node (lf 117110136283283) (lf 14362894422) (lf 117110136283283) (lf 117110136283283)) (lf 4362592287) (lf 139103322218701) (lf 70927023825007)) (node (node (lf 1302673) (lf 17047683198) (lf 1302673) (lf 1302673)) (lf 127008023109831) (lf 1053968771944571074) (lf 3309873)) (node (lf 1433773) (lf 5302181903) (lf 876643) (lf 3424615))) (node (node (node (lf 13490004101) (lf 1925155) (lf 13490004101) (lf 13490004101)) (lf 319511) (lf 14564384981) (lf 8523800679)) (node (node (lf 5838659591) (lf 125357748158536) (lf 5838659591) (lf 5838659591)) (lf 1581121) (lf 69825498701911) (lf 9408965512754617893054)) (node (lf 1351717) (lf 99135754527523827993837576) (lf 1062977070778040484) (lf 3522881)) (node (lf 15906250925) (lf 12396576851988690042896) (lf 15906480301) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 116557896908816) (lf 1204359) (lf 1204359)) (lf 16040452239) (lf 14295916691) (lf 16040960177)) (node (node (lf 96217938911367) (lf 116560312827956) (lf 96217938911367) (lf 96217938911367)) (lf 68723570860061) (lf 14967087323) (lf 8523849851)) (node (node (lf 10404369013426366930962) (lf 16644751446) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 55531042086981) (lf 140202699579599) (lf 3178765)) (node (lf 6912548903) (lf 1695939) (lf 1908841) (lf 3359063))) (node (node (node (lf 11074183301) (lf 126454307012636) (lf 11074183301) (lf 11074183301)) (lf 12953460905) (lf 972894631594852500) (lf 1007735)) (node (node (lf 7748434236364146507923) (lf 125357211287616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 139101174472877) (lf 68725987057693) (lf 114852675792889672658288700)) (node (node (lf 12684861595) (lf 15435915366) (lf 12684861595) (lf 12684861595)) (lf 56630151028807) (lf 12987084341976450695256) (lf 3522847)) (node (lf 92919941079177) (lf 14832738501) (lf 15638241481) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 16644292638) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094074917) (lf 8191327264458147414166) (lf 2056371)) (node (node (lf 14295408773) (lf 15302418532) (lf 14295408773) (lf 14295408773)) (lf 69823216705567) (lf 139103053717661) (lf 115457138711704186097745982)) (node (lf 1286289) (lf 7896134315035445444742) (lf 59930430971973) (lf 3522869)) (node (lf 128655344124076) (lf 14027448463) (lf 1925347) (lf 3178861))) (node (node (node (lf 13490266249) (lf 98967321215016) (lf 13490266249) (lf 13490266249)) (lf 11437512784544167936022) (lf 136903762043081) (lf 974951)) (node (node (lf 14429708439) (lf 16644636744) (lf 14429708439) (lf 14429708439)) (lf 12953559217) (lf 69825498701855) (lf 70926889394241)) (node (lf 55528894341157) (lf 110514274869385) (lf 1892455) (lf 3424585)) (node (lf 15906349229) (lf 15101206735) (lf 1957999) (lf 3391869)))) (node (node (node (node (lf 1089541) (lf 16644177936) (lf 1089541) (lf 1089541)) (lf 26941055115281) (lf 8043744303020015894674) (lf 15906709713)) (node (node (lf 10035389090457605750796) (lf 126455917625396) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 33538661785629) (lf 9224371956933029675162) (lf 8523833403)) (node (node (lf 102815008776339) (lf 126458870415456) (lf 102815008776339) (lf 102815008776339)) (lf 125908377215173) (lf 8265145767599913156766) (lf 3178773)) (node (lf 127005338443943) (lf 1925339) (lf 57731139051561) (lf 3490135))) (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (lf 434227) (lf 52232641372183) (lf 1007699)) (node (node (lf 29139004465157) (lf 16644571200) (lf 29139004465157) (lf 29139004465157)) (lf 139100905971869) (lf 68725718491165) (lf 139105067180253)) (node (node (lf 10551960982613777399822) (lf 139653412798566) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 56630687948871) (lf 15101321433) (lf 3326245)) (node (lf 128104447385737) (lf 8707854109071898083468) (lf 128108474212521) (lf 3375461))) (node (node (node (lf 40134926016521) (lf 12080021539) (lf 40134926016521) (lf 40134926016521)) (lf 103915996881045) (lf 9076798001593970114710) (lf 1126035161941164210)) (node (node (lf 117110136283269) (lf 2031811) (lf 117110136283269) (lf 117110136283269)) (lf 140200686117051) (lf 9298167940976811278492) (lf 140204578693311)) (node (lf 1581201) (lf 44535120453701) (lf 107598678058756990325784612) (lf 3506487)) (node (lf 7315267629) (lf 16040845519) (lf 68726792429613) (lf 3285391))) (node (node (node (lf 24740957921293) (lf 116559507521576) (lf 24740957921293) (lf 24740957921293)) (lf 1531963) (lf 136904298930389) (lf 16712130775)) (node (node (lf 1237129) (lf 123159530176596) (lf 1237129) (lf 1237129)) (lf 680003) (lf 69825364418591) (lf 3227907)) (node (lf 125905692598437) (lf 128107668971721) (lf 108203214782563847118798918) (lf 3195211)) (node (lf 3288719375) (lf 15101206733) (lf 13503584176538449985582) (lf 3539325)))) (node (node (node (node (lf 2483200005) (lf 92369446043676) (lf 2483200005) (lf 2483200005)) (lf 106114751783081) (lf 102762974726248130400632852) (lf 1071986469257216176)) (node (node (lf 1543675923) (lf 138550545711156) (lf 1543675923) (lf 1543675923)) (lf 106115557187765) (lf 53332555816989) (lf 17114816731)) (node (node (lf 981886983952629915) (lf 138553498501216) (lf 981886983952629915) (lf 981886983952629915)) (lf 117111747289221) (lf 9371950412022486253726) (lf 3375389)) (node (lf 126455515504774) (lf 6241787981) (lf 128108608659625) (lf 3490139))) (node (node (node (lf 10134560903) (lf 98966650126366) (lf 10134560903) (lf 10134560903)) (lf 12550840499) (lf 103367511405016791359471638) (lf 679987)) (node (node (lf 10182836931262867980292) (lf 13423370312) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 9298010295745849426076) (lf 121510733455517) (lf 139104999932092)) (node (node (lf 14966579351) (lf 16913358972) (lf 14966579351) (lf 14966579351)) (lf 113812943986823) (lf 1859683) (lf 3309867)) (node (lf 1044931881915957384) (lf 7449747535) (lf 136904835670185) (lf 3506533))) (node (node (node (lf 13490004103) (lf 14362001443) (lf 13490004103) (lf 13490004103)) (lf 846776247694688404) (lf 53332287348809) (lf 7852564565)) (node (node (lf 5838659603) (lf 17047249022) (lf 5838659603) (lf 5838659603)) (lf 140200551866527) (lf 53332690034775) (lf 1148555360443678910)) (node (lf 303139) (lf 48933166964745) (lf 130307766132901) (lf 3350935)) (node (lf 7315234829) (lf 53331750412305) (lf 15906676941) (lf 3359091))) (node (node (node (lf 918828892453732493) (lf 126455112319016) (lf 918828892453732493) (lf 918828892453732493)) (lf 12819341499) (lf 16711885013) (lf 1144050661371723990)) (node (node (lf 14563844233) (lf 15772319828) (lf 14563844233) (lf 14563844233)) (lf 1728707) (lf 140202833862875) (lf 3350935)) (node (lf 99517413499013) (lf 8560262138234951729288) (lf 128108608413863) (lf 3342667)) (node (lf 7449468943) (lf 1728595) (lf 17114718415) (lf 3441023))))) (node (node (node (node (node (lf 1106053) (lf 9664225296) (lf 1106053) (lf 1106053)) (lf 16040452263) (lf 5839151123) (lf 140203773255855)) (node (node (lf 43432789811215) (lf 105565196386356) (lf 43432789811215) (lf 43432789811215)) (lf 9224227824150620029082) (lf 9150593986187843240136) (lf 136905708339416)) (node (node (lf 32437673631771) (lf 125358687682646) (lf 32437673631771) (lf 32437673631771)) (lf 55531042054213) (lf 140202699612375) (lf 3383707)) (node (lf 1026919682631049348) (lf 1679555) (lf 9076843046387410583718) (lf 3473749))) (node (node (node (lf 11074084997) (lf 117658213859356) (lf 11074084997) (lf 11074084997)) (lf 11879686313) (lf 121510330671253) (lf 1007733)) (node (node (lf 10403094675) (lf 116561118134336) (lf 10403094675) (lf 10403094675)) (lf 106115557138605) (lf 53332555767837) (lf 68727732019293)) (node (node (lf 10478164998020038606868) (lf 16644866148) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 8412670172895966150788) (lf 70925010313305) (lf 3359007)) (node (lf 2751766537) (lf 14027432133) (lf 136904835915945) (lf 3440993))) (node (node (node (lf 11208417415) (lf 123155906297886) (lf 11208417415) (lf 11208417415)) (lf 3557187605) (lf 135804653068487) (lf 2023603)) (node (node (lf 12147990677) (lf 15033172035) (lf 12147990677) (lf 12147990677)) (lf 8523358271) (lf 139103322218653) (lf 115457138711704186634747998)) (node (node (lf 1581215) (lf 139654889193596) (lf 1581215) (lf 1581215)) (lf 118211393151111) (lf 1876069) (lf 3375413)) (node (lf 1532077) (lf 14027448519) (lf 1007723) (lf 3457383))) (node (node (node (lf 110512261111941) (lf 2031651) (lf 110512261111941) (lf 110512261111941)) (lf 4228276247) (lf 123709622509769) (lf 8523800663)) (node (node (lf 10671546515) (lf 126457259802696) (lf 10671546515) (lf 10671546515)) (lf 11806492703664705601584) (lf 53332690001951) (lf 70927023841377)) (node (lf 55528357437477) (lf 99135754527527676485877768) (lf 1044961022799544484) (lf 3547567)) (node (lf 12684992677) (lf 123709085573321) (lf 139104127590605) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 117657408552976) (lf 1597575) (lf 1597575)) (lf 8781505959783715618958) (lf 14698602707) (lf 16040927441)) (node (node (lf 113811198697607) (lf 117659824472116) (lf 113811198697607) (lf 113811198697607)) (lf 68723839311925) (lf 14832853147) (lf 8389615707)) (node (node (lf 10404369013426501148690) (lf 138552827412566) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 55531042021381) (lf 122609976598687) (lf 3326223)) (node (lf 6912598055) (lf 1794255) (lf 57731273498697) (lf 3408215))) (node (node (node (lf 13221666949) (lf 10469859356) (lf 13221666949) (lf 13221666949)) (lf 11879653521) (lf 990909030104334484) (lf 974931)) (node (node (lf 1220629) (lf 126456722931776) (lf 1220629) (lf 1220629)) (lf 139101174472861) (lf 68725718556749) (lf 114852675792889672121417788)) (node (node (lf 14832607389) (lf 15772467302) (lf 14832607389) (lf 14832607389)) (lf 56630687899719) (lf 12987084341976450695248) (lf 3195173)) (node (lf 128104447402149) (lf 15906480325) (lf 15638241449) (lf 3539297))) (node (node (node (lf 1122313) (lf 138549069316126) (lf 1122313) (lf 1122313)) (lf 93091568025196665124454420) (lf 9076798002144061571222) (lf 1859795)) (node (node (lf 14295670933) (lf 15435874371) (lf 14295670933) (lf 14295670933)) (lf 8523341871) (lf 139103053652125) (lf 115457138711701987074490430)) (node (lf 1581213) (lf 8486430125394151096454) (lf 107598678076773038304280644) (lf 3359031)) (node (lf 1417261) (lf 14966972615) (lf 2056427) (lf 3309933))) (node (node (node (lf 7379454313395251101828) (lf 105564391079976) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 532533) (lf 14564384969) (lf 974935)) (node (node (lf 14429642887) (lf 138551887888456) (lf 14429642887) (lf 14429642887)) (lf 106115624304816) (lf 69825364451415) (lf 3162371)) (node (lf 55528894275589) (lf 128106595147913) (lf 57731273482279) (lf 3457353)) (node (lf 1433647) (lf 14027448465) (lf 69826438291535) (lf 3416479)))) (node (node (node (node (lf 1409359877) (lf 138548129792016) (lf 1409359877) (lf 1409359877)) (lf 35737416605713) (lf 1744981) (lf 15906709681)) (node (node (lf 10035389090457605750792) (lf 12080472116) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 68723570810909) (lf 1810525) (lf 17114833147)) (node (node (lf 120409073901723) (lf 15033262176) (lf 120409073901723) (lf 120409073901723)) (lf 117111478853765) (lf 9371954918371161194654) (lf 3227925)) (node (lf 127004935774343) (lf 1053962173398220994) (lf 15638257893) (lf 3539287))) (node (node (node (lf 2617434119) (lf 139648446742556) (lf 2617434119) (lf 2617434119)) (lf 3557187603) (lf 103367511432038939215151174) (lf 1007667)) (node (node (lf 46731190509573) (lf 138551351017536) (lf 46731190509573) (lf 46731190509573)) (lf 139100905906333) (lf 123709890978005) (lf 139104127525053)) (node (node (lf 10551960982613777367054) (lf 2031723) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 56630687883271) (lf 15101321425) (lf 3522857)) (node (lf 792726454291169416) (lf 1695823) (lf 16712016073) (lf 3391845))) (node (node (node (lf 9740205152082650513412) (lf 12885426211) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 103366241173668) (lf 1777753) (lf 8389566565)) (node (node (lf 7822230220957683957892) (lf 16912449603) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115691307167) (lf 9298154428528259072156) (lf 140204310388959)) (node (lf 1843345) (lf 48933166964805) (lf 107598678076771388835266596) (lf 3522871)) (node (lf 4094009381) (lf 14966972559) (lf 13429720636300764741676) (lf 3309935))) (node (node (node (lf 42333143965709) (lf 117659019165736) (lf 42333143965709) (lf 42333143965709)) (lf 4228358203) (lf 15101272277) (lf 17114783975)) (node (node (lf 1777815) (lf 125358553464916) (lf 1777815) (lf 1777815)) (lf 811075) (lf 69825364353055) (lf 3252619)) (node (lf 99517145063557) (lf 8560262142083443769540) (lf 108203214782563847118798886) (lf 3244363)) (node (lf 7449485359) (lf 15101206729) (lf 17114718439) (lf 3359103)))) (node (node (node (node (lf 4630683653) (lf 98966515908636) (lf 4630683653) (lf 4630683653)) (lf 11879702697) (lf 102762974708232082422267924) (lf 130857723101360)) (node (node (lf 1812111379) (lf 139650057355316) (lf 1812111379) (lf 1812111379)) (lf 139101174472891) (lf 51133398294557) (lf 17114816699)) (node (node (lf 981886983818403986) (lf 139653010145376) (lf 981886983818403986) (lf 981886983818403986)) (lf 125908377182341) (lf 1843297) (lf 3391773)) (node (lf 1384489) (lf 7315529805) (lf 16712016103) (lf 3211615))) (node (node (node (lf 11208302727) (lf 105563719991326) (lf 11208302727) (lf 11208302727)) (lf 12148170899) (lf 103367511432038939215052822) (lf 111830139851395718072385586)) (node (node (lf 12147925139) (lf 14227767363) (lf 12147925139) (lf 12147925139)) (lf 1564735) (lf 139103053766813) (lf 1139548160517701820)) (node (node (lf 14966579343) (lf 17046683755) (lf 14966579343) (lf 14966579343)) (lf 127008023060679) (lf 6913040483) (lf 3326251)) (node (lf 1044931881915941000) (lf 5436465167) (lf 9150634525732254580904) (lf 3539301))) (node (node (node (lf 110512261111943) (lf 15033172003) (lf 110512261111943) (lf 110512261111943)) (lf 103366241058964) (lf 53332287332425) (lf 7852564533)) (node (node (lf 2080563207) (lf 116561655005256) (lf 2080563207) (lf 2080563207)) (lf 140200551768223) (lf 69825498701915) (lf 1148555360443547838)) (node (lf 319523) (lf 57729796874309) (lf 128108474179749) (lf 3375425)) (node (lf 90673421238059478307602444) (lf 53331750395977) (lf 15906676909) (lf 3391859))) (node (node (node (lf 918828892453707908) (lf 15771959336) (lf 918828892453707908) (lf 918828892453707908)) (lf 12685107355) (lf 136904298930377) (lf 136905775456473)) (node (node (lf 1777801) (lf 16644735060) (lf 1777801) (lf 1777801)) (lf 1859779) (lf 123710025162959) (lf 3375365)) (node (lf 125906229502117) (lf 8560262142083443769480) (lf 131407143297191) (lf 3178833)) (node (lf 11879702695) (lf 5839167571) (lf 17114718383) (lf 3473791))))) (node (node (node (node (node (lf 1204357) (lf 13087408144) (lf 1204357) (lf 1204357)) (lf 12819226767) (lf 14430150867) (lf 9372022478413690945710)) (node (node (lf 9961593105863934074886) (lf 12080144436) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1548349) (lf 8255135771) (lf 16712007896)) (node (node (lf 50029859676187) (lf 126458199326806) (lf 50029859676187) (lf 50029859676187)) (lf 46734143692805) (lf 122610245099679) (lf 3522823)) (node (lf 1368103) (lf 1794253) (lf 9076870068535266164902) (lf 3490133))) (node (node (node (lf 13221568645) (lf 123155772080156) (lf 13221568645) (lf 13221568645)) (lf 12953460909) (lf 990910679573217476) (lf 958563)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (lf 106115557138589) (lf 68725987057741) (lf 114852675792889672658419804)) (node (node (lf 10478164998020038557708) (lf 138553766936676) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 1630279) (lf 106390194929471084095537232) (lf 3440927)) (node (lf 89464347790445215167578120) (lf 14832771277) (lf 128108608430249) (lf 3473761))) (node (node (node (lf 13355901063) (lf 125354929586206) (lf 13355901063) (lf 13355901063)) (lf 33538661834773) (lf 122609976533143) (lf 2056419)) (node (node (lf 14295474325) (lf 15033983072) (lf 14295474325) (lf 14295474325)) (lf 69823350956063) (lf 139103053717709) (lf 115457138711704186634747966)) (node (lf 1843359) (lf 127008023044231) (lf 59930162520133) (lf 3424565)) (node (lf 1925293) (lf 14966989007) (lf 1941739) (lf 3506535))) (node (node (node (lf 11342585993) (lf 16912449571) (lf 11342585993) (lf 11342585993)) (lf 3422871575) (lf 136904298930391) (lf 1040503)) (node (node (lf 14429642899) (lf 13422649416) (lf 14429642899) (lf 14429642899)) (lf 12953575613) (lf 69825498701903) (lf 70927023841345)) (node (lf 55528894308389) (lf 99135754527527676485861384) (lf 1062975421309026468) (lf 3375433)) (node (lf 11611185293) (lf 14027448521) (lf 139104127590573) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 123154966773776) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 14430134419) (lf 16040927409)) (node (node (lf 927828394321764486) (lf 123157382692916) (lf 927828394321764486) (lf 927828394321764486)) (lf 68723839311917) (lf 14967070931) (lf 8389615675)) (node (node (lf 102815008792731) (lf 139652339056726) (lf 102815008792731) (lf 102815008792731)) (lf 117111747322053) (lf 140202699579551) (lf 3522833)) (node (lf 6912532487) (lf 1925327) (lf 57731273498665) (lf 3424599))) (node (node (node (lf 13221798021) (lf 15771861020) (lf 13221798021) (lf 13221798021)) (lf 12953460881) (lf 990910679573102740) (lf 974899)) (node (node (lf 46731190509587) (lf 12885778496) (lf 46731190509587) (lf 46731190509587)) (lf 103915996946589) (lf 51132995575837) (lf 114852565098911132447113276)) (node (node (lf 1302559) (lf 16644882534) (lf 1302559) (lf 1302559)) (lf 47833655336967) (lf 12987084341976450662480) (lf 3227941)) (node (lf 97318121808009) (lf 15906611405) (lf 136904835899593) (lf 3228003))) (node (node (node (lf 40133315338247) (lf 139648580960286) (lf 40133315338247) (lf 40133315338247)) (lf 103915996995749) (lf 9076770979996205891734) (lf 1859763)) (node (node (lf 99516339626117) (lf 15436636262) (lf 99516339626117) (lf 99516339626117)) (lf 8523341855) (lf 8265136760400524181660) (lf 115457101795695841518534718)) (node (lf 1843357) (lf 8486466157489704943750) (lf 107598678076773038304280612) (lf 3408183)) (node (lf 3288703013) (lf 16040714439) (lf 1941613) (lf 3211631))) (node (node (node (lf 1155085) (lf 11274838056) (lf 1155085) (lf 1155085)) (lf 434217) (lf 16711885015) (lf 17114800375)) (node (node (lf 963857191810515078) (lf 139651399532616) (lf 963857191810515078) (lf 963857191810515078)) (lf 565315) (lf 69825364451359) (lf 3187075)) (node (lf 88253503491431971867082756) (lf 119311039013061) (lf 61029942616135) (lf 3490121)) (node (lf 3288719399) (lf 123709085556937) (lf 69826438291503) (lf 3441021)))) (node (node (node (node (lf 2483101701) (lf 139647641436176) (lf 2483101701) (lf 2483101701)) (lf 11215908654132681343016) (lf 102762974726248130400632900) (lf 130857723298000)) (node (node (lf 10035389090457605734408) (lf 15772057652) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 68723570745373) (lf 53332555817045) (lf 16980599003)) (node (node (lf 837756402579759250) (lf 15772418144) (lf 837756402579759250) (lf 837756402579759250)) (lf 125907571875973) (lf 9371954918371161129118) (lf 3277083)) (node (lf 126455515512999) (lf 1679437) (lf 136904835916005) (lf 3359067))) (node (node (node (lf 4764917767) (lf 10603487262) (lf 4764917767) (lf 4764917767)) (lf 483379) (lf 103366625961301253300994070) (lf 811091)) (node (node (lf 46732801187861) (lf 139650862661696) (lf 46732801187861) (lf 46732801187861)) (lf 7084401006900703232156) (lf 139103322218715) (lf 139105000063196)) (node (node (lf 10671579287) (lf 2031851) (lf 10671579287) (lf 10671579287)) (lf 118211393167559) (lf 15101305049) (lf 3162411)) (node (lf 1044931881915957412) (lf 5436465223) (lf 16712016041) (lf 3424613))) (node (node (node (lf 110510650499207) (lf 13422362659) (lf 110510650499207) (lf 110510650499207)) (lf 103366241173652) (lf 53332287348821) (lf 8389566549)) (node (node (lf 1237015) (lf 16913031292) (lf 1237015) (lf 1237015)) (lf 140200686117039) (lf 9298167940976408625308) (lf 140203773386943)) (node (lf 1843393) (lf 57729259987013) (lf 107598678076773038304034852) (lf 3391803)) (node (lf 7315234853) (lf 1712209) (lf 13429788191944845393964) (lf 3342703))) (node (node (node (lf 24740957888517) (lf 123156577386536) (lf 24740957888517) (lf 24740957888517)) (lf 8254873627) (lf 136903762026697) (lf 17114783959)) (node (node (lf 1220745) (lf 126458065109076) (lf 1220745) (lf 1220745)) (lf 1614019) (lf 105785658228184424664121374) (lf 3293443)) (node (lf 125906229469349) (lf 7969930299079227113608) (lf 108203214755541699262988326) (lf 3260747)) (node (lf 7449468967) (lf 14027399313) (lf 16040911055) (lf 3383707)))) (node (node (node (node (lf 4630814725) (lf 105563585773596) (lf 4630814725) (lf 4630814725)) (lf 12953460911) (lf 102762974726246480931749908) (lf 130857454665904)) (node (node (lf 1812127763) (lf 12885450816) (lf 1812127763) (lf 1812127763)) (lf 103916399665309) (lf 68725718605853) (lf 16846119099)) (node (node (lf 1286173) (lf 126459138850916) (lf 1286173) (lf 1286173)) (lf 7822338331541218279556) (lf 53332690051153) (lf 3440925)) (node (lf 22542605918217) (lf 5167947789) (lf 15638257865) (lf 3318163))) (node (node (node (lf 13355786375) (lf 109961766567966) (lf 13355786375) (lf 13355786375)) (lf 12550824083) (lf 103367511432038389123694614) (lf 2056439)) (node (node (lf 14295408787) (lf 14228676692) (lf 14295408787) (lf 14295408787)) (lf 4362592315) (lf 123709890928845) (lf 139104060407996)) (node (node (lf 8191210140077751713934) (lf 17047576702) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 118210990497927) (lf 106993846205060452603936802) (lf 3391789)) (node (lf 385069) (lf 6375989319) (lf 893035) (lf 3359079))) (node (node (node (lf 92918464454789) (lf 15301640227) (lf 92918464454789) (lf 92918464454789)) (lf 516147) (lf 119311441764553) (lf 7852433461)) (node (node (lf 47830836371463) (lf 117661166649416) (lf 47830836371463) (lf 47830836371463)) (lf 864796144299262110) (lf 53332690034719) (lf 1148555359906676926)) (node (lf 417827) (lf 99135754527527676485877828) (lf 130307497435301) (lf 3408193)) (node (lf 11879686309) (lf 53331750395921) (lf 16980484301) (lf 3506547))) (node (node (node (lf 1171471) (lf 16644374568) (lf 1171471) (lf 1171471)) (lf 16845873339) (lf 15101272265) (lf 136905708339416)) (node (node (lf 118757323341960) (lf 138552693194836) (lf 118757323341960) (lf 118757323341960)) (lf 1613893) (lf 140202833862871) (lf 3416479)) (node (lf 125906229436549) (lf 8560262142083443753096) (lf 9076870068535266394310) (lf 3375445)) (node (lf 12819243183) (lf 6107603027) (lf 16040714415) (lf 3506559))))) (node (node (node (node (node (lf 1597573) (lf 109960827043856) (lf 1597573) (lf 1597573)) (lf 16040583343) (lf 14698586323) (lf 16040960233)) (node (node (lf 113809185431687) (lf 109963242962996) (lf 113809185431687) (lf 113809185431687)) (lf 68723839311931) (lf 104576584825608357357961242) (lf 2056315)) (node (node (lf 10404368998033204142098) (lf 15772336214) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 55530236715013) (lf 140202699612319) (lf 3211529)) (node (lf 2751782919) (lf 1925325) (lf 9076870067985174806694) (lf 3539285))) (node (node (node (lf 11074117765) (lf 125354795368476) (lf 11074117765) (lf 11074117765)) (lf 11879686289) (lf 990910679573217428) (lf 958547)) (node (node (lf 12013723795) (lf 123158187999296) (lf 12013723795) (lf 12013723795)) (lf 139101174472885) (lf 53332555702301) (lf 114852675792889672658419772)) (node (node (lf 10537361557) (lf 139653278580836) (lf 10537361557) (lf 10537361557)) (lf 47834058006599) (lf 12986944728738600517712) (lf 3490079)) (node (lf 97318121824421) (lf 15906513101) (lf 16712016101) (lf 3490145))) (node (node (node (lf 13356032135) (lf 126454441230366) (lf 13356032135) (lf 13356032135)) (lf 29140480991253) (lf 9076798002144061571270) (lf 2056403)) (node (node (lf 12147925125) (lf 15301640259) (lf 12147925125) (lf 12147925125)) (lf 8523341883) (lf 121510330736797) (lf 115457138711704186634616894)) (node (lf 15101075615) (lf 8486466157489772093634) (lf 59930162520101) (lf 3506485)) (node (lf 1532079) (lf 16040730831) (lf 1958123) (lf 3539303))) (node (node (node (lf 13490069641) (lf 17046683683) (lf 13490069641) (lf 13490069641)) (lf 4228177943) (lf 15101272279) (lf 7986798679)) (node (node (lf 10671546503) (lf 15772221512) (lf 10671546503) (lf 10671546503)) (lf 12953575601) (lf 53332689936415) (lf 70927023611969)) (node (lf 55528088969221) (lf 119310502125765) (lf 1062977070777794724) (lf 3408201)) (node (lf 15906218149) (lf 114912858284177) (lf 9298226494919463764140) (lf 3375485)))) (node (node (node (node (lf 106662426886276) (lf 15771762704) (lf 106662426886276) (lf 106662426886276)) (lf 35737416622097) (lf 14698569875) (lf 16040730801)) (node (node (lf 927837191354318991) (lf 125356405981236) (lf 927837191354318991) (lf 927837191354318991)) (lf 68723839311901) (lf 14967070875) (lf 8523833435)) (node (node (lf 102814874558611) (lf 125359358771296) (lf 102814874558611) (lf 102814874558611)) (lf 125907840344261) (lf 140202699514015) (lf 3522835)) (node (lf 96218610196615) (lf 1794243) (lf 57731273269289) (lf 3473751))) (node (node (node (lf 7231862348606289805445) (lf 16644276252) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1466419) (lf 1761367) (lf 1007715)) (node (node (lf 46732801122323) (lf 15772155968) (lf 46732801122323) (lf 46732801122323)) (lf 139100905971885) (lf 68725718556701) (lf 114852675792886373586534460)) (node (node (lf 10551960982613777399830) (lf 138553901154406) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 56629748359175) (lf 12987084341976316444752) (lf 3309861)) (node (lf 128104984289445) (lf 14832738445) (lf 136904835899561) (lf 3342691))) (node (node (node (lf 40133315338245) (lf 11274616867) (lf 40133315338245) (lf 40133315338245)) (lf 99517816152213) (lf 9076798002144061472918) (lf 1728691)) (node (node (lf 117110136348821) (lf 2031683) (lf 117110136348821) (lf 117110136348821)) (lf 106115691405471) (lf 9298167940976811344028) (lf 140204578824415)) (node (lf 15101075613) (lf 1646665) (lf 107598382910851810972958756) (lf 3473719)) (node (lf 4094042157) (lf 13893165199) (lf 68726792429645) (lf 3244399))) (node (node (node (lf 15944059559941) (lf 109962437656616) (lf 15944059559941) (lf 15944059559941)) (lf 532521) (lf 123709622493385) (lf 16712130791)) (node (node (lf 1237141) (lf 117661971955796) (lf 1237141) (lf 1237141)) (lf 581699) (lf 69825364418639) (lf 3195139)) (node (lf 99517413531813) (lf 119310502109321) (lf 61029808365607) (lf 3162443)) (node (lf 4228259887) (lf 14027432137) (lf 13503516619794991923246) (lf 3506557)))) (node (node (node (node (lf 2483134469) (lf 86871887822876) (lf 2483134469) (lf 2483134469)) (lf 11215841098488869093392) (lf 102762089264516544363790356) (lf 130857723297968)) (node (node (lf 7674638247921714299016) (lf 16644472884) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 95507501207548606221221916) (lf 68725987057755) (lf 16980598971)) (node (node (lf 981871590655615122) (lf 16644833376) (lf 981871590655615122) (lf 981871590655615122)) (lf 125908377247941) (lf 9371954918370892693662) (lf 3326235)) (node (lf 126455112851590) (lf 5436448837) (lf 128108608659657) (lf 3391835))) (node (node (node (lf 79187223900077411688054791) (lf 92369580261406) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 417811) (lf 103367511432038939215151126) (lf 811059)) (node (node (lf 46732801122309) (lf 13422362691) (lf 46732801122309) (lf 46732801122309)) (lf 9298023808194401632412) (lf 139103053766869) (lf 139105000063164)) (node (node (lf 12819095703) (lf 16912449643) (lf 12819095703) (lf 12819095703)) (lf 127007486189767) (lf 1013431976714764496) (lf 3244331)) (node (lf 1044928033423917192) (lf 6376005711) (lf 15638012073) (lf 3457381))) (node (node (node (lf 11342520455) (lf 14227767331) (lf 11342520455) (lf 11342520455)) (lf 99517749035156) (lf 48934106603593) (lf 8389566517)) (node (node (lf 2080563219) (lf 17046683715) (lf 2080563219) (lf 2080563219)) (lf 140200686117023) (lf 1826911) (lf 1148555360443678942)) (node (lf 1008911880251736208) (lf 57729796874311) (lf 130307766132933) (lf 3178813)) (node (lf 7315365933) (lf 53331750412361) (lf 16980484325) (lf 3482023))) (node (node (node (lf 9887797121270329483268) (lf 125355600674856) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 94905178124558541550665754) (lf 14564368585) (lf 16577781975)) (node (node (lf 1777813) (lf 14227955796) (lf 1777813) (lf 1777813)) (lf 1630403) (lf 123710025195735) (lf 3326211)) (node (lf 125905424130181) (lf 8560226109437932765320) (lf 131407277777095) (lf 3293515)) (node (lf 7449600047) (lf 8265082710607389065360) (lf 16040911023) (lf 3408255)))) (node (node (node (node (lf 78582687194285503361908741) (lf 109961632350236) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11879702673) (lf 102762974726248130400518164) (lf 129757943038128)) (node (node (lf 5570224147) (lf 13087801408) (lf 5570224147) (lf 5570224147)) (lf 139100906021045) (lf 53332555767885) (lf 2072701)) (node (node (lf 33537051025429) (lf 15301697636) (lf 33537051025429) (lf 33537051025429)) (lf 8412634141899923931268) (lf 70925010329689) (lf 3490077)) (node (lf 3288670247) (lf 7315628109) (lf 15638257833) (lf 3375457))) (node (node (node (lf 11208351879) (lf 116558836432926) (lf 11208351879) (lf 11208351879)) (lf 102266662445202) (lf 122610110882003) (lf 2023651)) (node (node (lf 99516339626131) (lf 14362001475) (lf 99516339626131) (lf 99516339626131)) (lf 4362592303) (lf 139103322218709) (lf 2089087)) (node (node (lf 1302685) (lf 16913465468) (lf 1302685) (lf 1302685)) (lf 127007083520135) (lf 15504023779) (lf 3178801)) (node (lf 10994736881380318609442) (lf 7449731143) (lf 909419) (lf 3408231))) (node (node (node (lf 11342520453) (lf 15435874339) (lf 11342520453) (lf 11342520453)) (lf 516119) (lf 136903762043093) (lf 2023543)) (node (node (lf 5838725143) (lf 123158724870216) (lf 5838725143) (lf 5838725143)) (lf 1144019321196232862) (lf 53332690001999) (lf 1148553160883421374)) (node (lf 811043) (lf 99135164195684672269221896) (lf 1062977070778040516) (lf 3506497)) (node (lf 12685025453) (lf 53331750363153) (lf 16980484269) (lf 3252619))) (node (node (node (lf 17043571204103) (lf 138549740404776) (lf 17043571204103) (lf 17043571204103)) (lf 12819325107) (lf 16711950553) (lf 16712122600)) (node (node (lf 1269787) (lf 139652204838996) (lf 1269787) (lf 1269787)) (lf 46734412161093) (lf 140202833862863) (lf 3514795)) (node (lf 810742502202318980) (lf 12175328519692063703106) (lf 9076870068535266394278) (lf 3391829)) (node (lf 16040468655) (lf 5704933395) (lf 140203773452495) (lf 3539327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x251619584590865 0x251e19884df0865 0x336066817304b5 0xb344a4c6890d8d) (w 0xfec21b494b8cca 0xb4416a81c8929b 0x18ac31886c685a3 0x25462d28376929f)) (q (w 0x10d24a9c7eb0f65 0x95221ac43b0c56 0x1424223443b854a 0x1fd43c4462b8cea) (w 0x1d2a4abc76512ab 0x1b8c4a5474b8fea 0x1fac3f4495989d2 0x1a944aec7a112b7))) (q (q (w 0x19342bf495f8a52 0x21c04b49618c86 0x1b5a043c39300f6 0xc7a4b1c6410c8e) (w 0x109421385d70056 0x259620386950d6a 0x49c051c0a30229 0x1ad43238426824f)) (q (w 0x25a634986b492cf 0x25ae1fd84570831 0x1fca4b6c6750895 0x25c63f3896f8fea) (w 0x198c27886a90d8e 0x37c21c49738d12 0x25d61fd866b08ae 0x11262248641089d)))) (q (q (q (w 0x10a2227c4fb066a 0x25e606889778626 0x25ee44c85d7111d 0x7224bec63d0d69) (w 0x15c2167c2cf05a6 0x120446d42d38a76 0x11dc47d497f88f2 0x237a4c0c97f11d2)) (q (w 0x23a24c1c48108fe 0x26164c1891708fa 0x1ae238dc7eb0e35 0x32c21349878d26) (w 0x1e243fa877c9313 0x21240a388b09317 0x1f8438e498d922e 0x1fac3ae47458e8a))) (q (q (w 0x19b42d988ec931f 0x1dc24c8c6810d0a 0x50c42149938fca 0x14da4cbc155132b) (w 0x11cc43a499987e6 0xa9c4c3499b90e2 0x267e3fa879e933b 0x268629687f38fe6)) (q (w 0x10cc4d1c98b0835 0x1c0c3ec863a934b 0x269e16d81c88fb3 0x20ea4d4c997114d) (w 0x26a40aa89ab828a 0x26be19e8048935b 0x26c63e187d70f1d 0xdfc38a87d10ee9))))) (q (q (q (q (w 0x1dd62dc86848e2b 0x1dfa3e8c6350aa1 0x26d63d089b38fd6 0x157a4dbc79f0a4d) (w 0x267c3c449b98b62 0x92a4ddc527133f 0x1e9a3a2c1250e8a 0x14b43af87a78f52)) (q (w 0x9d4085475f85c6 0xcec226410b890a 0x12163f0878084eb 0x1e06092841d0e3a) (w 0x149a4dec6310d85 0xc3421249bf936a 0xfec22a84169383 0x271634986b69387))) (q (q (w 0x1b1a4e3c33d0891 0x52c40b49c98586 0x27362d986849397 0x206e40d80cb1041) (w 0x225a4e7c2210391 0x10b24e8c8870902 0x19c448649d3861a 0x32c43449d58cda)) (q (w 0x32c44349d790e2 0x32c47d49d991b6 0x175c35e49db912e 0x277e32486b693bb) (w 0x1dda37fc6ff0e3d 0x6fc1bf87390f3a 0x171c2fd81c88e3f 0x278e338868093c3)))) (q (q (q (w 0x9524f2c8e911ba 0x27a606089e78476 0xbaa4f5c5b90d05 0xcf400749ed8452) (w 0x27c615386b893df 0x105e20b8627083d 0x1cee0df86f90e75 0x6da4f9c405084d)) (q (w 0x1e8429749f5808e 0x5bc16882ea93ef 0xac435c49f9854e 0x27f6331894093f7) (w 0x27fe29587f31295 0x206c06180c51111 0xde41d1837a9037 0x2346468800e9403))) (q (q (w 0x1d1a501c5dd0d79 0x2422502c7850f52 0x2372503c46b0902 0x282650388e908da) (w 0x282e3db87d70f05 0x14ba506c5510836 0xac412a4a0f936a 0x107e507841e9423)) (q (w 0x27ba3c2c7a90f09 0x55445149ef85ee 0x5544524a1391e2 0x8a40dd4a159202) (w 0x53409f8842942f 0x286e2e686bc9433 0x1ef250ec4f7138d 0x287e3d887bd8fea)))))) (q (q (q (q (q (w 0x1242510c68f0d8d 0x130429b4a238d2a 0x1ce639c81be944b 0x27ea513c66d0d01) (w 0xeac30a4a298986 0x8840b781ba9457 0x177c111861e8443 0x28be4a78436945b)) (q (w 0x72402182190371 0x884053823901da 0x28c62548124814f 0x6e2519c1e70c2d) (w 0x1fb251ac5b70452 0x12a43544a378fc2 0x274e26389d29473 0x28ee443845b1111))) (q (q (w 0x28f6437845b10e1 0x1a124c7c98f0fd1 0x1a743284a3f88a6 0xc341f7837c9483) (w 0xdfc4c987cc9487 0x124c21249938bde 0x291e3f0878c948b 0x1f843b44a498ff2)) (q (w 0x1b5a525c7a30ed3 0x1f7c3784a4d8d26 0x29460008737149f 0x722529c1e70375) (w 0x1dca52ac29f055e 0x293e1bf8001149e 0x295e37e87e90d51 0x14bc52cc95d0d51)))) (q (q (q (w 0x2976270843294b7 0x1fac3b34a5f8cc6 0x178c2b04a618efe 0xa8415981c894c7) (w 0x29963f986c68567 0x299e16284e90a5a 0x2a237bc6f90ded 0x1f8c3b746f98476)) (q (w 0x152a384c37f0e12 0x1dfc3d984150c6a 0x1e9c29247b38dfa 0x29a64ac84e90ffa) (w 0x1d44535c7a90f21 0x2fe05f89e694db 0x14a24f3c6870d8d 0x10cc3c487030f3e))) (q (q (w 0xfec537c6630e07 0x1a543284a718942 0x128c05a841894e7 0x19bc33f4a758cba) (w 0x185a2bcc57914ef 0x25742974a798b9a 0x22a418188a094f7 0xfec335843294fb)) (q (w 0xf0c2f0839294ff 0x178617b861d0c2e 0x185252cca590a51 0x179c540c61d03c2) (w 0x1a6c0e44a838c2a 0x2a1e1e1861c950b 0x10523b6c7a90ed9 0x12143f64a898606))))) (q (q (q (q (w 0xbf435284171517 0x19542b085630b9a 0x1aa43188418951b 0x1bcc3788000951f) (w 0x105c530835e8de3 0x10644c58a5c8de7 0xbaa52ec3fb0cc6 0x1852530c20103f6)) (q (w 0xf5430a4a9187ee 0x18741d385e69527 0xc0c4474a958c2e 0xb41904a97910e) (w 0x1cce38087328643 0x7223a9c7010ea5 0x1c043a44a998322 0x1d2652881be8e03))) (q (q (w 0x6fa528ca4b0a5d 0x2a2c20c47378e6e 0x1dce3b9837e9537 0x96a54ec2990391) (w 0x72254fc55102c2 0x1aa2156c2ad053a 0x1fa420a8aa18c62 0x2a7a37ec6fd0efe)) (q (w 0x175c2b047e98c6a 0x2a8e4a98766953f 0x1daa552c1e304a9 0x17942b0476b8fae) (w 0x2aa624f8414954f 0x1bae37686eb0001 0x29c2376c4a30a51 0x172c5424a7189c2)))) (q (q (q (w 0x1a6428386e0950b 0x29be2708a6e9557 0x297a556c6930db1 0xc6c2b14aaf87f6) (w 0x2ace31986a89563 0x2ad621a899f0a59 0x13844404ab789c6 0xb643704ab990e6)) (q (w 0x19742518a5c9577 0x11e433e4abd816a 0x2b062648426957f 0x1a12561c4810d09) (w 0x282c20c4ac588da 0xa4c52c4ac78a9a 0xf6c2924ac98cae 0x2aee34d8aba9597))) (q (q (w 0x10e2566c78b0871 0x29b6335826914da 0xada54ec2a31539 0x11fc3424acf83c6) (w 0x2b4e23f868295a3 0xc0c3578a8b0829 0x2b5e202842895ab 0x1b1a56cc7f50f61)) (q (w 0x1aa256dc4f1058a 0x37c5364add9516 0xe9c30b4adf859a 0x11ec4e64ae18c3a) (w 0x2b962d9868295c7 0x2b9e2b8862f0d99 0x94a574c4af12d5 0x18f432186b70ab2))))))) (q (q (q (q (q (q (w 0x19fa575c6850d02 0x11944f14aed8b4e 0x19240ee825295df 0x10620eec1e10d6e) (w 0x41438f4af1895e 0x1f843fc4af38206 0x2bde238868095eb 0x19bc57cc59b0cfd)) (q (w 0x28de51b87b495f7 0x111a57ec4fb088d 0x113257fc40b09ee 0x1062298c4510a62) (w 0x1b6a580c94d1316 0x196420d4b038a02 0x12bc54d86a8960b 0x2c1e4d884389537))) (q (q (w 0x70c11c818104a5 0x2c2e3f587be9613 0x2c362f585ed0e3d 0xdf2587c6350ae9) (w 0xb40c04b1187e6 0x2c562cd86849627 0x10e24abc95706c1 0x115c4b58b179316)) (q (w 0x25ae1fd86670656 0x252a58cc47f0d01 0x18e421e494b89e2 0x18e63a7878f04d2) (w 0x14ec2ba87c30fae 0x169c45088a90656 0x9a258dc5890b66 0x1fe43a786cd0c66)))) (q (q (q (w 0x1f043e187e10fae 0x37c2788b1a8c67 0x22940c489ab059a 0x197c3368671116a) (w 0x11fc34288ab1632 0x1ea43e285749357 0x10e453687910c6e 0x13c431c47918cce)) (q (w 0x15ca31cc2cd01be 0x2a2c35646338c66 0x1f843da4a6d883a 0x2c6e2d988e68f6b) (w 0x1ada58eca0b0a95 0x2bd43e04b1f8b9a 0x1f0e3eb87c295eb 0x106a3bfcb0b0efd))) (q (q (w 0xd3c1fd8a9708ae 0x26ae0aa89aa9617 0x236a590c1890ae9 0x9b444d4b238b66) (w 0x2c9e136888e964b 0x1d22594c08115e5 0x40c080807f0102 0x1ab23a4c12f0266)) (q (w 0x1eda595c555146e 0x165434147b78fae 0x9e456745958cde 0x96a3ebc25704aa) (w 0x11fc58a4acf8186 0x192412a49ab9356 0x2ac597c6b9165b 0x2cc620a841b0926))))) (q (q (q (q (w 0x5843248b1f0aa9 0xa0a58fc25b04aa 0x29244a6410d821a 0x84011825a9667) (w 0x2cde2eb86b6966b 0x10e42a88ad90f11 0x2b6629d832b0606 0x37c2788b331295)) (q (w 0x2bc44174b398cd6 0x2cee32a80ab0186 0x1b6259ec0cb0851 0x161e33985870c8a) (w 0x94a59fc96b11d1 0x2d0e2b08b418c9a 0x95a5a2c5f30dad 0x101459e4b478c9a))) (q (q (w 0x2d2e0ff86d89693 0x2bca37bc6f70001 0x2d36091812500e2 0x186a5a7c4f70891) (w 0x13f42244b51840e 0x164c33b858296a7 0x1441b24b558a7e 0x2d66195879096af)) (q (w 0x25ca5adc66315b5 0xada5aec6e5058a 0x5f412b4b5f838e 0x1a243728adc96c3) (w 0x1054090812e95bb 0x1f843be87250836 0x10dc3c4878d0fea 0x19641fd84570606)))) (q (q (q (w 0x1e2613788b08243 0x14ec2b9478d82aa 0x2a96552825696c7 0x2d96002800301d9) (w 0x1e363c6826f1355 0xa3c257865516b9 0x12bc1478b5c9357 0x1d863b1876096cf)) (q (w 0x15d25b4c7ff05c6 0x10da5b5c32b0a76 0x1b942788adb1492 0x2daa524c6630d12) (w 0x1b943544b6b8cce 0x2a1436c4b6d8d12 0x2dc6188818096df 0xdea5b9c2570852))) (q (q (w 0x25325bac3f30b3a 0x1f843e04b7788ae 0x1f8625f84268f83 0x2de6154829b0391) (w 0xae60e081c70571 0x2c025bdc53f0af9 0x942144b0187f6 0x2dfe195843296fb)) (q (w 0xb143448b6915b5 0x1d8c3944b818cc6 0x2e0e13688968e53 0x2b6a5bac33f16e9) (w 0x17ec5424adb8d12 0x95a5c2c6df0db6 0x193c2ef85d71626 0x12fc4c4842d12ce)))))) (q (q (q (q (q (w 0x2e12589c0cb08e6 0x19cc2f98abb134e 0x2e1e06f884a934f 0x2a140e482d90db5) (w 0x1b7431e86de9713 0x1b7e06f88468dbb 0x2e2e47583031249 0x18125c6c23b01d9)) (q (w 0xbdc1a646058b8e 0xd1e17b8346869b 0x15021a5c2f70695 0xbdc1a4454185f6) (w 0x104617c84108693 0xc72191c2f50645 0xbd418f431d85ea 0x113e231844e863f))) (q (q (w 0xc822f3c5c50bcd 0x11845a4432185ea 0x10ee061843a9693 0x174a2eac5bd0ba9) (w 0x190c12a45d38b7a 0x5b60ac816c971f 0x17ba2f8c5bf0be1 0x170429e45ef8b7e)) (q (w 0x2abe22a8aae8a7b 0x25125b5c58b16d5 0x199c4a349458cce 0x272633289c8928f) (w 0x2b6a578c65515e1 0xabc0ee4adb8cc6 0x18e6332863883bb 0x29c252ec45514b9)))) (q (q (q (w 0x7142f04a7188aa 0x17863718a68838b 0x299a4b2c38f12c9 0x19845734a678dce) (w 0x2b9e3298b2a94d3 0x18ca586c5bf1619 0x2c04346338cd2 0x2b663338ad8810f)) (q (w 0x237ac6f50001 0x1bec00f40018dde 0xde3828036803f 0x6fa050c70f0141) (w 0x1cf40ed41bf8e6a 0x9de3aa827683b7 0xdfa377c76f06fd 0x1ddc1bf46fb8ee2))) (q (q (w 0xdfe3bc837e8e0b 0x121a387c795090d 0x1e6424347358f2e 0x1cf63d6853c890f) (w 0x18ea29ec7af0a79 0x1f7431d47558fb6 0x1c8e3fa87228c77 0x76a387c7f50e1d)) (q (w 0x1fac13b41db8fd6 0x1cd63f5873484ef 0x1c9a3aac7eb0ea9 0x1ea424347278f52) (w 0x1c863b18720890f 0xda386c7630e19 0x1d8c05040378ec6 0x6fe3f181be8143))))) (q (q (q (q (w 0x1caa377c7e30ddd 0x1f94000472b8fca 0x1bee3f286fa8003 0x1cb2389c7df0e25) (w 0x1f7c39e472d8fbe 0x1bd63ce86f48e7b 0x1c2a382c79d0e09 0x1d64398470b8eb2)) (q (w 0x1c5e3ac87168e63 0x3a1c4c389001d 0xbd400742f985f2 0xbde17b800e85eb) (w 0x3a17dc2fb001d 0xe3c00743838706 0x1d66464800e871f 0x3a3b1c8b9001d))) (q (q (w 0x227c007476f917a 0x1dde46a800e8ee3 0x3a3bcc8d9001d 0x233400747959182) (w 0x1e66462800e8f2f 0xe4a007c805001d 0x1c1c9400d801a 0x2e0058392800f)) (q (w 0x1cf21c9c15f0a79 0x1b9456d453d82be 0x1e763738a708e7b 0x25923d4c4551579) (w 0xc04347ad870a 0x1ebe2c58ad8810f 0x2dd22aac1650aa9 0xc441be47db80b2)))) (q (q (q (w 0x8c0c047dd8b52 0x23423efc257154a 0x24d4003800b001a 0xfcc18a837c8fc7) (w 0x176c15b47e58b52 0x96c12b85610472 0x1fae2d58175168e 0x1fd62ec83f10c29)) (q (w 0x201627c84ff0015 0x95244fc1e90d71 0x192434d8aa5056e 0x5d411d82569173) (w 0xfcc2db837a917b 0x221c19588909183 0x167c2f98616918b 0x1b6c10382dc9193))) (q (q (w 0x23b2466c693149a 0x95a46ac9270606 0xfa429b48d982e6 0x262420482f492cb) (w 0x1bc3c04a71885a 0x25823c0c6590616 0x4ca4b0c5f30b3e 0x4cc041812f1652)) (q (w 0x2b660148252957b 0x293a56dcb090472 0xd92527c3ff07fa 0x2ac3f44a5194a2) (w 0x254c32c8417082a 0x117c34047e99366 0x1a4c36d4b098ce2 0xa40f381809653)))))))) (q (q (q (q (q (q (q (w 0x1ae4324825304aa 0x2b6c12a4b2b8d7a 0xb3441f4adb8472 0x288626d8a2096eb) (w 0x113204ec09d020d 0x6245b141078c8e 0x2e4e26e85289723 0x14a2086c2390219)) (q (w 0x125426d8a210fe6 0x2e5633a8b2889b7 0x1f8a5c9c4951725 0x1a5c35c4b978a06) (w 0x2e6e016831e9733 0x2e7616684e90d95 0x1f8a315c3350c55 0x271435c83ad096e))) (q (q (w 0x13144e04b9f8d26 0x2e8e06884269743 0x1c005800d0ee1 0x1c0058778974b) (w 0xb243634ba7927a 0x1ffc394812e8593 0xa5e3ab82969753 0x11223abc5c30d49)) (q (w 0x1a34354450b8a16 0x7cc36242898512 0xbb420a4bab83de 0x1f242ea4bad85e2) (w 0x1dea2eac5bd0dde 0x29521f0c3e10dde 0x1d5a377c5c70406 0x73c35747578b7a)))) (q (q (q (w 0xc243d941cf8ba2 0xd42ba477b8b9e 0x7cc0f68b62975f 0x2ebe0198bae83db) (w 0x152a5d8c5f30c39 0x16fc3614bb38a76 0x7c40994bb58b86 0xe7c2a541ef83de)) (q (w 0xe7e19d857c83e3 0x2eba5dbc5f30b3a 0x173435a4baf8a76 0x2eee01682f49773) (w 0x1d625dec5df0301 0x1d66003800d0016 0x2e925dfc5f30dc1 0xe6c3d94ba5915e))) (q (q (w 0x17042a54bc1872e 0xea42684bc38b7a 0x177c4e24bc58852 0x2b6c0e44bc7855e) (w 0x2f2e00682f69793 0x1f2e38287cb0ba5 0x1e525e6c7d50bdd 0x241c00680070016)) (q (w 0x14b45258364920f 0x2f3e32286e09497 0x8ec0608aa516e5 0xc341ba4b7392f2) (w 0x140c01c87e307de 0x19d43158447089a 0x2f22315c33d080a 0x18a43644bc994aa))))) (q (q (q (q (w 0x12ec3f146c98d96 0x2bd436446cb8996 0x2e463348b9097a3 0x2dba5e9c2d11709) (w 0x2dbe112821d05a2 0x2125eac2cb0e71 0x149a5ebc1330e16 0xcec1bd4bd987aa)) (q (w 0x1f8a5eec59d17b7 0xc7a5efc3e507de 0x2f8621384290752 0x1ada5f1c0050182) (w 0x81c5c44be58d2e 0x2f9e5e38b95149a 0x72452a85df0d6d 0x2fae3448a5897d3))) (q (q (w 0x19425f6c4e90dc6 0x2c5dd46d18da2 0xea4003831e97df 0x15fa5f8c4270852) (w 0x166c2f986d70c8a 0x1b5c322857c97e7 0x2fcc2f9857917eb 0x1d4c3e34bf38b36)) (q (w 0x2e1616d8b8497ef 0x2e9e49e800d174d 0x1b225fcc6650d89 0x254c5e14bfb8bd2) (w 0x2ffe254852897fb 0x896112821d0391 0xb42525c3df1495 0x192412b4c01978e)))) (q (q (q (w 0x30163d085269807 0x301e3f482850df9 0x2f2e19a833d1795 0xbda604c6691641) (w 0x10144bc4c0b8182 0x28041918378981b 0x1541fa837a9403 0x15062e4854080ab)) (q (w 0x303e1bd802506e5 0x14a4608c9b50831 0x2b6656c82549827 0x1b0a60ac40d05f1) (w 0x1b0a60bc5290fe6 0x17e45414c198d12 0x30762fd86d89837 0x307e2ee84c512d1))) (q (q (w 0x30862fd82db0db1 0x308e06782ad04a9 0x1adc56c8bbd04a5 0x15425dec63d0c86) (w 0x173c2a54c2582da 0x722613c6530602 0x186455d82230436 0x30ae1d5831e9853)) (q (w 0x15c2614c5f31851 0x30a21dcc3b9076a 0xc941ae4c298b3e 0x30be3e685f0985b) (w 0xbbc176835d116d 0x301e3298c069863 0x111a619c4e70a59 0x7540b64c358a06)))))) (q (q (q (q (q (w 0x2ede33a8bb683ab 0x15e62be85790afd 0x1a0261bc3cd0695 0x21da61cc67108da) (w 0xe142674c3b8b4e 0x138c41b44cf89aa 0x30f6065825489ab 0x174e0df87c90ba5)) (q (w 0x220416680df145d 0x27323e4c65f0cda 0x30c5084c3f88ea 0x30c12a4a118c86) (w 0x310e135886a9883 0x21f2622c26b10d1 0x175c35a4c4795c6 0x79c2eb81809893))) (q (q (w 0x12fc2164c4b8d6e 0x10e41308b6a989b 0x13c40908c3a989f 0x2204439887101be) (w 0x1a145778b130cbe 0x21a423f8681144e 0x21ac160826b10fa 0x5340aa88371032)) (q (w 0x30ee623886f028a 0x2bbc4408b6710e5 0x21e25b3c655144e 0x11fc5b34c518b36) (w 0x51441b8c3b10fe 0x554435814d1032 0x12f45cd4b6790fa 0x262459e82570b4e)))) (q (q (q (w 0x190c135886913ae 0x21f43428af70c82 0x146c5b388711336 0x266e0aa886b188e) (w 0x29b6317863514d9 0x18c43dc87850839 0x194c53686ad0a96 0x2e6e1e1834896cf)) (q (w 0x30ee33985f316dd 0x187a08dc27b0235 0x11fc5134c478bb2 0x3156380824a98a7) (w 0x10d431a82610ae9 0x315e4aa87bd0866 0x2ae24aec95d0a55 0x289c4404c59944e))) (q (q (w 0x3a441b84e918b7 0x21d420286710896 0x21d462c84d71336 0x25146284c599336) (w 0x14a44cf843698a3 0x317e2d9886e98bb 0x2912630c32b0e05 0x1e7c1ae852705fa)) (q (w 0xcac1ef8c570eca 0x16cc400886f08b2 0x21e4135886b02a2 0x190432f866f0b12) (w 0x2c24340868510e6 0x29164cd887518b2 0x2de417586091389 0x1fda304caad0bf6))))) (q (q (q (q (w 0x25243448a5794ae 0x1af262bc4a90526 0x291443e4c598bbe 0x318e3188a58948b) (w 0x3196135814310d5 0x29d4633c14b1031 0x138c21b878b1366 0x19ac632883701be)) (q (w 0x21d443983fb08aa 0x21ac52288711336 0x16417c4a4584d6 0x21f44f18a4498cb) (w 0x9543218680948b 0x21a4061887f0562 0xf7c60389f698d3 0x12842d9886f0606))) (q (q (w 0x2b924fbc6850b12 0x28f44398ae58ce2 0x21c463489f708aa 0x1b9c62d49f790d2) (w 0x52c43589f7147b 0x21dc0a4880110fa 0x27de522899b10ea 0x2ae41fd845518b9)) (q (w 0x316e338866d10e6 0x316c634c5a70d05 0x21c4158887f0942 0x31b61958ab498d7) (w 0x95443980df18d5 0x30c321865f0ce2 0x31a40a5886b147a 0x21d443e813f106e)))) (q (q (q (w 0x291443489f71336 0x112c1e5834a93ef 0x31be0a0883698d7 0x199c638c0df18b9) (w 0x21e41fd845509c6 0x19c463445958b2a 0x50441b859510e6 0x1a0a2cac8710946)) (q (w 0x10543e4830318be 0x1e7c4d9895512de 0x115427185290f42 0x128c61c887307f6) (w 0x20042ca88770cb2 0x266c43a89f71032 0x16564008c6f10e2 0x196443b85a70d09))) (q (q (w 0x13844c847c990e2 0x1e84297852907be 0xfec22a84191366 0x128c05589e310e6) (w 0x35407e49e390e2 0x190c32f8c5b0fbe 0x1a1443886810b4e 0x21d44f188710946)) (q (w 0x21a44fb88191336 0x21f43e48595148a 0x165451e887c8b2b 0x2ef22cac99b10ea) (w 0x1b8c43f82a70b4e 0x1a143408a271102 0xfec63047c990fa 0x21cc55c887910de))))))) (q (q (q (q (q (q (w 0x30e42cd85b30cbe 0x1f2425186850d02 0x30e443947c9944e 0x21ac43887c908aa) (w 0x27dc40c859510fa 0x2914434899b10ea 0x156c342887c8b2b 0x95c552802d0302)) (q (w 0x32c3208643167a 0x165652288690b2a 0x16562ca868110f9 0x1f26016855b0301) (w 0x13524f1c63118b9 0xf7c29744d58286 0x28f61898b7093ef 0x2cba522cb470ac5))) (q (q (w 0xf541bb4b2f8562 0x29ee53d86ae96e3 0x21f262dc4e318e1 0x21ca62fc5950902) (w 0x2c3c4a244d589aa 0x1654236887c961f 0x13564cd887509aa 0x31862ed817b0ac1)) (q (w 0x2d4634c0df1601 0x128c05a8b0098df 0x21cc43880df0cba 0x21d443e846d08f2) (w 0x13542ca84531336 0x50c41b814b1032 0x31ce06f8b7698e3 0x11b423c887310e2)))) (q (q (q (w 0x11b44394c7590fa 0x31e63358c7790fa 0x149c3cf895518e9 0x21a4153887f0952) (w 0x200441b83df18e2 0x52c0a881431032 0x21bc229899b10ea 0x165463c84d518be)) (q (w 0x156407b825a98eb 0x200263dc6930d6e 0x2dda400c3df02a2 0x20dc3cf80df12aa) (w 0x21cc43881430a4e 0x1354229846d08f2 0x21bc400859518f2 0x21f44cd887518be))) (q (q (w 0xb42ae8c2a89ab 0x192432786bb0856 0x21c44eb825b04aa 0x10ec40c455d8482) (w 0x1ae42ae86490946 0x12a4633455d8926 0x21d426a855d10fe 0x135663a8c5f1336)) (q (w 0x31e426a8c7110d1 0x291c62844d58b2a 0x1b9c33186c70ff2 0x1a1c349867f1102) (w 0x21e22aec3fb0c7a 0x25544a286bb95f6 0x196418184150efa 0x1ae424985d710ee))))) (q (q (q (q (w 0x2202400c3fb0d6e 0x2004349855d0586 0x11b423c887310e2 0x1654229899b10ea) (w 0x13544358c5f10de 0x181c36b455d90fa 0x19b44e2867f0c0f 0x135c2368ab90d26)) (q (w 0x266c43a855d10fa 0x138c296455d8b2a 0x275e32c8a889003 0x19b441b82db0db5) (w 0x135c55c84e30d26 0x29546224a89885e 0x266c43a887b1512 0x2a262ae84d510d6))) (q (q (w 0x275a621c4d51885 0x21dc622c9451316 0x31462cd85a710f2 0x220419586e714dd) (w 0x19fc337866d10f2 0xac440c84a318a2 0x120c5448c4310d2 0x114c4cd88750826)) (q (w 0x21ac62f886f0b2a 0x1576217855d09aa 0x2a26438847910f9 0x2a222aec5950aba) (w 0x31dc2ca855d07f6 0x14fc2b0455d8b2a 0x310e4aa84369513 0x21e4440832b0f39)))) (q (q (q (w 0x1c0a633c66f0cda 0x135443586e908a6 0x11e443884a107f6 0x157443f899b10ea) (w 0x317c437832b0cce 0x165443e846d10e6 0x1e2c3df8c4e98e3 0x169c43b83030dfa)) (q (w 0x4fc40c828f0cfe 0x114c63884e3106e 0x12841fd86550dd2 0x21bc195866718ce) (w 0x21d4236887318be 0x21fc26a886b1336 0x165423c88710aba 0x2ae241bc87910fa))) (q (q (w 0x319c26b883717e6 0x11b4439847910e2 0x157443f887d0b2a 0x317c43784d510d6) (w 0x252241bc99b10ea 0x314433f4ab98cc6 0x319c25083fb08a6 0x11b4439847910e2)) (q (w 0x157443f887d0b2a 0x317c43784d510d6 0x135641b899b10ea 0x310a2aec4050899) (w 0x14b4533879f0c62 0x300430445958cc6 0x266e1ea861a906f 0x2bb2533c32b0869)))))) (q (q (q (q (q (w 0x29942944bf38cda 0x10d44d885709887 0x175c4be8aec989f 0x31463318b0092fb) (w 0x1f2262fc66d1651 0xc0c50647c9954a 0x31c610e82ea98cf 0x1b1263ac1ff0db9)) (q (w 0x2c7420d4af595ea 0x116c181841698ef 0x31f62008c5c98f3 0x109a63fc49709b2) (w 0x2eb2640c4250056 0x2eea5d6c4a10caa 0x320e12d82550476 0x16d44658b2110d9))) (q (q (w 0xbcc17785890b36 0x128c5374c858f86 0x138437386ec990f 0x17ec36e46ed88aa) (w 0x322e2718c5c9913 0x1f92646c4731311 0x19cc5df47e580c2 0x323e19b857c977f)) (q (w 0x96a648c6730bfe 0x19cc5a24c9382ea 0xe7e33b839e968b 0x2db2614c6731851) (w 0x19dc2264c95851e 0x32660f3817e992f 0x9d264dc06901f9 0xbbc59042758cee)))) (q (q (q (w 0xc442144b2185e6 0x17e428786dc993b 0x328615486b6993f 0x2ac2651c5e50d26) (w 0x25545574ab18b56 0x11b420a88bf0efa 0xbb417882ef08a6 0x329e3498c20994b)) (q (w 0x112c22683cb0a29 0x32ae23c86809953 0x32b621383a90851 0x2c825e2cbc5084d) (w 0x14a2590c6690b1e 0x1b944e44caf8dd2 0x19b433f4cb18d12 0x111c022844a9967))) (q (q (w 0x32de1a18448996b 0x221208dc1290235 0x117c65a4cb98cba 0x2eb265dc671080a) (w 0x119433e4bad88b6 0xc742b144658ce2 0x10c2264a6394c6 0x32fe24089cc997b)) (q (w 0x17a4401822b0c39 0xd742b883d507be 0x200e17982ed05de 0x27aa660c4e11961) (w 0x15c0dc49eb8902 0x2b060628ac09987 0x331619183e506f9 0x331e31e86471969))))) (q (q (q (q (w 0xdd2664c2310ea9 0x187a1f6c3ed061e 0xc442164ccb8452 0x102417c4ccd8196) (w 0x8ec20680a8999f 0x2a668c0e50176 0x2f9250ec44f143a 0x17cc30a4be58bae)) (q (w 0x33560fe861a99a7 0x13ec65bc0eb196d 0xcf41f68a1c99af 0x32721f6c05901d6) (w 0x13dc5114a1d8812 0x13e434c84909447 0xf141e386dc993b 0x109432386b499b3))) (q (q (w 0x161266dc3a3074e 0x1a1266ec6770676 0x2c844654cdf8b6a 0x33862d9859b116e) (w 0x233a671c40b1969 0x168c3414ce599be 0x1e34672886c99cf 0x9d2672c8cf08fe)) (q (w 0x26843644275881a 0x33a603487de9343 0x2512675c693166d 0x289c45f88d709c2) (w 0x33843e28a6b1872 0x16d42cd886d1196 0x339446182f10d0a 0x30c2676ccbf116e)))) (q (q (q (w 0x25144eb876d0a3a 0x231c3c1878f0f8a 0x169c6428ce11196 0xbc433f85890b36) (w 0x32fc45b8ce51186 0x19ac23c88bb08a6 0x1476676846d117e 0x21b4618c5b50cfd)) (q (w 0x5d465c451d8a3a 0x175c2498561194a 0x200c2c588c712fa 0x2eb459088d310da) (w 0x1e3c4d9876b0f86 0x235c4658a5f0f16 0x18fc336866f0cf6 0x22fc45d866b0a3a))) (q (q (w 0x33b4229846d08f2 0x339446182f105de 0x187228eccbf116e 0xf1c30b467b87ca) (w 0x17f430b48038c3e 0x22de0cd85ba90db 0xdd245dc33706f5 0x3ac2248059078a)) (q (w 0x231e1a58446917f 0x32b4268838b0912 0x235e66c861a9197 0x333228ec51d119d) (w 0x11844f94b2188ee 0x102c22549f38196 0x321605d88bc975b 0x32662b18c990abd))))))))) (q (q (q (q (q (q (q (q (w 0x2f450e4ca58c96 0x32e63498c48943b 0x2ee62a584931771 0x95a666c2470ea9) (w 0xac07e4ce18196 0xe1428a4ce5804a 0x33a667480fc99db 0x306e1c083e91835)) (q (w 0x2c003800d0edd 0xb640864cef91f2 0x112c1a28c14821b 0x94a60ac6770892) (w 0x273a678c1750472 0x86c0dc49cf8432 0x120433e4cf38322 0x108c1914cf58cde))) (q (q (w 0x19cc2be4cf78056 0xcac0ce836099f3 0x19cc2c2419d96d6 0x1a244af4cfb8be6) (w 0x257e32a86e30942 0x6da67ec02d02fd 0x305a67fc1bb03f6 0x1bda60bc4a10d12)) (q (w 0x1bf205bc0af016e 0x30437c4d018942 0x102c51146f98812 0x9e40e44a23896a) (w 0x340e35c86b503d2 0x30d633a840b1869 0x28e634482931471 0x14b2682c73b1799)))) (q (q (q (w 0x12f44e04d0787be 0x1ebe1fd87ae9383 0xcac5b589b10869 0x12a41478a589a13) (w 0x343619284349a17 0x2152583cb070ae9 0xcac2ba4d0f8b66 0x57c0ad86671a23)) (q (w 0x345623c8b3c9a27 0xfe417e830310ae 0x5744a987550aa2 0x213a68bc15f02b2) (w 0x34446c4d198f1a 0x303622e8c0c91b3 0x56468dc3030aa1 0x11dc4bc415982be))) (q (q (w 0x2d5619d8b5492f3 0x27124dec9bd086d 0x30e44314d1d8bba 0x16246898d0e9a3f) (w 0x215c32c81589a1f 0x16cc589885d10aa 0x254c2c485b50b4e 0x19bc42f8d0f0f7e)) (q (w 0x347c42c86810d0a 0x343e32782569627 0x218a589cb1310c5 0x2a7a589cb1308fe) (w 0x1f0c5b5885d02ea 0x13841958a7f0f1e 0x219c42f885710aa 0x19bc22984790902))))) (q (q (q (q (w 0x19fc342863f0cda 0x56c61c88590b6a 0x215a68fcb1310b6 0x1f145358aaf08f2) (w 0x34862c7832b1a26 0x217c690848110a9 0x19c4337886710b2 0x216c342867f0cda)) (q (w 0x348668f884f1626 0x289c63d81ff1791 0x774349866d0db2 0xaec16682eb10ce) (w 0x20d41538d2110c2 0x213c13788530286 0x2ef434048619a3e 0x32aa5e4c4810b5a))) (q (q (w 0x217c42b8c7b8cde 0x2f2442a8d1316ee 0x1d3c3a887c314d6 0x37c271886104d2) (w 0x214c1538143106a 0x5740ad866b04de 0x347c4278b1310b6 0x21623a7cd210b12)) (q (w 0x1d3e3a788619872 0x17cc589c6731559 0x1d3e3a7886296ef 0x2d0e0ba85b11685) (w 0x21825e4cbd10ae5 0xeac18e48618cd6 0x347e2da884e97a3 0x346656885b51a31)))) (q (q (q (w 0x57432a83fb0ea9 0x19b4655415f82be 0x1a2442b88671a43 0x1efc4a98d1702b2) (w 0x217c42e8d130ca6 0x1d3c432859b0b4e 0x162461c885910c2 0x3382689c5b310aa)) (q (w 0x1b0a68bcabf0c86 0x2b0a691c68909c2 0x1e2c53f4d259a26 0xcac23c885702be) (w 0x219c42f868909c2 0x19fc342866d0cde 0x344c430874f10ca 0x216c692885508b2))) (q (q (w 0x57e61c88591a32 0x15842b185d90639 0x21862048b728e9f 0x20d2432c5f31529) (w 0xa6467848358286 0x57e0af886296e7 0x56233dc5f90cf5 0x217442f8b6b143e)) (q (w 0x16cc2d3859b10aa 0x2c420acc58902b6 0x282c4eb485d88fa 0x57c13688509a27) (w 0x214432e81589a33 0x20d20acc86302be 0x120442a832b15be 0x19b4337886710be)))))) (q (q (q (q (q (w 0x56c0ac867f0d0a 0x56643183fb02ba 0x214c0af826b10a1 0x2b8c42a415982b2) (w 0x218c22a845710b6 0x11e4342415982b2 0x5660ac885702b7 0x57c428826d1a3d)) (q (w 0x2b120acc86302b2 0x56442c815d8b6a 0x56468c884e82b3 0x57e072827482b3) (w 0x187a13ac02d0639 0x2cda41ac5dd07e2 0x3245e2484f8556 0x5660ac886290a3))) (q (q (w 0xe4a29ec2f30a79 0xea467b42f385e6 0x214e23b8a1c8727 0x1f6a0afc46b02bd) (w 0x19bc2bc47db88fa 0x21561d28cda8af3 0x33ca3f2c47d0fc9 0x168467a48578b3e)) (q (w 0x1eb625b87ac8b43 0x155242cc6651739 0x1a4c45c45558cb6 0x73e32981ce90b7) (w 0x306a1f6c46b07d9 0x195c51c485f871a 0x219e3718d2290c7 0x29c23d7c4570f5d)))) (q (q (q (w 0x195437e48b98196 0x1ece32c87b28dfb 0x2f023bdc6550ef5 0x11743154a1d8cb2) (w 0x18ae3128a6c88bb 0x1e0251cc6e51701 0x1b8c62b47818166 0x26f633189bc94db)) (q (w 0x145a2cac4e10b29 0x1612289c5130716 0x2e4228bc5810c7e 0x10245f145818b1a) (w 0x218e37188628b0b 0x1eba433c66310cd 0x12ac3bd47af8cb2 0x1dee1cc8a1c8957))) (q (q (w 0x2f9a50ec65714d9 0x1b9c2ca4a6d8cea 0xde40158a008b2b 0x2e063308bc894e3) (w 0x2e4624a849f06fd 0x14ec0b2865b0aa1 0x2f060068bee973b 0x2cbe26480cf165d)) (q (w 0x226a5e4cccd0835 0x19b445a88330876 0x2c3429e4be38c86 0x75c0fb82730e6e) (w 0x1d5c3528ab90d86 0x256c3aa87350ffa 0x26c4a6878b14d6 0x199428e823701b2))))) (q (q (q (q (w 0x8de0ac83fb0caa 0x75c0fb82730e6d 0x1d5c3528ab90d86 0x1e2c535895b0ffa) (w 0x1bac19680e10872 0x199428e87110e26 0x9cc5ea453d82b2 0x1d5c3528ab903ae)) (q (w 0x1e2c535895b0ffa 0x75c39b471382b2 0x1fdc3f38bb50d4a 0x9cc16587550fb2) (w 0x2f560ac866504c6 0xdfc05c811f090d 0x256c3aa8757048a 0x2f5436387f70ffa))) (q (q (w 0x10cc193832b05e6 0x1bc437a86f70e26 0x14f4332851d01c2 0xb2c2e9411f82b2) (w 0x1a9455c81d704e6 0x29ac4ad87fd0eae 0x8dc08f894d0f16 0x115c1fd86550cca)) (q (w 0x56417f83050606 0x1bdc17987d8823f 0xcb419580d904c6 0x25bc21984371572) (w 0x564332851d12aa 0x1aa408f8418846f 0xc1411b87e70efa 0xfec22b86550606)))) (q (q (q (w 0xb2c0eb8d04823f 0x1aa4193832b04e6 0x2ae43618bb50d4a 0x25544b787ef0866) (w 0x47c20a877d0f0a 0xfec22b86550cca 0x18f433f411f82b2 0x1a5425d89fa846f)) (q (w 0x18f46188b2a848b 0x98e15889fb13ba 0x2dac165cc391149 0x1efc454886b0312) (w 0x228453e845b0fd2 0x169c2d988ab1152 0xac42c485b50b36 0x19fc0618b8e85e7))) (q (q (w 0x229c45182b105e6 0x98c24984c30992 0xbce3bf8b6a84c7 0x1edc243c19d0aa1) (w 0x1df43c187bd0ed6 0x14ec22b83fb13ae 0xb2e165853d8cb2 0xb2c251878d114d)) (q (w 0x98c40e88a314fa 0x22ac2da886b0b12 0x22842d388a90b36 0xeac35e42cb8b66) (w 0x2cf43e48ce08ba7 0x32c34086410c86 0x16d4165871388f2 0x1d5e1d482748597))))))) (q (q (q (q (q (q (w 0x175c4be855f0ac2 0x26cc4eb88a90eff 0x128c1fd8a5f0f16 0x229c45188a10656) (w 0x11e424088ab116a 0x19bc336845308fe 0x19fc34288a50c7e 0x98c40e82cb1872)) (q (w 0xb42ad831e84c7 0x32c59e8cad0597 0x1f7c02b82f88f93 0x24b23efc64f0046) (w 0xcac2b84a7d8cce 0x1d625eac53b0ae3 0xabc35e47599242 0x11bc29b4be78bbe))) (q (q (w 0x16741bc4bef87e6 0x2400180d29837 0x1bec3cd84f481a7 0x199c195843889eb) (w 0x302e0688c0a8f37 0x302c2158367084d 0x1bac38880b886cf 0x1b6428940b982b2)) (q (w 0x118446546eb8286 0x2652388c0cb13e6 0x1b843e1891b0c72 0x2404375832b16d6) (w 0x80c10089110e22 0x273c0d981850322 0x245448788df153a 0x8e4324864300be)))) (q (q (q (w 0x5cc12d82a5054e 0x236432789790196 0x2a740c888ca8dd7 0xba41c88b650366) (w 0x320407e8bc50286 0xa9c321805f0006 0x32c0b9825b054a 0x1c4646c864f12f2)) (q (w 0x108401783af00f1 0x10862548bec875f 0x2dac49386391089 0xd743b6876b0f8a) (w 0x194c21048cb8656 0x23b4470883d0843 0x211a605c8eb103e 0x24bc498891d0842))) (q (q (w 0x242460588cb1052 0x80c36c861b07aa 0x10862c481850322 0x1084465c9351539) (w 0xbf418d83190bce 0x6cc0dd83af0856 0x5440a182e505d2 0xa14324864300be)) (q (w 0x96c15282a70546 0x193c4bc80cb02e6 0x11e4230845311b2 0x2d1c3888ab10dd6) (w 0xc66065800302e6 0xbd41d7c4d10855 0x6ca210c383071e 0xc7c21546eb8452))))) (q (q (q (q (w 0x13a4271890c8e23 0x2104270884c9563 0x63c4654ab19562 0x108402b82e90366) (w 0x32140ba82570c9e 0xa9c23c83190196 0x11e449a48cb854a 0x12a41ef85e098af)) (q (w 0x24fc41788111282 0x1b64605cc0b1092 0x336e15282a7050a 0x1242bb83cd068d) (w 0x63c6618cdb0412 0x15de320864705f2 0x17f466dc3470091 0x122438842098412))) (q (q (w 0x302a679c511070a 0x82c0458cf30dba 0xa9415382850412 0x15dc2108857031e) (w 0x11e4230847708a6 0x273c54e82a5054e 0x232c14c831918ae 0x3cc172814302a2)) (q (w 0x122c388408b8196 0x102437c8119070a 0xc6406581430116 0x3cc152829908ee) (w 0x1f7c210408b9196 0xc7c1d742098196 0x22e07d808a875f 0xeba2bbc66b1211)))) (q (q (q (w 0xe1c1c885c50d6e 0x192464983190296 0x11dc06582550c9e 0xe2c1d747df8116) (w 0x108402483470702 0xebe4cf8434868f 0x37c19588cb8a4e 0x2424496881107be)) (q (w 0x27c424988491302 0x81442b8ab1068e 0x54407980fb05a2 0x50c1758a610296) (w 0x5bc11487df0392 0x1924327823b0472 0x22c649825504b6 0x114c18c80cb0826))) (q (q (w 0x22e23c846108ee 0x37c27882cd145d 0x11e4045891681e7 0x101c30185108117) (w 0x81632886d90db6 0x16121a3c18f0365 0x1dd448b47df990a 0x267e0458c850b0a)) (q (w 0x32ac3ba86410f91 0x302e17481b90366 0x193c05389eb0f91 0x302c12a825b0c86) (w 0x3f40758043122e 0x50c4cf879900ae 0x22c18c80cb122a 0x3f40218a34814f)))))) (q (q (q (q (q (w 0x10a418f82f500d2 0x954327823b195a 0x17824cfc0cb1926 0x814484894108b2) (w 0x191c325840507be 0x16dc3e488e90c82 0x24fc41781c90952 0x302c4088849126a)) (q (w 0x6c40a8814305ca 0xa6415382a30356 0x29c4cf824d054a 0x822053c3190116) (w 0xa9c18c81b91986 0x16120d5c175054a 0x5d40dc81ab00d2 0x2a520d5c08b05d2))) (q (q (w 0x1a1449a81c90406 0x5d405382e90356 0x267c14c82a70546 0x722053c3190116) (w 0xe4402b89cf068e 0x193c11d8bc50842 0xa6415280a704ae 0x32c4cf82a3054e)) (q (w 0x3a045c08b0632 0x203c0058007001a 0x36407080b8801f 0xe401e8448814f) (w 0x19dc19d8afe8073 0x14b41cc85288357 0x8260ac8748840b 0x2d3218cc15915e5)))) (q (q (q (w 0x564586434782b2 0x60ac80008843 0x1bda2f0c159149d 0x56437846f782b2) (w 0x1bd60ac86f48de3 0x2af239cc1590e71 0x56439d474982b2 0x1cde0ac87368e77)) (q (w 0x1c7a0dfc159037d 0x56405b471f82b2 0x5662448510816f 0x1f2623c84611211) (w 0x23ba407c5b5147d 0x16d426a499f88da 0x293e2448514947f 0x26e04c809b025d))) (q (q (w 0x8141f082130e3d 0x1f244cf42058a5a 0x16e403481ba933f 0x2bce2da815a957b) (w 0x2bfe47583df1025 0x2c3626c84951825 0x24c25a6c53b18cd 0x1e62605c66d0cde)) (q (w 0x245400680070016 0x17741f7861498af 0x330e37b837e98cf 0xc2404c8035076a) (w 0x10cc4a685250036 0x291c3d38419082a 0x1fdc3fc87fd1366 0x198c270865907f6))))) (q (q (q (q (w 0xf5c193835c876b 0x174e1d485d299e7 0x1adc35e86950999 0x6e401181b499eb) (w 0x341632486b499ef 0x145a56ac65315a9 0xd142c14d199532 0x1dca2c1c6770326)) (q (w 0x288268fc4df09b2 0x7cc2f74d238cc6 0x349617f8cc283e7 0x10b2657c4a1195d) (w 0x349e18980c908ee 0x24522bcc59b0af1 0x9d42b0491588fe 0x17242e283870abe))) (q (q (w 0x34a62c9857e84eb 0x47a695c64f1679 0x2a42696c68909c2 0xe341c385c7045a) (w 0x11c413a422d8b8a 0x1854342836d045a 0x17142e385a70abe 0x231a116c9350b92)) (q (w 0x9d63388cbb080a 0x1b62116c22d1241 0x171c17389350cda 0xc945b842e78b96) (w 0x241c61c89349243 0x2dc61c8838d070e 0xfec5b589b11289 0x32ac24088f911ce)))) (q (q (q (w 0xc0c29e4cbb8d02 0x120447c88e70946 0x2c6a473c58d08f2 0x24e434486e3023e) (w 0x23e426684a30d6a 0x20b447386850e26 0x138465d86430876 0xe1c2e5878d18ae)) (q (w 0x6242e28391071a 0xb9c49e822d10f6 0x225208fc93516e2 0x8a443d811f04da) (w 0x8b633986d8823f 0x24d2173c73b1799 0x24ac2e485c70af2 0x33f42af411f823e))) (q (q (w 0x36421b43918ac2 0x17263c684d48af3 0x172e07280bd01f9 0x2e424d84ad0ee5) (w 0x1141a644ad8de2 0x225600c816c905b 0x74e0e981d70a99 0x146c240822b1521)) (q (w 0x17141c683870b8e 0x1a1449a8915126a 0x9bc45748e7926a 0x239c08f887b115f) (w 0x23e61818b9c91cf 0x22ba48ac32b161d 0x16d449a411f823e 0x47e473811f10f6)))))))) (q (q (q (q (q (q (q (w 0x32f2473c64304a5 0x1ef448a492b808e 0x1154294491592aa 0x163c29e49398942) (w 0x17142e38616927b 0x18d42b84a91823e 0x1fe452387c1128a 0x219e33084e110ce)) (q (w 0x171c30d815107ed 0x17241c6811f0b8a 0x2a442d983870b6a 0x152c551835c823f) (w 0x10a406284d0870f 0x16d443d438d884a 0x47c45745c59522 0x2a2c4eb411f8b8a))) (q (q (w 0x171e020834a8b8b 0x152a43dc3030835 0x1b0a0eac55103aa 0x1542457c4e50bd6) (w 0x1bc2545c1670616 0xc041ae4a918806 0x2c3e24f852e9547 0x159a58dc1851a21)) (q (w 0x24d21b4c36b06d2 0x1a4460411f823e 0x24d606480fc86d7 0x6ca5b8c46b1935) (w 0x5840d94b9d80be 0x16ac0c14bcd830a 0x1f4618187d09977 0x105265ec0e10ded)))) (q (q (q (w 0x1a9a0f8c30903e2 0xdca146c28d0ba2 0x1dda353c59d07e6 0x52c4184d1180b2) (w 0x170c2e087d89a5f 0x34ce2ce8cfa9a63 0xdfa164c6910591 0x1b1c1df8d358d1e)) (q (w 0x14fc67c4d378d92 0x159269cc5930be6 0x17cc1164d3b8d66 0x14fc2f98d289a7b) (w 0x19142af4d298ce6 0x35062c9855e9a7f 0x350e33985f31499 0xb426a0c53f1a81))) (q (q (w 0x47c0e442d1823e 0x21e08f80868393 0x27e2167c11f059d 0x47c54a49f9823e) (w 0xace08f82b2952b 0x2a72156c11f0559 0x47c5414a9d823e 0x269e08f89a69507)) (q (w 0x29525bcc11f16f1 0x47c5c44a55823e 0x1e08f80069713 0x32005c11f0015) (w 0x47c402400d823e 0x29b608f8a6c900b 0x2fa25b7c11f16dd 0x47c5f84be9823e))))) (q (q (q (q (w 0x2f4e08f8bd297e3 0x20da611c11f1845 0x47c3044837823e 0x30a608f8c288c13) (w 0x3002112c11f0449 0x47c61d4c01823e 0x2f2e08f8bca9877 0x340a1f6c11f07d9)) (q (w 0x47c4e74d03823e 0x2f0608f8bc0939f 0x3462432c11f10c9 0x47c54c4d19823e) (w 0x2a6611a87d8823f 0x1bdc1bf83970a5d 0x1dda1cbc01b0a3a 0x1a3454c4d4581c6))) (q (q (w 0x351e15f87389533 0xa5a6a4c14b1049 0x2c3cb4297837e 0x2a726a5c007001a) (w 0x4040504d4d8bf6 0x353e4d989d68143 0xd726a8c1431071 0x22d21dbc3bd076e)) (q (w 0xbaa1dec84d0286 0x8841688a951a9a 0x88611480690b6e 0x2c426a6c98b0f35) (w 0x14da6a9c0690b6e 0x16dc1f98b110726 0x5d42d58a449aab 0x27e411c89ce9aaf)))) (q (q (q (w 0x27e6153825b04aa 0x35661538c0113d9 0x2e224e5c1431395 0xb6c6444d5b9842) (w 0x9546afca551abb 0x1a4c5e38d5b0c86 0x7fc37781b29ac3 0x358e16d81c883ff)) (q (w 0x359632182391199 0x35940b78ca71711 0x329e12a825b0c86 0x192411c89e10dc1) (w 0x359e05686f693c3 0x29160ba85b11489 0x159a1b5c47d06d5 0x35a617e85ab0bae))) (q (q (w 0x10e26b5c22f0ea9 0x11f46a94d6d865a 0x35be29d85509aa7 0x190c6b282db1651) (w 0x5d4649825714aa 0x35b60708d6c9ae3 0x3f26afcd5f130d 0x7226b9c06908fa)) (q (w 0x106a6bac21b0446 0xf3436b4d77816e 0x2ab41e885109af3 0x12ec5d24d7b9652) (w 0x35f60a18b86974b 0x29546ba85fb0c35 0x1ad435b83a5053e 0xa0a6bfc6930bba)))))) (q (q (q (q (q (w 0x2240244d8185b2 0x18045564d83831e 0x7b41714d858ce6 0x1cd634587349b0f) (w 0x18726c4c2fd1aa5 0x2826c5c3f30b6e 0x83c04940a18466 0x8ce1ee8cc28127)) (q (w 0x27c26c6c4a31065 0x1532596c2a7165a 0x17345634d8f9416 0x13c44cb4ac78926) (w 0x364e0c282689b23 0x2dcc2d889cf0375 0x15c0d94b7382ea 0x32ec0dc4d95831e))) (q (q (w 0x16ac30b4cbb8366 0x34961828d249b2f 0x366652a81fd0365 0x366e0c98599036d) (w 0xb8a6cec1f70bdd 0x17b4210820503a6 0x7c2102c53b0d92 0x367e4a989b30a76)) (q (w 0x368619589570865 0x31242d585d71a7d 0x368e0a5881e9a7f 0x15c3b14da59142) (w 0x36a60aa89129b4f 0x36ae3cd89b116d5 0x224223dc47b0ee9 0x75c14b4dad95f6)))) (q (q (q (w 0x1bb42518c10852f 0x9446cc4c1187f6 0x1a241478a9a9b33 0x36be692841a9537) (w 0x248621c89210a5d 0x2c2a6d7c9b31b5d 0x2a32179c88f05e6 0x29da585c62f0a72)) (q (w 0x5c455345a38b46 0x12bc2e28b6c94ef 0x5144244db1851e 0x23426dacb391b67) (w 0x31726dbc0e301ce 0x36e61fd84e10942 0x9540b080ab1419 0x36d448b4dbb84a6))) (q (q (w 0x10bc2bb80d51b72 0x36f62fb857e9b6b 0x2ce46dfc13f1091 0x1e9c37689169b83) (w 0x2ac47487ef1ae6 0x12bc54d8db10d52 0xfec6e0882f051e 0x22c26dacdb50d12)) (q (w 0x21246da8dc18286 0x12c1b04db59672 0x1e3c0d9876b1b87 0x36ac3cd8161030a) (w 0x167c496832b0f5e 0xfec2fd821b152a 0x2a526e2c3030a86 0x4326e3c5fb0436))))) (q (q (q (q (w 0x2532086c1c9150a 0x33fa6e4c0df09c6 0x63c0dc4dcb8b6e 0x316c4244dcd8436) (w 0x15dc1fd813f1b9f 0x53448b84a1085e 0x834464892c9ba3 0x1d743c582e30f36)) (q (w 0xc0c56a8c070b9a 0x301c5664dd387f6 0x354c46082fd064a 0x23a44c2806907f6) (w 0x212406f82c11ba6 0x12bc4a0828f028a 0x22c2460c51b105e 0x15dc4608acd82aa))) (q (q (w 0x23066e88db5085e 0x30a415f8d871259 0x135c26c83d50e3e 0x33cc5ff852f0512) (w 0x1d9c3d087bf0fde 0x17342e885cf0eba 0x275c56a8c070f0a 0xa3c25783fb0606)) (q (w 0x2544199892c95ab 0xc9405682fd072e 0x1e9c21c8af1082a 0x1fbc1ea8955090a) (w 0x1abc53d87e70fda 0x317426f8c7f051e 0x30924a8c4af07f6 0xf8435487810c5e)))) (q (q (q (w 0x1e1429787b70fde 0x301c20a87a10f06 0xb8a612c28f095e 0x2a6438f82bf041e) (w 0x20443d5879f0ec2 0x361e1ea83f50a5e 0xa242ba818b0e3d 0x1e2c3c7895b0f86)) (q (w 0xddc49683250872 0xbf42a28d871852 0x347c2db872d184a 0x25442e685d10b9e) (w 0x317463f84d709be 0xa3c257819b07f6 0x245c56a88e900d2 0x36d44a0882f1182))) (q (q (w 0x374428e842f0aee 0x1bc41858c248a8b 0x17442e78d1f0e5a 0x1cb626f84d907f6) (w 0x1e9c57883970829 0x1abc3f687ef090a 0xfec26c84df0e5a 0x24a1cbc28f095e)) (q (w 0x1c1c39c83c100a6 0x1bd440883d51b0e 0x5042e883770002 0x301c35782fd0616) (w 0xc94386895b0956 0x1e84317868b0d1a 0x24e452c87030f56 0x66c1fd85b7072e))))))) (q (q (q (q (q (q (w 0x23a4034828f095e 0x20bc460891715aa 0x10bc2bb8db51282 0x38406c8dd10a3a) (w 0x15dc1fd8dcf0a8a 0x374441784af085e 0x373a000c8c1122e 0x245c00088b10286)) (q (w 0x374441784af1182 0x6217857707f6 0x24b43d78bcd1b55 0x14e10d83fb10ae) (w 0x3464049cb9b0c39 0x6c43d7892d0bee 0x8ec05d825702c2 0x14c02f805711a2))) (q (q (w 0x10bc52a829f0436 0x51448b405391d2 0x69e0d382528617 0x86c1cbc5fd0c35) (w 0x24821e0ca550d66 0x23a44aa87a10b6e 0x25ac3be89b300ae 0xe4c496841911a2)) (q (w 0x2d1405580bb018e 0x1a4c26b8d5f1ac2 0xfec62e84e11282 0x150c09f882f0946) (w 0x1a3602b88d08a8b 0x275c383c3df141d 0x1e846cf8d368e5b 0x136c27083b514de)))) (q (q (q (w 0x128c1fd82c30dda 0x248628387e29183 0x25046af8d7f0cf6 0x16dc42b892d1182) (w 0x1bdc39688e900d2 0x86c0a088110f02 0x128c1fd828514aa 0x34da396c13f105e)) (q (w 0x1bdc4d9895303e2 0x1b1c05987a10c5e 0x136c27083b514de 0xfec1618c110dda) (w 0x141c36e41f18946 0x1cb416d85fb099a 0x7c44a08d7f14aa 0x104c28d813f105e))) (q (q (w 0x106429d8d8e876b 0x239c055892d02c2 0x141c6ad8ca7168a 0x261c4e284cd0b9a) (w 0xfec5e38d7f076a 0x250434984a305c2 0x151406c80e103e2 0x104c28d813f105e)) (q (w 0x128c4fd882e876b 0xed418544db8926 0x24fc21785770a3a 0x362c37781b8876b) (w 0x14c10d80690b6e 0x2ccc5ad405394aa 0x2504343854589e2 0x2f9c02989870d72))))) (q (q (q (q (w 0x23a46c487e88e5b 0x25464a681210f16 0xe4c4968d53167d 0x25046538d430156) (w 0xf044a884d709e2 0x130441787e307d2 0x1cb424984c3096a 0xb0406f82e10a86)) (q (w 0xfec6a689d68987 0x15dc26189168e5b 0xed4424893f085e 0x26c43d82048987) (w 0xb240fc81090bde 0xb044c3894110b2 0x1c143e9882f0562 0x20041dd8b910e2e))) (q (q (w 0x1e7c3fe8133025e 0x1d8439489b312a6 0x124c251849f092a 0x1e4c3c5895514d6) (w 0x130c271894d18ba 0xed442480df0582 0x10bc2bb851d07f6 0x2fec6c5409b927e)) (q (w 0x48453588e90ffa 0x250416684f1129a 0x53c4178d590452 0x22c448b898d01be) (w 0x136c3fe89e68213 0xaec4a68c5d14d6 0x8a44a082eb09c2 0x53e15383fb1ab2)))) (q (q (q (w 0x42649f81091162 0x37c102c1431091 0x26c45881090593 0x621785770002) (w 0x24b4195836b11d1 0x6dc6cd8439008e 0x23443be805712aa 0x5343f580c71676)) (q (w 0x1a7c0ba83fb0b56 0x1e2c3cd409b990a 0xbf4474892d0dfa 0x15842b285b10b32) (w 0x2d1c11c82b703d2 0x1a7c0ba83fb04ae 0xb8404d4109850a 0x245c21785771246))) (q (q (w 0x125606f8db2876b 0x96a1dac917076a 0xb8a084c1750212 0x1c7c0dd82bf041a) (w 0x1abc1d081d90b56 0x1c843f78a310512 0x1e1c3c280570ec2 0x2ac0638b3b11a2)) (q (w 0x31fc62e84df0212 0x321409f882f051e 0x322c42482e102ea 0x1bf2084c3fb0942) (w 0x1a7c3f5428985fa 0x42c26f8714857f 0x2ffc35486af0742 0x1e843f78a310246)))))) (q (q (q (q (q (w 0x1e1c4d987850e42 0xafc0558b3b161a 0x212409f882f051e 0x128408480df01b2) (w 0x14741fd82e1076a 0x4491842f0aee 0x128464582048213 0x15dc1fd8155122e)) (q (w 0xb2408488b1085e 0x2b3a084c1091162 0x1924624410b8562 0x248c0ba849304ae) (w 0x26cc6b4841a857f 0x2124278894d0f16 0xfec15f80ab028a 0xafe491893f02ea))) (q (q (w 0xed62eb85ab0ac1 0x248c261c175168e 0x1c562788db28b33 0xafc2cc80ab1602) (w 0x178c68242bf927e 0x13fc27c87e30982 0x16660ba82571ae2 0x20140d98d9918e9)) (q (w 0x1ad452a85e3031e 0x178e3498175130e 0xf8c19c85b106f5 0x25ac3f188e9130a) (w 0x178c24984b50982 0x234402b8d9b125a 0x25042cc80ab018e 0x10bc2bb82e1057e)))) (q (q (q (w 0x321428d893f02ea 0x72215fcacd1246 0x29545a18cf10bca 0xc941958d8311d2) (w 0x25546cd8439125a 0x23446db877d00ae 0xfec05580c70832 0x25021f1cc8502ea)) (q (w 0x317426b84e11ae2 0x322c42483e3029e 0xfec085882f0946 0x245c0ba842f0aee) (w 0x53e49f8923057e 0x33c415fcaa70391 0x63c2ba8a550a72 0x10c42d581b7030a))) (q (q (w 0x1e846cd8529125a 0x1df44d980570f7a 0x2ac063841911a2 0x128c64283fb0986) (w 0x42c4178145122e 0xea418e43e382ea 0x37c1f188488987 0x248c084893f029e)) (q (w 0x621785770002 0xd341d5857b0c29 0x217c1918045036e 0x354c1b583f30b6e) (w 0x1a7c0348d7316ca 0x16dc4fa41098a86 0x23440a7c06906d6 0x2ec29cc0c707c7))))) (q (q (q (q (w 0x26ac4a081090af7 0x514424842f0826 0x115c474814d105e 0x2b34084c455122e) (w 0x334a2f2c455122e 0xc8c022834d0756 0xdac1f985b710be 0x150c34f8d731aa6)) (q (w 0x10744c5843c808b 0x355417e832509ae 0x1a41fd8d5306d6 0x250402288018156) (w 0x37c21784131356 0x150c0a6882f095e 0x15dc2f28173159a 0x5144248453085e))) (q (q (w 0x115448b845711d2 0x256c55982688bcb 0xb8c3ad875d0e96 0x614106828f0582) (w 0x2dcc0db81bb1162 0x179449181750b62 0x1a42178577095e 0x37c474814d105e)) (q (w 0x115448b81451092 0x372c52a45e588ae 0x15ec3a5c06904b6 0x115c22a891711d2) (w 0x14622bdc5e5127e 0x14dc19183cb070a 0x1d6e6a9836b07e6 0x354c3ad84c10645)))) (q (q (q (w 0x150c21786bf0eb7 0x35fc191487b82e6 0x21ec4a089519aa6 0x104c2a1857b02e6) (w 0x179449f88e908a6 0x115c22a8917028a 0x321429c874a8af7 0x24fc2bd892302ea)) (q (w 0x115c48b88e90bca 0x1512000c00108aa 0x22c40a2884901be 0x18fc466453982aa) (w 0x3594129829f1a76 0x130418e8805028a 0x31c46880570bc6 0x104c29c89410b32))) (q (q (w 0x32140ba842f0aee 0xafa29cc1551246 0x7ec52a8cf11682 0x16c415fc1b70376) (w 0x29ba2a2c17500d2 0x15c6cd892d0656 0x35462e457b91a2 0x15ec063805f01fa)) (q (w 0x15ee642817509c2 0x10e42ccc0d91a49 0x1e7c4d989551386 0x14bc26c84df0f42) (w 0x2ac19583df0e06 0x50407e892d1022 0x36dc01880571b36 0x1b822f1c3fb11a2)))))))))) (q (q (w 0x295409b813903fe 0x17c12d80fd0c86 0x1a4c2f180c716c2 0x32141fd857b1282) (w 0x20bc251854511d2 0x128c6e781750216 0x151429c89170906 0xfec209810b105e)) (w 0x5d421785770a3a 0x195449f86231246 0x1378cb2 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,41209739403933076197173018212229095476),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,981897982155816976),(15,124521868339641412000743429),(27,130868802688602808906743815),(28,999917878961578119),(34,42373706437707432373588878522045145189),(41,2821381865110480603412157387235787073989025814),(42,8560262138234951311495),(67,4422080338314117699579800034803847),(69,1008923427472842921),(73,71939646520200921903136902),(77,2765604140654328901462997512493644932937588758),(78,10404368998033204142103),(80,1072080858955935917306779172883),(81,837756402579759253),(83,26296571781038489540403204),(91,15089819494550180372486),(92,19949194611137382822494212),(95,103366241001619),(102,846776247090651269),(105,954862087519248519),(121,945889557894546085716781883423),(131,9261373529272213880982),(132,41209739403943956861568416957099319361),(133,139100368961693),(134,77075957791451526288629917),(141,119859452272786),(143,1040433780048076967),(144,19608161693956502602547372067463077910),(147,102265185853589),(155,5030485767081674344978820503363669),(167,1013420428419694727),(172,8265145769249180598430),(173,16712007893),(174,16711868585),(175,127008023060627),(182,10773132750418941878276),(206,487338849888236706186831970438570788069413),(211,6936791021115759992999),(213,8523409192380991725769),(223,1751958533056086060),(226,8781695134059420057773),(228,12483674284),(231,114852675792878126175232045),(233,107598678058756990325727277),(234,59156568563266547544185103954687098884),(237,126034501461787381667758092),(238,139100369068205),(246,108203214755541699464142895),(247,10551960975468025602070),(248,6428530773079400963643443932238437657633365038084770345664518),(249,1648378493358686257),(258,16644579358),(260,389300641935207681905832873525591345864708),(272,77078319186376988414091433),(274,12953534641),(278,1148555359906750654),(281,17614238560735380225211535125561524228),(283,16846364904),(290,139102919237789),(305,1139547607808778304),(314,616563660990074482535658275016),(315,126035017979635242799349786),(324,1032501537083552653159231561788),(326,940873120095352198417305051181),(331,269902967459890680502558244892),(342,103915996954781),(345,139100905914525),(348,1135011022027219100),(351,76473118411299328345014408),(356,136352394567703),(357,1049450876786745509),(359,106115691282591),(360,140200686117036),(361,108203214782563847118823494),(371,33551602663459632861003820),(377,37886649000831981842614427130519666708),(378,108311694327940),(379,109411205955716),(380,116008275722372),(381,124804368744580),(389,16644300896),(396,2150128559605231334346751075393563),(398,954875284611965060),(399,1026932878649892996),(400,1026937276696404133),(401,1026937276964839556),(419,3166850113202627131669033295454382120826470417),(420,963883583378350214),(421,1035941177416278150),(422,1035945575865442438),(435,66498779337646440900370566),(436,8707894637619850805385),(437,123708548628649),(447,15053020595190753755202),(449,112709740839044),(451,19275996696640531701773554442528407620),(452,113809252466820),(454,623989487689483388551901577412),(455,120406322233476),(456,71335183677961894102401192),(457,125359158239381),(459,1062963875161702575),(463,8781695141208057897161),(471,13023824702788266934294),(474,1139536614974103716),(475,99135754559057272326660164),(476,108203214755541699263078479),(478,139646432968734),(480,76472712488368409553576105),(496,262470492148165809933201719312),(497,74961702756256622971076740),(502,1031448024156020871),(520,981902380739747986),(523,12544200349672429617172),(527,2596435660676373745416846627602452),(528,314470321470415540720478142508),(538,12617996333166656798742),(541,106115020243101),(548,999917878962077846),(551,1013428127551529110),(558,9408956488511255027847),(562,136904768757975),(573,136904298799273),(578,3449173),(579,32705069114394032561562431790843370025581464289321),(586,136354542051351),(597,126035128849273411341033549),(598,17614157418716658088526419101206233092),(609,995412079304810628),(615,1135030266232471708),(618,1376296),(621,76473782579654369976492117),(634,2555846082366163931527589801771038),(645,7969961827575153287318),(649,1144037465621446814),(651,1071984270166769830),(654,67),(664,9076811512392852226198),(670,2109625644956638050465994297081897),(672,15436906723),(674,1139536613296480425),(682,107598382910851808959569961),(686,9076770979996407218326),(696,886400735498763035597200875593),(699,16644751479),(700,103367511432038939215151123),(704,1612349146651205673),(705,8560329705974398263431),(706,8412688192242479177875),(707,9408911461310067622054),(714,314466089676631058707153936406),(716,17614096576441723353657453712809058310),(720,16711999689),(721,16711999657),(738,115153910974975868154822729),(739,1035941177416278159),(740,1843368),(741,972895731307405448),(745,139101979844796),(746,37480722203628425615786028),(752,262468981064678267941168398340),(755,1135037413527748780),(759,1648378493358686254),(760,1648386740299874350),(770,1144045712428351662),(771,9408965512754550874334),(772,1148557009710751934),(789,309517654471344368206515503124),(793,2576138397908276708165766120521750),(796,15643410979491829563423),(797,129359564235807841105625138),(829,1148545462221480112),(838,1116985626119446660),(851,8523409190730717511876),(861,136900472782888),(868,14093889002892771967038),(869,1139547059999326365),(872,77078097816453000413569202),(878,140203706269886),(879,1035914782559625239),(885,869287647956467848),(886,106390158035979087915786269),(887,1139542110049312935),(888,1787965337157812228),(889,1866199586675493380595453123526664),(890,1823994134176776196),(891,1842008532686258180),(892,959366236768223379),(893,14499618272979467206722),(894,1032480683002335215376782622780),(895,3514653),(896,3547445),(897,2596440612436604691930289309106246),(898,14942340130748496445506),(899,103065648925529754084909073),(900,9924825742699498405954),(901,3350799),(902,3547409),(903,124826092304153396034289690),(904,564567156693471053444235296900),(905,1121524414615560360),(906,1117016411169611863),(907,3350811),(909,3416349),(911,262470492037476332793191841836),(912,3547421),(913,3383583),(915,3514655),(916,3547423),(917,3219749),(918,255046176864330880180107681814),(920,3350821),(921,3547433),(922,126035128804232467466305562),(923,1783483730447679532),(924,1819512527466643500),(925,1842030525603495980),(926,14093884498192089227295),(930,2352987313126665153439487945244684),(932,389300641935232441916208542080267184160785),(935,70126147164364328548991108),(937,3547447),(938,126035018231867610875183154),(939,995412079304810661),(940,1026940575633997924),(941,345768926251986704783418882359792153903236),(943,2596388618048038926263045560172592),(944,3547457),(945,900800198816596040),(948,3449161),(949,3481929),(950,3514697),(951,954843394345042004),(952,864771401797632064),(953,14610298737421724516418),(954,136903694819497),(955,1134987379439861884),(956,1143994578694602878),(957,126034354072504369630814285),(959,76473745614135025456545992),(960,250091696365813772688004620293),(962,3514709),(964,16644571177),(966,1843241),(968,2109625641027444646751467171266582),(970,963850593599782998),(971,1035908187637710950),(972,1008886589873487968),(973,103366958002694580072947734),(974,38388006895679902000398401),(979,3514721),(980,38386973832974677473402909),(982,1139531116745236680),(983,31133566489239492302766102),(985,1032474637598514425730978979908),(986,3449189),(987,3481957),(990,3383655),(992,3449191),(993,3481959),(996,14564368470),(997,269902968788186869195566759980),(1000,881448370657337257603008897060),(1003,76169411045732989051043988),(1004,124826092412252981700476978),(1005,127008694149255),(1006,8449581680390435315848),(1007,7969952816526467080339),(1008,9335065929974743187604),(1009,136354073264332),(1010,125909182521477),(1012,8458230324885248585012813404741700),(1013,76170776109298042581254292),(1017,3137889),(1018,1071984270032773325),(1024,2542591242655952951744021593579853216414867478),(1025,129757943029936),(1031,16711491673),(1037,81919253839900),(1046,1035945575865442455),(1050,1139538264174731440),(1051,1148557009710751925),(1063,1139548160047718557),(1064,623989487689483388551901184133),(1065,125908377215123),(1066,1139529467276435661),(1067,127005338443912),(1068,14093889002892771991583),(1069,9408969986663605567636),(1070,1044958822098567304),(1071,9408974512256620175567),(1072,7969952817076222886035),(1073,14020097521897922011165),(1074,77078319204407881946759340),(1075,314474552969101674194794111049),(1078,1062977069301235887),(1098,10773132750418941878293),(1103,1139548160584810669),(1111,945824880326280696911385862223),(1115,9150634525732254580777),(1116,8117540287061850898564),(1117,70126220906302428560302216),(1118,1031423831812767891),(1119,65289927291497307614773383),(1120,20489244797062511682222961433729782482515204864140035672776733),(1122,8486403092793753395252),(1123,4990042282019735149658621567631494),(1124,1148547662855143593),(1125,240188780772721991279926886422),(1126,77078356160941473930887326),(1128,136349240836228),(1130,9371972920119111884869),(1131,9408911464059450671280),(1132,959366238378991749),(1139,135802303979684),(1148,881444743842984925567394422825),(1155,981902380337037398),(1162,8376927351593283010995480424947750),(1168,9408956492908831801503),(1173,9076770979996205637767),(1178,972894627567829125),(1180,106390195055573523063562325),(1182,255046176864326375480163336233),(1186,103366958043230825345597513),(1187,103366958043227526810714191),(1188,115457138711705835902058558),(1189,14093889002893778542623),(1190,103367511432038939215175702),(1191,14093889002891698135102),(1192,5172640915508128068266314360496260),(1193,3416421),(1194,3383639),(1195,103669226351078687398985736),(1196,1720444885033295903),(1197,3416445),(1198,14056995498251604688976),(1199,38388006945224996063739989),(1200,1148544910586355878),(1201,140203706269907),(1202,1013431976714764495),(1203,9335115471769868869780),(1204,140204713017564),(1205,287233222348656069942127542292),(1206,9408839395470833500310),(1207,3383679),(1208,3137917),(1209,2596462903820604222816333502840863),(1210,12617964806319058239519),(1211,7969952822025367224453),(1212,959382182841196677),(1213,1067452076055625780),(1214,139104932896988),(1215,136903760969800),(1216,14563311688),(1217,136903761068104),(1218,14563409992),(1219,140204712886460),(1220,990910679573217461),(1221,2810197),(1223,3121473),(1224,136903694205000),(1225,274854729019115366590001463342),(1226,123158255108126),(1227,12952797214),(1228,1013431976714764489),(1229,130857722839121),(1230,1148557007965921461),(1231,136903760986196),(1232,316951037510550711913381756990),(1233,103669669072943054303297556),(1234,19608465930100859682899665421626540052),(1235,1148544913472061599),(1236,123151745286174),(1237,38388006850642804872568861),(1238,6442975262),(1239,64987179143083960426365063),(1240,2941271),(1241,3416405),(1242,2892117),(1243,15200554017583746711632),(1244,8707894651363880632489),(1245,12654903335411828588624),(1246,7748727258272121498166378772488214),(1247,12581116359116990382160),(1248,8302007727800893153481),(1250,140204713017532),(1251,8191327264457543041159),(1252,14093889002893577273409),(1253,12952256540),(1254,16711876809),(1255,106115355779241),(1256,119309091799092),(1257,7969952819276588228756),(1258,136905774579798),(1259,102762421323925919114084425),(1260,900801844728102964),(1261,136349441753140),(1262,139103590645948),(1263,139104060145843),(1264,77078097798420458015973548),(1265,2596452998183968788183682070011926),(1266,118760678277192),(1268,117110606307475),(1269,136905708085417),(1270,106115624304809),(1271,968384434159108228),(1272,1139548159443738805),(1273,120960709206197),(1275,106390194929469984315351057),(1276,9408978994412616229012),(1277,1139548159443640477),(1278,139654620700759),(1279,316951038063953034124936740895),(1280,574473094970082794893887996036),(1281,139102986543292),(1282,2793781),(1283,14564270166),(1284,14563328072),(1285,2924885),(1286,19275915559573569796066474858350149652),(1288,139104798285981),(1289,116554675683392),(1290,117654187327552),(1291,1044941227764777096),(1292,10536878110),(1293,139102986403949),(1294,314474553264218049226603929629),(1295,2941285),(1296,115457138711701986202050622),(1297,1139534415481462938),(1298,9335065933273479381197),(1299,17114800344),(1300,1139548159779184797),(1301,1071984268623323333),(1302,1139538263033618601),(1303,63477573699765219608126880083576602646),(1305,1071984266475577509),(1306,905329639316308104),(1307,3121509),(1308,38388006850631809420886047),(1309,7822320306140880773172),(1310,7859218307238809895077),(1311,16712015912),(1312,9076816018191502762162),(1313,8560262144832491298952),(1314,8449514117048363720852),(1315,3449175),(1316,314474552157368362210888507414),(1317,2596405950115504683259946011336712),(1318,1148557009711120606),(1319,9371954918371362455710),(1320,2596405950115430896287499799789576),(1321,8744801622820511883400),(1322,139100905971886),(1323,115759370157600644539318332),(1324,2596457951153752739106110466359356),(1325,2596457951153752739105010686230588),(1326,314471832406338143370275766292),(1327,103367843486943064869191750),(1328,106115489980583),(1329,626467786025566783427505848452),(1330,106692426519498125117997118),(1331,103366958029716727928528918),(1332,7748766872050519959116362566647870),(1333,3514711),(1334,9408979010357816631455),(1335,316951037030912844700194586694),(1336,574473094970082794893888102536),(1337,9335160511064878760114),(1338,102762273731957281459183645),(1339,9335097462319832473769),(1340,130857454403693),(1341,2596457949340068861777887571345468),(1342,136354877857879),(1343,12617996333166656921670),(1344,130857454665901),(1345,9298230997419579539660),(1346,140204578291884),(1347,1071984268556165296),(1348,1062977070912282788),(1349,881448370657337264749968433157),(1350,315820090238240890759275090892326087335956),(1351,63145226135999178799854289615189409812),(1352,14647106653327127003140),(1353,130857723297873),(1354,9298230997419579277484),(1355,8412616116498780954676),(1356,124826203092717423957786683),(1357,21270224108098389645728455261793001492),(1358,106115557138606),(1359,1139538264443338916),(1360,114852675792886372512718908),(1361,812120101569158104334538973254),(1362,99517749108884),(1364,841834289141892124979080306756),(1365,9408947493956786569375),(1366,1148557009711120574),(1367,12618144956902162473030),(1368,1144031963700273247),(1370,316941969976567255590391824406),(1371,316941969755201819257287729174),(1372,115457138711705834291388478),(1373,9408947493956987871391),(1374,1121506819946389668),(1375,136905708339413),(1376,1139529467276443805),(1377,16712007881),(1378,16712007895),(1379,322624406117450257745026127261752365449236),(1380,2596457951153051749319410840936477),(1381,871548476862227120910640980041),(1382,16644841536),(1384,16712007905),(1385,136905708339425),(1387,972895731307806868),(1388,103366241173637),(1389,1026924081684324520),(1390,103065612158155590640083004),(1391,314463369556620914147390177311),(1392,130857454641328),(1393,16711950537),(1394,136903694934217),(1395,2535603290470878943056945564057636),(1396,841837009925958029095454613524),(1397,9335174023512826806453),(1398,16712122597),(1399,16711950551),(1400,102763306749625409193877524),(1401,16711852201),(1402,108505815248920068880187454),(1403,136905708282069),(1404,16712122599),(1405,2040039),(1406,74357239914028594649227462),(1407,9298059812248247607377),(1408,2393611563733162676467502080507924),(1409,9408965512753745215647),(1410,102762421305909871135719444),(1411,19608222563471558921442954922405707798),(1412,16711868629),(1413,38552256955644819670701812343116570644),(1415,106390194929467785090826317),(1416,8560302678878136598664),(1417,1148557009174192318),(1418,16711999704),(1419,103065279950113134065795094),(1420,16712122593),(1421,886415545135201219983943852105),(1422,103065206253218178899132484),(1423,7221164273386064983183097988948036),(1424,1031445275242733749),(1425,1121524414547656776),(1426,139650057355305),(1427,125356405981225),(1428,1148557009710989502),(1429,9335079442970970595496),(1430,1139531664957284500),(1431,139102516584605),(1432,6896645719727638112269359454502980),(1434,103366240837765),(1435,139105000005820),(1436,38690312263661193588809759),(1437,841874186793267153692955156562),(1438,972894631594852533),(1440,124807187701924),(1442,140204511650014),(1443,124806717800596),(1444,118211795779765),(1445,9408965512751396298927),(1446,19275915564526236647572706930163220500),(1447,8302021240249378193558),(1448,1062963874087960751),(1449,9408852906269715513494),(1450,1040457422434017446),(1451,812120101089506725772176728081),(1452,2109625641027444646753116438708246),(1454,314474553190408551085539557407),(1455,9298023808193663434908),(1456,1031423832416747653),(1457,108203214782563847118823462),(1458,117658348609669),(1459,63140865368410444705342629295335899156),(1460,14130782456952109105200),(1461,13208332683068834390054),(1462,114852638899398225093468220),(1463,1148553160883183793),(1464,968384432145875092),(1465,8449514115399096279176),(1466,954849990944653375),(1467,140204712976574),(1468,139101174472878),(1469,9076870068535266418886),(1470,7969952822021810364549),(1471,846786653983331405525146026057),(1472,2596462899286689726949350430982182),(1473,16644472873),(1474,9408947485157740609695),(1475,1134993975838171159),(1476,9408947485157673500831),(1477,9298185943824139460677),(1478,7896021713497137275014),(1479,135802303979668),(1480,123314344747336099095494722),(1481,106390194929469434559635487),(1482,1148557008100319422),(1483,9408956492909435797708),(1484,139102986404027),(1486,792726454291169413),(1487,9408979024651333779644),(1488,9335025395928628043977),(1489,8117540287063797440645),(1490,76472712479359561232523328),(1491,1144034165945630846),(1492,14130629332913430413334),(1493,115457138711704186634248239),(1494,9076798003793396162710),(1495,108203214755541699463929863),(1496,1148545463832150192),(1497,107598678076773038438522948),(1498,14093889002893308944478),(1499,1148544913740849353),(1500,7221164292122016912313637610954820),(1501,108312969494662),(1502,9335165015761937146024),(1503,1148555359436914878),(1504,981897982156251301),(1505,13134604256868827963460),(1506,623989487689483388551901184148),(1507,140204712566957),(1508,4650168178185767948605416452004964240816775205),(1509,8043748802220925706372),(1511,9408947493957323702462),(1512,1067469673342738564),(1513,1148553159809441964),(1514,886400735498763035597402202185),(1515,67962582286406772106685809587392741382),(1516,12987449133546267705432),(1517,70126220906306276918108296),(1518,8523368657784785150088),(1519,136354073288905),(1520,68916741670855888258367620),(1521,9187591007088845160476),(1522,139103590383803),(1524,1139548157161939118),(1525,2596462903820604245338181943885884),(1526,314474553190431071833998983199),(1527,1013431976714739913),(1528,564566552341255224669725327508),(1529,17114800357),(1530,77078097870501145153880262),(1531,2941239),(1532,14093889002893577404478),(1534,15385107033861393260612),(1536,1148557006153965749),(1537,138000857333908),(1538,15348127970173423124560),(1539,69289680713377433653755666482873409604),(1540,13208337187768711561257),(1541,136905774579814),(1542,968391031363379333),(1543,8560262142083443769477),(1544,2576153251072574496536709065580564),(1545,2596435660676447550409189578391572),(1546,8523395679932774531204),(1547,2596462903820678090862921339568213),(1548,115457138711705835902189662),(1549,8523368650087532626056),(1550,1148555360443285679),(1551,140204712829133),(1552,1148555360443162783),(1553,959366238379032733),(1555,107599010100150317097787465),(1557,1067478469435760772),(1558,99139259480963673854910532),(1559,1765480330611507246),(1560,16712122537),(1561,106390194929467784755273759),(1562,1148538315999994054),(1563,1076486768202145926),(1564,2040023),(1565,140203236270257),(1566,117110606307506),(1567,16711852233),(1568,103366241173661),(1569,2596462902913983667603504901062718),(1570,17115859209289541455071325853751853129),(1571,1044961021591658672),(1572,139105000005852),(1573,9335178504569244393604),(1574,9335065929974743072916),(1575,19608344260406572436277187413438677014),(1576,2576153250166027710283027342082068),(1577,17114800353),(1578,130870499888153826834022420),(1579,1008926177124515936),(1580,139102986404013),(1581,316948316947818711784551497759),(1582,2596440612436604691930289309106198),(1583,1148557009912316094),(1584,1044961022799421613),(1585,2596457949339663019897467079123004),(1586,950370032092782724),(1587,1139541563179376841),(1588,2393611563733162676467502080581652),(1589,4990042280206309504225034221305990),(1590,2596403474235426112507093600247830),(1591,19608465930102068645621777045601378333),(1592,106115624304815),(1593,103367511432038389325045791),(1595,19275996696640531701773557191911440404),(1596,102762421346446116274118676),(1597,16711999701),(1598,2596440612436604691931938643697686),(1599,316950433342788808128879845398),(1600,990910679573217413),(1601,887312492832915590),(1602,125906229469331),(1603,2596462895357090445326705238786077),(1604,140202632265903),(1606,1013430876733325493),(1607,74357719601440902302261449),(1608,9408884439714182586569),(1609,1031427680908943508),(1610,114852638899398225093468189),(1611,8523368657784919343254),(1612,70126147164355531113824388),(1613,972888031773245588),(1614,9408852908469007302810),(1615,140201625632927),(1616,1139548160517480621),(1617,1148557008569901229),(1618,70126147096801536703266948),(1619,631425892784853728715590672532),(1620,5152341173534742346508954449985686),(1621,16712122581),(1622,972894631594926228),(1623,106390084249006641569767489),(1624,1720444885033271361),(1625,17114800360),(1626,9076798002144061571207),(1627,999917878962151559),(1628,140204712960220),(1629,54408155911284314405404804),(1630,15089828501747421822980),(1631,2040009),(1632,14093884498192760496193),(1633,262470492037476332790507159556),(1634,4706083593994918282795631124742276),(1635,1130525566757953671),(1636,126035018231867610875183157),(1637,1062977069368484009),(1638,8458066897759923964227587458506773),(1639,117112149426308),(1640,118209647952019),(1642,1071986467646464175),(1643,1013428677844263047),(1644,140201759989950),(1645,4665484109443757495728421985124487),(1646,8781695141207319584934),(1647,16711876777),(1648,117110136520868),(1649,9076798003793396162695),(1650,118760477474949),(1651,1121531562649387177),(1652,68916741616796748334940308),(1653,140204712960188),(1654,9371954918370355814558),(1655,981901280825409620),(1657,812120101421584155593287475268),(1658,76473265962750964663812252),(1659,1044931881915957381),(1660,9408911461862038323398),(1661,1148545463832068262),(1662,887308094182588581),(1663,1044931332160127112),(1664,8458081755156015568616188358983740),(1665,1139548159443722414),(1667,106390194929471083826978833),(1668,255046176938117856474140295190),(1669,2596457951153752739106110197735453),(1670,12618469214426132832278),(1671,116010624778388),(1672,9298064316948259307644),(1673,107900356057288093106585673),(1674,1121513419298078901),(1675,1121523864859746468),(1676,71939646596761015184359593),(1677,881448370657337264749968695332),(1678,140204712763580),(1679,119687567288493311217205314),(1680,17114800341),(1681,115457138711690440927273022),(1682,2150158272886700121074969509773318),(1683,120960574890117),(1684,140203236565158),(1685,972894630655205555),(1686,316951038063953033025089609801),(1687,138551418126364),(1688,15237542093418975084594),(1689,1148544912062988454),(1690,123315119627687931564097602),(1691,555404296048233203809773628726184908439614),(1692,140203236565190),(1694,140204511649982),(1695,1139536614571671721),(1696,129757876101316),(1698,9297875168512487489660),(1699,14905446628856175214636),(1700,123158255108124),(1701,1035947774888738918),(1703,126034243351507530727178313),(1704,106114952101918),(1705,123708548612265),(1707,1031432078955454612),(1708,1148557006153883817),(1709,9408965512753543741599),(1710,140202632143007),(1711,9408979010358152175775),(1712,9408979010355534749844),(1713,1148522920823586975),(1714,77078356052838589461323934),(1715,123615801299341883471872004),(1717,126037121178707512993267794),(1718,103367511405016791359496199),(1719,107598678058758090038738980),(1722,12483698857),(1723,67963677590997754188706848728603336710),(1724,9408965512753544028359),(1725,631425893670441575936614187166),(1726,1135013217291657239),(1727,1148557006959190185),(1728,77078245219249010892857498),(1729,59848285192545700758487175),(1730,1148557008704094383),(1733,1071980419862626473),(1734,9371648620262064889941),(1736,869264553514098775),(1737,11437733491713040072726),(1738,792729753027379335),(1739,1071986469055627433),(1741,8523427179288220205191),(1742,1648378493358686271),(1744,19608222563470349995623340293432573960),(1745,109964115378204),(1746,109955995140124),(1747,7379458818094390083656),(1748,12952887392),(1749,255046176716752421241219235862),(1750,136901278089268),(1751,38091680010452851256318753550251776113793724203014),(1752,21104030021518613679314231677703168029),(1753,16644841502),(1755,136350113390724),(1756,2596462903820678032311177911640086),(1757,255922417318506501220991690794211434184772),(1758,9076843046387410395302),(1759,16644284446),(1760,16644300864),(1761,99136972084698533400723524),(1762,23295492576445468454358718309469215770766542970902),(1763,77078319204406229122515113),(1764,103367511445549738097287199),(1766,1044931332159897735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4dc22b854511d1 0x195432c893f1246 0x171435440018002 0x4e623f8cde826f) (w 0x16d467f41ff8002 0x15ee2508d2c8a73 0x20f22e2cb391432 0x2ce42e285e3827e)) (q (w 0x95c3218c308b8b 0x43a5c0c30bcb 0x21ee3368c30900b 0x302c618498d9236) (w 0x279e2a8853b1387 0x12844eb87830f6e 0x27d61fd8303131a 0x27d4507c87b11d9))) (q (q (w 0x42e2880502c2 0x36c44d445c583fe 0x2ce41fd857b104a 0x7c40a188a0900b) (w 0x20f46dc80d901c2 0x2ce4402881f11be 0x30c20f8c66b0a3a 0x201609b828511ce)) (q (w 0x541b0832b1385 0xdfc2e8873102da 0x1a2c2a58c270aa2 0x14740cd88050c5e) (w 0x275c3c187b70002 0x301c3b38cf307f6 0x279a0b6c3030942 0x1e0c3db816d02c2)))) (q (q (q (w 0xc0c4c684a113ae 0x7c4507800107f6 0x5b60ff80010b8a 0x7c602f80570eed) (w 0x95c156823b0a72 0x29a2e2c0c304b6 0x1ebc5a68da10026 0x24ba053c66b07f6)) (q (w 0x58405388058b46 0x23ac28e84e10b8a 0x47448c85431716 0x72411c8c40814f) (w 0x21ec4a145c5855a 0x2012053c0a7131b 0x26341fd84e1128a 0x128c4eb877d12aa))) (q (q (w 0x23ac48c80a71062 0x41fd81ff02da 0x95c321867e814f 0x243c0b6c5af02ea) (w 0x15ec2f141ff8186 0x246a0ffcb3903fe 0x249a2f1c90f17e6 0x1d2c0ba880590f6)) (q (w 0x29c000813903fe 0x2ce454d89ac83ff 0x1d2e1fd8827124e 0x16bc569863f0e9d) (w 0x104c28d8c530e96 0x243c2bd88048e97 0x2a6c4d4474f91c2 0x2a744504805904a))))) (q (q (q (q (w 0x2d0454d80571b06 0x1d8c41e80d5064a 0x36e452e8a8d103e 0x2ce440284a10af6) (w 0x201633583fb0d12 0x26a62d78cb31235 0x366c0db8b1b1261 0x2fcc476877900ae)) (q (w 0x10643be87bd1616 0x16bc40289a90942 0x2ec063874b0e9e 0x19ac1fd85e50156) (w 0x7fe00080a703fe 0x249c59c81451089 0x7fc0ba874f18a6 0x96a0ffc0a70002))) (q (q (w 0x2b423a5c0c3055a 0x32cc4a1474f8b5e 0x1d3c48c84a314ba 0x1ddc6cd892f0656) (w 0x20c40b680ab018e 0x6ec0db81fb0e96 0x16bc0ba8c8503e2 0x29c0ff88eb124a)) (q (w 0x1bc468f40a78002 0x29fc17f830501b2 0x26cc53584170f36 0xcac2ba87bf0f8a) (w 0x1ddc0188d9b125e 0x5b425180ab018e 0x7ec48c874b1062 0x6ec0db874f030a)))) (q (q (q (w 0x16bc0ba8c8503e2 0x195432c88eb124a 0xfec05386210c4a 0x3312053c0010a3a) (w 0x11c0cc41ff8702 0x6dc12b81fb14e2 0x120403485b9157a 0x18864f5866f0c86)) (q (w 0x29c312c5b91585 0x14e452a40a78002 0x239c2da868501f2 0x16622f2c5e51862) (w 0x251c3cd835d09b2 0x19ac6b6832b128a 0x282c598459987f6 0x12b23a7c659163e))) (q (q (w 0xd844eb83b70026 0x25543b6878514fe 0x36407087b10f72 0xcac5a687af0aa2) (w 0xc0c32c83fb0a76 0xede3358c5a8027 0x275a256cc310001 0x128c3768805936a)) (q (w 0x20a409c8911128f 0xfec0098c0b1156 0x433781610a3a 0x29c5c782b1054e) (w 0x26b64c18cde9353 0x2cc05683330ded 0x128c60888c10e06 0x23b440f89ad09c2)))))) (q (q (q (q (q (w 0xac44d488e31142 0x19b43378b8f054e 0x14741fd84ad0cbe 0x196400080a70bca) (w 0x23060a1883c895b 0x128c60883b71142 0x26a6476881f11be 0xedc4558143108d)) (q (w 0x20a448884a31822 0x19641fd8b4d1816 0x30c433689a90cde 0x12b405580c30272) (w 0x17940b083fb0cb2 0x1c0a256c001014e 0x4e448784e10946 0x2e3c15885e5904e))) (q (q (w 0xcac336892707f6 0x17924d4c66f123a 0x247419589a90186 0x30c4336866f124e) (w 0xfec25688e10cd6 0xafa256c0a70002 0xbec53142bf82ea 0x321415f805f00ae)) (q (w 0x104c25685af02ea 0x431280a70002 0x12b602f8da6814f 0x6000880f014d) (w 0x31da053c185036d 0x26c45ea45e58cb2 0xd742f48a929353 0x1d3a4d8c32b17aa)))) (q (q (q (w 0x19bc67349b58562 0x15840158bd093cf 0x18fc61849eb8ac6 0x5d42d7816d13d6) (w 0x190c4f5825682db 0x6343c849f58c7e 0x5bc0e447918666 0x282e12a825b0472)) (q (w 0x2ac5634a0f855a 0x14ec35b89f102c2 0x244431e88e7171e 0x19642d1867f054e) (w 0x27c250cc90f114e 0x2fcc4a14237846e 0x298e09c888c9463 0x21ec44d4a8d912e))) (q (q (w 0x225c546857b1527 0x1e6a546c001110e 0x221c44888c512ae 0x36ac0b080a6918b) (w 0x2262053c3fb0f5e 0x10524abc001151a 0x1dd444b4a8d963a 0x255c1a7800113a2)) (q (w 0x12c2da81b68eeb 0x36ac4628161030a 0xfec4478a970f5e 0x255e4488887112e) (w 0x454dc139112d 0x225c2d18956954f 0x33cc5c849578002 0x1bdc4d9876b13ae))))) (q (q (q (q (w 0x368400a878b0f1e 0x19ac1fd8013128a 0x2acc2d188909567 0x13844ab80d901c2) (w 0x2a9c44688970a3a 0x454b8887111e 0x189400088971526 0x130a4abc001112e)) (q (w 0x18fc1da855f02ee 0x1a7c4bd897d15da 0x225c0bbc5af0a86 0x225c4ab86250826) (w 0x1052261c0010eea 0x130a3bac6591772 0x60008897101e 0x7243f185fd1b15))) (q (q (w 0x1a5c34a85dd1aea 0xfcc51686b90d7a 0x262c6b644c38b6e 0x1b824abc3fb13ae) (w 0x2e145c446038c06 0x1f0c3fe8a688dc3 0x17ac219878f14d6 0xb4a277c33109de)) (q (w 0x2c5c20a498b8f7a 0xc9442484af01be 0xdac0a2882f05fa 0x19ac1fd814d1aa6) (w 0x30844244aa78caa 0x3714321864901be 0x30c3a582570382 0x18ec1328b6a957b)))) (q (q (q (w 0x1df43c286a10f7a 0x12bc4eb872d151a 0x4c0b08abd105e 0x248c49683030a76) (w 0x19ac1fd85ab0b3e 0x250434f86550a3a 0x371a350c0010dca 0x30c55e8a0f02de)) (q (w 0x17345464abd9246 0x1ef4181853b1362 0x275c3c1876b0efa 0x64416e49b187f6) (w 0x1f5c280823912c2 0x19cc42d86d9168a 0xf5461642dd8be6 0x17340c9861519f6))) (q (q (w 0x31c05d8b6711a2 0x24b42f982dd0156 0x1e143b587ef1362 0x12bc14789d70f06) (w 0x248c1818abd105e 0x195434f866b07f6 0x35d40dd42dd85c2 0x212402b8b0305b2)) (q (w 0x37c063864505f6 0x26c3f589f513d6 0xb740ba8c85029a 0xb8433584130d42) (w 0x437289410d3e 0x245c553891711d2 0x4240b980448137 0x10bc20989231002))))))) (q (q (q (q (q (q (w 0x20bc25784530caa 0x11622b88e9029a 0x5d464287e507c5 0x51442480df008a) (w 0x250404d845711d2 0x245c33580010dca 0x26e0aa8916808b 0x14a022c0451162)) (q (w 0x26cc5988053855e 0x2124278894d0f16 0x125432c83fb028a 0x24fc33581098606) (w 0x17c02b82fa855f 0x32142d582bf076a 0x2d1449642dd82ea 0x48439683e389ae))) (q (q (w 0x21244c382c10926 0x248c335814500a6 0x1a4c514882f05ba 0xabc4a084950d43) (w 0x23a449f82dd1246 0x130c1c9874e855f 0x248c42480df00a6 0x354c16e814505fa)) (q (w 0x24fc48b82af07f6 0xabe5b28ce480a7 0x51415789510eb5 0x115c4748d5305ba) (w 0x10bc209805308a6 0x114566893f122e 0xc3c2b34045922e 0x88447440538bb2)))) (q (q (q (w 0x149c17e83df1aae 0x2ac4d9879f082a 0x2534580878b12aa 0x212440880df09c6) (w 0x19ac1fd814302a2 0x1284458894108aa 0x1a7c32a86e90dc6 0x125606189b48443)) (q (w 0x255439683e31299 0xf8e1fd89d70efa 0x1662261c50f1241 0x269c4968ab30a42) (w 0x37c06c88490986 0x1e0c4aa876b07c6 0xc0c4eb89570efa 0x115428e866b07f6))) (q (q (w 0x17ec10d861c8a43 0x2f1c12285c517be 0x80436e42458b6e 0x29546ba85fb0372) (w 0x1bda2cccca7053e 0xc241f0837f00fe 0x105429381050776 0x26cc3cf812f0266)) (q (w 0x1e2c4aa82c10e52 0x130c4a688490f26 0x2b4059859909ae 0x147433583fb0156) (w 0x136c6bf82e108aa 0x16dc03486590d26 0x3dc53843bb91d2 0x16644aa8439064a))))) (q (q (q (q (w 0x2c0420c84d70efa 0x19ac1fd84130776 0x1a4c26d82e108aa 0x16dc03489230cb2) (w 0x35d21ddc82f11d2 0x1b740dc83e185b2 0xb4c2ba85e9030a 0x2f641bb45c58a76)) (q (w 0x1e842e283250862 0x10643be89b30f7a 0x357c055892d0726 0x21242618d61134e) (w 0x16dc12283bb01be 0x196429088e900d2 0x19ac1fd82dd1246 0x136c5e38d7f08aa))) (q (q (w 0x24fc37389410d26 0x10c600080450442 0x1a41178d931469 0x1e4c47482550ea6) (w 0x31444a681210156 0x212432c84a301be 0x50c491882f0576 0x8a416e814b05d6)) (q (w 0xa9c22a866b09c2 0x171624484cc8a43 0x14862908d591281 0x1f9632c83031661) (w 0x16ac6498b4113d5 0x23a43f2892302ea 0x22c2400c2a70826 0x88449f84310a42)))) (q (q (q (w 0x2462022c001008a 0x246a110c6e50272 0x19fc342866d08fe 0x29a110c2210b6a) (w 0xcac4928b8b1b86 0x23ac3cd878f0ed6 0x3e429c443187f6 0x36ec0b08a5504ae)) (q (w 0x1964181853b0026 0x11fc3218911121e 0x30c416e84531306 0x168c28e83fb19be) (w 0x40228221008a 0x26c425788248027 0x5b432a843b121e 0x12044888919114e))) (q (q (w 0x168c209898308fe 0x1a14229867f0c86 0x4c022866b0b6a 0x2cdc29a8a1881f3) (w 0x114c31e82a7046e 0x16d466f8c3104c6 0x1141fd801301f2 0x3640708ab281f3)) (q (w 0x10c44928b8b0443 0x104c312816d11d6 0x24bc27084550a3a 0x437185b50b46) (w 0x263211bc04501f2 0x19544d844318dd2 0x250c47689270946 0x19fc3368c0b17c6)))))) (q (q (q (q (q (w 0x18940b684550b6a 0x8dc218866b0826 0x8de07c80450002 0xa9c21dc0f7171d) (w 0x14d666f8c3104c6 0x36344d845398dce 0x249c46a8659092a 0x30c46598c0b11da)) (q (w 0x5b422a83fb0b6a 0x14e433584130c4a 0x402280f9046e 0x231402580a6808b) (w 0x223c44383fb1122 0x1b8c531404b952e 0x444c8a93112e 0x298a053c045112e))) (q (q (w 0x16d4659889b0dce 0x3e60228001112e 0x221c0258a970441 0x13844478891110a) (w 0x337c2298a9b111a 0x16d4659889b0b46 0x337c2408045112e 0x157a025c045112e)) (q (w 0x5dc2eb861f06da 0x19fc66f863f0096 0x16d407c88830452 0x11444b80a70826) (w 0x1e2c4d98bc8808b 0x19741fd879b0f5e 0x12e29d830308ae 0x1d5420d82470aa1)))) (q (q (q (w 0x29e32e89b312a6 0x179207cc26b0089 0x39c6a241778156 0xdf41e1834c8443) (w 0xcb4661423786f2 0xcb631f8562848f 0x31121b6c9a91289 0x7ec0cc449587f6)) (q (w 0x1ebe2d786828a73 0x3302442c0f91161 0x15ea462cb6d12e2 0xf7c4df457b8dc6) (w 0x544417881114ea 0x52c41748d58296 0x255e13588b09243 0x19fa442c09b1109))) (q (q (w 0x4e448849718b5e 0x263609c890e9307 0x243a4d4c14b104d 0x16bc34249b195a2) (w 0x128c6be8b00936b 0x26fe0a58831016a 0x286619983311985 0x269200ac01506c1)) (q (w 0x92a4d2c32505fa 0x18de32e8a0d0c6e 0x283625a84c10fc5 0x106e20d8a050c6d) (w 0x212231bc5df0391 0x29d44904a0581be 0x27f44a6878b1366 0x319c2614a2987f6))))) (q (q (q (q (w 0xaf615e8d4694c7 0x19cc30082db1559 0xacc6ba886c951b 0x35d440142a18542) (w 0x16ac2eb82a117ca 0x212406f8a288543 0x28a62718c688567 0x2d425181431092)) (q (w 0x22c42bb814b105e 0x1974217888501f2 0x1a3c6924885808a 0x1a1423f89109537) (w 0x1dd2559c5a3154f 0x1e2c34389b312a6 0x199c1fd879b0096 0x1dd2025c53b0606))) (q (q (w 0x26cc4a980a70d0e 0x314c2d18910814f 0x2af609c891a8eeb 0x2f5426b85e91499) (w 0x29c3c587bf14fe 0x19ac1fd853b0606 0x243a563c32b0cda 0x2b3e3368c5312e2)) (q (w 0xa8425d84cb174d 0xc0c05344bb9892 0x26a445440a78a76 0x1d5454d841495a7) (w 0x13bc05b856f1722 0x2b7c166818d14d2 0x1384118866b0cba 0x1e3c3e1878b1366)))) (q (q (q (w 0xfec52f8a6b0ffa 0x20ea057c0af0656 0x132c5d240b7909e 0xa860a1897d0542) (w 0x2bc580849312f9 0x197415080b701be 0x25c431e84e10a3a 0x297c3c580a715a6)) (q (w 0xcac02287a90cd6 0x2bc12540b787f6 0xed440b828502c2 0x2dc40e8143166e) (w 0x2b4c4b8863d0c7e 0x1e4c3c58701014e 0x19741fd87a914be 0x114118866b0a3a))) (q (q (w 0x12ec41940af8656 0x25d43c589b314ea 0x19b445a8143109a 0x2de1fd89710c7a) (w 0xef2150c14b1151 0xed60258ac701be 0x211425180b51451 0x22a41508143104e)) (q (w 0xcac05780b7076a 0x2be33580450cba 0x29d405bc14b1051 0x138c21b878b1366) (w 0x22ac0a186df108e 0x168c02283fb015e 0x29d46d240af8cd6 0x138c21b878b1366)))))))) (q (q (q (q (q (q (q (w 0x22840a1883d01be 0xa8633583fb0c4a 0x36ba057c045015e 0x1e4c3c5849b0142) (w 0x25d44b5879109de 0x12a050c0df059a 0x4e44c6884301be 0x284421404b8286)) (q (w 0x2b444128143016a 0x19741fd804b0b5e 0xcac335851d008a 0x28609c88a68097) (w 0x12e05789ad0096 0x2bc025814b0141 0x12e05785a31306 0x26b41da8acf1579))) (q (q (w 0x2843ba89308143 0x1142d180af0096 0x28665f886e8097 0x282057c63d109d) (w 0x2bb2050c04b04da 0x9b440c8877015e 0x1ea452f878b014e 0x29e195866307f6)) (q (w 0x29c136815510e9 0x1aea050c04b0142 0x286050804b04da 0x284053c26d10d5) (w 0x5945a640a18096 0x201429240af8cba 0xef61ef8b56876b 0x126e2cd85a71239)))) (q (q (q (w 0x368a25dc60d16dd 0x20ca265c6810902 0x132c33684ef8296 0x183657689268997) (w 0x1552277c0b509dd 0x261c2e684931a26 0x1b622aac303138a 0x1c065bc82d10c02)) (q (w 0x1a4c15482ab1052 0x1aec2aa849a8eeb 0x2ca22aac67f0eea 0x52c26682d10912) (w 0x34744c389a91946 0x2bb441346bb9632 0x155456386bb0556 0x132c1fd841309de))) (q (q (w 0x220235dc04b016a 0x1e463368775964a 0x1aee120804b0d76 0x261c26684890c0d) (w 0x181e34989c51a3a 0x201615482d10c11 0x2c6424088ed0c0e 0x47420986810cfe)) (q (w 0x132e12087910996 0x166c49880af0c19 0x19fc26583fb1102 0x132e2098606815f) (w 0x197418181650835 0x106e24d867e82cb 0x106c0b2870110f1 0x47426582850552))))) (q (q (q (q (w 0x2c6433f83fb0aaa 0x52c303411d8d26 0x104c4028b190cfe 0x12c35d80af02cb) (w 0x284120804b0f22 0x1b641e88b288143 0x12c05340af8d26 0x62413440a18142)) (q (w 0x1e4c2cd875311c6 0x20f416680df129a 0x198c12a8143045e 0x21bc47682a709c2) (w 0x19fc24089d1130a 0x27444e640a78d02 0x106e15383d1910e 0x29e34080f7014d))) (q (q (w 0x1a12265cbbd07a1 0x132a2aac4810b5a 0x106c053863d166e 0x1d3a053c0a10096) (w 0x126c448841b8606 0x1f0c243449b8b36 0x1e2c3c789530ed6 0x2a5c52f86590a76)) (q (w 0xfec434888d111e 0x21da243c32b069e 0x106c4228adf0312 0x121c12a822f0286) (w 0x19fc1fd849b0656 0x15644ef449b9632 0x126a265c25b04aa 0x132c493449b95da)))) (q (q (q (w 0xfec24d889b0836 0x166c448449b8cfe 0xa9c44d8aed090e 0x126e33f8b190936) (w 0xd3c4478a970a79 0x132c2a1897a8997 0x1ae443488910926 0x18f434f8b8f0d6e)) (q (w 0x121a265c49b0cde 0x25ec1c8448782aa 0x121c2d6c5a70a86 0xaa4153889b1122) (w 0x126c31f866f0996 0x3dc34044878d3e 0x21a429e88908937 0xd3c5de888f152e))) (q (q (w 0x18f435c8493166e 0xbca265c49b0cde 0x6242d6888f0cb2 0xaa415388691122) (w 0x126c31f866f0996 0x1a7c05384870156 0x592025c0a10096 0x220a025c04b0cda)) (q (w 0x28402580a784c6 0x2861768d248097 0x17920b2c2a71779 0xbb648f82638606) (w 0x247c20d830302ed 0x17042de83fb15da 0xbce333857082ef 0x98c48f8971023a)))))) (q (q (q (q (q (w 0x2d453a877d0f7a 0x12040a588e51056 0x16fc2de83fb0d02 0x47602588ad0b82) (w 0x2f0c1218d310f61 0x198c48f830304c6 0x474472893b15da 0x16f41fd865d0902)) (q (w 0x47602586810b82 0x1a04240817711c9 0x22b408e8893054e 0x2c64489411d8096) (w 0x1b3208ec04b023a 0x1fdc21b857304ce 0x33220bbc78b0f7e 0x132c47242438cba))) (q (q (w 0x196448f855502ea 0x95447380ab0832 0x124c15389b30c86 0x197c121889313e2) (w 0x18f41fd85c30b82 0x170c1fd84e102ee 0x24ec32f85c10b7e 0x36a433789290cda)) (q (w 0x12e02588ad023a 0xb4208ec5f50a2d 0x162433f41778bbe 0x48441442638096) (w 0x211c36f814b059a 0x1a1424088e30286 0x197c2c48c0b09c2 0x120443742678cde)))) (q (q (q (w 0x121e15481828837 0x1adc17585df059d 0x1a14150841a8997 0x99c2c5858d0b12) (w 0x2742150c2630096 0x1a1420d82a10a6a 0x1624133858b0b1a 0x1a12133c2630096)) (q (w 0x99c553858b130a 0x98c337804b0b12 0x24742aa877e84cf 0x19bc31f85890826) (w 0x12043bf88e08543 0x1624342863f0b1e 0x21dc240877e8ae3 0x1ea444745738b12))) (q (q (w 0x249c569832b0a6a 0x1a14240866d11c2 0x15cc240877f0b12 0x104c15086850ae2) (w 0x98c31f804b0b12 0xd3c3bf42a184ce 0xa844d88685130a 0x12c2c4841304ce)) (q (w 0x21aa133c2630c7e 0x162c2c688a10c4a 0x163c2aa88a08543 0x18942c4877e8ae3) (w 0xa84454857110d6 0x22ac31f804b0826 0x12e13182670cde 0x2ddc131c1771389))))) (q (q (q (q (w 0xa862fa861c84cf 0x1a5c3f18bdf044a 0xc3c67e8ca10d2a 0x14fc2eb855f0ac2) (w 0x12243f145718b2e 0x2de44e28987075a 0x2ca458980af0c02 0x21f22b9cca305a2)) (q (w 0x170e44285ad84da 0x81c30e45e58096 0x16741128be905d6 0x954293864907aa) (w 0x2c044aa80ab0f3e 0xa9c33580df129a 0x124c424860789c6 0xa9c56d8b2b0286))) (q (q (w 0x221447485e5112e 0x19642a1804b125a 0x1836251882e8bcb 0x1b7e46a86bb8296) (w 0x1e0c408876b0779 0x225c15387e502a2 0xfec2f283030b86 0x1796025888510fa)) (q (w 0x1794380c78d122d 0x1796025888510fa 0x15c22b9c6730ae5 0x248c47488850482) (w 0x15c6025892d0bca 0x175c2af830f19e9 0x225c153814b0e9f 0x104c47485970ae2)))) (q (q (q (w 0x24b42f289230a7e 0x25322b8c51b0096 0x204406f83df1376 0x13840a181511092) (w 0x1e460a5882f0946 0x15cc4fe89410ae2 0x12c49685e51246 0x12c442887d0e02)) (q (w 0x12c0a182b28ae3 0x12c04d84e10d7e 0x2ddc0bb86168567 0x25042b9cc3b0be6) (w 0x24b42b885890566 0x196430342b38096 0x128c153892315b6 0x50c424814b105e))) (q (q (w 0x179429f874e8bcb 0x104c153814b0a36 0x1624474809b0a42 0xacc44b892d0ae2) (w 0x174c18e45e58096 0x175c2b0855f02fa 0x16242c889230a7e 0xf7c293431d869e)) (q (w 0x26cc0a887a11022 0x245c55884a31002 0xc7443e81550286 0x10bc209814b105e) (w 0x15cc1a782a707f6 0x24b415988970bca 0xace2b885890096 0xc3c5e083e50c3d))))))) (q (q (q (q (q (q (w 0x15842af8695044a 0x15c64e781b8863b 0x2cdc5f286450639 0x18042bf431d8bae) (w 0xacc02589328ba7 0x170e49985c28567 0x255430e879f17b1 0x37c16f894d040e)) (q (w 0xbac48b884909c2 0x8940aa81430926 0x170c44b8adb1656 0x24cc44286670d7e) (w 0x20da2f2c8e9063a 0x9b444b8607977a 0x23a418e85e51282 0x1796499888510fa))) (q (q (w 0x2ac3c58d6b04a9 0x18cc628894d0d82 0xfec0c483b701be 0x2ac44a082bb0cce) (w 0x124c17589171092 0x8940aa8143106e 0x225c56d8bbd1656 0x248c32c853b0b86)) (q (w 0x23a421785e50b52 0x170e499888510fa 0x16242c6831d1245 0x31bc29088968bcb) (w 0x248c41786590946 0x26c18e84e30296 0x21f40a1884911d2 0x199c2e185890bca)))) (q (q (q (w 0x148602588e90566 0x55448b84a31451 0xacc33381431092 0x1974155882f016a) (w 0x12c29082a7112e 0x49403983468a43 0x212427186de868f 0xfec0aa8143122e)) (q (w 0x179602585210b87 0xc0c59584930a79 0x14f62c7819b0a86 0x199c0aa8791122d) (w 0x1b7c67589408dbf 0x248a29ec53d1246 0x1142c586df85ba 0x179444b853d10fa))) (q (q (w 0x12c49985210566 0x14f62e489168567 0xacc15385c3112d 0x15ca159c04b0a42) (w 0xb446c245218b3a 0xc722b9cb790552 0x17dc5bc431d8b52 0x2f9411245c38c2e)) (q (w 0x12c15988b08bcb 0x47619b811c8097 0x19cc0e4811f0ba5 0xa861f282a08567) (w 0x72219bc26f0095 0x167447445d385b2 0x17d464747018b36 0x1e462fe86148e9f))))) (q (q (q (q (w 0x2cdc1c881e30ac1 0x169c2eb863d0c7e 0xb646b1439195da 0xcde19b84d48ac3) (w 0x2dfa3d4c5931511 0x118c0d547e58cce 0x14e2d480528357 0x172a08ec59d0239)) (q (w 0x16743a745cb88c2 0x178617885e08e9f 0x2e2400c50d14d9 0x199c5ea40b98a3a) (w 0x9d622f8274902f 0x2a2a22fc59111f1 0x198445748198cb2 0x436156810c903b))) (q (q (w 0x3402396c4570e59 0x198c079483b8caa 0x213e333891481e7 0x2782435c4551821) (w 0x115424a48778c86 0x10c63738430892b 0x1dfa43cc2ef1431 0x1b8c60b477f8b4e)) (q (w 0x22be3338c4e9103 0x34da0cec58b0339 0x11f43ad48d585de 0x23e615880be8eb7) (w 0x155c6408c3f063d 0x190421283ab0d0a 0x18f425f86b508e2 0x162c40b447195ee)))) (q (q (q (w 0x205e181893c8aaf 0x329a46acbb511a9 0xc0c582491593f2 0x2bb431f877e927b) (w 0x253616c8be88eff 0x124c25189fb103d 0x25ee32c886a92eb 0x20a24bec8e1103e)) (q (w 0x25ee488891d12f6 0x321a4c1c185109d 0xfec48788270dce 0x16e447280f8931b) (w 0x1a5c31b49b18b12 0x187231bc6b90d7a 0x12a4e6c3e50bfa 0x274466f49cf84d6))) (q (q (w 0x23b24e8c337139e 0x26c465989df997e 0x30c24f0c3370096 0x25f64be89f99422) (w 0x25f415f8c850959 0x26b402589b1197e 0x12b619b89d113c2 0x3e42de85c105d9)) (q (w 0x17065e180f885db 0xfec2c485af05d9 0x162c1358dac85db 0x1e0c3db85c10096) (w 0xfec1818659127a 0x9ac447497d8096 0xd3c02584130efe 0x25f619b84ad12fa)))))) (q (q (q (q (q (w 0x24ec07c858b1385 0x25ea4e1c9270096 0x154c0b0810b15f6 0x1f342f781bd0baa) (w 0x18bc292849f0df6 0x2724364832706ae 0x1b9c52f8d23176a 0xc0c331869f09c2)) (q (w 0x1e0c3db896f0cb2 0xb0c2c589b30f42 0x1df44aa851d0096 0x2442085c3fb127a) (w 0x270c2c5810b15f6 0x32cc209834f02da 0x1edc2e0804b05da 0xc0c32c893d0f06))) (q (q (w 0x2472085c04b07f6 0x27e44c641bd8b46 0x270c08581bd0656 0x32cc209834f02da) (w 0x25f4568804b05da 0x12c19b84ad05da 0x115c65f88de8217 0x6f608585c908aa)) (q (w 0x42e0de880f0215 0x17e433d83e10db9 0xbb61358896837b 0x127e08583e18096) (w 0xfec1b589a51aa5 0x154e02c837a895b 0xb842e0c78910f9 0x25ee08585d58096)))) (q (q (q (w 0x27f44a087150959 0x282c6e688d0895b 0x2fe15880cd017e 0x245c435882f0186) (w 0x25ec2db8069095a 0x42c4a0849f0096 0x15142e044ad8cb2 0x42c24f84ad1246)) (q (w 0x2122256c04b05c2 0x25544b7813f01e6 0x24f4435877d105e 0x21f416e89230cb2) (w 0x23a424f83fb04de 0x245c02586e7095a 0x248a079c10b1282 0x1724084c2dd0212))) (q (q (w 0x27f425688e901e6 0x3ce24f810b1282 0x12b652a8d8117d1 0x1a4c546894d16ed) (w 0x122c6e684ac8e2b 0x31c3f1864311a2 0x6f46af8d5b0176 0x212426180690b32)) (q (w 0x35fc5e3869301be 0x162c49141bd90fa 0x212438a82dd125a 0x16240de44ad81be) (w 0x24cc4bd819b110a 0x3cc24f804b05c2 0x354a2ccc10b11d2 0x261438ac951055e))))) (q (q (q (q (w 0xb741dd89170616 0x24cc209842f048a 0x3cc24f859911d2 0x1666085804b12f6) (w 0x248c48b84db07c5 0x12b42bb82dd0d42 0x1a4c4bd88850b32 0x10bc025849f01e6)) (q (w 0x14f2079c10b1266 0x127e08580f308aa 0x245c29ec15512ad 0x42c44b80f308aa) (w 0x354c157875a8b33 0x114c209842f0eb7 0x151422a8917028a 0x127c079845711d2))) (q (q (w 0x1d22435c5990216 0xbb4458494d8576 0x1c562a2871485db 0x127c435830b0b32) (w 0x115422b891711d2 0x10bc08580f308a6 0x9b443a40f38826 0x115c46f410b911a)) (q (w 0x32fc19b830b88aa 0x245c22a85d4866f 0x17a42c04337866e 0x1e846a7891c893f) (w 0xfec38185290656 0xa7c56d459988aa 0x143c16d86028bab 0x2ddc1008d288c07)))) (q (q (q (w 0xcde2e4833690d7 0x21d60c4858f16b1 0x247640f80b5110d 0x23b24a8c625066d) (w 0x25ee02589b11966 0x25f66d6858b111d 0x224c02288870efe 0xcdc2098951139e)) (q (w 0xbd24a8c337101e 0x22f415f831500b6 0x20b450042bf948a 0x3f4310817303fe) (w 0x12042d080690a8a 0x25bc2b686c88a8b 0x207c376879f14de 0x238c31e8a1112ea))) (q (q (w 0x1b9c1fd8afb0cfe 0x416184e10096 0x237c472897b0dce 0x104c21789b10a8a) (w 0x3cc05583370482 0x16622a2c04b12a2 0x162c000456d8946 0x15b44158829104e)) (q (w 0x633186e709c2 0x2acc487858b0025 0x19fc50880011226 0xd3c0b6824115f6) (w 0x32cc0b689c30826 0x12c19b89510826 0xcdc2da8545069e 0x12c4d88ad08003))))))))) (q (q (q (q (q (q (q (q (w 0x2009c3370002 0x2ff43df454595a2 0x247c2ab86590606 0x162407c85bf1252) (w 0x5b42d180130a8a 0x104c025800108f6 0xcdc407833712a2 0xb6c53186dc8003)) (q (w 0x41f040138bf6 0x6f412283ba85b7 0x245c02582e10336 0x24cc4428589057e) (w 0xcdc16d800111d2 0x23520dec0f30156 0x38420a86f70612 0x29bc62e89b312de))) (q (q (w 0x1bb425187a10f3e 0x2fc41780b3015a 0x1b9c27080690586 0x19640de894113fa) (w 0x2ac1fd82bf1246 0x162402588cf01e6 0x245c4998337110a 0x6f616d800111d2)) (q (w 0x1a32122ca551415 0xac405f88f9019a 0x2fc4a3882e817f 0x2ac1fd82dd1246) (w 0x22142c4804b01e6 0x6f448b8933066e 0x2fe00089cf112e 0x136c2bb83e30dbd)))) (q (q (q (w 0x2fc4a08693095a 0x221421789cf112e 0x448b8933066e 0x1c543ad40bf837a) (w 0x146c4748145130a 0x27f408440cd85ba 0x104c05f80cd1282 0x416d8337085e)) (q (w 0x42425686a08213 0x12c209842f019a 0x2fc4998337110a 0x225a025c00105b6) (w 0x53441780b5019a 0x12c22a8457122e 0x10bc07983370002 0x44c24840018826))) (q (q (w 0x2fe0618a0e8097 0x10b2066c05705e9 0x227c4b440f38052 0x79c0c141098d26) (w 0x1f8a0dec1b519ee 0x72215fc4b7098a 0x2e843f141fd83fa 0x99a16dc6470d2a)) (q (w 0x122467742678ae6 0x2c00682f4866f 0x91a18bc31b062e 0x91e1b283630602) (w 0x144218dc663145d 0x10da1ddc381070a 0x15e21f0c4eb0802 0x17c34643e38806))))) (q (q (q (q (w 0xb6c5bc86b88807 0x1a41508857057e 0xa86458887d0452 0x2c54474870104da) (w 0x11ee22c84530dce 0x2504474852112ad 0x114c58a847b08b2 0x4240c181ba88f7)) (q (w 0x19ec15f8cb91a4e 0x21f411480690b6e 0x250413684ad9162 0x10c66744db8482) (w 0xafa290c0fd084e 0x10c2908199139a 0x60a290c0fd16ca 0xc7417582df0386))) (q (q (w 0xd1c4688285031e 0x148405580bd0192 0x1c9c09980810106 0x9a43a687510e36) (w 0x10bc11882cd01be 0x1afc53e89330482 0x6140a188490376 0x544408814b105e)) (q (w 0x8a403485b70372 0x1516458851d10fa 0x2de435982e9072d 0x136c13685448adb) (w 0x147c291845304d6 0x11ee23d845911d2 0x11ea26dc6411af5 0x9b4437451f987e)))) (q (q (q (w 0x147c2298cdf0a47 0x60223dc45908f6 0x193c5f489790382 0x96c12a85d50c92) (w 0x147e04582a7063a 0x86c42b85210371 0x9142db80690026 0x1e22009c89710fa)) (q (w 0x250400988e90a3e 0x276c28f88b10dce 0x4217889711d2 0x11ec22c84530a36) (w 0x916373889a8027 0x337c290c7130d09 0x4c2b9cc3f110e 0x4e229845908f6))) (q (q (w 0x11ee25b84070849 0x124c23d84db0849 0x1e7c1ae852705fa 0x146c3c789550ed6) (w 0x42449182d10b16 0x1e7c29384931972 0x204421a83df12aa 0x12b447481510656)) (q (w 0x138c170842f0336 0x90406f85ad1092 0xb846e08849125a 0x1f8a23dc2670026) (w 0x19042fc82bf0922 0x307c3498b290dba 0x11ee23d8956895b 0x5de4e2817705d5)))))) (q (q (q (q (q (w 0x124c359899b0a4d 0x15e646b851089b7 0x166636e84b70d66 0x23a426d832b075d) (w 0x124c15f85450bfa 0x28d21d7c92d09c2 0x1ff436645a180d2 0x10d44578a6b0c5e)) (q (w 0x80c2d088e90656 0x28c21342038bd2 0x28e34a84070922 0x3d4468818f1975) (w 0x18866408427017a 0x61403e85fd0415 0x1d4c39482690266 0x10dc2ee87930fc6))) (q (q (w 0x188432383f90d6a 0x9040cd83af0146 0xb3406f823105c2 0x8945bc82a909c2) (w 0x16b442482ab0536 0x32ec05e80cc80fb 0x3362128c81084e 0x162c1b686c10c75)) (q (w 0x3124491865b0a76 0x29ac066864707f2 0x1684474832b086a 0x2de403e8201075e) (w 0x8c417082410552 0x37c28d842f0a26 0x24b42d682290336 0x11ec4fe894109c2)))) (q (q (q (w 0x188203ec8490026 0x149c24986b90c8e 0xf7c21a89550f3e 0x29842d088e90656) (w 0x8a40a888110382 0x1e2c3608754819b 0x23a421b858b06da 0x14ec328854507f2)) (q (w 0x248c2a084930cb6 0x1a5c13f8be50d72 0x1f44f680cd05be 0x212406f85ad0336) (w 0xb844fe82410026 0x8c4496894109c2 0x50c23d842f0cf2 0x82c4c188e880fb))) (q (q (w 0xf241f2879f0b12 0x17f42b684db0c2e 0x8945bc82bf0d66 0x28c3f140cd8536) (w 0x346457086b30786 0x16b42cf86170c3a 0xaa428d842f0a26 0x17dc14d82250556)) (q (w 0x2e0c43e40a396f2 0x28e0a180a28557 0x175c13481850379 0x17d43d586170ea6) (w 0x167c24982bf0a4e 0x177c31082de86db 0x1ae435e86470d2e 0x8c406f83df06da))))) (q (q (q (q (w 0xaec47481511022 0x8a42cf89ed0542 0xb844fe82410336 0x2124051894109c2) (w 0x4c03e81430b5a 0x175c0de407d88f6 0x28e2cf811f0c2e 0x47e4a086e71161)) (q (w 0xe1a03ec47b00fa 0x196c29d858b05fa 0x248c2e683df0856 0x32e44b488110c82) (w 0x3340a880f70c12 0x26040bb832b05ca 0x99c496800109c6 0x2de45cf40cd8452))) (q (q (w 0xb5c2618c9f1aba 0x33415542a1983e 0x90400982a11092 0x62442740cd80fa) (w 0xc1c027801e8543 0x1d40b480850162 0xdfc18c870b0dee 0x2a8a00fc1050202)) (q (w 0x1d600f804f87b6 0x1d449185d71b2d 0x233c1018a690bd6 0x1dac4aa81eb1266) (w 0x29ac3fe878f0f86 0x1e4c3948133025e 0x20bc270832b086a 0x15c203ac2290296)))) (q (q (q (w 0x63403a858901f6 0x1e4c3a98269030a 0x8c416680df086a 0xcac270829b16f2) (w 0x248a03ac0011302 0x124c25389dd003e 0x149c0c5818d0106 0x1e7c134812f0266)) (q (w 0x1e4c4aa87530e52 0x37c408843507be 0x27b415d81510462 0x52c195882f00ea) (w 0x24cc46780011302 0x7e42485ad09c2 0x8942fb80a30b59 0x904154829b16f2))) (q (q (w 0xdb45cc4075925a 0xf7c16f823101be 0x54407d881110ae 0x21f411489ed0576) (w 0x44c0807504da 0x24b442484e10482 0x50c4fe8941003e 0x7e03e8013019a)) (q (w 0x340c0e4827b0959 0x255a03ac6930212 0x19340d3401f803e 0x1f667c85170c3a) (w 0xb3c324816f04a5 0xa9c11489ed0996 0x28e16c8c9e810b 0x2e7c59b8bbd015d))))))) (q (q (q (q (q (q (w 0x1a4c6008d59054e 0x10ac23b8c2a8163 0x336065898911b2 0x19043218cb912d2) (w 0x35d42178aad0b32 0x225c52a85fb053e 0xcac4c08988834f 0x80e21b843507f2)) (q (w 0x11dc1268b9d1855 0x32c4c4842b019a 0xc041838cc2859f 0x16242db854f11d2) (w 0xc402b8dcd0766 0x236446887e302c2 0x193c204840719c2 0x4bc0808105059e))) (q (q (w 0x1e4c3c5872912a6 0x44b485cd0406 0x2cbc4178933119e 0x37c2178577183e) (w 0x14ec14f8d7514aa 0x80e44b82dd1246 0xf944aa8a6711d1 0xafc26d83c10f3e)) (q (w 0x80c14f8d7509c6 0x8042fd82c101be 0x138c45885c1034e 0x225c52a851b1092) (w 0x1acc32580cc8407 0x167c46482b312c2 0x804101892d10d6 0xa7c52a8d75034e)))) (q (q (q (w 0x170444b8bc70a36 0xcac1ef88ca819b 0x16dc04388e91022 0x8ec468861d00ae) (w 0x95410d8173078a 0x32c505825b122a 0x2f1c60f8b2f09c6 0x2e7c2fc838b01be)) (q (w 0x69e44b89870926 0x167c1e583c500f9 0x17e40d3892d168a 0x2c42e080cd173e) (w 0x7c44b88490026 0x414123407d8d26 0x25543b4812f07c6 0x1e7c3d180110e52))) (q (q (w 0x149c2c881810f56 0xf7c02889230bbe 0x204459b86b70766 0xafc47482cd01be) (w 0x96c0a886490926 0x32c12a8b2d0a3e 0x138c49988cf0a36 0x21f41538b2f105e)) (q (w 0x70c16f40b19092 0x22c05840cd8382 0x1f44fe811f1282 0x7c44b80130a36) (w 0xafc05181c880fb 0x2f1c2618d5f1aba 0x1f400f8897183e 0x7c0a1811e803f))))) (q (q (q (q (w 0x2014131401f80fa 0x348400f407d8cda 0x69e13684d48147 0x62468480df1aa1) (w 0x4c23c85731b5a 0x226c270888f003e 0xe440d388690146 0x9144414013803e)) (q (w 0x4e0518013034e 0x6d467b84870d6d 0x2bcc00940a3837a 0x1a5418b4013803e) (w 0x1482101cc491a7e 0x7c009824588f2 0x91e1d5842c8027 0xa9c3408aeb02c9))) (q (q (w 0x7c579801284c7 0x2de411283968027 0x13e45a2401f8536 0xace0c48b6a8537) (w 0x3572167c013122d 0x172416742d78a1e 0x59c183855085b3 0x2de431b41678b22)) (q (w 0x35d443681c885bb 0x175c322869714ee 0x554167436d8b56 0xebe1f88536870f) (w 0x45400280c10e21 0xbda002c407193a 0x101c21380bd029e 0xdac69385190306)))) (q (q (q (w 0xc7a0a7c46f028a 0x32c626864f11b2 0xf0625f8473191a 0xdae5f783cb06d5) (w 0xad613d81290569 0x357415a8b2f0009 0x13e464e807504f6 0x261c08487e3080e)) (q (w 0x1f8a002c4bf183e 0x5143d68519075e 0x10bc00284bf08e6 0x53a002c387059e) (w 0x1f8c20384f9191a 0xb6c51686b50bba 0x11bc1f985b717de 0xb3c25f842f000a))) (q (q (w 0xe1c176400585b2 0x141c082d90782 0xb64002836b059e 0x80a002c2cf097e) (w 0x12fc0028c4906da 0x42a002c2d9059e 0x4c0028af3048a 0xcda002c00508e2)) (q (w 0x317c05789871a3a 0x23ec336807d100a 0x1d60d388888027 0x18e403ec143107d) (w 0xcac15981890f86 0x4c47f887111ea 0x2bec002800111e6 0x400288db11f6)))))) (q (q (q (q (q (w 0x141378870815f 0x405788a30002 0x37c68440af800a 0x50c051883f030a) (w 0x23fc31e84e10a6a 0x168c0098c3111ea 0x16d422c82e10452 0x23cc47888fb015e)) (q (w 0x4e002800111b6 0x1b9c051c87b11fd 0x23c447d80131146 0x4e0578001000a) (w 0x426000800511f5 0x4c0848139015d 0x400288fb0efe 0x2be15386068027))) (q (q (w 0x2c8c03a81650cfd 0x4009834f11f6 0xa9c03a410b800a 0x4c0008005063a) (w 0x2c8c65940758216 0x228c37388fb11fe 0x23c4009834f00ea 0x422002c0050002)) (q (w 0x14009c0130c4a 0x174a002c0130b92 0x154a009cc9f05ae 0xaec532407588ee) (w 0x722084c2eb0a52 0xbc4219410b843e 0x19c1be414f85de 0x11dc695416588ee)))) (q (q (q (w 0xf8c65e4203987a 0x3674361414f829e 0x25bc4a787e4843f 0x11dc64d42b592aa) (w 0x16fc2ab8928859f 0x1bec0fa8c2e85af 0xb6616b855716d6 0x157a16dc3e71175)) (q (w 0xc6a176c3a70746 0x157a177c95512de 0xc5c003800b05f6 0x1eb442a83c7001a) (w 0x175c1148ccb0c2e 0x223c159888685e3 0x329218dc8691122 0xf41b943378192))) (q (q (w 0xfbc003436b86fa 0x11c1a4436d87ca 0x23a21c3c57d0afe 0x2e0a1d1c91708b2) (w 0x13521d7c4d502b6 0x97c4a743c184de 0x29ac3fd8d090fca 0x11643e287c309c2)) (q (w 0x221c18d889b0312 0x69c5138dad111a 0x11e400284d5164e 0xc6e2e483af0b76) (w 0x25021d7c24510f9 0x2be0a180af0162 0x199c48b83a30f12 0xc6c122831b075e))))) (q (q (q (q (w 0xc6c122892c8163 0x2ba058c5c90162 0xaac2e0826713fa 0x2bec1d189170162) (w 0x1b1a057c5c90162 0xdb2058c691058e 0x16dc2e442ab986a 0xebe1818bc28637)) (q (w 0xbd21e3c5f516f5 0xa0c11243c9981e 0xcdc21243e385d6 0xe8403b4337885a) (w 0x19942788c7280ef 0xf9e53c86ac8743 0x212406f8a491599 0x15ec48b845707f6))) (q (q (w 0x452215c001127e 0x4d4052827b0252 0x4a625a8998814b 0x45422480090695) (w 0x4d635c827b014a 0x2424219c1390b91 0x2eb405286b888e3 0x288c052c1350cee)) (q (w 0x40a6812908e2 0x51425a86950716 0x288c0a680a48253 0x51425a86950716) (w 0x124413d8126814b 0x12d434a84070fc2 0x14dc308867c826b 0x253c21e447b8d6a)))) (q (q (q (w 0x1c943938a470ffa 0x13c406f832b025e 0x23fc47a80ff059a 0x197c336866f0922) (w 0x23ec002847b0c82 0x4d441f88ef11b6 0x12d434a80a50d72 0x14dc1f98129028a)) (q (w 0xaa462c40a5896a 0x2224000888a81ff 0x4d61818bb28253 0x352c17a8bcb0d4d) (w 0x118c005800d000e 0x241c0008cee88f7 0x12b633a8a4c890f 0x41a052c4f70149))) (q (q (w 0x1b8c49f41078c7a 0x188c35744cb800a 0x123428a44db8d56 0x33e227cc449089a) (w 0x34a2287c5ff0682 0xada289cd39008e 0x193c22341118222 0xbe422345198c86)) (q (w 0x206c12a451f85ee 0x14861208285051e 0x1f9229ac62d18a9 0x282a2a2c40109d6) (w 0x24ac1e4454f953a 0x19dc0af846b06e6 0x169c64c43c98676 0x15b613587708aa7)))))))) (q (q (q (q (q (q (w 0xd722b8c5d70f51 0x16661dc85738652 0x152a2d1ccad063d 0x16ee31a84931436) (w 0x289a1a8c3510a95 0x11e41c645d38902 0x70416a82b6871b 0x32421445ff84f2)) (q (w 0x1dec19785e08c0f 0xd86181836506c2 0xb2e65682cb0851 0x12844a1436584b6) (w 0x254c3e884148c13 0x912308c6591366 0x16cc1b2462195e6 0x3452311c64f0d06))) (q (q (w 0x23fa2d1c4790b46 0x14ba310c89b0c42 0xf1a316c3db094a 0x188c12a43c78682) (w 0x18844a04623971e 0x3ce01680f28c43 0x2eb231bc2410ee9 0x1ba44a146398a0a)) (q (w 0x2bcc4a0463b800a 0x116463646378c6e 0x137c1eb8ab48cf3 0x23fc31b86208cfb) (w 0xbc62d582f08c43 0x18de33b834115f9 0x892346c1411029 0xcec35346a195b6)))) (q (q (q (w 0x23b465f89408d4f 0xc4c30346ab88b6 0x1aae35586208c0f 0x109a357c4b9084d) (w 0x2b9235ec4090182 0x16ac30f446988d2 0xe2c26846c38bb2 0x13845f546c98702)) (q (w 0x206c21346df8dc6 0x1bb620984930952 0x224237dc9b50b91 0x1bea385c88f102e) (w 0x2bd42c0447f88fe 0x81c0e446fb8cc2 0x1c4e3d387b88e23 0x226420984690251))) (q (q (w 0x30fc4434469910e 0x4a2234c4691112 0x1c5644c842f15e6 0x2ba392c26f10d1) (w 0x11a41a787150722 0x4a644c842f0252 0x1a04094846d1115 0x4a6094888b0ce2)) (q (w 0x187c30e81e90e21 0xd44169439184f2 0x1f9c3f687bd0f6a 0x56c44442d38a76) (w 0x19fc338888b0af6 0x16d40948433111a 0xd4644b8a93112e 0x128440b8c391115))))) (q (q (q (q (w 0x223c4488cab1112 0x22340948bf315f6 0x11a633688690866 0x20640d1881d06c1) (w 0x18443aa876d0ff6 0x1f143e1825d12a6 0x19842c086fb0f7e 0xd8212ec53b0b1e)) (q (w 0x1da44eb88190346 0x1fe44d989530c22 0x50c41c89590fee 0x1a24449825d0bd6) (w 0x28ec234889b0dc6 0x1954219888d0942 0x2a5c434858f0252 0x14ec1a78b091112))) (q (q (w 0x19c45768891111e 0x25220d1c67115f2 0x34243e1825f0ff6 0x56c2d3888f0566) (w 0x22440c4857b1112 0x4a4371886915f6 0x10cc446845909c2 0x226c0d1888b0cc6)) (q (w 0x68e44b835108d2 0x128432a83fb1825 0x225c0d183d084bb 0x25c44be80448347) (w 0x1c2a1a8c66d1126 0x311a1b0cbf315f6 0x2de42f243d187de 0x2da44a44469843a)))) (q (q (q (w 0x2a611e80a88bcb 0x35021e3c677078d 0x338c1a546fb8bb2 0x1184223470b986a) (w 0x144c1a44711880a 0x19dc38847159a72 0x1d6e27489fe8eab 0x2fe2107c20f0e75)) (q (w 0x3a45d6473b8586 0xde2338c67108da 0x18463247759776 0x1ea61c08cec8ef7) (w 0x12b62fc85090959 0xf1a3e8c2ff1551 0x87c36343c78b26 0x1f8636a861a843f))) (q (q (w 0x1fee27283d70a49 0x325a407c67517a5 0x2a443b94819868a 0x207627085eb128a) (w 0x2932413c0c916f9 0x1a4c36d8d03040e 0x20b61eb8c329057 0x1a2425486e31591)) (q (w 0x213e3e484269073 0x11ac0af833b0ee9 0x9e40ef81fc8eeb 0x7f62b482d883bf) (w 0xc1c2008baf1039 0x309c2a887e5086a 0x1fe44a98a470f82 0x194c27086610fee)))))) (q (q (q (q (w 0x162c433832b0a76 0x2074183801485b3 0x10d461380330802 0x162c5b587e50aae) (w 0x254c270832b05b2 0x1f043b48a470fee 0x260200ac53b0ff2 0x1b8c3fe87a71272)) (q (w 0xb5c00a403389c2 0x114c28e85690066 0x290200ac7f90f82 0x102c5394033881e) (w 0x23ec000890885af 0x2f4064838885b3 0xbdc17a8c1a860f 0xa5e13982968803))) (q (q (w 0x175c6a087570ae1 0xd2e1a5844c881f 0x154655c81f71831 0x155e25984bd0fc5) (w 0x1da2b8c98f16d9 0x1b9c31d407783b2 0x18ee282867083b3 0xeba338c46f1381)) (q (w 0x199405843af8cb2 0xf462d483d08163 0x4d2353c4630d4d 0x196468d41358cb2) (w 0x77e0ef83908eaf 0xa5a1c8c45b0fa1 0x16fc17342978b7a 0x53e335814e85cf)))) (q (q (q (w 0x9722d1c0cb0b45 0xc9c33e425d88aa 0x184618186108cfb 0x342a3adc6e30eb5) (w 0x1b942f247c18dd2 0xb4e2c582d28bcb 0x2bc223ec47d06f5 0x1bea3e8c4af15ba)) (q (w 0x1a6414d46fb861e 0x20765158a828537 0x191454281fb0afd 0x13ac10f457f8ce6) (w 0x87e69a87d506fe 0x13ae37184a912e5 0xf1c0d5830f08f5 0x2d7a0d5c5690d4e))) (q (q (w 0x4479430f8382 0xf6c58743c79206 0x1a9e0e6854c88f7 0x414041807f0141) (w 0x26cc0978133082a 0x1e4c3c588df0e52 0x314421b8cbf015a 0x54440682cd01be)) (w 0x12bc32a83fb1226 0x55441280011232 0x265c27886630296 0xff)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,16979599447),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,981897982155816976),(9,140201625485471),(10,948327659004351385512732008535),(15,9335115465172194959549),(25,9076816018189959184531),(27,130868802688602808906743815),(28,999917878961578119),(34,6235476935654773530676),(37,75566055071195379099197599),(39,812120101569198641129231818822),(41,125907840344228),(42,8560262138234951311495),(58,8560248631284561657991),(59,1207024624592855044),(62,116561185243166),(63,75262753286233053152862293),(66,1139516820744904863),(67,4422080338314117699579800034803847),(69,1008923427472842921),(73,71939646520200921903136902),(77,16644579424),(78,10404368998033204142103),(80,262470492295739760873408970758),(81,1121512866790228052),(82,1139534415481471191),(83,1139547607807819828),(84,7748474768760792842387),(87,9335079439123485098071),(88,1720445434923302971),(91,126456790040604),(92,1918587496001439842308),(95,99517480640669),(102,139650795937950),(105,954862087519248519),(121,990910679572848773),(124,6235476935654773530689),(127,139102986444973),(131,1130522268155822230),(132,262729227690886480597385798164882129649752),(133,102266461061265),(134,9408654724793481027741),(136,623979815212817127169307402387),(141,119859452272786),(142,127007486189734),(143,1144050657679908961),(144,19608161693956502602547372067463077910),(147,102265185853589),(148,136901278269492),(154,107598382910852910686052425),(155,174245343525695836867151463478174633500732),(156,16711950505),(167,123625283051928999770120196),(172,8265145769249180598430),(173,16712007893),(174,16711868585),(175,127008023060627),(178,8560248631284561641617),(179,107598678045244540498288645),(182,9187509989583680348329),(187,1148557006153941168),(206,59489605696771159777096836939048624165),(209,12953485364),(211,1376309),(213,1040457423105220809),(222,71637415128336662732808358),(223,1751958533056086060),(226,8781695134059420057773),(228,12483674284),(231,114852675792878126175232045),(233,107598678058756990325727277),(234,59156568563266547544185103954687098884),(236,1143985230362370113),(237,126034501461787381667758092),(238,139100369068205),(239,127557309030589),(246,108203214755541699464142895),(247,10551960975468025602070),(248,1135000024628928636),(249,1648378493358686257),(254,59485508650031222213458178638443257922),(255,574473094970082798192624205956),(257,959377234703384757),(258,16644579358),(260,389300641935207681905832873525591345864708),(263,123616576058105324443631633),(271,555404296048233203809773664761029711200322),(272,1134994527406293116),(274,12953534641),(278,1148555359906750654),(281,17614238560735380225211535125561524228),(283,574473699433001609407595872390),(289,126035018231857714398117941),(290,136903493329064),(291,8744747601617900642452),(302,38690238350587407719112724),(305,9335174016364457664680),(307,140204712976577),(314,75264118773201901591314632),(315,126035017979635242799349786),(324,1032501537083552653159231561788),(326,940873120095352198417305051181),(331,32945590051500394952376348),(333,140203236532443),(336,1022569908321500267456127115305),(341,77076990962261284754079877),(342,103915996954781),(343,972895180477939845),(345,13208332683068834390057),(346,8376952117345392167870998744997950),(348,1135011022027219100),(350,1819512527936544812),(351,1139547059999383758),(356,136352394567703),(357,70427898945374174726889620),(359,959377232891134100),(360,140200686117036),(361,7727890247903465320234632484626505),(363,9335160511064878801074),(364,139104865665236),(365,70126220906301878401376392),(366,139102986444974),(371,4095636594410358423596),(374,1044961022799651021),(375,1022577162761848156671816744982),(376,76473007672305685198545065),(377,108202919607636519910301769),(378,108311694327940),(379,109411205955716),(380,116008275722372),(381,124804368744580),(387,117111881113734),(389,1008916273667170389),(391,1135012671898640540),(395,1031444175731146949),(396,2150128559605231334346751075393563),(397,15638208713),(398,1139536613296578748),(399,1026932878649892996),(400,1026937276696404133),(401,1026937276964839556),(406,1112516666678870180),(411,574473397349129672136303476904),(419,386578382959305066761281567924922548912145),(420,963883583378350214),(421,4990042280206309504228332823298182),(422,1035945575865442438),(424,631424682309403973571603669044),(432,5172630997475796552911225985859625),(434,576945348160505239364223541396),(435,66498779337646440900370566),(436,8707894637619850805385),(437,8560262142083443753095),(438,119860794826885),(447,15053020595190753755202),(449,112709740839044),(451,609138438975003871660595593416),(452,113809252466820),(454,623997043697225916068012851396),(455,120406322233476),(456,102762974748764479068676169),(457,125359158239381),(459,1062963875161702575),(463,8781695141208057897161),(464,12618144951404470018079),(465,1117015866312695895),(471,13134563722822712729673),(474,21269696696117403557895721817414959177),(475,38689205310397983312461855),(476,108203214755541699263078479),(477,1008928926440464542),(478,812120101421584147895967621137),(480,1376321),(483,1139536064413335652),(484,70126220901799928511668391),(488,125907840344240),(496,103367843581520306378563606),(497,9224241336049080877210),(499,7707904978970525956690276782932028),(502,1031448024156020871),(512,69823435981488475943780484),(513,136350784438409),(519,9335092958719869878472),(520,981902380739747986),(523,12544200349672429617172),(525,1121515615501746216),(527,2596435660676373745416846627602452),(528,314470321470415540720478142508),(533,9150296699125889671241),(536,9298280502374219653185),(537,2040033),(538,12617996333166656798742),(541,135804250194101),(548,999917878962077846),(551,1013428127551529110),(558,9408956488511255027847),(559,107598198429891477224464425),(562,136904768757975),(564,139103590424753),(568,15101247574),(573,106390194929467785090801737),(574,8560302674480090103944),(575,16711983329),(578,3449173),(579,9335034403677772824780),(586,255046177048825345263880806473),(589,16712122517),(591,1612420065151197225),(597,126035128849273411341033549),(598,140204712845519),(605,1148553160547639473),(609,1148554259388268703),(613,1116963634611494999),(615,1135030266232471708),(618,1376296),(621,14020102025498287898684),(629,2576175539736011317931827882352669),(631,9371815253447471964181),(634,2555846082366163931527589801771038),(636,5152341173534668555024111376777366),(645,7969961827575153287318),(647,9408884439714182652111),(649,140203236565127),(651,1071984270166769830),(652,999917878962077875),(654,67),(655,74357129233564148096352388),(656,6678523064141644046397),(657,109962437656629),(664,9076811512392852226198),(666,130870610820823696716103700),(668,126455716831366),(670,16644841525),(672,15436906723),(674,103367843513966311968006217),(679,869294245563146388),(680,945824880326294207709663911983),(681,75264081897717705106325636),(682,16711983305),(683,1117016417478811854),(686,9076770979996407218326),(688,140200551743647),(694,864771401797632053),(696,97020983060082444766552124),(697,812120101642945080629511397444),(699,16644751479),(700,42373970163505269163197417732135321758),(701,4686035998007800537161),(703,77078282337941882249027756),(704,1612349146651205673),(705,8560329705974398263431),(706,8412688192242479177875),(707,9408911461310067622054),(714,314466089676631058707153936406),(716,59489605733910268203474826212166672452),(720,110513871986854),(721,75264044945690460455084164),(726,16644374581),(733,7221164273383666708286885067382852),(736,16644571304),(737,76473265998790206305050800),(738,8265145769249046364316),(739,1035941177416278159),(740,1843368),(741,118211795378312),(745,17114800329),(746,1139536062601142440),(752,32039670540121858879045636),(753,1121519460974100576),(754,314474553264204522484803272752),(755,1135037413527748780),(759,1648378493358686254),(760,1648386740299874350),(767,9408974489714014150812),(769,9408965512752537133215),(770,1144045712428351662),(771,972894631594893445),(772,9372080965826292457557),(774,1116978476005171285),(776,1032473428561973812063675949092),(784,17046683732),(785,9187451443337475039380),(786,16711753897),(789,309517654471344368206515503124),(790,106390195055573522660827209),(793,2576138397908276708165766120521750),(795,8523409190731657134287),(796,9076784491345179041942),(797,136903896260767),(824,1013427028241260745),(828,316943783476004163574175440918),(829,1148545462221480112),(830,38689205292383034510221334),(838,139648648069136),(848,8412584595705879208104),(851,881448370804924729788666880045),(853,139646433239129),(855,8080646798916378140820),(861,1116998816970285141),(862,990910679572979859),(865,1031438677635891369),(868,1135030266232430748),(869,1139547059999326365),(872,77078097816453000413569202),(878,140203706269886),(879,314474553190431071833999204412),(880,1148553159809269919),(885,869287647956467848),(886,65289853517990023437983796),(887,1139542110049312935),(888,1787965337157812228),(889,1866199586675493380595453123526664),(890,1823994134176776196),(891,1842008532686258180),(892,959366236768223379),(893,127008962617545),(894,1032480683002335215376782622780),(895,3514653),(896,15638257736),(897,2596440612436604691930289309106246),(898,14942340130748496445506),(899,103065648925529754084909073),(900,9924825742699498405954),(901,5172623584951930333818784113606856),(902,3547409),(903,124826092304153396034289690),(904,1108007568553976006),(905,2924897),(906,9408879935014238273736),(907,3350811),(909,3416349),(911,262470492037476332793191841836),(912,3547421),(913,3383583),(914,98967321321524),(915,3514655),(916,3547423),(917,3219749),(918,31133566511758590756855830),(920,3350821),(921,3547433),(922,126035128804232467466305562),(923,1783483730447679532),(924,1819512527466643500),(925,14093889002893577404481),(926,14093884498192089227295),(930,2352987313126665153439487945244684),(932,389300641935232441916208542080267184160785),(933,99517480599709),(935,1108012517094449353),(937,3547447),(938,1040453574143418566),(939,107598235323386772274618404),(940,1026940575633997924),(941,4686035998008136040479),(943,2596388618048038926263045560172592),(944,3547457),(945,900800198816596040),(948,3449161),(949,3481929),(950,3514697),(951,954843394345042004),(952,864771401797632064),(953,14610298737421724516418),(954,70126220901794977823129734),(955,1134987379439861884),(956,1143994578694602878),(957,116011966808201),(959,1139547610292060360),(960,250091696365813772688004620293),(962,3514709),(964,16644571177),(966,1843241),(968,1062977069368598703),(970,963850593599782998),(971,1035908187637710950),(972,1008886589873487968),(973,103366958002694580072947734),(974,38388006895679902000398401),(979,3514721),(980,1144037465621373086),(982,1139531116745236680),(983,1121531562515169449),(985,1032474637598514425730978979908),(986,3449189),(987,3481957),(990,3383655),(992,309521886338924840862033125405),(993,3481959),(996,14564368470),(997,269902968788186869195566759980),(1000,21104030021514684559706499545024405524),(1003,76169411045732989051043988),(1004,124826092412252981700476978),(1005,127008694149255),(1006,8449581680390435315848),(1007,7969952816526467080339),(1008,9408902449713437466800),(1009,136354073264332),(1010,103366958029716727928602697),(1012,8458230324885248585012813404741700),(1013,76170776109298042581254292),(1017,3137889),(1018,1071984270032773325),(1021,871548477969045276132096204873),(1024,1148557007630278815),(1025,129757943029936),(1026,1148557009710751933),(1031,1148539965200146604),(1035,31133566511758590756855849),(1036,8523368657784918950023),(1037,81919253839900),(1038,9298230997419579539653),(1043,972894631594369157),(1045,1148557009710989532),(1046,106390194929467784688115743),(1050,1139538264174731440),(1051,1148557009710751925),(1052,38388006895683750492282909),(1053,1032480683002357733374919475260),(1063,990909030103941206),(1064,623989487689483388551901184133),(1065,125908377215123),(1068,14093889002892771991583),(1069,9408969986663605567636),(1070,1044958822098567304),(1071,9408974512256620175567),(1072,7969952817076222886035),(1073,14020097521897922011165),(1074,77078319204407881946759340),(1075,314474552969101674194794111049),(1082,255042247670922662602304987158),(1083,9408839381174900383916),(1084,262474421489161483201370275844),(1085,17114800297),(1088,314474553264276597673174958165),(1098,10773132750418941878293),(1111,2231322579063310946033274303594518),(1115,9150634525732254580777),(1116,8117540287061850898564),(1119,65289927291497307614773383),(1120,109964115378206),(1122,314474553190431071833931915324),(1123,4990042282019735149658621567631494),(1126,77078356160941473930887326),(1128,136349240836228),(1139,135802303979684),(1166,7379508363184359145493),(1168,16644579356),(1173,9076770979996205637767),(1178,972894627567829125),(1180,106390195055573523063562325),(1182,102762421305909871135760404),(1186,103366958043230825345597513),(1188,115457138711705835902058558),(1189,14093889002893778542623),(1190,389314765226121140755054586796708659904529),(1193,3416421),(1194,3383639),(1195,16644571189),(1196,1720444885033295903),(1197,3416445),(1198,14056995498251604688976),(1199,38388006945224996063739989),(1201,140203706269907),(1202,1013431976714764495),(1203,9335115471769868869780),(1204,140204713017564),(1205,287233222348656069942127542292),(1206,9408839395470833500310),(1207,3383679),(1208,136905708314793),(1211,7969952822025367224453),(1212,959382182841196677),(1215,136903760969800),(1216,14563311688),(1218,14563409992),(1219,140204712886460),(1220,990910679573217461),(1221,124825944802264998271033414),(1224,136903694205000),(1225,274854729019115366590001463342),(1226,123158255108126),(1230,1148557007965921461),(1231,136903760986196),(1232,316951037510550711913381756990),(1233,103669669072943054303297556),(1235,1148544913472061599),(1236,125357278396444),(1237,38388006850642804872568861),(1238,136900539842632),(1239,64987179143083960426365063),(1241,3416405),(1243,15200554017583746711632),(1244,8707894651363880632489),(1245,12654903335411828588624),(1246,7748727258272121498166378772488214),(1247,343036695997015262031021751512182016352309),(1250,140204713017532),(1251,8191327264457543041159),(1253,12952256540),(1257,7969952819276588228756),(1258,136905774579798),(1259,102762421323925919114084425),(1260,900801844728102964),(1261,136349441753140),(1262,139103590645948),(1263,139654687866952),(1265,2596452998183968788183682070011926),(1266,118760678277192),(1267,136904701575337),(1268,117110606307475),(1269,70126147164364328548991125),(1270,106115624304809),(1271,968384434159108228),(1272,1139548159443738805),(1273,120960709206197),(1274,74659729681894429093699748),(1275,106390194929469984315351057),(1277,1139548159443640477),(1278,139654620700759),(1280,574473094970082794893887996036),(1281,139102986543292),(1282,136350045757463),(1283,14564270166),(1284,14563328072),(1286,1139547060267884750),(1287,815247201408360596),(1288,139104798285981),(1289,116554675683392),(1290,117654187327552),(1291,1044941227764777096),(1294,314474553264218049226603929629),(1295,2941285),(1296,115457138711701986202050622),(1298,9335065933273479381197),(1299,17114800344),(1304,1135044010663985276),(1305,1071984266475577509),(1307,3121509),(1308,38388006850631809420886047),(1310,7859218307238809895077),(1311,16712015912),(1313,8560262144832491298952),(1315,3449175),(1316,314474552157368362210888507414),(1317,2596405950115504683259946011336712),(1319,9371954918371362455710),(1320,2596405950115430896287499799789576),(1321,8744801622820511883400),(1322,139100905971886),(1323,115759370157600644539318332),(1324,2596457951153752739106110466359356),(1325,2596457951153752739105010686230588),(1326,314471832406338143370275766292),(1328,106115489980583),(1331,103366958029716727928528918),(1332,7748766872050519959116362566647870),(1333,3514711),(1335,316951037030912844700194586694),(1336,574473094970082794893888102536),(1338,102762273731957281459183645),(1341,2596457949340068861777887571345468),(1342,136354877857879),(1343,12617996333166656921670),(1344,130857454665901),(1345,9298230997419579539660),(1346,140204578291884),(1347,1071984268556165296),(1351,63145226135999178799854289615189409812),(1354,9298230997419579277484),(1356,124826203092717423957786683),(1358,106115557138606),(1359,1139538264443338916),(1360,114852675792886372512718908),(1362,99517749108884),(1365,9408947493956786569375),(1367,12618144956902162473030),(1368,1144031963700273247),(1370,316941969976567255590391824406),(1371,316941969755201819257287729174),(1372,115457138711705834291388478),(1373,9408947493956987871391),(1375,136905708339413),(1376,1139529467276443805),(1377,16712007881),(1378,16712007895),(1381,871548476862227120910640980041),(1387,972895731307806868),(1388,103366241173637),(1391,314463369556620914147390177311),(1392,130857454641328),(1393,16711950537),(1395,2535603290470878943056945564057636),(1396,841837009925958029095454613524),(1398,16712122597),(1399,16711950551),(1400,102763306749625409193877524),(1401,16711852201),(1405,2040039),(1407,9298059812248247607377),(1408,2393611563733162676467502080507924),(1409,9408965512753745215647),(1411,19608222563471558921442954922405707798),(1416,8560302678878136598664),(1420,16712122593),(1424,1031445275242733749),(1429,9335079442970970595496),(1430,1139531664957284500),(1431,139102516584605),(1432,6896645719727638112269359454502980),(1434,103366240837765),(1435,139105000005820),(1436,38690312263661193588809759),(1437,841874186793267153692955156562),(1438,972894631594852533),(1440,124807187701924),(1442,140204511650014),(1443,124806717800596),(1444,118211795779765),(1445,9408965512751396298927),(1447,8302021240249378193558),(1448,1062963874087960751),(1449,9408852906269715513494),(1450,1040457422434017446),(1451,812120101089506725772176728081),(1454,314474553190408551085539557407),(1456,1031423832416747653),(1457,108203214782563847118823462),(1458,117658348609669),(1459,63140865368410444705342629295335899156),(1461,13208332683068834390054),(1463,1148553160883183793),(1464,968384432145875092),(1465,8449514115399096279176),(1466,954849990944653375),(1472,2596462899286689726949350430982182),(1475,1134993975838171159),(1478,7896021713497137275014),(1479,135802303979668),(1481,106390194929469434559635487),(1482,1148557008100319422),(1483,9408956492909435797708),(1489,8117540287063797440645),(1492,14130629332913430413334),(1493,115457138711704186634248239),(1494,9076798003793396162710),(1496,1148545463832150192),(1497,107598678076773038438522948),(1499,1148544913740849353),(1501,108312969494662),(1502,9335165015761937146024),(1503,1148555359436914878),(1506,623989487689483388551901184148),(1507,140204712566957),(1511,9408947493957323702462),(1515,67962582286406772106685809587392741382),(1516,12987449133546267705432),(1517,70126220906306276918108296),(1518,8523368657784785150088),(1519,136354073288905),(1520,68916741670855888258367620),(1522,139103590383803),(1526,314474553190431071833998983199),(1528,564566552341255224669725327508),(1529,17114800357),(1530,77078097870501145153880262),(1531,2941239),(1536,1148557006153965749),(1537,138000857333908),(1538,15348127970173423124560),(1540,13208337187768711561257),(1541,136905774579814),(1542,968391031363379333),(1546,8523395679932774531204),(1550,1148555360443285679),(1551,140204712829133),(1553,959366238379032733),(1555,107599010100150317097787465),(1557,1067478469435760772),(1560,16712122537),(1563,1076486768202145926),(1564,2040023),(1565,140203236270257),(1566,117110606307506),(1567,16711852233),(1569,2596462902913983667603504901062718),(1571,1044961021591658672),(1572,139105000005852),(1573,9335178504569244393604),(1574,9335065929974743072916),(1577,17114800353),(1579,1008926177124515936),(1582,2596440612436604691930289309106198),(1584,1044961022799421613),(1585,2596457949339663019897467079123004),(1589,4990042280206309504225034221305990),(1592,106115624304815),(1596,102762421346446116274118676),(1597,16711999701),(1598,2596440612436604691931938643697686),(1599,316950433342788808128879845398),(1600,990910679573217413),(1601,887312492832915590),(1602,125906229469331),(1604,140202632265903),(1606,1013430876733325493),(1608,9408884439714182586569),(1609,1031427680908943508),(1610,114852638899398225093468189),(1620,5152341173534742346508954449985686),(1621,16712122581),(1622,972894631594926228),(1623,106390084249006641569767489),(1624,1720444885033271361),(1625,17114800360),(1626,9076798002144061571207),(1627,999917878962151559),(1629,54408155911284314405404804),(1631,2040009),(1632,14093884498192760496193),(1635,1130525566757953671),(1638,8458066897759923964227587458506773),(1640,118209647952019),(1642,1071986467646464175),(1643,1013428677844263047),(1644,140201759989950),(1645,4665484109443757495728421985124487),(1646,8781695141207319584934),(1647,16711876777),(1648,117110136520868),(1650,118760477474949),(1652,68916741616796748334940308),(1658,76473265962750964663812252),(1661,1148545463832068262),(1667,106390194929471083826978833),(1668,255046176938117856474140295190),(1670,12618469214426132832278),(1671,116010624778388),(1672,9298064316948259307644),(1674,1121513419298078901),(1675,1121523864859746468),(1678,140204712763580),(1680,17114800341),(1683,120960574890117),(1687,138551418126364),(1689,1148544912062988454),(1692,140203236565190),(1694,140204511649982),(1700,123158255108124),(1703,126034243351507530727178313),(1705,123708548612265),(1711,9408979010358152175775),(1712,9408979010355534749844),(1714,77078356052838589461323934),(1715,123615801299341883471872004),(1719,107598678058758090038738980),(1723,67963677590997754188706848728603336710),(1724,9408965512753544028359),(1736,869264553514098775),(1738,792729753027379335),(1753,16644841502),(1755,136350113390724),(1758,9076843046387410395302),(1759,16644284446),(1764,103367511445549738097287199),(1766,1044931332159897735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x158e2cb83150ac5 0x32d22cbc0c704b5 0x11923eac67509fa 0x13ec4b244658b4e) (w 0x215609c887e901b 0x215e1fd89a30f35 0x21ae1fd84571279 0x24fc42ac78d10a9)) (q (w 0x21f665f88ea90db 0x24fa442c26f1165 0x34ba447c92f15f6 0x18468848918946) (w 0xccc0708b069127 0x205c43e48998cd6 0x249413788b31122 0x21fc447886d1232))) (q (q (w 0x50c442487d927e 0x28c2448cb8710fe 0x21d40a1884b059a 0x24fc43f83fb11d6) (w 0x1154447889110fa 0x32fc459886d1232 0x21f643f826f127e 0xc9c1aa8d77043d)) (q (w 0x25bc1c88aaf128a 0x1e843cf89b312aa 0x11541fd83df0a5a 0x87e27086630cba) (w 0x1e8455783570a4d 0x11543be89b312aa 0x26ec557435789c2 0xd5c20a835506b6)))) (q (q (q (w 0xd56270845507f6 0x2e1c25180b512d5 0x22cc0a581431062 0x2494497858b01f2) (w 0x32fc5f98afb11d6 0x19744368919126e 0x22ca1abc93f10fa 0x115449b80f9137e)) (q (w 0x1384331887d0cba 0x21b448c83571286 0x165406e821e81f3 0x204c57f884b0dce) (w 0x52c0a4813f1166 0x23ac1aa84a31062 0x246422a88d3126e 0x3e465f865d10da))) (q (q (w 0x37649f83571286 0x23ac0b6858b1249 0x30c4337892f1586 0x162449f81290826) (w 0x24dc43e80dd008a 0xfd4115861881bb 0x1b24110860502ae 0x32b44c48ce90bce)) (q (w 0x190c0b781730b46 0x2afc68b830f0c82 0x16d443d87eb0c46 0x11e44f388550116) (w 0x24fc07cc0dd11fa 0x886122893e843f 0xc3e10f80dd11fa 0xd5607580e50eed))))) (q (q (q (q (w 0xd5e20384b31919 0xdd21c8c86d1231 0x2184449436d86da 0xb3e06580fd059e) (w 0x2f1403584890071 0x27cc5a48405004a 0x5440a5830f1216 0x32c07e83910a36)) (q (w 0x96167887f110a 0x32c3ef81f101f9 0x9d2012c2cf004a 0x1b245e2848918f6) (w 0xd541898c830256 0x27cc5a4840501d6 0x941c8851b0196 0x373409588b880d7))) (q (q (w 0x32c50785b90c46 0x23ac57f867883e3 0x138c07c814903e2 0x1ac497890b16ca) (w 0x22cc49f89e70862 0x35407882210116 0x146c065884b004a 0x9bc43f40258722)) (q (w 0x22cc09f80cb043e 0x24fa035c0250286 0x242c2028bc50c76 0x32c012813f00d6) (w 0x24fa012c3910a36 0xe7a012c02508f2 0x123c08c406b8c1e 0x3e63088c0481e3)))) (q (q (q (w 0x10641fe83ff0141 0x30e449f40a1882e 0x9447e80dd1216 0xc346a985c8804b) (w 0x42e113810a83e3 0x310a10fc3cd1505 0x337c392422189d2 0x221a0d1c1a31106)) (q (w 0x1284236888b06c2 0x4a40d184791112 0x221a113c433111a 0x10cc44681290af6) (w 0x11b444584791112 0xd4443441298346 0x2224094889b044e 0x68c23684791116))) (q (q (w 0x1f0c0fe4129910e 0x120409442278f1e 0xe6c35241298346 0x225a0d1c4a50a4a) (w 0xb3411041298252 0x9d61e785c68443 0x8a415384690d41 0xc3e4ee8b2a859f)) (q (w 0x149c0b086110f41 0xf7c2c7825b1206 0x114c07b899f0efe 0x98c12288dd120a) (w 0x124c4848cbf15f6 0x50c5588873061e 0xbac60081551202 0xa9c16781511016)))))) (q (q (q (q (q (w 0x30c421d8cde86a3 0xa9c1a8890906ab 0x27541ef875a86a3 0x242465f8c3111ba) (w 0x2104411880b0952 0x50c0a58151142a 0xd861a8802505c2 0x159200fc01f0d6d)) (q (w 0x2a7409443918bb2 0x84403881da8737 0x254c2e881d302c6 0x74e153812882c7) (w 0x76e29f859318c1 0x1a4411a82c704ed 0x9de25188fc846b 0x2062163c509172d))) (q (q (w 0x216c094439f81d6 0x29d43188a5a879f 0x1e844d986550526 0x20f21fec4a10a5e) (w 0x127c20d43ff997e 0x10c6336822916de 0x58c18c873510f1 0x14ec33383b91812)) (q (w 0x201c20d858903d6 0x30c46598a9d0a4e 0x207c48e8151015a 0xc24218814b05d6) (w 0x277c3368bf311c2 0x1f0c3cf87fd12b2 0x10dc3c7895514d6 0x199c472851d01be)))) (q (q (q (w 0xffc27184150036 0x12844d984190286 0xfec00080dd0caa 0x2824240897f08a6) (w 0x58c4a6401b930a 0x1e2c394801b0956 0x138c06f84370f26 0x52c40383ff103e)) (q (w 0x114c28e81510286 0x19541fd88e5130a 0x19ac4bf800101ba 0x1624618841b1412) (w 0x19fc2cd88e30a76 0x6e2408aed11c2 0x1b8c0b1cb391181 0x114c00d866d13be))) (q (q (w 0x282400080dd0902 0x58a00dc97f130a 0x279446f86e30616 0x91413188db11d6) (w 0x21bc3c685230252 0x6c4c886850b6a 0x37447e401b997e 0x128420c41639216)) (q (w 0x806100819884c7 0x97637184e104b9 0x138462e86311885 0x19d42818bac8613) (w 0xffe19c83728773 0xa0a20acc8315ad 0xa0e0e482d1150a 0x106605d80e516e1))))) (q (q (q (q (w 0x252220dc3ad0bcd 0x5e42cb443189d2 0x1284254882082f3 0x8601083888877) (w 0x2402019c0330019 0x2fb4012448f8002 0x278a153c285054e 0x127e25487c10c52)) (q (w 0x23ca1dac45b0769 0x2a52252c6550ca6 0x115413144ab9466 0x406e865507f6) (w 0x14960f485e68a47 0x159611d80c104b1 0x4da2cdc63717e1 0x123c47841378caa))) (q (q (w 0x32ac58c8c39091f 0x4057883e8b47 0x172613788a68b8f 0x1d9a20ac4150251) (w 0x142a1dec3bd0c22 0x1994110450b81d2 0x17663358dc88443 0x4a2302c4070d5d)) (q (w 0xa1441d425584aa 0xf1a307c4a10fd2 0xbe21e3c46d08f2 0x3cc6874619800e) (w 0x208a079cba301a2 0x1862311c8a5051e 0x126463e46198016 0x8f4019462989b2)))) (q (q (q (w 0x8f613588a68067 0x134a31bc01b1141 0xe2c1c08537029a 0x457480dc89a7) (w 0x8de18982368c77 0x12e20585050095 0x1b32152c2a50251 0x91409445058842)) (q (w 0x191c34c8bc4848b 0x31606289d28cdf 0x142a33ccad90251 0x167466e450b866a) (w 0x1a4619a88be8cff 0xcde23b8311066d 0x2892067c0cf0251 0x335436c46a187e2))) (q (q (w 0x143437046a58bf6 0x30e06181288d5f 0x1b361c585030e15 0x1c0a11dc23b0251) (w 0x125c52c46e198c6 0xf7453d44978d16 0x1fc4547470b8b9e 0x492392c6550f0e)) (q (w 0x1cd625787250e42 0x8fa0b7c16f0251 0x94c094423f8482 0x95e12b812884a7) (w 0x4a214cc2990251 0x32c09442a38546 0x96612c81288197 0x4a212dc25b0251))))))) (q (q (q (q (q (q (w 0x30409440bb8176 0x31e06381288183 0x4a2068c0d10251 0x934094417382e6) (w 0x93e1278128849b 0x4a211cc2390251 0xa7c094429d853a 0x5d60ba8128853f)) (q (w 0x4a20bdc17b0251 0x9040bf417d82fa 0x60e120818282ff 0x4a2128c2510251) (w 0x262409442b18562 0x1fae4fd81288fbf 0x4a2156c2ad0251 0x2cf40944807966a))) (q (q (w 0x207e5a481289027 0x4a241ecb310251 0x2a9409441dd83ba 0x1f5e3eb81289097) (w 0x4a242aca550251 0x2d84094485b9676 0x21a65a0812890c3 0xae2436cb470251)) (q (w 0x1fa409442b98482 0x21be5c681288fd3 0x4a243ccbc70251 0x161409448019002) (w 0x21f64ce81288b0b 0x4a2377c6ef0251 0x20dc094487f9846 0x220e5de8128906f)))) (q (q (q (w 0x4a2442cb210251 0x320c09448879926 0x222e4f881289113 0x4a2446cc8d0251) (w 0x3384094488f99a2 0x224e67481289123 0x4a237cc6f90251 0x25e40944897981a)) (q (w 0x227e4f981289137 0x4a245ccc850251 0xd9c09448bb971e 0x22f668b812886cf) (w 0x4a2045c08b0251 0x90406948bf965e 0x2306473812881a7 0x4a2464cd650251))) (q (q (w 0x357c094487790ee 0x234e6b081289197 0x32ea46acb730251 0x43409448d78482) (w 0x23665968128821b 0x4a23a5c74b0251 0x5b409448e793ea 0x23ae508812882db)) (q (w 0x4a22eac5d50251 0x30f40944085810a 0x6f612081bc91db 0x4a2101c2030251) (w 0x153c09445218a42 0x154e12085528a9f 0x4a235ec6bd0251 0x3454094436586ca))))) (q (q (q (q (w 0x23f64f4812891f3 0x4a2483cc610251 0x94094435786ae 0x24566018128804b) (w 0x4a248ccd0f0251 0xd4409445978b2e 0xd861b0812886a3 0x4a205fc0bf0251)) (q (w 0x5e409445658aca 0xb3e167812882f3 0x4a2187c30f0251 0x1064094435586aa) (w 0xa9e15381288833 0x4a20edc1db0251 0x3cc094460f8c1e 0x4a6120833681e7))) (q (q (w 0x90647d8afb11e9 0x23a219bc4670d99 0x10ae48489410856 0x24122b1c53f0ac5) (w 0x194248ec2410002 0x2f6a34dc69b0472 0xa7412c492588c6 0x122c08c429d8472)) (q (w 0x17fc174820a8917 0xdca0e3c1c7056e 0x82e474870117be 0x1f8a174c4fb0aad) (w 0x218a2ffc489074a 0x1c0637184a912ba 0x283425f84ad05b1 0x2ecc51b8b669253)))) (q (q (q (w 0x18c43e0492f8ca6 0x101433846278c4e 0x113c5a7800a8ce3 0xbd4075833d08c6) (w 0x118c69380bd084a 0x118c2138671080a 0x3942274427880a 0x109c25e84b3001a)) (q (w 0xdd401c8020889f 0x25dc1c440218846 0x32dc19a84050042 0x113c213846309f6) (w 0xc6c1b9402187e6 0x2c00382f705ea 0x12f422783f30042 0x8623184270966))) (q (q (w 0xd520e8c1d10d4d 0x280218dc8fb03a6 0x140c36b4355867a 0x185a1b9c6750d32) (w 0x22bc0c285e9037a 0x28e05188fa837b 0x109e06f84e31a11 0x113e68484530d01)) (q (w 0x37c22784e31425 0x23bc0c48143107e 0x23cc438801b05c2 0x2bec47a866d15da) (w 0xda41b78446889f 0x37600080dc86d3 0x95a1b7c51904ad 0x2ac12b44638c86)))))) (q (q (q (q (q (w 0xa40f3817e8967 0x1904196855f0852 0x31c40e440298c7e 0x118c340417f85a2) (w 0x10a609c81a6865b 0x2fc311857105c5 0x2294374820d0436 0xcb432082ca817f)) (q (w 0xb2e0658cab02b6 0x2a52196c6250f92 0x17a4032861714a6 0x1fdc4fb86c51016) (w 0x183c2da80bf0f42 0x116c481858b0606 0x23bc0b684a10caa 0x189446e826b065a))) (q (q (w 0x241433482c30d12 0x1ba434f890915f6 0x2fe2388901114a 0x2fc486887b1211) (w 0x202c0a08ab0817f 0x118a196c9f70a52 0x184420b81610156 0x128c19687a11366)) (q (w 0xc0c13588eb1046 0x1b9c3bf89030b16 0x27542298a09140e 0x24146188cdf10f6) (w 0x2424238890115f6 0x2fc48588a50826 0x2fc57988ee817f 0x1edc6b740bf9212)))) (q (q (q (w 0x128c0a58822865b 0x157e6188908897b 0xd861668a1d06c1 0x12f40b0858b01f1) (w 0x267c07d81bb1206 0x16d43bf83df08a6 0x6c66f8af30452 0x2ac41b0890b0c4a)) (q (w 0x50c411880b1082 0x2754336814b02a2 0x241405f855f0cbe 0x11c4480890915f6) (w 0x21cc1368350817f 0x9bc45240f9817e 0x3e605f887301f2 0x2fc07dc3c11149))) (q (q (w 0x3e607c890a86a3 0x135c15182e510ed 0x149c05587e904ae 0x1e9463c845f02c2) (w 0x1dac4d989530c22 0x116c1818b570ece 0x6c481858f07be 0x19b457d890515da)) (q (w 0x32ac40588ef0876 0x11c4480814b02a2 0x242433680bf10e6 0x6a172c0f906a2) (w 0x202c254852b07be 0x24240a581511046 0x1e9c371812d1562 0x243407c89590ffa))))) (q (q (q (q (w 0x3ec238890105ca 0x50c1a840bf817e 0x31e205fc0bf1082 0x58425940f99366) (w 0x116c4d9861118f2 0xb9611d825481f7 0x214c3bd84770fb9 0x4a62d4812886a3)) (q (w 0xd861d283e50c31 0x4a4429840706a2 0xe9c1e186188253 0xc442d889b906f2) (w 0x1dec203864b08ee 0x4a6094835110a6 0xd4409483611109 0x154a094c853080e))) (q (q (w 0x234417d837900d2 0xc44409885305ee 0x16a423b81290c0e 0x1894014868286a3) (w 0x16a423b81291026 0x16844ab40298622 0xde402380290b5a 0x16a4409835100b2)) (q (w 0xa618884770252 0x4a600583e507fd 0x4a609483ef06d5 0xc4620484070c31) (w 0x95a1a8c63f179d 0x1e4442a40c18182 0x255427089bc86c3 0x169c057436b92de)))) (q (q (q (w 0xbfc1ed835c8787 0xfbe4d580dc85ff 0x280a1ffc6550fa1 0x299c484445f8982) (w 0x13dc3f1447191d2 0x23941d7891e8967 0x12f60e98254875f 0x5cc12d44f78476)) (q (w 0x1fa42dd883c8aa7 0x157e4a989b30606 0x19e0328067015d 0x24241f583d3012e) (w 0x54c2e282c702b2 0x9520a9c1490282 0x96a2b8c0cb1192 0x15c40a9807b004e))) (q (q (w 0xb6406581410992 0x28f412c4027895a 0x184c11c80af02ca 0x32c013810b0456) (w 0x175c1d686b304d6 0xb6448482e10bbe 0x55a013c3eb095a 0xb6426480270026)) (q (w 0x24a417085df095a 0x150413f82d6804f 0x19d43578b45119a 0x1f8c16c85c5172a) (w 0x24a401386cb057e 0x177c2eb83ad0d62 0xcb43c1402785c2 0x196463c83030b16)))))))) (q (q (q (q (q (q (q (w 0x23a450489c680f7 0x1352057c0eb085e 0x54e2c485910b06 0x4d20b2c57b01b9) (w 0x128412041358b16 0xcb62b48afb127e 0x9de21d82771061 0xeb647f80011219)) (q (w 0x640480011015 0xe061c0838b0999 0x223a1c5cba90d8d 0xbd415282990916) (w 0x50c40f889f1112 0x74c26844c98196 0xe42ae84891176 0x3f40a58155007a))) (q (q (w 0xea423080cb01d6 0x245a01cc89f103e 0x6ec26a44899872 0x15c6152825a899b) (w 0x122605f81550911 0x1a441bd855b0645 0x3ac2248003078a 0xe9c1ba455b80b2)) (q (w 0x31c414143a78756 0x160e48a86d88507 0x13522d6c64d04a9 0x5d426a45bb8452) (w 0x177e32782548b8b 0x95a2b8c0c30ae1 0x5e2309c0bb0476 0x2ec27b41798546)))) (q (q (q (w 0x165e0be859689ef 0x32c23080390829 0x5cc4f78a008c33 0x1a42db8a1711aa) (w 0x32a220cc41908d6 0x3bc31e86470d2a 0x188e46c888b01ee 0x42615384e90211)) (q (w 0x882153c0850c45 0x6ea311c4a308b6 0x22e40ba85ab0806 0x1a24311820482eb) (w 0x6ee28d808b11f6 0x13a431883df0769 0x212433281091022 0x116c012808502a2))) (q (q (w 0x8a40ba89230cb2 0x6ec28d808b11f6 0x23a40a5882f0946 0x10640ae88fb1282) (w 0x122428d808b017e 0x24b40c8854e8213 0x16242c580ab0372 0x1e844d9855f18f2)) (q (w 0x204427483df0a4e 0x124c0a888490cb2 0x214491845b0806 0x23a40e984f7054e) (w 0x8a420c802502ea 0x30e447d89410dc6 0x146c05f808b0212 0x1fa460240858912))))) (q (q (q (q (w 0x164422d83df0606 0x9a45fb8c088213 0x146406a832502bb 0x14ec0c480fd045e) (w 0x31c03086790b1a 0x2bc33f851f125a 0x81c08488e91412 0x175444182df14c2)) (q (w 0x23ec27b84d50a86 0x204424982eb0576 0xc3c1c08a4f02a2 0x199442484e9010a) (w 0x1864167814b0286 0x146c371802503a6 0x6ee4a080bf0912 0x33d416f83a516a1))) (q (q (w 0x6ec49185d717ca 0x1864175830f0286 0x940e982cf0296 0x122428d80bf0dc6) (w 0x21220ddc941010a 0x23a4343882f0c46 0xc7459b814b0286 0x248c0dd89410912)) (q (w 0x81e05f861911f6 0xdea153c0bb05c9 0x23a41ea85a913de 0x3dc42486230eb6) (w 0x1a24250814301ea 0x23ec2cb80c3105e 0x3f2172c2a70c32 0x188c4748a0900b2)))) (q (q (q (w 0x50c0a58849105e 0xa9c46880eb05ca 0x23ec10380250d12 0x122405f86190b2e) (w 0x81e49181bb1282 0x1aa4014865511f5 0x1fdc1ef895b11d2 0x212440889590eb6)) (q (w 0xb96344814302a2 0xb9201cc0390991 0xa94012882f0952 0x248c103828503a6) (w 0x81e0dd89410912 0xb960a189591091 0x1aa4187c7e712de 0xa9441784a90703))) (q (q (w 0x25621dac689050a 0x116c181860f0fee 0xa543a444038b22 0x204435483dd059a) (w 0x1ca44ad87a70a56 0x1ff40a8882f01aa 0x52c07e87ff0fee 0x13a42018a0905ca)) (q (w 0x23ec0a184a11092 0x194c1da8619100e 0x122405f851d0d12 0x8ca172c0c71266) (w 0x61c08081050106 0x9a409781330a56 0x1ff43a987290f4e 0x2fdc13440838ffe)))))) (q (q (q (q (q (w 0x16240c4815c825f 0xdd41be8993064a 0x4ce1ea83d907ba 0x67c0d080710129) (w 0x1ca438682690412 0x4cc29587ab0ea6 0x21643638a210c5e 0x35440884a30106)) (q (w 0x52c07e8151105e 0x8bc499851d08d6 0x74c30c88fb097a 0x212416684e90cca) (w 0x14452540838286 0x116c18181511022 0x13a404188e90b22 0x23ec0a181eb1092))) (q (q (w 0x222430c88070392 0xb9401281d30baa 0xc00880c702f2 0x150c26a8489017e) (w 0x28244f7844c8107 0x4ce46880eb11d2 0x116c18183df083d 0x193c129415d8cb2)) (q (w 0x2ec251815d0266 0x230412d882f0156 0xe447d84890ae2 0x19dc0ca4187817e) (w 0x156c04784f9135e 0x2bc4f781430f52 0x3ac0ae88e91412 0x2ec41788d10946)))) (q (q (q (w 0x122428d80ab0186 0x204405f803911f6 0x6ec04181810382 0x21410385431282) (w 0x39407588d0811f 0x20bc2518108833f 0x13a407e814b1412 0x122404781431092)) (q (w 0x67c01c88fb09aa 0x20c4088187017e 0x6ec10380851282 0x116c18183bc811f) (w 0x3c422541098b22 0x49a078c8bb0286 0x103444780f10286 0x282402c814b11a2))) (q (q (w 0x70c047810911d2 0x13540c381610302 0xe447d86bb033e 0x2fc4a081bb0106) (w 0x122404282070a86 0x1a241c0408f9022 0x23c14281d3004a 0xe447d86bb0cb2)) (q (w 0x2fc4a081bb0106 0x5442448085040e 0x203a01cc0bf1872 0x9d40e340838546) (w 0x191c083892b13de 0x67c1c185fb0db2 0xb440e9839b0cea 0x223c61c82c70546))))) (q (q (q (q (w 0xa64152850d0232 0xd2a042c0830a06 0x3f401180611232 0x3072030c0c70006) (w 0x1b3c0e3408f922a 0x9340cb85410ca2 0x234047817302fa 0x31c030844102a2)) (q (w 0x143428480850006 0x74c1cd86750106 0x18615182d1054a 0x135449181090415) (w 0x218447d8161005a 0x192433789150322 0x544408822d0b0e 0x12a415182d10a36))) (q (q (w 0x74c01282a5105e 0x140c1cd80610c02 0x21622280c71872 0x3f401189150459) (w 0xa8c16880c7010a 0x8e1cd80610c02 0xe0c40c86470459 0x4644478023033e)) (q (w 0xa942868503058e 0x180415182d10532 0x203c61c839b00c2 0xc6438740238546) (w 0xc1419485e10f96 0x6945ab83630422 0x1354496818900a2 0x1ab449181750a26)))) (q (q (q (w 0x1ccc4ad80fb0ed2 0x1eac3d0879f0f46 0x24541ef81610a4e 0x2b8407b88110b12) (w 0x1a1c367822502a2 0x12a4499851d0c92 0xe5426b865508a6 0x1860f58c1d0062)) (q (w 0x216491810909a9 0x2454430816102e6 0x54460e88110c92 0x223c03088d1018e) (w 0x140c16388490232 0x282447d80830a1a 0xb44254802308c2 0xa641cd8025105e))) (q (q (w 0xa140e982a50546 0xe461c86750912 0x154c0424023817e 0x18612d81610b2e) (w 0x18442c581531259 0x5ec34d817e8107 0xa9c46880831246 0x135c21f85270f42)) (q (w 0x5841ef85ad08a6 0x94250806104b6 0x5444088675106e 0x30e430c88fb01ee) (w 0x5bc0bd8084811b 0x96c0b0808d101e 0x9407b88110942 0x23ec33a883702a2))))))) (q (q (q (q (q (q (w 0x8c5048c390c32 0x21605f84890072 0x124c250887d0049 0x19d441b8024811b) (w 0x1e844d9885a811f 0x30e415388d081e3 0x140c222836c81f7 0x18440780fd11d2)) (q (w 0x3ec0bc8807005a 0x186447d808d04b6 0x18661c81511022 0x18406380bb11a1) (w 0x12ec3f040619872 0xb1c1bd83e3074e 0x2bc4f78bdf0c8e 0x2433a88e90266))) (q (q (w 0x2be07583b90006 0x135c1fc80f10a4d 0xa0a078c449089a 0x1ec491817b05a2) (w 0xf7c0788345125a 0x58412780af08b6 0x544408808f0cea 0x52c07583b9022e)) (q (w 0x23404280610012 0x1224011861911f6 0x30e407a80ab0286 0x248a07dc0bf0072) (w 0x1bcc17e83030722 0x1f8c37584d500a2 0x3c41928343008e 0x2ac075845b07be)))) (q (q (q (w 0x4cc32780ae80a3 0x3d407d886900a2 0x544408808f0cea 0x3ac1dc81170006) (w 0x21403080090296 0x8c30c88fb011a 0xe461c81430912 0x177c2264051817e)) (q (w 0x144046c0fd007a 0x8c042806101d6 0x2fc24480390cea 0xe6075808c8047) (w 0x944c380271389 0x2fc33a8038804f 0x32bc04187a08073 0x248c0b080270942))) (q (q (w 0x1354443825b0b5a 0x14645884d70f12 0x16b449181610105 0x1704030c88704b6) (w 0x22c42508caf0f42 0x1cd40598d668107 0x20bc04b828f00da 0xf5440881490216)) (q (w 0x11ec29789f706fe 0x1ba425089330a3a 0x1e8403083c080db 0xf4020806d00c3) (w 0x954327823908a2 0x137425080eb0062 0x9c33a808309ce 0x1844fb403d9162))))) (q (q (q (q (w 0xf442481411022 0x22c401384a10dd2 0x245c23088fb00a2 0xe42298a0908ce) (w 0x3652013c023017e 0x115436f40398432 0x192412a403d8caa 0x7245a582ea8083)) (q (w 0x1ca4104405185a2 0x176458087930166 0x72c15d857701be 0x10bc112805105d6) (w 0x18627184551266 0x24b40c4812f0b01 0x1f7a036c5e90be6 0xf140ac83f708ee))) (q (q (w 0x1b436b861b0776 0x1354329806111f6 0x5bc15d84a91246 0xbac417817b03ce) (w 0x940a5881100a2 0x20dc0a8822501be 0x245c0a188490aee 0x22ec011842f0a3a)) (q (w 0x8bc12d81550082 0x18612a82390c9e 0x186c1dd83c507ed 0x9dc084406d8dae) (w 0xec462b8759001e 0x1b542fc860b0922 0x79426a811500da 0xbac22784cf03ce)))) (q (q (q (w 0x54419081430296 0x14443d8aed106e 0x6c2d984bb08f2 0x8ec0308cb3144e) (w 0x10bc12a864f0472 0x58402088bb0046 0x20fa007c25b02aa 0xd92028c8f109c6)) (q (w 0x193c45d8abf08f2 0x1ebc26a406191da 0x249c0b288e080db 0x12a41104083921e) (w 0x1b8c3448849105e 0x52c3108917010b 0x8c1d1800f0286 0x3c011842f0856))) (q (q (w 0x37c184408d8286 0x124c15d89171092 0x1431086b905d6 0x894046802501ba) (w 0x27f40a180410472 0x95401183a3001e 0x171c0c48426811b 0x10bc1e385a3123a)) (q (w 0x23e22984d515f6 0x1a2404bc6e31885 0xfec43a8930815f 0x3c6310884d01be) (w 0x1a245588277012d 0x25c03f8a12812f 0xaec047802501e2 0x1a04112845305d6)))))) (q (q (q (q (q (w 0x18411c84d50cd6 0x9546188aed0036 0x52c0a1808d15f6 0x22ec011842f05c2) (w 0x2cc3784061801e 0x9cc14b80350e6e 0x2642de81d703ee 0x220401e8a6f18ba)) (q (w 0x1b8c057825d12be 0x21201ac4a107f6 0x32fc0a189170296 0x18465f894100c2) (w 0xf743a4403d801e 0x72c3ad882f1022 0x52c0a887290dda 0x80c3ff864f147a))) (q (q (w 0xb3406f808b11da 0x212437188fb1296 0x2ac435584551266 0x114c011842f0a3a) (w 0x96c01e8917197e 0x3c0308cbf0286 0x312c44d82d8807b 0x8e416f8a610b42)) (q (w 0xb3c25e82eb0c9e 0x32fc0a1803d004a 0x104011842f00c2 0x3e0aa800f04b6) (w 0xf64aa83df136d 0x54427185d91022 0x10ec01181431092 0x94152891711d2)))) (q (q (q (w 0x554185800f03a6 0xe6a030c4130046 0x179c2bc407f843a 0x17ec60e83bb0d32) (w 0x2363368aed1912 0x8c217807f0286 0xb441cd815503a6 0x18600782a300c2)) (q (w 0x186c30e85a90bcd 0x25543cf852707aa 0x135c1dd88490bb2 0x8942fd8c890286) (w 0x115421d839b05a2 0xa94011842f122e 0x74c01282990546 0x3c03085d30826))) (q (q (w 0xa447d406182aa 0x2b8430e8cd907ee 0xb440a885fb152a 0x3c0e982a30736) (w 0x894659806102aa 0x23ea03fc00f0532 0xfdc24683710fbe 0xeec66c81590a22)) (q (w 0x15642318582811f 0xeec047861b0bce 0x5442fd8c89011a 0x8c217839b05a2) (w 0x55400781d30546 0x8940a1807f00c2 0x2ae2030c00f0532 0x128455886e314ae))))) (q (q (q (q (w 0x1fe3448655085e 0x23ec32980291245 0x21403f84eb0746 0x245c4178941059a) (w 0xa9414280231092 0x55400781d3004a 0x91203fc14300c2 0x2dd404b40858116)) (q (w 0xd62178ab1006a 0x2054426803d0bb1 0x116421d803511fe 0x135201ac42f1562) (w 0x1cb443a808302da 0xfec22b82cd01be 0x23c44218911095e 0x21401a891b104a))) (q (q (w 0x2bec00d8cbf0cd6 0x1840a8814300fe 0xa94011851d05c2 0x55400781d3004a) (w 0xd62ec8204801f 0x1154291877d12aa 0x6c00780ab122e 0x276c0118155069e)) (q (w 0xf61a7800f0036 0x1a02030c9db001d 0x1dfc07b831b1106 0x3c065803d03a6) (w 0x88403e407f80c2 0x9413b86890dc6 0x276422c80c300fe 0x8c0aa88f1007a)))) (q (q (q (w 0x289a03ec00f0196 0x1f447f807f81ee 0x18600780cb00c2 0x37432a843b14b9) (w 0x25546c887e480fb 0x1f4412863b0efa 0x3c06580c30156 0xc2c06e865507f6)) (q (w 0xcac0aa803d00c2 0x246a03ec0230036 0x1fe0aa800f00fe 0x50c07b8a271561) (w 0x1f940078023085e 0x1fc291877d12aa 0xfec00780ab00fa 0x8c01e80610616))) (q (q (w 0x23a203ec01b02aa 0x81203fc07d007a 0x25543f2808389c6 0x3c05585230efa) (w 0xf4030830b07f6 0x1fc03e81550046 0x1860aa807d122e 0xd202bc05709a9)) (q (w 0x18ec3be895508ae 0x37432a80ab11d2 0x8c00780c3105e 0x3dc50040358136) (w 0x16406585130b3a 0x31c4688035067e 0x184496800f0176 0x1f6c12e891680fb))))))))) (q (q (q (q (q (q (q (q (w 0x18449680dd0156 0x3c05d80c711a2 0x8c03e8941006a 0x18400780cb0482) (w 0xe840a38846806b 0x1df44aa8c531262 0x2ac01e88e30c76 0x247401288f50caa)) (q (w 0x2bec414842f0196 0x18400780c3006a 0x15ec471407d8046 0x247401288f5007a) (w 0x8c007842f0196 0x2bec030807d1222 0x302c24d4023806a 0x3c03080350046))) (q (q (w 0x50c2ec8846801f 0x2bc43be895515f6 0x3c05a845707f6 0x8c62989108047) (w 0x6c57d80b715f6 0x2dac0a188448047 0x69c13087bd12e2 0x2d4578896b0efa)) (q (w 0x8c33683fb0cba 0xd6007801b08ae 0x26a201ec4a11396 0x25ac05a81a712e2) (w 0xf427180df092a 0x8c336800f0cba 0xd201ec4a10036 0x2d4257896b01be)))) (q (q (q (w 0x6c011800f0cba 0xd609c84d48047 0x8c007826d1a92 0x13bc4b54023807a) (w 0x3c32e884d01be 0x50c57d81651262 0xf601184a10036 0xf448d8429001d)) (q (w 0x15ac53440238046 0x90c3e187fd0ade 0x2b7c3c5878f14d6 0xfec1d084f1059a) (w 0x2654195866b0462 0x3c57d81391222 0x26b40118689007a 0x8e00781a7007a))) (q (q (w 0x8e01184570035 0x3c01eccdf034d 0x8c05f846d00c3 0x37461c80be8047) (w 0x11e401e40238046 0xf661c800f02c6 0x30e405f8af30785 0x1f661f803d02b6)) (q (w 0x14406f81bd084d 0x50c2da8229107e 0x23cc29d858b034e 0xd3c19584590efe) (w 0x9040aa88f10036 0x30e405f803d00fa 0x20e200dc023001e 0x52c478882109c2))))) (q (q (q (q (w 0x337c09c8453133e 0x8c00d800f0146 0x18200dc00f034e 0x4a200dc01b08f2) (w 0xb742db84b70726 0x7040c180388047 0x27b2011c023001e 0x70c0f1823f0da2)) (q (w 0x135411488d70366 0xe6007854104da 0x17fc0d382290d85 0xb1c01c8317084a) (w 0x3c38089410772 0xe7c0a5882f0b96 0x55448b88e907be 0x3ac0a8801b1022))) (q (q (w 0x11c22183cb09ae 0x2c1d589688073 0xafc21287ad0a2a 0x50c1e58039127e) (w 0x145201cc01b02aa 0x1241e9803d8f5a 0x2504380893f0286 0x52c417855d0cea)) (q (w 0x55448b88e907be 0x3c26b81511022 0xc7a028c01b01d6 0x1532030c4251892) (w 0x254c1a3807d8492 0x1eac3d085ed0e42 0x196c166852b1702 0x1bc04a407f8a76)))) (q (q (q (w 0x27c29383590de2 0x1f643d382690aea 0x1ee43a9870d0f7a 0xf7c33487bb0f62) (w 0x6fc39f821500fa 0x196c11882910e6e 0x149a03ec58b0a76 0x1e842ba854b06a6)) (q (w 0x1c7438d87bd0f6a 0x2162c5853b0e32 0xd1c38f868f00f9 0x19a41ef8085059a) (w 0x15340b4854b0602 0x22e29d865b0b16 0x1bc409881050ee5 0x18cc3e380d70e52))) (q (q (w 0x22c2f6808116c6 0x152c2a6801d0602 0x14ec32d82cd0cd2 0x1f41a3401d8b16) (w 0x1ef45b185ed0d82 0x1fc042801d0f62 0xb7c32d858b04e2 0x66c17889ed1246)) (q (w 0x17343598a61032a 0x19a4499851d05c2 0x24fc42482cd125a 0x23a41ef89410e02) (w 0x124c0c2801b001e 0xecc1e28061003e 0x1c0449f8051007a 0x41c33a87a91282)))))) (q (q (q (q (q (w 0x3c26b80390aba 0x20bc07e80ab0062 0xf7c0a1839f0296 0x20440aa891711d2) (w 0x7607581510036 0x18200fc1b709a9 0xafc21286b50756 0xb342748a1d127e)) (q (w 0x25b46638cb71282 0x212448b8669003a 0x6c007882f125a 0x5540a5839f0286) (w 0x8c07e401d81d6 0xb3450e893f0052 0x55448b81431092 0x135c007814b105e))) (q (q (w 0x19d44a0865f0892 0x3ac2e589ef0aba 0x3c00e81a70036 0x11ac0af8400803b) (w 0x1c5461d8a868047 0xe62c98d390be6 0x142428786451689 0x1adc34b8224807b)) (q (w 0xa3c1ff40518c3e 0x123c480802507f6 0x6c468406191e2 0x23e4468407d8ada) (w 0x1f617c82f500fa 0x135203fc5b709a9 0x30e424340859862 0xe241c1838f00fa)))) (q (q (q (w 0x1405f407d8eee 0x236235850a8117 0x17fa025c69d0095 0x1e7406e408f878a) (w 0x25e33a86cc812b 0x31c204cc4770c0d 0x24e406e409f85aa 0x2de22c867c8147)) (q (w 0x11ea078c6630aa1 0x194c14640f588b6 0x41e32a826281f7 0xbfa084c675066d) (w 0xa2c290411788b6 0x49e22b88568233 0x2262094c58f0541 0x16fc4c9412f831a))) (q (q (w 0x4ce22c84268263 0xc2209cc85b13b5 0x1acc1b041478cc6 0x4d43518ccc82a7) (w 0x11429d86670e5a 0x1f0c3b5819d09aa 0xd3c2a183af0f1e 0x1e2c4a98d6f024e)) (q (w 0x162c1fd84570f36 0x11618180dd0caa 0x1352093c22309a9 0x16bc26a413582de) (w 0x5b62dc84d482bf 0x13520b7c5ab09a9 0x167c26a41758b62 0x5ee2d284d482f3))))) (q (q (q (q (w 0x13520bec22b09a9 0x6bc26a417f8436 0x65e0d684d4830f 0x1352032c06509a9) (w 0x17c26a406980d2 0x17602e84d480bf 0x135202dc05b09a9 0x63c26a417382e6)) (q (w 0x6460c884d4831f 0x13520c9c19309a9 0x18c26a417182e2 0x6760d884d480c7) (w 0x13520d0c1a909a9 0x6cc26a41a5836a 0x6a60dc84d4834f 0x6020cac19b0329))) (q (q (w 0x1f446841818336 0x11ac034837880fb 0x1a403f83788337 0x2dac50f8756835b) (w 0x11dc0d641af8a76 0x6c651f8684835b 0x45c0fe41b391a2 0x2546598778822f)) (q (w 0x12043ca87630656 0xe343b781b308da 0xbd451f80350f32 0x1dc43cb807d0d3e) (w 0xe3c1c182f90036 0x231203ec8d115f6 0x9bc3b84095851e 0x1f6468807d0036)))) (q (q (q (w 0xbec2f982f70af9 0x1de433981790ef2 0x6d603481a88367 0x22aa0dbc3f31249) (w 0x13320dccafb0036 0x5fc0e441bb824e 0x11dc11b41bd824e 0x1fc1bd41bf8006)) (q (w 0x13ec25941c780d2 0x7602b801c8397 0x1f20e9c0bd00f9 0x2a2071c0e701c6) (w 0x57c56240a9821e 0x57e00d85c8821f 0x145a0ebc3190245 0x55a0f2c33f0326))) (q (q (w 0x24d20fbc0fd00ca 0x5f4266420380be 0x229c00d8916840b 0x82e635855c840f) (w 0x7600184050039 0x846063817304b5 0x245c103826f0361 0x1014105420788a6)) (q (w 0x8ec2e282568417 0x114c0d842158b0a 0x86e51f801e8433 0x209210ec01b0479) (w 0x81c05580c300c2 0x133429c801e80c3 0x11452485e28443 0x6c453820701be))))))) (q (q (q (q (q (q (w 0x37457d891111be 0x6c423c88f107f6 0x89651f81ba8447 0x892111c2231085) (w 0x70457d819900ae 0x28fc09381a4844b 0x63c03e4127844a 0x95c11c823b0392)) (q (w 0x9ac00d88a700c2 0x11e400d88a7085e 0x32ca030c1270362 0x18448d8127947e) (w 0x1f402b821a80c3 0x18610e80610c26 0x16644eb839909e9 0x29fc344868b06ba))) (q (q (w 0x1ef43ec876d0f0a 0x1ec43dc826512aa 0x1141818757035e 0x1714487853b0b16) (w 0x81c48988c3043a 0x244446f832b0cce 0x37432a83fb15f6 0x4b40d8847911e2)) (q (w 0x184096c1610446 0x4b451f822080c3 0x2bec030800300be 0x12040b6868480c3) (w 0x18648b815f00c2 0x17c0ce861300f9 0x152426d412d80ae 0x17602e820482bf)))) (q (q (q (w 0x1a920b6c6751009 0x347435a8855074a 0x23320cec6930bba 0x81616b8b9504fe) (w 0x79603f85f303c9 0xec0e481350999 0xae404f403b831e 0xbac0a180cc813f)) (q (w 0xc7420740cd8552 0x164c2eb85c313ba 0x6446de420788d2 0x3403e421b82f2) (w 0x12d4003c0070016 0x22dc0de400b8982 0x1da006c6150c36 0x49408280170e12))) (q (q (w 0xfa426940178246 0x5bc2e2856680ef 0x13f43ea88c6843b 0x164c3fa42238cea) (w 0x2ec4540857e844b 0xec0d242298be6 0x8ae1f480068077 0x1332116c05f00f9)) (q (w 0x24020f0c1e103ce 0x4d43a541e780c2 0x331c61b8446845f 0x19d436d86dd0c8e) (w 0xec11684cc8467 0x30c3a5829d02fe 0x8b62e2861302de 0x6ea086c22f0219))))) (q (q (q (q (w 0x2a8408341bb826a 0x41e25089b312b6 0x8be00f80470441 0x159a11bc503000d) (w 0x5c42ed84cd06d2 0x1c281840b101e 0x1fc2dd867b07a2 0xc54011423d8cea)) (q (w 0xcec0bd80690336 0x8a0bdcb550326 0x1a423583c90556 0x17cc33f81e502f2) (w 0x8e5db864b0676 0x8a428783f1000d 0xa6c27e8b450c8a 0xdcc01e80068337))) (q (q (w 0xdcc003403d8be6 0x95a11fc4ad033a 0x86c4f581c90472 0x5e429f81db0b8a) (w 0x91611c82528487 0x16e02d80630365 0x6a2031c67317e9 0x9360bc817f0322)) (q (w 0x32440e480330365 0x171437d85630436 0x19cc35f853f03b6 0xf2019c1e502f2) (w 0x16ec2f9817915c2 0x18c0de81c4807b 0x19cc2808abb134e 0x18e14d81790be6)))) (q (q (q (w 0x2e4c07a882d0e09 0x12b40ce823681eb 0x1a0d9c675172a 0x7162f9829b044a) (w 0x2a120edc4b7000d 0x17cc5df83510436 0x66e0bc819a844b 0x32b2064c0c900f9)) (q (w 0x8de20284610196 0x93e03f80691485 0x268212ec16f188d 0x98e27283d70bd6) (w 0x19142fe82ed000d 0xb1a132c61f0c2e 0x9c633a882b183e 0x1a0fdc1fb0329))) (q (q (w 0x9ce35080a5101a 0x9d645384a11165 0x175c132427f9146 0x182447f42659892) (w 0x5bc34a82648507 0x99616e85bb1892 0x213c640801d03a5 0x10bc47d84050f92)) (q (w 0x124c0a5860d03a7 0x245c13588b104da 0xafa145cc390a7a 0x9940b785d71006) (w 0x12e400342658b76 0xafc138428d898e 0x18e40034271895a 0x25c428819e8523)))))) (q (q (q (q (q (w 0x10bc3e484050416 0x26403e42978cea 0x23ec202801d0b96 0x82214cc06908d6) (w 0x254c3938d6f02d2 0x2044134874d0ea2 0x3540d38151030a 0x209c10182fd005a)) (q (w 0x162c5f08ad70022 0x13a416683070cb6 0x99442482bf1246 0x16ec00e814303a6) (w 0x23a441788cf1266 0x101433482311162 0x9b421788fb0f92 0x218a008c92d122e))) (q (q (w 0x440c2c93f061e 0x4648b88b1105e 0xe7403886310a09 0x105c53a81050206) (w 0x26cc4b78123024a 0x1eac3d0879f0e42 0x116c05a83df0a4e 0xe94028412589d2)) (q (w 0x5bc2eb89dd19ea 0xa14124807b1246 0x2d420989171162 0x5444088125105e) (w 0xa2c0a18849059a 0x20bc33488b1119e 0xd6c1fe4051922e 0x18d40c6832f0aea)))) (q (q (q (w 0x1fec20b8a750142 0x1fb43d087bf090a 0xa4c3718863020e 0x24cc1458051127e) (w 0x20bc05a865d0cd2 0x44136891708b6 0xa5a008c92d11d2 0x10bc3e488b1003a)) (q (w 0x9b4008894104e2 0x1460b68176803b 0x15c0cc40a18b76 0x972083c1a5099a) (w 0x135c16387a717b2 0x5c4125880f0e8e 0xa2c0b7810702c2 0xda083c5bb0462))) (q (q (w 0x62c06d832f009a 0xc6400b86f70102 0x1664082810106fe 0x1ef43b585cf0246) (w 0x1df43c1892f0e42 0x162c0b581690f0e 0x1ec29d8c790606 0x27c14981071246)) (q (w 0x50c42480a1127e 0x19a446789330516 0x2d432e88b1125a 0x23ec136845b105e) (w 0x23a40088941003a 0x23c3aa4011922e 0xafc2fa83410c3a 0x5e42dd88fb03a6))))) (q (q (q (q (w 0x248c07c87a0802f 0x2d422d82070a4e 0x13a41ef80170826 0x50c0a888491022) (w 0x250448b882f0516 0x25040c288b1007a 0x245c458882f007a 0x46474801104da)) (q (w 0x4200bc2bf01fd 0x4613588b102aa 0x66200ec3d70ae5 0x1bd4069873903d6) (w 0x36c06b810301fa 0x1bfc3a4812301aa 0x1c4039806f0e46 0x92c3a287430e8e))) (q (q (w 0xc10040378462 0xa1418e82eb0306 0x2d432e8811006e 0xa640a880cd0826) (w 0xa2c1668a1d127e 0x5840d48933119e 0x20bc03f85bb099a 0x2504274892d0cc2)) (q (w 0x11ac03481431092 0x11741aa40378022 0x14404f81990006 0x1a40d48037047a) (w 0x44235807f0b76 0x9ac48b826d1162 0x6a40c98774806f 0x16742dd8069099a)))) (q (q (q (w 0x4401b88b104da 0x52c4ab815504d6 0x24fa008c26b1162 0xcd40e340378dd2) (w 0x335a01ec46b07ca 0x11b40d8405188ce 0x2042008c01104da 0x1e7c683806f82a2)) (q (w 0x23a4041800505de 0x2124166851b0746 0x80a03dc8b10286 0x1334066818316ca) (w 0x1ec23b806900fe 0x50c2dd89090d7e 0x4416c88b104ca 0x1f0c1ed81fc80f7))) (q (q (w 0xcac314878f156a 0x23a41d18471016e 0x20628d8909119e 0x13340df80170305) (w 0x204034807f0cf6 0x2504133892d14fa 0x20c491882f00f6 0x22c42dd82650296)) (q (w 0x4416c8909000a 0x1ee49f826d002f 0x3c41df8acb0261 0x1e9c238843507c2) (w 0x1fbc4aa896f06d6 0x233c25488630fce 0x27f428d83a311d2 0x24244a084cb09c2)))))))) (q (q (q (q (q (q (w 0x12ac26640838022 0x16ec0bc85f30072 0x149c1ef806e8073 0x24b423889550f3e) (w 0x24241d188e90072 0x17cc1f340398a36 0x10dc496863102f2 0x1e7c4ad895508e2)) (q (w 0x15dc1ef85270f42 0x20c01c80651022 0x16ec32b869f0952 0x138c28d83a311d2) (w 0x4448481431092 0xb3450e40399242 0x27f44a084e3105e 0x21240a580111212))) (q (q (w 0x78430b406f8286 0x20e2dd85f310ca 0x3f40d684230921 0x240218047022a) (w 0x185c17586d50332 0x60c0e181e103c6 0xc4434c8083037e 0x11dc014824f0fc6)) (q (w 0x1a426681a90022 0x27c03f85bb0cf6 0x14d458040478296 0x115453a80b50f0e) (w 0x12a402388fb07f6 0x138c037814b105e 0x13340b081431092 0x16ec01c806900fe)))) (q (q (q (w 0x1a7c45880111212 0xe6136807b0cae 0x242401c82c91161 0x281400b40398022) (w 0x22c400889090286 0x248200bc93f04da 0x5c45880390526 0xc4419c8074802f)) (q (w 0xe623b807f049e 0x32200bc26b002d 0x1401b4047817a 0x12a43138702806f) (w 0x22c400b809a80df 0x12fc16c401784d6 0x1ee00d88b480eb 0x228a041c01b1151))) (q (q (w 0x136424b401b8036 0x26e51f815a811f 0x5c51f815b0035 0x1ea04fc26d04d6) (w 0x2fc0b2801704d6 0x45a050c09f0022 0x136426f87bd0ed6 0x275c24a877d0f06)) (q (w 0x6e4041832b0b16 0x37425083fb0a3a 0x5c0508bf304d6 0x27c00880bf02ca) (w 0x20c01a81e68107 0x79c3c680170022 0x18da008c0110106 0x9ac00b8011197e))))) (q (q (q (q (w 0x4613680170432 0x76a00bc3f10455 0x8a45a24083898a 0x5e403481b6813f) (w 0xfa427f809e8143 0x234148409f838a 0x2a7a046c46b01d2 0x442e2816f10da)) (q (w 0x2f661c8788816b 0x2d600880cb0169 0x1e2400884790595 0x4405a8029001e) (w 0xada014c011004a 0x440b7822d120e 0x21b412d82570472 0x32c00787890b8a))) (q (q (w 0xa600880290d3e 0x2d6008823b0181 0xa601485a702b5 0x5fc01d80bb00f9) (w 0x21b442a829f0056 0x175c54f821d10d2 0xae008816f0b8a 0x1540de804b02ad)) (q (w 0x8bc2668221000e 0xf40bd806900a6 0x44116816f0b8a 0x3dc226403b88d6) (w 0x8e412b89eb0c96 0x3ac266822f037a 0x1714473824300ae 0x8b4267803b02de)))) (q (q (q (w 0x44014851b05c2 0x1f402f82208097 0x239c121804b00ab 0x8b430984cf0076) (w 0xb840b785c50052 0x2fc01580110a36 0x215412281c88077 0x133400f81dd031e)) (q (w 0x2152025c01100ae 0x17c108801f0322 0x184c025807d00aa 0x1e2401d404b8022) (w 0x3c458403b85c2 0xee008803b0183 0x115427082c3015d 0x46a064c0dd0942))) (q (q (w 0x21dc09e82530226 0x39c2b081bd007e 0x6ec266801f0986 0xcc034805300aa) (w 0x442e2861302de 0x204438381388067 0x15c073814101fa 0x120c473824300aa)) (q (w 0x5bc309803311d2 0xedc424851b0b8a 0x374250845507f6 0x23ec0648941006e) (w 0xec21785770052 0x30417087890022 0xa43bf40338022 0xcc0088555004a)))))) (q (q (q (q (q (w 0xfe2aa80328077 0x1384116806f1041 0x1ba413784590656 0x90400d88db11fe) (w 0x169c56280bf0052 0x18da00dc01117e6 0x95a029c1650192 0x13340de823901ee)) (q (w 0x239c02a806d00ae 0x169c01485c50c26 0x9bc008803315f6 0x6c5f9805300f6) (w 0x2fc01d803f0cd6 0x6e01985a7158a 0x23ea019c0dd017d 0x6c01488f108fe))) (q (q (w 0xfe00882528077 0x962036c01104ad 0x4412d407b8022 0x33600880ce8183) (w 0x31a05dc0110175 0x4406840c78022 0x346008823a819f 0xa7a069c0110471)) (q (w 0x4412840d78022 0x3c600882b081b7 0x1f7a07bc0111035 0x444ed40f98022) (w 0x40600887ea81ff 0x207a082c0110559 0x4442541078022 0x45600887d68227)))) (q (q (q (w 0x21b208bc01110a9 0x44437411b8022 0x49600883ce8247 0x200209cc01110f1) (w 0x44377413d8022 0x52e008887e8287 0x22220a8c01104a9 0x4444741558022)) (q (w 0x586008889082b7 0x1be20b2c0111125 0x4444b41698022 0x5b6008889e82d7) (w 0xd9a0b8c0111175 0x4405c41778022 0x5ee00888bc8173 0x29a0c1c011117d))) (q (q (w 0x4446540a78022 0x62e00888d2830b 0x23b20ccc01111cd 0x4435e41a58022) (w 0x6de00888fc835b 0x32a0dcc01103a9 0x4448c40cb8022 0x7160088414837f)) (q (w 0x1592012c0110049 0x441ab41d38022 0x76e008888c83ab 0x30a0eec0110c1d) (w 0x4407940c38022 0x786008869a81e7 0x54a100c01106dd 0x4423141538022))))) (q (q (q (w 0x81e00885c48407 0xa9a007c011001d 0x442d642098022 0x10600880408433) (w 0x9a0b9c01102e5 0x4409a40278022 0x8760088612826b 0x4b2110c0110459)) (q (w 0x440ce412d8022 0x8460088210833b 0x6ea086c0110219 0x4444a41bb8022) (w 0x85600882148457 0x8fa0d9c0110365 0x44121422d8022 0x4600882368463))) (w 0x8740ba83ed00a9 0xac0124175840e 0x3c05e80be8057 0xae015803b01ba))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139528367697166352),(2,16979599447),(3,14631420108),(5,139103322218702),(6,614090199279714842849350058170),(7,193),(8,14430150861),(9,140201625485471),(10,948327659004351385512732008535),(11,15101280465),(13,1876065),(14,812120101642985617424204243012),(15,1044926384022028328),(16,123709488275657),(17,1148544913002537000),(18,2064508),(19,9408956473663485435990),(20,1876181),(21,1876092),(25,14362312789),(26,16711950376),(27,1116963632598147137),(28,7859263349284343439400),(29,1876052),(30,118211393167400),(31,12617924772),(32,16845865108),(34,3800484190580992712726),(35,14295408774),(37,139103791513640),(39,812120101569198641129231818822),(40,123709488226439),(41,75263011540662180318470229),(42,8560325168285279633448),(43,9195020328),(45,8523301065852458090536),(46,1044925283235307560),(47,9195003944),(48,15033172055),(49,1148544913673281576),(50,9731907624),(51,9335079439119793856599),(52,13490004008),(53,70126220951342273258922161),(54,11946721428),(55,21270183525942279616123556462634475549),(58,1139547060267884758),(59,9298172445126060310735),(61,103366039732372),(62,9798992004),(63,15638011944),(64,2765583719557177947923874962960457089891409942),(65,139103053717710),(66,16712122408),(67,4422080338314117699579800034803847),(69,16980295809),(70,1108003719524982943),(71,316950433269001831834041638972),(73,71939646520200921903136902),(74,314474553190431071833931915293),(75,9408875425917187055816),(76,117112082866309),(77,16711852072),(78,10404368998033204142103),(79,1148545463832322273),(80,1040455223410761768),(81,12987084341976450654293),(82,1139534415481471191),(83,139104932593728),(84,7748474770410060284051),(87,314474553264218049228617482302),(88,1720445434923302971),(90,14295531667),(91,4722803379867558158358),(92,126112335646474244),(93,1220755),(95,1753174),(96,12617810068),(97,1286293),(98,972894631259349149),(99,1220741),(100,4686004472810408943681),(101,1745045),(102,14295474325),(103,14295408773),(104,1466515),(105,1532083),(107,16980091067),(109,12684927125),(110,8322211925),(113,10671546500),(120,16980091037),(121,120960776315013),(122,67299307011736541624086313707455922207),(123,9999908892),(124,120960776315090),(125,114852675792889671651434541),(127,16644218964),(128,139104999932061),(130,12685000861),(131,14430150852),(132,9408875429215923265736),(133,12483698833),(134,1148513573162688552),(135,136904567349288),(136,623979815212817127169307402387),(137,11946795156),(138,9298023809293376258196),(139,16980091054),(140,801709458786361405),(141,15235055764),(142,127007486189734),(143,1144050657679908961),(144,19608161693956502602547372067463077910),(145,963868737152409734),(146,1148555906574942356),(147,17114800168),(148,124825391341390493196558377),(150,15637487656),(151,31435871780660690543067143),(152,33551455035463848864268334),(153,31133566534276588088115231),(154,11611185192),(155,21270183535847008782439235897457713212),(156,17114833069),(158,140204712845471),(161,139104261480615),(163,316951037030912844700194422806),(165,117109935161501),(167,123625283051928999770120196),(168,12617924756),(169,9335097457920578281661),(170,108314513014918),(172,8265145769249180598430),(173,14429667475),(174,316943179013085347960351522833),(175,940873120095275628976698597436),(176,14295646372),(177,138552828133500),(178,8412688185643932762260),(179,107598678045244540498288645),(180,117108324352147),(181,118211795820677),(182,14765711573),(183,15638241320),(184,16577429652),(185,11074052136),(186,8486533721930549764136),(187,8117526774615044055174),(188,15638257704),(189,136904768659620),(190,11879456808),(191,11879702568),(192,1026915284114505769),(193,16980287645),(194,1148557008100360351),(195,128104984256552),(197,1148557008099860628),(199,96218475716648),(200,127005338427432),(201,127004801294376),(202,126455515504681),(203,97317853143080),(204,9113736533434378551460),(205,1148544913673740328),(206,140204713099469),(207,136353871487108),(208,91820295004200),(209,63145469524914422841368397206182887501),(210,14295728306),(211,792724804889280552),(212,1044931881714384936),(213,1040457423105220809),(214,120960776315027),(215,257522661737848336671320621092),(216,16711876648),(217,140204712845502),(218,1044945626281066536),(219,14295728275),(220,7221260810945623479514783197495300),(221,127554959769640),(222,12483698728),(223,14161313940),(226,7969961830873016991878),(227,972891882211819560),(228,12483674284),(229,1117016417613045964),(231,114852675792878126175232045),(232,107598678058756990325628973),(233,117110606168211),(234,15101288661),(235,3166850113202627131669033295454389267786342420),(236,1143985230362370113),(237,123709823819986),(238,8458081755155572864777765843017796),(239,127557309030589),(240,1148553160078016699),(242,1148544912062472232),(243,15034138720),(246,108203214755541699464142895),(247,10551960975468025602070),(248,123709353992393),(249,1648378493358686257),(251,554662426678370931947808653352),(253,126455716831273),(254,59485508650031222213458178638443257922),(255,574473094970082798192624205956),(256,8191327264457341829268),(257,16577233044),(258,5172640920948331195066187226022046),(259,15369281576),(260,1540243),(261,609136020532996767301737037958),(263,123616576058105324443631633),(264,12617556008),(266,7969952816524252307496),(268,15235252372),(269,1108012517094187048),(270,1343635),(271,76170886951906917381406919),(272,15369216040),(273,631418941572179510276503748808),(274,77078097838970447452274728),(275,56993206157934504951763540400417611842),(276,1148555909259911376),(277,1315075283132653589),(278,1148557009711120599),(279,8560325187527941095464),(280,9076838541687332077608),(281,77077507502624395243356350),(282,1878070867628875802),(288,14227914836),(291,8744747601617900642452),(294,127005338173480),(295,972894631259349032),(305,316951037252296291582309113918),(312,1148557009845149909),(313,9335065933273747882199),(314,9298167925025503092800),(315,1135023664799686749),(319,9298167936027263213632),(321,9372081013107238641757),(324,1032501537083552653159231561788),(326,121510330744989),(333,140203236532443),(343,972895180477939845),(345,13208332683068834390057),(346,8376952117345392167870998744997950),(350,1819512527936544812),(351,1139547059999383758),(361,7727890247903465320234632484626505),(364,139104865665236),(365,70126220906301878401376392),(371,4095636594410358423596),(372,9150598493086475280597),(377,108202919607636519910301769),(392,117112150016204),(401,1026937276964839556),(406,1135034113918247005),(420,963883583378350214),(422,1035945575865442438),(447,15053020595190753755202),(451,609138438975003871660595593416),(453,2596462902913983654075109738758166),(459,1062963875161702575),(463,1040450275608510599),(465,1117015866312695895),(470,1144053407936053374),(475,38689205310397983312461855),(503,4685864854623413854237),(520,981902380739747986),(525,1135037413527888044),(528,314470321470415540720478142508),(536,945824880326294207709865033759),(537,2040033),(538,12617996333166656798742),(548,999917878962077846),(559,139103322087612),(562,136904567431383),(568,846825948168123455144152727574),(574,8560302674480090103944),(575,16711983329),(581,995397782834741403),(591,21270183520990519458982035362702139414),(594,125358553669749),(598,140204712845519),(609,1148554259388268703),(613,1116963634611494999),(614,1044931881580167208),(651,1071984270166769830),(654,67),(657,1531277205459083284),(658,1135037413527748797),(664,9076811512392852226198),(672,15436906723),(674,103367843513966311968006217),(683,1117016417478811854),(688,140200551743647),(714,314466089676631058707153936406),(717,38386083324817990516506040708009361556),(740,123158187999273),(745,17114800329),(752,32039670540121858879045636),(754,314474553264204522484803272752),(759,1648378493358686254),(760,1648386740299874350),(769,9408965512752537133215),(770,986407079945412756),(771,972894631594893445),(776,1032473428561973812063675949092),(784,17046683732),(787,37782510954694210417598493),(789,309517654471344368206515503124),(790,106390195055573522660827209),(829,1148545462221480112),(838,139648648069136),(853,139646433239129),(868,1135030266232430748),(880,174245343444566197243692767160099404300348),(888,1787965337157812228),(890,1823994134176776196),(891,1842008532686258180),(894,1032480683002335215376782622780),(898,14942340130748496445506),(901,21270183520991728495500129383205011473),(902,3547409),(904,1108007568553976006),(905,2924897),(907,3350811),(911,262470492037476332793191841836),(912,3547421),(914,1069618884180896623623756283924),(916,3547423),(917,3219749),(920,3350821),(922,316950432235930103464388100108),(925,14093889002893577404481),(926,14093884498192089227295),(935,1108012517094449353),(938,1040453574143418566),(943,2596388618048038926263045560172592),(944,3547457),(948,3449161),(960,250091696365813772688004620293),(964,16644571177),(966,1843241),(979,3514721),(985,1032474637598514425730978979908),(986,3449189),(992,309521886338924840862033125405),(996,14564368470),(1017,3137889),(1035,31133566511758590756855849),(1038,9298230997419579539653),(1050,1139538264174731440),(1053,1032480683002357733374919475260),(1070,1044958822098567304),(1071,9408974512256620175567),(1075,314474552969101674194794111049),(1077,12544240881519320178708),(1111,2231322579063310946033274303594518),(1115,9150634525732254580777),(1122,314474553190431071833931915324),(1193,3416421),(1197,3416445),(1201,140203706269907),(1203,9335115471769868869780),(1205,287233222348656069942127542292),(1207,3383679),(1216,14563311688),(1218,14563409992),(1221,124825944802264998271033414),(1232,316951037510550711913381756990),(1239,64987179143083960426365063),(1241,3416405),(1259,102762421323925919114084425),(1269,70126147164364328548991125),(1271,968384434159108228),(1275,106390194929469984315351057),(1280,574473094970082794893887996036),(1282,136350045757463),(1283,14564270166),(1308,38388006850631809420886047),(1311,16712015912),(1315,3449175),(1320,2596405950115430896287499799789576),(1333,3514711),(1336,574473094970082794893888102536),(1342,136354877857879),(1346,140204578291884),(1356,124826203092717423957786683),(1365,9408947493956786569375),(1371,316941969755201819257287729174),(1373,9408947493956987871391),(1375,136905708339413),(1376,1139529467276443805),(1378,16712007895),(1393,16711950537),(1395,2535603290470878943056945564057636),(1399,16711950551),(1405,2040039),(1409,9408965512753745215647),(1416,8560302678878136598664),(1442,140204511650014),(1449,9408852906269715513494),(1454,314474553190408551085539557407),(1461,13208332683068834390054),(1493,115457138711704186634248239),(1501,108312969494662),(1503,1148555359436914878),(1515,67962582286406772106685809587392741382),(1518,8523368657784785150088),(1519,136354073288905),(1520,68916741670855888258367620),(1528,564566552341255224669725327508),(1546,8523395679932774531204),(1551,140204712829133),(1555,107599010100150317097787465),(1557,1067478469435760772),(1564,2040023),(1569,2596462902913983667603504901062718),(1574,9335065929974743072916),(1582,2596440612436604691930289309106198),(1599,316950433342788808128879845398),(1610,114852638899398225093468189),(1624,1720444885033271361),(1627,999917878962151559),(1632,14093884498192760496193),(1645,4665484109443757495728421985124487),(1650,118760477474949),(1661,1148545463832068262),(1667,106390194929471083826978833),(1668,255046176938117856474140295190),(1670,12618469214426132832278),(1680,17114800341),(1683,120960574890117),(1689,1148544912062988454),(1694,140204511649982),(1703,126034243351507530727178313),(1719,107598678058758090038738980),(1724,9408965512753544028359),(1753,16644841502),(1755,136350113390724),(1759,16644284446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2f60f3810f122d 0x6644f5864b0a61 0x10c117802902ea 0x87402a8057003e) (w 0xfbc6d9401f840e 0x5d61f9847c821f 0x23a45818a0512d5 0x43c4a081750332)) (q (w 0x2fc41788b1095e 0x2ac05e8035003e 0xfc036827904fa 0x133411781bd01a6) (w 0x88410e805500ae 0x15a400d8029001e 0xec0b782070caa 0x6c2e4401f8056))) (q (q (w 0x7c3c6800f003e 0x244457d8916803f 0x8c200dc01f0036 0x6ac33b878d0052) (w 0x20ba014c465125a 0x27c4a08221021e 0x2fc3c6847f0b26 0x7c496803b0052)) (q (w 0x11fc458801b08fe 0x204200dc01b001e 0x34c0e4401f8292 0xae21988e88053) (w 0x21a01dc00f1145 0x55c0ca81fb0382 0x74a01fc059135e 0x122c0e1827b0302)))) (q (q (q (w 0x16600d816d02b6 0x3ac65b83d3007d 0x5ac1f2805900fa 0xfac0a9403f8022) (w 0x82c321815700f6 0x41c0168003116e 0x12dc041803f17c2 0x6c065840502da)) (q (w 0x17f41f5800c8007 0x45c06b86b302ae 0x101401e8be10422 0x6c0b680830196) (w 0x54c1f5815680b3 0xfc07588b7038a 0x12dc04180590006 0xe00d80cb02da))) (q (q (w 0xf45f0812b0421 0xa3423080cb080a 0x325201ec01b02da 0x6c491882f0ca6) (w 0x21241608430807f 0x199401f87e712de 0x5b424986bf023e 0x1ee3c4803c80b3)) (q (w 0x9403d80591161 0x186c085815680b3 0x1d5406b86b3078a 0xe7c2fa8341038a) (w 0x16456080830006 0x1014065816d08c2 0x1663a780068007 0x23ec48b8003017d))))) (q (q (q (q (w 0x23432181648007 0x11840748ce517c2 0x101406581070022 0x23647d807b8036) (w 0x1e40b98313005d 0x6ec09f814101c6 0x1a403f824f01fa 0x2fa017c0cb08ee)) (q (w 0x1b2001c003011a 0x29c2036c0cf02e6 0x3f405d80c713de 0x6c235807f00d2) (w 0x23639781b880f3 0x133408d806b17b9 0x67c063817300aa 0x1e403f80eb01ca))) (q (q (w 0x353a02ac46b00d2 0x310c29487a10c62 0x154474406b88b6 0x3c40208100813f) (w 0x30c24984a1004a 0x13a46df40bd922e 0x104c04f80bd00d6 0xb0c49186650006)) (q (w 0x1e2435f8917023e 0x104c04f40bd8036 0x23204fc0030f12 0x18443d986f50a8e) (w 0x2cc056804d12a6 0x27dc0ae8a510f42 0x116c251865907be 0x7e4048408d8606)))) (q (q (q (w 0x1f3c03985ef03e6 0xd7c02686f10bc2 0xfe439d8451064a 0x24b44eb86770c62) (w 0x1c344d9896f0ed2 0x1e8c05980ad0b16 0x2343d587a10f3e 0x20441ef89f702ba)) (q (w 0x116c25189330282 0x6c07489230606 0x135c27484e51092 0x20bc251809f00d6) (w 0x199428e8789017a 0x47c00189230586 0xe00d86bf122e 0x13629687f30161))) (q (q (w 0x722001c0031161 0x56c0608281026a 0x1ae108807d0176 0x302001c0031211) (w 0x6dc065807d02e6 0x2360b9807c80e7 0x1c614a80710e69 0x18b2048c1730999)) (q (w 0xa04fcc270e26 0xa3c09b4003801e 0x2fc61c80028163 0x2ce00d89228007) (w 0x101c0768bdf0071 0xe8c0fb80f9035a 0xe6065842f08a6 0x6b4188833900f9)))))) (q (q (q (q (q (w 0x93c69381c701f2 0x1ca45eb40bb88ee 0x22bc0fa818d06fe 0x4cc13183df0f26) (w 0x23a4238832b0b16 0xe42ca83d50176 0x10bc2498499094e 0x14ec28e84cb09c2)) (q (w 0x22c4161882f1266 0x2f6001884901be 0x55c039817d010d 0x12dc0dd83e502a6) (w 0x1fc034824f0106 0x51c22983a30072 0x132c42480df017a 0x22c416181830166))) (q (q (w 0x50440840878006 0xad43cf8d07017b 0x21c01788e90746 0x132c27088b10586) (w 0x9406e88fb0006 0x87c00340878006 0x93c5ef837b018f 0x33e00d807f00d2)) (q (w 0x23a41d18d07003d 0x7e0658605019e 0x25641784a90129 0x1ff400a87a7003e) (w 0xc26584e11982 0x32447d86530d3e 0x2cc33180871162 0xb6c0ab40158006)))) (q (q (q (w 0xbc03480390106 0x5e40c184530746 0x72406981a4805f 0x5e412681bb022e) (w 0xb9c1d98348810f 0x6442fb82130a2e 0x1344d0875f03d6 0x23a41ef8285022e)) (q (w 0x15c034881100e6 0x5e4017808700ce 0x10bc458892d0586 0xc00a84cb09c2) (w 0x37401288fb0036 0xa40a5402f8006 0xa60bc824d0376 0x114c4c08d071021))) (q (q (w 0x104c014801f00ca 0x32c43fe87a7012a 0x132c27088b1125a 0x317200fc69f0006) (w 0x198c026c0af04be 0x324120406789c2 0xc331801f1162 0x54059802f0ca6)) (q (w 0x7e03f81b4802b 0x1ae2017c09b0029 0xf5430e81a90286 0x14b40be80650926) (w 0x1e7c68380010a52 0x18f42298981056a 0x2140d882c3147e 0x58c12088a30116))))) (q (q (q (q (w 0x5401984e1005e 0xd32000c003085e 0x7c50081ff031e 0x80c106810502e6) (w 0x9dc07b85e502a2 0x46403488c50952 0x228c46d86430586 0x114c22a84590d06)) (q (w 0x2bec2708663085e 0x6c51f84a50d3e 0x3546868a00803f 0x30c101816502e6) (w 0x21600d864300d2 0x22e33180c91041 0x21624080850d05 0x8d406f87170139))) (q (q (w 0x108421a837f050e 0xcac2a280fb0bd6 0x23cc47b858b10ce 0x21402988db0482) (w 0x291c3d381a30116 0x1fdc3fc87fd12b6 0x13843318cb10f82 0x129428e86e30d12)) (q (w 0xfec02640538036 0x7c02988a304fe 0x1a7c00184e10cc6 0x540178a3f0dc6) (w 0xc3402c40018002 0x3e4216864b080e 0x7e3c48000802b 0x22ca017c26f0001)))) (q (q (q (w 0x13600f802f014e 0x602029c171157d 0x14c32081e30c0e 0x32c23a8abf02f6) (w 0xdfa029c5b30036 0x13c0b38545029e 0x1d943d88d0914d6 0xacc09481890f8a)) (q (w 0x11642c6853b09c2 0x228443385eb0656 0x194c456889d00a6 0x22a457d88ab0b1a) (w 0xc026802f0036 0x19a000c01f0002 0x1b8c451845507f6 0xbc053827f1166))) (q (q (w 0x6001801f0002 0x200fc64f17c1 0x115447d4001801e 0x40308002805f) (w 0x8bc072808c8003 0x1fc0348079067a 0x119c01083f3038e 0x32c0ea859a8007)) (q (w 0x6c23384050042 0x421989228043 0x14403e404d8036 0x117c1088209000e) (w 0xa027c467014a 0xfa41cb40038142 0x2e08b800b0d66 0x36c028c19f01f9))))))) (q (q (q (q (q (q (w 0x4b40a181a702e6 0x14cc2ee88350c36 0x5fc00582730396 0x119c577804f022e) (w 0x80407784488017 0x3c61c88b0809f 0x1660a6800080a7 0x186000878d0015)) (q (w 0x149406983cd0019 0xfa4108806d009e 0x2fc45f082e9005a 0x5b408380110042) (w 0x3fc47d840503aa 0x8600d84670f1a 0x75c1bf87310455 0x14ec6b78c2703a2))) (q (q (w 0x8aa016c28f0ca6 0x2b9c315872b039a 0x7cc2e78c270f9a 0x13cc276802d0262) (w 0xb8c658873b1756 0x1d84390896f0f6a 0xfc3f887e70fda 0xac01084af0606)) (q (w 0x20bc00182c5051e 0x1e3433289331092 0x147402680590002 0x18401286e50d12) (w 0x2424000814500a6 0xb457780be805b 0x67c60a402d8002 0x13c02f8090809f)))) (q (q (q (w 0xb8c658820d09ae 0x1fc43f3876112de 0x162c257892d007e 0xc162802b0042) (w 0x94372828f1092 0x14c4178467028a 0x1e34026814d0016 0x2bbc01685890002)) (q (w 0x162c46e400b8002 0x242457d8ae3120a 0x4026802d0016 0x30ac1f980ba8017) (w 0x1d4626896701e6 0x8600d80cb08e6 0x5a2016c4af0161 0x11c03e81130222))) (q (q (w 0x2ea01fc06d00e6 0xfcc217802500ea 0x7c406381c6808f 0x13e03f83f303aa) (w 0x1a7c00d846f0f1a 0x23ea023c78d008e 0x43c47d405381ba 0x4023814d105e)) (q (w 0x1662178020808f 0xfe438f83270879 0x291c0ed81ef01f6 0x12c4081872912b6) (w 0x1fdc3fc8493093a 0x2d7451c838b0ffe 0xa3c27880df0e7a 0x20bc01588490586))))) (q (q (q (q (w 0x1a2432986e51266 0x5140a68059004a 0x43c68663009a 0x18600580470a3a) (w 0x115c0a6802d105d 0x1b9447d802b07f6 0x11c03080530d12 0xd4000800b009a)) (q (w 0x13a005c0010f1a 0x22c2015c01b08de 0xd4005802d801e 0x2502000c0010f1a) (w 0x2e00080bf04e2 0xfd433d82bf0175 0x20403f815702fa 0x60c48b882f09c6))) (q (q (w 0x2504424802101be 0x2c2178a7d000a 0x94059856905c2 0x6fc04c40058002) (w 0x307c261400b82e6 0x8600089410316 0x11dc07e800b1b6d 0x2e20980ff00d2)) (q (w 0x6c0d28211003d 0x63c3018cda803f 0x34c09a81c90112 0x5c406080e700ae) (w 0x82023c073034a 0x94209800501fe 0x1b541028006800b 0x8b40d984ad033a)))) (q (q (q (w 0x15a42a082e10cea 0x4f4000801b1282 0x1447d80331282 0x612002c001004a) (w 0x4c04180070a0e 0x142009cc1f0272 0x281c02a80cb02d6 0x1342010c90900d2)) (q (w 0x4401e816d012e 0xb4c0e740258f92 0x7b410b85f10ba2 0x3d417187410fa6) (w 0x14bc0a088490582 0x20440a4882f051e 0x1e843df801d13ee 0x116c0ee875d0ece))) (q (q (w 0x9447d84a10606 0x1ba401088e90b16 0x1a7c28e85690a36 0x24cc05980050ca6) (w 0x433489091282 0x4946bc8006803b 0x19d406580110e22 0xc944c5401189fa)) (q (w 0x3bc20e8b530efa 0x258c08a85e90156 0x8cc111864f07f2 0x23ec18184af00ee) (w 0x23a4084858b0022 0x13f4233882f0006 0x19a400e8917029a 0x15a417089411212)))))) (q (q (q (q (q (w 0x2cc00286530d3e 0xce40aa40038002 0x2ec0e3837d0256 0x1a4302800707ca) (w 0x1fc0668477018a 0x7a420d8246800f 0x10f2008c01b0a4a 0x14dc1fc8a6b09ae)) (q (w 0xbcc2ab8bf10f8a 0x15a453e85e90bf2 0x23a419580171282 0x245a00ec0010036) (w 0xcc403740218056 0x11a012c6e909be 0x1c01740418082 0x11e001814d122e))) (q (q (w 0x6a40e380430699 0x1fc0be83f50d92 0x55c07e842f0072 0x2c22980690196) (w 0x1a7c2b482e10a36 0x8400280470006 0x78201cc0050d3e 0x72420885370da6)) (q (w 0x242fd83850752 0xd34157881d0646 0x71c42f81bb1622 0x1a42a083f300fe) (w 0x44a0869f0036 0x115448b8009828a 0x142b4803911f6 0xe62298003085e)))) (q (q (q (w 0x340c380d302c1 0x5c00e86150c36 0x37c00d81d50ad2 0x51400f88490022) (w 0x115c47d80ff001b 0xe447483a30b16 0x1a7c059853b08a6 0xeda008c003000a)) (q (w 0x1c41784a90c4e 0xc00286e909c6 0x8400588490022 0xb8a003c0050d3e) (w 0xaf43b08a99041e 0x148c03887250efa 0xdfc38286f7015a 0x12841fd870b0f02))) (q (q (w 0x194c374828f011e 0x256c0af883a803b 0xccc09784390f16 0x12841fd853b01c2) (w 0x8400e80bc8043 0x4fc417828f004a 0x1ba425083b71092 0x2cc002853b0a3a)) (q (w 0x44499856914fa 0xc00388fb07f6 0x245c4c280088073 0x15a41a780070072) (w 0x1e001842f000a 0x2dc04f822708e1 0x14ec06f84e318fe 0x162c2b48a7d085e))))) (q (q (q (q (w 0x2600086e911d2 0x1e9c01cc9f70179 0x23c04f81fd0f8a 0x20bc14284a9004a) (w 0x24424813f0082 0x194c29d851d0dd2 0x15a453e842f000a 0x2cc2c580111282)) (q (w 0x32c001800711d2 0x11cc00640098002 0x14ec0658009122e 0x162c00180050d3e) (w 0x26059800711d2 0x275c00c84af0171 0x6bc3df89b310d6 0x4bc06c826116d6))) (q (q (w 0x2447d83fb008a 0x4400388e90b16 0xc00280b30a76 0x47414681768007) (w 0x102405a81a11a66 0x401481e500b6 0x1f4068803e800b 0x1e02f805701c6)) (q (w 0x86c20680a90391 0x8640cf807d026a 0x19cc01382110182 0x406189091282) (w 0x1944fb88108013 0x41437e824d0f42 0x116c1818009050a 0x248c01e8241065a)))) (q (q (q (w 0x24fc374802311d2 0x245c33985f3045a 0x24b44a089090336 0x2600d80010006) (w 0x55c1cf8bbb00b9 0x41c006c21517c2 0x23ec07f807b080a 0x245c0bc845308b6)) (q (w 0x250401188e90336 0x32008c0010036 0x10143e481070196 0x8c0cd817900f6) (w 0x400d89091282 0x64c13c806a801b 0x6ec0d481c9044a 0x135c032817d049a))) (q (q (w 0x1e844fb85291022 0x3412083030dfa 0x20bc14784a90022 0x8b449f86e90012) (w 0x8c2f9891711d2 0x248c17081790336 0x2504001892d0ce6 0x2600d80011212)) (q (w 0x5640918115177d 0x7dc09280870d92 0x1a423b81e5002a 0x2504339800b000a) (w 0x2ada002c0010196 0x33ec424832501be 0x2d41ef81a1027e 0x15c032807d1022)))))))) (q (q (q (q (q (w 0xdc4a0802900be 0x141d188e902f2 0xb84001892d085e 0x2e00080090a36) (w 0xc9409d81930091 0x135c6db806f007e 0x7240698abb00da 0x24fc003824d0376)) (q (w 0xdc33586730026 0xe8c4a085f302f2 0xc496842f000a 0x20bc004851b05c2) (w 0x33ea003c0010016 0x15c0d081970126 0x17cc0bc80870096 0x24fc329849e801b))) (q (q (w 0x212406f84e3001a 0xe8c005882f000e 0x250449182e1000a 0x146c2178003125a) (w 0x6c0008009006e 0x1e841448376800b 0x2f7c37080a3064a 0x2efc555828f09ae)) (q (w 0x4345428561105e 0x19cc034824d0376 0x212449186590cd6 0x10bc01984a1076e) (w 0x9041fd802f006e 0x17cc0bc8009000a 0x44a08003125a 0x1e8401c40078036)))) (q (q (q (w 0x248c47489d71366 0xcc25083b71092 0xfec0178037085e 0x2400180050482) (w 0x7a002c0070036 0x5c01586d903be 0x19cc02c81790be6 0x4940ea84730196)) (q (w 0x2504170814d0196 0x245c0048003125a 0x2172003c001000a 0x30c417400b80d2) (w 0x23a41c381210432 0x34f426b81df0016 0x8a406f82c1168a 0x5c42f881d1092))) (q (q (w 0x5e42f980630536 0x250449686731246 0x90400289170cd6 0x10bc00382d90006) (w 0xe000801b0012 0x1600084130c41 0x20cc012801d0d19 0x1f40188007827e)) (q (w 0x19a449d82110412 0xcc57d89310a76 0xfec1db884d124e 0xa0c35581d911fe) (w 0x28fc5628005075a 0x400180351236 0x24ec00340098036 0xfec1db884d0a76))))) (q (q (q (w 0x76400482850042 0x249c01986690d56 0x23fc56283ad0506 0xd448d8a3f000a) (w 0x40018afb1262 0x28fc56280bf0036 0xc09380030a3a 0x1600788b48007)) (q (w 0x22d2003c0030059 0x40018007024e 0x1e3c48003801e 0x14004c26f0005) (w 0x348401640058002 0xea002c009000a 0x1a002c0050012 0x174c45a400b9872))) (q (w 0x1a7c13a88171142 0x2bec45588a90066 0x2400588a5000e 0x400d8003000a) (w 0x780030f1a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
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
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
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
  intro h27 h28 h60 h76 h80 h81 h91 h120 h122 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3900,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1166 85),(R u57 Z2076 57),Z2850⟩,⟨⟨Z308,Z4033,Z308,Z308⟩,(R u85 Z1487 85),(R u76 Z2269 76),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z619,Z4124,Z619,Z619⟩,Z1724,Z2418,Z3339⟩,⟨(R Z932 u81 81),(R u101 Z1889 101),Z2643,Z3710⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3950,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1219,Z2154,(R u57 Z2914 57)⟩,⟨⟨Z429,Z4067,Z429,Z429⟩,Z1536,Z2341,Z3160⟩,⟨⟨Z678,Z4143,Z678,Z678⟩,Z1762,Z2443,Z3458⟩,⟨(R u28 Z997 28),(R u37 Z1915 37),Z2681,Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3971,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1288,Z2209,(R u121 Z2937 121)⟩,⟨⟨Z495,Z4084,Z495,Z495⟩,(R u27 Z1559 27),Z2369,Z3213⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4166 u60 60),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,Z1808,(R Z2537 u81 81),Z3550⟩,⟨(R u85 Z1060 85),(R u37 Z1971 37),(R u37 (R u21 Z2719 21) 37),Z3787⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4006,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u28 (R u27 Z1349 27) 28),(R u76 Z2253 76),(R u57 Z3010 57)⟩,⟨⟨(R u27 Z532 27),Z4106,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1606,Z2388,Z3263⟩,⟨Z883,Z1842,(R Z2589 u122 122),Z3619⟩,⟨(R u85 Z1106 85),(R Z2034 u56 56),(R u120 Z2795 120),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3907,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1171 85),(R u121 Z2100 121),(R u120 Z2889 120)⟩,⟨⟨Z343,Z4039,Z343,Z343⟩,Z1510,(R u101 Z2304 101),(R u57 Z3106 57)⟩,⟨⟨(R Z643 u5 5),(R Z4130 u60 60),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1729,Z2425,Z3372⟩,⟨(R u27 Z945 27),(R u101 Z1894 101),Z2647,Z3716⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3954,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u120 Z1226 120),(R Z2167 u122 122),(R u57 Z2919 57)⟩,⟨⟨Z455,Z4071,Z455,Z455⟩,Z1541,Z2345,Z3181⟩,⟨⟨(R u80 Z700 80),Z4148,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1771,(R Z2458 u16 16),Z3467⟩,⟨Z1018,(R u101 Z1936 101),(R u120 Z2685 120),Z3763⟩⟩,⟨⟨⟨Z139,(R Z3978 u60 60),Z139,Z139⟩,(R u28 Z1299 28),Z2218,(R u121 Z2941 121)⟩,⟨⟨(R u76 Z500 76),Z4088,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1569,Z2374,Z3235⟩,⟨(R u80 (R u76 Z814 76) 80),Z1813,Z2553,Z3570⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1988 101),(R u101 (R u85 Z2745 85) 101),Z3810⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4017,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u27 Z1367 27),Z2257,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u76 Z545 76),(R Z4111 u60 60),(R u76 Z545 76),(R u76 Z545 76)⟩,(R u80 Z1646 80),Z2392,Z3280⟩,⟨Z901,Z1848,Z2594,Z3654⟩,⟨(R u85 Z1111 85),(R u120 Z2045 120),Z2806,Z3874⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3915 u60 60),Z35,Z35⟩,Z1194,Z2112,(R u120 Z2897 120)⟩,⟨⟨(R Z377 u16 16),Z4043,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1517,Z2325,(R u57 Z3118 57)⟩,⟨⟨Z656,Z4134,Z656,Z656⟩,Z1752,Z2430,Z3412⟩,⟨Z969,(R u101 Z1901 101),Z2663,Z3722⟩⟩,⟨⟨⟨Z88,Z3959,Z88,Z88⟩,(R u57 (R u27 Z1239 27) 57),Z2188,(R u57 Z2924 57)⟩,⟨⟨Z476,(R Z4076 u60 60),Z476,Z476⟩,Z1545,Z2349,Z3192⟩,⟨⟨(R Z748 u16 16),Z4153,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1782,(R u80 Z2468 80),Z3496⟩,⟨Z1031,Z1957,Z2689,Z3775⟩⟩,⟨⟨⟨Z160,Z3983,Z160,Z160⟩,Z1331,Z2222,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z505,(R Z4098 u60 60),Z505,Z505⟩,Z1583,Z2379,Z3253⟩,⟨(R u80 (R u76 Z820 76) 80),Z1819,Z2565,Z3578⟩,⟨(R u21 Z1080 21),(R u101 Z1998 101),Z2771,Z3823⟩⟩,⟨⟨⟨Z261,Z4023,Z261,Z261⟩,Z1447,Z2261,(R u121 Z3028 121)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4115,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,(R u37 (R u1 Z1677 1) 37),Z2401,Z3321⟩,⟨Z922,Z1861,Z2615,Z3663⟩,⟨(R u21 Z1132 21),(R u120 Z2051 120),(R Z2830 u56 56),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3943,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1213,Z2140,(R u120 Z2908 120)⟩,⟨⟨(R u1 Z408 1),Z4048,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1527,Z2333,(R u121 Z3143 121)⟩,⟨⟨(R Z668 u69 69),Z4139,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1756,Z2434,Z3451⟩,⟨(R (R Z988 u81 81) u91 91),(R u37 Z1907 37),Z2677,Z3739⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3964,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 Z1268 121),Z2194,(R u57 Z2928 57)⟩,⟨⟨(R Z480 u12 12),Z4080,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1551,Z2362,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u80 Z757 80),Z4159,(R u80 Z757 80),(R u80 Z757 80)⟩,Z1798,Z2488,Z3524⟩,⟨(R Z1040 u92 92),(R u37 Z1961 37),Z2693,Z3782⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3997,(R u76 Z176 76),(R u76 Z176 76)⟩,(R Z1339 u122 122),Z2228,(R u57 Z2954 57)⟩,⟨⟨(R u27 Z528 27),Z4102,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1595,Z2383,(R Z3259 u128 128)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1827,Z2580,Z3613⟩,⟨(R u21 Z1086 21),Z2020,(R u120 Z2791 120),Z3833⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4027,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1475 85),(R u76 Z2265 76),(R Z3050 u91 91)⟩,⟨⟨(R u76 Z606 76),Z4119,(R u76 Z606 76),(R u76 Z606 76)⟩,(R u101 (R u65 Z1703 65) 101),Z2411,Z3328⟩,⟨Z926,Z1868,Z2630,Z3670⟩,⟨(R u21 Z1145 21),Z2064,(R u120 Z2840 120),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3904,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1168 85),(R u57 Z2080 57),Z2852⟩,⟨⟨Z309,Z4035,Z309,Z309⟩,Z1496,Z2270,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z621,Z4125,Z621,Z621⟩,Z1726,Z2420,Z3341⟩,⟨(R Z934 u81 81),(R u101 Z1890 101),Z2644,Z3712⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3951,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u120 Z1221 120),Z2161,(R u57 Z2915 57)⟩,⟨⟨(R u65 Z437 65),Z4068,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1537,Z2342,Z3166⟩,⟨⟨(R Z694 u16 16),(R Z4145 u60 60),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1763,Z2447,Z3460⟩,⟨(R u28 Z1003 28),(R u101 Z1932 101),Z2682,Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3972,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u28 Z1291 28),Z2213,(R u121 Z2938 121)⟩,⟨⟨(R u76 Z497 76),Z4085,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u27 Z1560 27),Z2371,Z3232⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4167,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,Z1809,Z2541,Z3563⟩,⟨(R u85 Z1062 85),(R u101 Z1985 101),(R u37 (R u21 Z2720 21) 37),Z3789⟩⟩,⟨⟨⟨Z183,(R Z4011 u60 60),Z183,Z183⟩,(R u27 Z1353 27),Z2254,(R u57 Z3011 57)⟩,⟨⟨(R u76 Z539 76),Z4107,(R u76 Z539 76),(R u76 Z539 76)⟩,(R Z1630 u16 16),Z2389,Z3267⟩,⟨Z896,Z1843,(R Z2591 u122 122),Z3620⟩,⟨(R u85 Z1107 85),Z2042,Z2796,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3908,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1180,(R u121 Z2102 121),(R u120 Z2891 120)⟩,⟨⟨Z345,Z4040,Z345,Z345⟩,Z1513,(R u101 Z2311 101),(R u57 Z3111 57)⟩,⟨⟨(R Z644 u5 5),Z4131,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1732,Z2426,Z3390⟩,⟨(R u27 Z954 27),(R u101 Z1895 101),Z2650,Z3718⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3955,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u120 Z1227 120),(R Z2168 u122 122),(R u57 Z2921 57)⟩,⟨⟨Z459,Z4072,Z459,Z459⟩,Z1542,Z2346,Z3182⟩,⟨⟨(R u80 Z713 80),Z4149,(R u80 Z713 80),(R u80 Z713 80)⟩,Z1773,(R Z2459 u16 16),Z3489⟩,⟨Z1019,(R u101 Z1937 101),(R u120 Z2686 120),Z3764⟩⟩,⟨⟨⟨Z141,Z3979,Z141,Z141⟩,Z1313,Z2219,(R u121 Z2942 121)⟩,⟨⟨(R u76 Z501 76),Z4089,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u27 Z1571 27),Z2375,Z3236⟩,⟨(R u80 (R u76 Z815 76) 80),Z1814,Z2562,Z3572⟩,⟨Z1076,(R u101 Z1995 101),(R u101 (R u85 Z2746 85) 101),Z3816⟩⟩,⟨⟨⟨Z190,Z4019,Z190,Z190⟩,(R u28 (R u27 Z1395 27) 28),(R u76 Z2258 76),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u76 Z547 76),Z4112,(R u76 Z547 76),(R u76 Z547 76)⟩,(R (R Z1654 u92 92) u128 128),Z2394,Z3317⟩,⟨Z903,Z1854,Z2598,Z3656⟩,⟨Z1129,(R u120 Z2047 120),Z2823,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3916,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1196,Z2117,(R u120 Z2898 120)⟩,⟨⟨(R Z378 u16 16),Z4044,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1519,Z2329,(R u121 Z3132 121)⟩,⟨⟨Z660,Z4135,Z660,Z660⟩,Z1753,Z2431,Z3415⟩,⟨Z972,(R u101 (R Z1904 u69 69) 101),(R u120 Z2674 120),Z3724⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3960,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1245 57),Z2191,(R u57 Z2925 57)⟩,⟨⟨Z477,Z4077,Z477,Z477⟩,Z1546,Z2356,Z3204⟩,⟨⟨(R Z749 u16 16),(R Z4156 u60 60),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1785,(R u80 Z2470 80),Z3515⟩,⟨(R Z1036 u92 92),Z1958,(R u120 Z2690 120),Z3776⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3987,(R Z165 u12 12),(R Z165 u12 12)⟩,(R (R Z1336 u92 92) u122 122),Z2223,(R u57 Z2951 57)⟩,⟨⟨Z510,Z4099,Z510,Z510⟩,Z1587,Z2380,Z3254⟩,⟨(R u80 (R u76 Z821 76) 80),Z1820,Z2566,Z3579⟩,⟨(R u21 Z1081 21),(R u101 Z1999 101),(R Z2776 u56 56),Z3824⟩⟩,⟨⟨⟨Z262,Z4024,Z262,Z262⟩,(R u21 Z1449 21),(R u76 Z2262 76),(R u121 Z3036 121)⟩,⟨⟨(R u80 (R u76 Z598 76) 80),Z4116,(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,(R u37 (R u1 Z1678 1) 37),Z2402,Z3322⟩,⟨Z923,Z1865,Z2616,Z3665⟩,⟨(R u21 Z1133 21),(R u120 Z2054 120),(R u120 Z2837 120),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3944,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u120 Z1215 120),Z2141,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4049,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1530,Z2336,(R u121 Z3144 121)⟩,⟨⟨(R Z669 u69 69),Z4140,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1758,Z2435,Z3452⟩,⟨Z989,(R u37 Z1908 37),(R u120 Z2678 120),Z3752⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3966,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1271 121),Z2195,(R u57 Z2929 57)⟩,⟨⟨(R u76 Z488 76),Z4081,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1553,Z2365,(R Z3209 u122 122)⟩,⟨⟨(R u80 Z759 80),Z4160,(R u80 Z759 80),(R u80 Z759 80)⟩,Z1799,(R u57 Z2490 57),Z3525⟩,⟨(R Z1041 u92 92),(R u37 Z1962 37),Z2697,Z3783⟩⟩,⟨⟨⟨Z177,Z3999,Z177,Z177⟩,(R (R Z1340 u92 92) u122 122),Z2234,(R u57 Z2955 57)⟩,⟨⟨(R u27 Z529 27),Z4103,(R u27 Z529 27),(R u27 Z529 27)⟩,Z1599,Z2385,(R Z3260 u128 128)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1830,Z2583,Z3614⟩,⟨Z1102,Z2022,(R u120 Z2792 120),Z3835⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4029,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1481 85),Z2266,Z3086⟩,⟨⟨(R u80 (R u76 Z609 76) 80),(R Z4121 u60 60),(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,(R u101 (R u65 Z1704 65) 101),Z2413,Z3329⟩,⟨Z927,Z1869,Z2639,Z3689⟩,⟨(R u85 Z1156 85),(R u57 Z2067 57),(R u120 Z2841 120),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3905,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1169 85),(R u121 Z2093 121),Z2858⟩,⟨⟨(R Z323 u5 5),Z4036,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1500,(R u37 Z2296 37),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z622,Z4126,Z622,Z622⟩,Z1727,Z2421,Z3349⟩,⟨Z936,(R u101 Z1891 101),Z2645,Z3713⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3952,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u120 Z1223 120),(R Z2164 u122 122),(R u57 Z2916 57)⟩,⟨⟨(R u65 Z443 65),Z4069,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1538,Z2343,Z3179⟩,⟨⟨(R Z697 u16 16),Z4146,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1765,Z2456,Z3463⟩,⟨Z1012,(R u101 Z1933 101),Z2683,Z3761⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3973,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1294,Z2214,(R u121 Z2939 121)⟩,⟨⟨(R u76 Z498 76),Z4086,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1563,Z2372,Z3233⟩,⟨(R u80 (R u76 Z810 76) 80),Z1811,Z2547,Z3566⟩,⟨(R u85 Z1064 85),(R u101 Z1986 101),(R u101 (R u85 Z2736 85) 101),Z3791⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4013,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u27 Z1355 27),Z2255,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u76 Z542 76),Z4108,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u80 Z1635 80),Z2390,Z3268⟩,⟨Z898,Z1844,(R Z2592 u122 122),Z3652⟩,⟨(R u85 Z1108 85),(R u120 Z2043 120),Z2797,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3909,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,(R u121 Z2106 121),(R u120 Z2892 120)⟩,⟨⟨(R Z348 u69 69),Z4041,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1515,(R u101 Z2313 101),(R u57 Z3112 57)⟩,⟨⟨Z647,Z4132,Z647,Z647⟩,Z1749,Z2427,Z3399⟩,⟨(R u27 Z956 27),(R u101 Z1896 101),Z2651,Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3956,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u120 Z1228 120),(R Z2169 u122 122),(R u57 Z2922 57)⟩,⟨⟨Z466,Z4073,Z466,Z466⟩,Z1543,Z2347,Z3183⟩,⟨⟨Z724,(R Z4151 u60 60),Z724,Z724⟩,Z1774,(R Z2460 u16 16),Z3491⟩,⟨Z1027,(R u101 Z1939 101),Z2687,Z3769⟩⟩,⟨⟨⟨Z148,Z3980,Z148,Z148⟩,Z1319,Z2220,(R u121 Z2943 121)⟩,⟨⟨Z502,Z4090,Z502,Z502⟩,(R u27 Z1572 27),Z2377,Z3237⟩,⟨(R u80 (R u76 Z816 76) 80),Z1817,Z2563,Z3574⟩,⟨(R u21 Z1077 21),(R u101 Z1996 101),Z2753,Z3820⟩⟩,⟨⟨⟨Z247,Z4020,Z247,Z247⟩,(R u28 (R u27 Z1396 27) 28),(R u76 Z2259 76),(R u121 Z3026 121)⟩,⟨⟨(R Z564 u91 91),Z4113,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u37 (R u1 Z1666 1) 37),Z2398,Z3318⟩,⟨Z904,Z1855,Z2600,Z3658⟩,⟨(R u21 Z1130 21),Z2048,Z2824,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3917,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1204 u56 56),Z2138,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z379 u16 16),Z4045,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1520,Z2330,(R u121 Z3137 121)⟩,⟨⟨(R Z665 u69 69),Z4136,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1754,Z2432,Z3446⟩,⟨(R (R Z984 u81 81) u91 91),Z1905,Z2675,Z3733⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3961,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 (R u27 Z1248 27) 57),Z2192,(R u57 Z2926 57)⟩,⟨⟨Z478,Z4078,Z478,Z478⟩,Z1547,Z2358,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u80 Z751 80),(R Z4157 u60 60),(R u80 Z751 80),(R u80 Z751 80)⟩,Z1796,(R u80 Z2474 80),Z3517⟩,⟨(R Z1037 u92 92),(R u37 Z1959 37),(R u120 Z2691 120),Z3778⟩⟩,⟨⟨⟨Z174,Z3993,Z174,Z174⟩,(R (R Z1337 u92 92) u122 122),Z2224,(R u57 Z2952 57)⟩,⟨⟨Z512,Z4100,Z512,Z512⟩,Z1588,Z2381,Z3257⟩,⟨(R u80 (R u76 Z822 76) 80),Z1821,Z2567,Z3591⟩,⟨(R u21 Z1083 21),Z2011,(R Z2777 u56 56),Z3825⟩⟩,⟨⟨⟨Z264,Z4025,Z264,Z264⟩,(R u21 Z1467 21),Z2263,(R u121 Z3037 121)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4117,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,(R u101 (R u65 Z1692 65) 101),Z2406,Z3325⟩,⟨Z924,Z1866,Z2618,Z3666⟩,⟨(R u21 Z1142 21),(R u120 Z2056 120),(R u120 Z2838 120),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3946,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u120 Z1217 120),Z2142,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4065,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1532,Z2339,(R u121 Z3150 121)⟩,⟨⟨Z671,Z4141,Z671,Z671⟩,Z1760,Z2437,Z3454⟩,⟨Z992,(R u37 Z1912 37),(R u120 Z2679 120),Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3969,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1280 121),Z2196,(R u121 Z2935 121)⟩,⟨⟨(R u76 Z489 76),Z4082,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u27 Z1554 27),Z2366,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z776,Z4161,Z776,Z776⟩,Z1800,Z2511,Z3528⟩,⟨(R u21 Z1044 21),(R u37 Z1969 37),(R u37 (R u21 Z2710 21) 37),Z3784⟩⟩,⟨⟨⟨Z179,Z4001,Z179,Z179⟩,(R u28 (R u27 Z1342 27) 28),Z2251,(R u57 Z2956 57)⟩,⟨⟨Z530,Z4104,Z530,Z530⟩,(R Z1600 u91 91),Z2386,(R Z3261 u128 128)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1839,Z2586,Z3615⟩,⟨(R u85 Z1103 85),Z2026,(R u120 Z2793 120),Z3840⟩⟩,⟨⟨⟨Z300,(R Z4031 u60 60),Z300,Z300⟩,(R u85 Z1482 85),(R u76 Z2267 76),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4122,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,Z1712,Z2414,Z3331⟩,⟨Z929,Z1870,Z2641,Z3707⟩,⟨(R u85 Z1157 85),(R u57 Z2070 57),(R u120 Z2842 120),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3906,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1170 85),(R u121 Z2096 121),(R u120 Z2886 120)⟩,⟨⟨Z333,Z4038,Z333,Z333⟩,Z1504,Z2299,Z3105⟩,⟨⟨(R Z640 u5 5),Z4128,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1728,Z2424,Z3352⟩,⟨(R u27 Z944 27),(R u101 Z1892 101),Z2646,Z3715⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3953,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u120 Z1224 120),(R Z2166 u122 122),(R u57 Z2917 57)⟩,⟨⟨(R u65 Z446 65),Z4070,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1539,Z2344,Z3180⟩,⟨⟨(R u80 Z698 80),Z4147,(R u80 Z698 80),(R u80 Z698 80)⟩,Z1770,(R Z2457 u16 16),Z3465⟩,⟨Z1016,(R u101 Z1934 101),(R u120 Z2684 120),Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3974,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1296,Z2217,(R u121 Z2940 121)⟩,⟨⟨(R u76 Z499 76),Z4087,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u27 Z1566 27),Z2373,Z3234⟩,⟨(R u80 Z813 80),Z1812,Z2548,Z3569⟩,⟨(R u85 Z1066 85),(R u101 Z1987 101),(R u101 (R u85 Z2742 85) 101),Z3792⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4015,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u27 Z1358 27),(R u76 Z2256 76),(R u57 Z3013 57)⟩,⟨⟨(R u76 Z543 76),Z4109,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u80 Z1640 80),Z2391,Z3274⟩,⟨Z899,Z1846,(R Z2593 u122 122),Z3653⟩,⟨(R u85 Z1109 85),Z2044,Z2804,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3913,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1190,(R u121 Z2109 121),(R u120 Z2895 120)⟩,⟨⟨(R Z350 u69 69),Z4042,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1516,(R u101 Z2317 101),(R u57 Z3117 57)⟩,⟨⟨Z650,Z4133,Z650,Z650⟩,Z1750,Z2428,Z3410⟩,⟨Z968,(R u101 Z1898 101),Z2657,Z3721⟩⟩,⟨⟨⟨Z87,(R Z3958 u60 60),Z87,Z87⟩,Z1235,Z2170,(R u57 Z2923 57)⟩,⟨⟨Z469,Z4074,Z469,Z469⟩,Z1544,Z2348,Z3184⟩,⟨⟨(R Z747 u16 16),Z4152,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1775,(R Z2461 u16 16),Z3495⟩,⟨Z1028,(R u101 Z1940 101),Z2688,Z3774⟩⟩,⟨⟨⟨Z154,Z3981,Z154,Z154⟩,Z1322,Z2221,(R u121 Z2944 121)⟩,⟨⟨Z504,(R Z4097 u60 60),Z504,Z504⟩,Z1582,Z2378,Z3251⟩,⟨(R u80 Z819 80),Z1818,Z2564,Z3577⟩,⟨(R u21 Z1078 21),(R u101 Z1997 101),Z2770,Z3821⟩⟩,⟨⟨⟨Z258,Z4022,Z258,Z258⟩,(R u28 (R u27 Z1399 27) 28),Z2260,(R u121 Z3027 121)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4114,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,(R u37 (R u1 Z1672 1) 37),Z2399,Z3319⟩,⟨Z920,Z1859,Z2607,Z3661⟩,⟨(R u21 Z1131 21),(R u120 Z2049 120),(R Z2829 u56 56),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3940,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1205 u56 56),Z2139,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z402,(R Z4047 u60 60),Z402,Z402⟩,Z1521,Z2332,(R u121 Z3138 121)⟩,⟨⟨(R Z666 u69 69),(R Z4138 u60 60),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1755,Z2433,Z3449⟩,⟨(R (R Z986 u81 81) u91 91),(R u37 Z1906 37),Z2676,Z3735⟩⟩,⟨⟨⟨Z113,Z3963,Z113,Z113⟩,(R u57 (R u27 Z1251 27) 57),Z2193,(R u57 Z2927 57)⟩,⟨⟨Z479,Z4079,Z479,Z479⟩,Z1550,Z2361,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u80 Z756 80),Z4158,(R u80 Z756 80),(R u80 Z756 80)⟩,Z1797,(R Z2482 u128 128),Z3521⟩,⟨(R Z1039 u92 92),(R u37 Z1960 37),(R u120 Z2692 120),Z3780⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3995,(R u76 Z175 76),(R u76 Z175 76)⟩,(R (R Z1338 u92 92) u122 122),Z2225,(R u57 Z2953 57)⟩,⟨⟨(R u27 Z524 27),Z4101,(R u27 Z524 27),(R u27 Z524 27)⟩,Z1589,Z2382,(R Z3258 u128 128)⟩,⟨(R u80 Z827 80),Z1824,Z2579,Z3598⟩,⟨(R u21 Z1085 21),Z2016,(R u120 Z2790 120),Z3830⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4026,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1470,(R u76 Z2264 76),(R u121 Z3039 121)⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z4118,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,(R u101 (R u65 Z1698 65) 101),Z2409,Z3327⟩,⟨Z925,Z1867,Z2626,Z3668⟩,⟨(R u21 Z1144 21),Z2059,(R u120 Z2839 120),Z3882⟩⟩⟩,⟨⟨⟨⟨Z61,Z3949,Z61,Z61⟩,(R u120 Z1218 120),Z2143,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4066,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1533,Z2340,Z3158⟩,⟨⟨Z677,Z4142,Z677,Z677⟩,Z1761,Z2441,Z3456⟩,⟨(R u28 Z994 28),(R u37 Z1913 37),(R u120 Z2680 120),Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3970,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1282 u81 81) u91 91),Z2197,(R u121 Z2936 121)⟩,⟨⟨Z491,Z4083,Z491,Z491⟩,(R u27 Z1558 27),Z2367,Z3211⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4165 u60 60),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,Z1801,(R u121 Z2516 121),Z3545⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),(R u37 (R u21 Z2716 21) 37),Z3786⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4003,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u28 (R u27 Z1347 27) 28),Z2252,Z2999⟩,⟨⟨(R u27 Z531 27),Z4105,(R u27 Z531 27),(R u27 Z531 27)⟩,(R Z1605 u91 91),Z2387,(R Z3262 u128 128)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1840,(R Z2588 u122 122),Z3618⟩,⟨(R u85 Z1104 85),Z2029,(R u120 Z2794 120),Z3854⟩⟩,⟨⟨⟨Z305,Z4032,Z305,Z305⟩,(R u85 Z1484 85),(R u76 Z2268 76),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z618,Z4123,Z618,Z618⟩,Z1723,Z2416,Z3337⟩,⟨(R Z930 u81 81),(R u37 (R Z1888 u5 5) 37),Z2642,Z3708⟩,⟨(R u85 Z1159 85),(R u57 Z2074 57),Z2849,Z3886⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
