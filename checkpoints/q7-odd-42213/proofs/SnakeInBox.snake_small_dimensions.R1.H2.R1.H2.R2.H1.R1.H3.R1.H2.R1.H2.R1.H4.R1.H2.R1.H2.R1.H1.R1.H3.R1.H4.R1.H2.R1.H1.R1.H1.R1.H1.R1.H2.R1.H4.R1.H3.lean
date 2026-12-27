import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2695528 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3506545) (lf 548869) (lf 548869)) (lf 10920688686960707141640) (lf 114912455614661) (lf 909419)) (node (node (lf 86321394720901) (lf 100066161770526) (lf 86321394720901) (lf 86321394720901)) (lf 62126769446953) (lf 62127843418185) (lf 2056371)) (node (node (lf 118209782145171) (lf 100067638165556) (lf 118209782145171) (lf 118209782145171)) (lf 12819341499) (lf 16846151899) (lf 3227907)) (node (node (lf 53330676293661) (lf 117661166649416) (lf 53330676293661) (lf 53330676293661)) (lf 12953559217) (lf 1892455) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (lf 1417379) (lf 1925325) (lf 139104127590605)) (node (node (lf 114908697043081) (lf 11275624488) (lf 114908697043081) (lf 114908697043081)) (lf 7084346957107568115856) (lf 114912724066449) (lf 16712130775)) (node (node (lf 50029859676187) (lf 12214362166) (lf 50029859676187) (lf 50029859676187)) (lf 68723839311917) (lf 6510338139) (lf 3522833)) (node (node (lf 1335331) (lf 16643981396) (lf 1335331) (lf 1335331)) (lf 42336097181701) (lf 9076843046387410583718) (lf 3375433))) (node (node (node (lf 2617434119) (lf 117657408552976) (lf 2617434119) (lf 2617434119)) (lf 11879686285) (lf 1679557) (lf 132507191861423)) (node (node (lf 7748434236364146507923) (lf 14362632278) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846776247694688404) (lf 1761367) (lf 2072701)) (node (node (lf 10478020867438799962132) (lf 12885590080) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 103915996946589) (lf 122610245099679) (lf 3309861)) (node (node (lf 125905692598437) (lf 126459138850916) (lf 125905692598437) (lf 125905692598437)) (lf 56630687899719) (lf 62129454227497) (lf 3539285))) (node (node (node (lf 4899020807) (lf 13087506460) (lf 4899020807) (lf 4899020807)) (lf 12819226791) (lf 14027448519) (lf 13577312604388730732592)) (node (node (lf 1237015) (lf 98967321215016) (lf 1237015) (lf 1237015)) (lf 12282405033) (lf 9076770979996205891734) (lf 141304224751857)) (node (node (lf 7010483411371519295630) (lf 15033172035) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 4228309039) (lf 15101272273) (lf 3178801)) (node (node (lf 88859811084653856798556166) (lf 16913358972) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 127008023044231) (lf 128108608430249) (lf 3359079)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (lf 10920940892388331913224) (lf 119311039013061) (lf 2056427)) (node (node (lf 918828892453707908) (lf 109961766567966) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318524493969) (lf 53331750363153) (lf 1126035161941164210)) (node (node (lf 118209782145159) (lf 109963242962996) (lf 118209782145159) (lf 118209782145159)) (lf 16845889723) (lf 16980386011) (lf 3318163)) (node (node (lf 53330676293649) (lf 13422649416) (lf 53330676293649) (lf 53330676293649)) (lf 17248559265) (lf 1612349146718330950) (lf 3473729))) (node (node (node (lf 10000343173) (lf 85771570872336) (lf 10000343173) (lf 10000343173)) (lf 1532079) (lf 1794243) (lf 9298240007368015970476)) (node (node (lf 7674638256168252850316) (lf 12215148598) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550840499) (lf 132506252353737) (lf 16577650871)) (node (node (lf 87421711769747) (lf 117659958689846) (lf 87421711769747) (lf 87421711769747)) (lf 106115557187765) (lf 53332690001951) (lf 3375385)) (node (node (lf 1368227) (lf 126458199326806) (lf 1368227) (lf 1368227)) (lf 55531042021381) (lf 62129454243941) (lf 3490121))) (node (node (node (lf 10134560903) (lf 15771762704) (lf 10134560903) (lf 10134560903)) (lf 15906218149) (lf 1679501) (lf 1080995317913600174)) (node (node (lf 5704425491) (lf 15302156388) (lf 5704425491) (lf 5704425491)) (lf 170428463505446) (lf 188022327394326) (lf 16980599021)) (node (node (lf 10537361549) (lf 126456722931776) (lf 10537361549) (lf 10537361549)) (lf 7084401006900703232156) (lf 1843297) (lf 3375401)) (node (node (lf 125906229436549) (lf 136354743648356) (lf 125906229436549) (lf 125906229436549)) (lf 98530627489893313900199942) (lf 66528037642313) (lf 3473751))) (node (node (node (lf 2751602697) (lf 123155772080156) (lf 2751602697) (lf 2751602697)) (lf 16040452239) (lf 14966972615) (lf 9445818464107210014928)) (node (node (lf 2080563207) (lf 13087604776) (lf 2080563207) (lf 2080563207)) (lf 12953493673) (lf 136904298930391) (lf 141304224686273)) (node (node (lf 8191210140627843072142) (lf 15435874371) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115691307167) (lf 15504023779) (lf 3506485)) (node (lf 127004935774343) (lf 1646665) (lf 136904835899593) (lf 3539303)))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (lf 11342749833) (lf 8560262138234951729288) (lf 110016824881924623630630956)) (node (node (lf 113809185431687) (lf 125354929586206) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849681) (lf 123709085573321) (lf 991285)) (node (node (lf 2214780937) (lf 125356405981236) (lf 2214780937) (lf 2214780937)) (lf 1548349) (lf 15101173917) (lf 3449251)) (node (node (lf 106113677910161) (lf 138551887888456) (lf 106113677910161) (lf 106113677910161)) (lf 581699) (lf 1612349146650951718) (lf 3178821))) (node (node (node (lf 11074117765) (lf 92368640737296) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 5436448837) (lf 62129856897071)) (node (node (lf 1543675923) (lf 1597475) (lf 1543675923) (lf 1543675923)) (lf 12550824083) (lf 8855446076609906966728) (lf 17249018089)) (node (node (lf 102815008776339) (lf 12214689846) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021045) (lf 6376087639) (lf 3490073)) (node (node (lf 29140078370853) (lf 138552827412566) (lf 29140078370853) (lf 29140078370853)) (lf 112713432342661) (lf 66528037642343) (lf 3293515))) (node (node (node (lf 11208351879) (lf 86871887822876) (lf 11208351879) (lf 11208351879)) (lf 1433647) (lf 6376005711) (lf 62129856913457)) (node (node (lf 3556941829) (lf 1335403) (lf 3556941829) (lf 3556941829)) (lf 1396149973036613654) (lf 119311441748119) (lf 16980484285)) (node (node (lf 6936696433977169445004) (lf 136352327729216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4362592315) (lf 193520556818464) (lf 3506473)) (node (node (lf 1368103) (lf 131956831289446) (lf 1368103) (lf 1368103)) (lf 127007486189767) (lf 132506789404901) (lf 3375457))) (node (node (node (lf 79791760605864921497911300) (lf 15771861020) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62125695688745) (lf 14966972559) (lf 9445818464106941382832)) (node (node (lf 5838659591) (lf 123156577386536) (lf 5838659591) (lf 5838659591)) (lf 105565331554472) (lf 136354476007638) (lf 141303956119745)) (node (node (lf 18144022470673) (lf 1597547) (lf 18144022470673) (lf 18144022470673)) (lf 1581121) (lf 125909316706469) (lf 3424567)) (node (lf 127005875298439) (lf 44535120437257) (lf 136905372803241) (lf 3211631)))) (node (node (node (node (lf 873787397950718084) (lf 3416479) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560081976655523119240) (lf 12175328519692063703106) (lf 132507057823949)) (node (node (lf 113811198828687) (lf 131951999451166) (lf 113811198828687) (lf 113811198828687)) (lf 132504104607917) (lf 123709085573265) (lf 827477)) (node (node (lf 153933104447496) (lf 131953475846196) (lf 153933104447496) (lf 153933104447496)) (lf 35738221977645) (lf 138553499271324) (lf 3383707)) (node (node (lf 123705863938193) (lf 15435874388) (lf 123705863938193) (lf 123705863938193)) (lf 1859779) (lf 131407143297191) (lf 3211591))) (node (node (node (lf 7231862348606289805445) (lf 9664225296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4094009381) (lf 14027432133) (lf 7449927727)) (node (node (lf 10403111059) (lf 13423108168) (lf 10403111059) (lf 10403111059)) (lf 1387141674136010772) (lf 14698569875) (lf 16980599003)) (node (node (lf 981886983952621714) (lf 138550679928886) (lf 981886983952621714) (lf 981886983952621714)) (lf 139101174472885) (lf 123710025195679) (lf 3440925)) (node (node (lf 55528088969221) (lf 15772418144) (lf 55528088969221) (lf 55528088969221)) (lf 1026932878448541828) (lf 66527500754985) (lf 3178833))) (node (node (node (lf 13356032135) (lf 98966515908636) (lf 13356032135) (lf 13356032135)) (lf 11879702695) (lf 5302181903) (lf 13577312605488510992432)) (node (node (lf 99516339626131) (lf 16643981347) (lf 99516339626131) (lf 99516339626131)) (lf 12819292311) (lf 118211661586583) (lf 25636487230)) (node (node (lf 122606218076311) (lf 688195) (lf 122606218076311) (lf 122606218076311)) (lf 4362592303) (lf 17248821471) (lf 3244331)) (node (node (lf 56628540153895) (lf 16108052592) (lf 56628540153895) (lf 56628540153895)) (lf 127007083520135) (lf 136905372803303) (lf 3490145))) (node (node (node (lf 756683911430455428) (lf 10603487262) (lf 756683911430455428) (lf 756683911430455428)) (lf 62125695672361) (lf 53331750412361) (lf 2023635)) (node (node (lf 47832446984199) (lf 15771959336) (lf 47832446984199) (lf 47832446984199)) (lf 1531963) (lf 1827035) (lf 3162371)) (node (node (lf 53330676293663) (lf 16644595832) (lf 53330676293663) (lf 53330676293663)) (lf 1441187619047604256) (lf 1062977070778040484) (lf 3391803)) (node (lf 26940786663433) (lf 99135754491495030974873608) (lf 9150634525732254580904) (lf 3408241))))) (node (node (node (node (node (lf 548883) (lf 3539313) (lf 548883) (lf 548883)) (lf 10920940892388331929636) (lf 119310502125765) (lf 1941739)) (node (node (lf 112709673787525) (lf 105563719991326) (lf 112709673787525) (lf 112709673787525)) (lf 62125695639569) (lf 62128917192781) (lf 1859795)) (node (node (lf 100615985488007) (lf 105565196386356) (lf 100615985488007) (lf 100615985488007)) (lf 16845873339) (lf 14967070875) (lf 3252619)) (node (node (lf 4362346513) (lf 123158724870216) (lf 4362346513) (lf 4362346513)) (lf 12953559201) (lf 61029942616103) (lf 3375425))) (node (node (node (lf 4630683653) (lf 3473791) (lf 4630683653) (lf 4630683653)) (lf 1532077) (lf 1695939) (lf 139104127590573)) (node (node (lf 6493974569610265067656) (lf 12080021539) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8855301943827497320616) (lf 132506252353741) (lf 16712130743)) (node (node (lf 10404368998033204142098) (lf 13087719478) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723839311901) (lf 53332690034719) (lf 3277077)) (node (node (lf 303139) (lf 16912449620) (lf 303139) (lf 303139)) (lf 55531042054213) (lf 9076870068535266164902) (lf 3408201))) (node (node (node (lf 4764917767) (lf 123154966773776) (lf 4764917767) (lf 4764917767)) (lf 15906250925) (lf 15906480325) (lf 131407143362735)) (node (node (lf 1220629) (lf 15033172003) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 52232641372183) (lf 8389500989)) (node (node (lf 10478020867438799912972) (lf 117660629778496) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 139100905971885) (lf 122609976598687) (lf 3326245)) (node (node (lf 125906229469349) (lf 15301697636) (lf 125906229469349) (lf 125906229469349)) (lf 47833655336967) (lf 66527500738633) (lf 3359063))) (node (node (node (lf 1140924421) (lf 109961632350236) (lf 1140924421) (lf 1140924421)) (lf 11745419407) (lf 14966989007) (lf 141303419363565)) (node (node (lf 2080563219) (lf 100066832859176) (lf 2080563219) (lf 2080563219)) (lf 16711606453) (lf 9076798002144061472918) (lf 141304224751841)) (node (node (lf 8191075032088930599054) (lf 15033983072) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 4228309023) (lf 17248821465) (lf 3375413)) (node (node (lf 88859811120685952352403462) (lf 136355548954736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 7896134315035445444742) (lf 136905372803301) (lf 3424615)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (lf 11342766245) (lf 8560262142083443769540) (lf 1941613)) (node (node (lf 1171471) (lf 10603888670) (lf 1171471) (lf 1171471)) (lf 132503030849705) (lf 62127843385361) (lf 1024121)) (node (node (lf 819742003734659206) (lf 12080283700) (lf 819742003734659206) (lf 819742003734659206)) (lf 12550824091) (lf 15101288605) (lf 3326211)) (node (node (lf 88521357631633) (lf 15772221512) (lf 88521357631633) (lf 88521357631633)) (lf 9445602264933595480224) (lf 1612349146718330918) (lf 3506497))) (node (node (node (lf 11074084997) (lf 86871082516496) (lf 11074084997) (lf 11074084997)) (lf 1925295) (lf 1925339) (lf 9298226494919463764140)) (node (node (lf 7674638256168252850312) (lf 12885426211) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12148170899) (lf 123709085524113) (lf 2039929)) (node (node (lf 102815008792731) (lf 123157516910646) (lf 102815008792731) (lf 102815008792731)) (lf 106115557187741) (lf 6510338127) (lf 3408153)) (node (node (lf 1466531) (lf 15772336214) (lf 1466531) (lf 1466531)) (lf 97926681079912863791333380) (lf 66527500755045) (lf 3539273))) (node (node (node (lf 11208302727) (lf 131951059927056) (lf 11208302727) (lf 11208302727)) (lf 15906349229) (lf 15906480269) (lf 1076488969238724782)) (node (node (lf 1946329093) (lf 15435874339) (lf 1946329093) (lf 1946329093)) (lf 170428463505430) (lf 1540282755446259734) (lf 139105067180221)) (node (node (lf 12684861595) (lf 12885778496) (lf 12684861595) (lf 12684861595)) (lf 9298023808194401632412) (lf 53332689952801) (lf 3408169)) (node (node (lf 6641602578041397330052) (lf 138553766936676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 98531217785703672605851654) (lf 66528037642281) (lf 3490135))) (node (node (node (lf 4899086345) (lf 125354795368476) (lf 4899086345) (lf 4899086345)) (lf 8781505959783715618958) (lf 16040714439) (lf 9445818464107210014896)) (node (node (lf 3691241495) (lf 109962437656616) (lf 3691241495) (lf 3691241495)) (lf 16711688373) (lf 136903762043081) (lf 141304224555201)) (node (node (lf 8191210140077751713934) (lf 15436636262) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 105015911309471) (lf 1876069) (lf 3522869)) (node (lf 100617059360903) (lf 44535120453701) (lf 136904835899561) (lf 3178861)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (lf 11879653513) (lf 8560262142083443769480) (lf 110016824881924623630434348)) (node (node (lf 96217938927759) (lf 126454441230366) (lf 96217938927759) (lf 96217938927759)) (lf 97318390276241) (lf 132505178595529) (lf 1024101)) (node (node (lf 2214764553) (lf 126455917625396) (lf 2214764553) (lf 2214764553)) (lf 35738222026805) (lf 16980385949) (lf 3482023)) (node (node (lf 123705863954577) (lf 14362001492) (lf 123705863954577) (lf 123705863954577)) (lf 1614019) (lf 131407277777063) (lf 3227973))) (node (node (node (lf 13221601413) (lf 98965710602256) (lf 13221601413) (lf 13221601413)) (lf 3288703013) (lf 7315529805) (lf 7584211023)) (node (node (lf 1812127763) (lf 1335363) (lf 1812127763) (lf 1812127763)) (lf 6863008549520194945170) (lf 8265082710607389065360) (lf 17249018073)) (node (node (lf 981871590655615122) (lf 15772074038) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021021) (lf 6376054863) (lf 3522841)) (node (node (lf 55528357437477) (lf 125359358771296) (lf 55528357437477) (lf 55528357437477)) (lf 125907571875973) (lf 62129454243913) (lf 3342667))) (node (node (node (lf 13355835527) (lf 10469269532) (lf 13355835527) (lf 13355835527)) (lf 3288719399) (lf 7449747535) (lf 62129856716849)) (node (node (lf 5704425477) (lf 1925283) (lf 5704425477) (lf 5704425477)) (lf 12282388647) (lf 122610110881991) (lf 1153060609606910140)) (node (node (lf 1302559) (lf 138551351017536) (lf 1302559) (lf 1302559)) (lf 35738356211759) (lf 1585320401457250336) (lf 3522857)) (node (node (lf 30239724216359) (lf 136354877866086) (lf 30239724216359) (lf 30239724216359)) (lf 113812943986823) (lf 136904835916005) (lf 3408225))) (node (node (node (lf 110510650499207) (lf 131951865233436) (lf 110510650499207) (lf 110510650499207)) (lf 35737416622097) (lf 16040714383) (lf 9445818463007429755056)) (node (node (lf 5838921751) (lf 125355600674856) (lf 5838921751) (lf 5838921751)) (lf 136351657132200) (lf 136354006221000) (lf 141303419248833)) (node (node (lf 2214846481) (lf 16107044931) (lf 2214846481) (lf 2214846481)) (lf 11806208975238779502624) (lf 130307766132933) (lf 3473719)) (node (lf 6715398561535624495238) (lf 57729259970569) (lf 132506789159081) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (lf 385069) (lf 1695949) (lf 132507057823917)) (node (node (lf 927837191354310790) (lf 136350046027806) (lf 927837191354310790) (lf 927837191354310790)) (lf 132503030833297) (lf 132505178595473) (lf 827445)) (node (node (lf 153933775552520) (lf 136351522422836) (lf 153933775552520) (lf 153933775552520)) (lf 35738221977629) (lf 138553499156636) (lf 3178761)) (node (node (lf 123708011454621) (lf 876628) (lf 123708011454621) (lf 123708011454621)) (lf 1613893) (lf 9076870068535266394310) (lf 3227975))) (node (node (node (lf 1543577607) (lf 13087408144) (lf 1543577607) (lf 1543577607)) (lf 7315365933) (lf 1712333) (lf 110620845065368920025317422)) (node (node (lf 14161207443) (lf 688163) (lf 14161207443) (lf 14161207443)) (lf 12148170917) (lf 981902380672499858) (lf 16980598971)) (node (node (lf 1286173) (lf 12885450816) (lf 1286173) (lf 1286173)) (lf 106115557073053) (lf 123710025162959) (lf 3490079)) (node (node (lf 88255274378863047984037892) (lf 131956428636256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1630279) (lf 57731273269289) (lf 3375445))) (node (node (node (lf 7305658333200028598407) (lf 100066027552796) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819243183) (lf 7449862223) (lf 111225344864161882050265136)) (node (node (lf 99516339626117) (lf 16644333688) (lf 99516339626117) (lf 99516339626117)) (lf 12282290327) (lf 9076798002144061571270) (lf 25636356158)) (node (node (lf 105014032031887) (lf 1597524) (lf 105014032031887) (lf 105014032031887)) (lf 4362592287) (lf 15101321377) (lf 3260715)) (node (node (lf 56627600613383) (lf 16643981419) (lf 56627600613383) (lf 56627600613383)) (lf 127008023109831) (lf 132506789404873) (lf 3514795))) (node (node (node (lf 900812293645844612) (lf 10940039198) (lf 900812293645844612) (lf 900812293645844612)) (lf 35737416605713) (lf 62127843434569) (lf 2023603)) (node (node (lf 84023517546408279781031942) (lf 131952670539816) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4228358203) (lf 1794259) (lf 3187075)) (node (node (lf 2214830097) (lf 16912449603) (lf 2214830097) (lf 2214830097)) (lf 1441187618913386528) (lf 1044961022799544484) (lf 3244349)) (node (lf 57727649128487) (lf 12101532526851584983048) (lf 9150666052579047833768) (lf 3441009))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940888539839889416) (lf 119311039013063) (lf 1958123)) (node (node (lf 95118293082253) (lf 10603749406) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446929) (lf 53331750395921) (lf 1859763)) (node (node (lf 118208171532423) (lf 12080144436) (lf 118208171532423) (lf 118208171532423)) (lf 12819325107) (lf 14698569883) (lf 3260675)) (node (node (lf 6509830161) (lf 125357748158536) (lf 6509830161) (lf 6509830161)) (lf 12953460897) (lf 57731273252903) (lf 3408193))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (lf 1925293) (lf 1794255) (lf 130307497500845)) (node (node (lf 7674566190327676371080) (lf 12080930868) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8855234388183685070992) (lf 123709085556881) (lf 16577781975)) (node (node (lf 10404369013426366930962) (lf 109963377180726) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 95509714816837451367415836) (lf 53332690001999) (lf 3293461)) (node (node (lf 319523) (lf 123159664394326) (lf 319523) (lf 319523)) (lf 46734143692805) (lf 9076870067985174806694) (lf 3424585))) (node (node (node (lf 4765048839) (lf 125353990062096) (lf 4765048839) (lf 4765048839)) (lf 12684992677) (lf 13758931085) (lf 1080995317913796814)) (node (node (lf 1946329107) (lf 15033720928) (lf 1946329107) (lf 1946329107)) (lf 34638307581975) (lf 188022797295686) (lf 208915598770236)) (node (node (lf 10537361557) (lf 123158187999296) (lf 10537361557) (lf 10537361557)) (lf 139100905971869) (lf 1008928926708973774) (lf 3309863)) (node (node (lf 125905424130181) (lf 15772450916) (lf 125905424130181) (lf 125905424130181)) (lf 56629748359175) (lf 66527500738601) (lf 3408215))) (node (node (node (lf 2751537157) (lf 10469670940) (lf 2751537157) (lf 2751537157)) (lf 16040452263) (lf 16040730831) (lf 141303419363537)) (node (node (lf 3691175955) (lf 105564391079976) (lf 3691175955) (lf 3691175955)) (lf 16711688375) (lf 9076798001593970114710) (lf 141304224751809)) (node (node (lf 8191210140627843104918) (lf 15301640259) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405471) (lf 15101272225) (lf 3391797)) (node (node (lf 127005338443943) (lf 138554572243056) (lf 127005338443943) (lf 127005338443943)) (lf 8486430125394151096454) (lf 132506789388489) (lf 3457383)))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (lf 11879653543) (lf 7969930299079227113608) (lf 68727060930661)) (node (node (lf 9961593105864873598982) (lf 117658348077086) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 106114751783057) (lf 62128917192721) (lf 991333)) (node (node (lf 2214780949) (lf 117659824472116) (lf 2214780949) (lf 2214780949)) (lf 16845856923) (lf 16980336797) (lf 3350935)) (node (node (lf 106113677910173) (lf 131954818023496) (lf 106113677910173) (lf 106113677910173)) (lf 1597507) (lf 1612345848116068390) (lf 3522881))) (node (node (node (lf 13221568645) (lf 9663963152) (lf 13221568645) (lf 13221568645)) (lf 1925307) (lf 1053962173398220994) (lf 1957999)) (node (node (lf 7674638256168252833928) (lf 12886237248) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550856883) (lf 132505178546321) (lf 25233924200)) (node (node (lf 120407194837147) (lf 125356540198966) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472891) (lf 53332689936415) (lf 3424537)) (node (node (lf 1859747) (lf 131955757547606) (lf 1859747) (lf 1859747)) (lf 97926681115943859833552900) (lf 57731273498697) (lf 3162443))) (node (node (node (lf 13355786375) (lf 136349106503696) (lf 13355786375) (lf 13355786375)) (lf 15906218125) (lf 1695823) (lf 1974385)) (node (node (lf 3557007381) (lf 15436374118) (lf 3557007381) (lf 3557007381)) (lf 170427993604118) (lf 1540282755446259734) (lf 17249050861)) (node (node (lf 10537312397) (lf 15772155968) (lf 10537312397) (lf 10537312397)) (lf 1564735) (lf 193520556818512) (lf 3424553)) (node (node (lf 8412526040113757855906) (lf 15435915366) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 98531217821735768159698950) (lf 62129453998121) (lf 3539287))) (node (node (node (lf 40134926016521) (lf 126454307012636) (lf 40134926016521) (lf 40134926016521)) (lf 1450033) (lf 13893165199) (lf 8892402629997261095088)) (node (node (lf 5838725143) (lf 11274977320) (lf 5838725143) (lf 5838725143)) (lf 16711590057) (lf 136904298930377) (lf 141303956250849)) (node (node (lf 1318945) (lf 876611) (lf 1318945) (lf 1318945)) (lf 105015642808479) (lf 59930162274341) (lf 3359031)) (node (lf 127005875364007) (lf 44535120453641) (lf 128108474212521) (lf 3309933)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (lf 15637815465) (lf 8560262142083443753096) (lf 110016824868412175078228012)) (node (node (lf 113810124972175) (lf 10604077086) (lf 113810124972175) (lf 113810124972175)) (lf 132503030833321) (lf 114912858284177) (lf 1024085)) (node (node (lf 1261025489326342152) (lf 12080472116) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 35738222026781) (lf 16980222109) (lf 3514795)) (node (node (lf 123708011454623) (lf 15033172052) (lf 123708011454623) (lf 123708011454623)) (lf 1630403) (lf 128108608413863) (lf 3293509))) (node (node (node (lf 13221666949) (lf 100065222246416) (lf 13221666949) (lf 13221666949)) (lf 4094042157) (lf 5436448781) (lf 7584210991)) (node (node (lf 10134659219) (lf 1597603) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 14698602707) (lf 16712016089)) (node (node (lf 981886983952629915) (lf 131953610063926) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557138605) (lf 6376054815) (lf 3244315)) (node (node (lf 29139809902597) (lf 126458870415456) (lf 29139809902597) (lf 29139809902597)) (lf 125907840311429) (lf 62129454243881) (lf 3391821))) (node (node (node (lf 11208417415) (lf 10940022812) (lf 11208417415) (lf 11208417415)) (lf 4228259887) (lf 6375989319) (lf 62129454063665)) (node (node (lf 5704687637) (lf 16107044899) (lf 5704687637) (lf 5704687637)) (lf 12282388631) (lf 119311441649815) (lf 7449862207)) (node (node (lf 86441664369572614550798358) (lf 13422362691) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356211743) (lf 193520556703776) (lf 3162411)) (node (node (lf 56628003282983) (lf 138553901154406) (lf 56628003282983) (lf 56628003282983)) (lf 127008023060679) (lf 128108608659657) (lf 3440993))) (node (node (node (lf 110510650499205) (lf 136349911810076) (lf 110510650499205) (lf 110510650499205)) (lf 62126769446959) (lf 8781650092566125265038) (lf 2056439)) (node (node (lf 47832446984211) (lf 126455112319016) (lf 47832446984211) (lf 47832446984211)) (lf 136352328237224) (lf 136354476007624) (lf 1157563659344281792)) (node (node (lf 4362346527) (lf 16107724912) (lf 4362346527) (lf 4362346527)) (lf 1441187619047702576) (lf 130307766132901) (lf 3506487)) (node (lf 8486285992611741450374) (lf 12101532530700077023300) (lf 136904835670185) (lf 3309935)))) (node (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (lf 10994736881380318609442) (lf 1679555) (lf 139104396091597)) (node (node (lf 1187857) (lf 138549069316126) (lf 1187857) (lf 1187857)) (lf 132503030800529) (lf 123709085556937) (lf 696373)) (node (node (lf 153933775536136) (lf 138550545711156) (lf 153933775536136) (lf 153933775536136)) (lf 68723839311925) (lf 1826911) (lf 3211535)) (node (node (lf 123708011454609) (lf 1925204) (lf 123708011454609) (lf 123708011454609)) (lf 46734412161093) (lf 9076870068535266394278) (lf 3293511))) (node (node (node (lf 2617319431) (lf 109960827043856) (lf 2617319431) (lf 2617319431)) (lf 11879686309) (lf 15906513101) (lf 132507192058063)) (node (node (lf 12013756563) (lf 1335380) (lf 12013756563) (lf 12013756563)) (lf 12685058213) (lf 5704818709) (lf 16846119099)) (node (node (lf 33537050976269) (lf 13087801408) (lf 33537050976269) (lf 33537050976269)) (lf 139101174472877) (lf 123710025162911) (lf 3178789)) (node (node (lf 88255274414894044026257412) (lf 136354475212896) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 47834058006599) (lf 66528037642341) (lf 3391829))) (node (node (node (lf 1122313) (lf 105563585773596) (lf 1122313) (lf 1122313)) (lf 11879702671) (lf 6375989263) (lf 13577312605488510795824)) (node (node (lf 85771907383428) (lf 16912449571) (lf 85771907383428) (lf 85771907383428)) (lf 9076653868811560468630) (lf 8191327264458147414166) (lf 210014103650366)) (node (node (lf 105014031999119) (lf 14362001475) (lf 105014031999119) (lf 105014031999119)) (lf 4228341815) (lf 141302345490641) (lf 3309867)) (node (node (lf 56628540203047) (lf 16644923512) (lf 56628540203047) (lf 56628540203047)) (lf 118211393151111) (lf 136904835915977) (lf 3539297))) (node (node (node (lf 24740957921293) (lf 92369580261406) (lf 24740957921293) (lf 24740957921293)) (lf 62126769446957) (lf 62128917192783) (lf 2056419)) (node (node (lf 100615985488019) (lf 136350717116456) (lf 100615985488019) (lf 100615985488019)) (lf 4094124059) (lf 2056411) (lf 3195139)) (node (node (lf 4362346525) (lf 16913031292) (lf 4362346525) (lf 4362346525)) (lf 12953575601) (lf 1062975421309026468) (lf 3277117)) (node (lf 26940786647049) (lf 12101532530700077023240) (lf 1925227) (lf 3457393))))) (node (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (lf 10920940892388331929608) (lf 128107668906183) (lf 1925347)) (node (node (lf 112710479126669) (lf 13087522846) (lf 112710479126669) (lf 112710479126669)) (lf 91882494582086001678942224) (lf 62128917192777) (lf 1728691)) (node (node (lf 118209782210711) (lf 13087703092) (lf 118209782210711) (lf 118209782210711)) (lf 12819325083) (lf 16846119067) (lf 3293443)) (node (node (lf 6510092321) (lf 126457259802696) (lf 6510092321) (lf 6510092321)) (lf 17248559281) (lf 61029808136231) (lf 3440961))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (lf 1433763) (lf 1925327) (lf 8855504637150434525356)) (node (node (lf 7674638247921714299016) (lf 12214255651) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12282405043) (lf 132505178579089) (lf 16577781943)) (node (node (lf 10404369013426501148690) (lf 12214501430) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 95509714830349899516968988) (lf 6510338135) (lf 3277079)) (node (node (lf 1351843) (lf 125358687682646) (lf 1351843) (lf 1351843)) (lf 55530236715013) (lf 1908841) (lf 3457353))) (node (node (node (lf 9597689991) (lf 9664552976) (lf 9597689991) (lf 9597689991)) (lf 11611185293) (lf 1941709) (lf 1080995317913796782)) (node (node (lf 3556941843) (lf 15301640227) (lf 3556941843) (lf 3556941843)) (lf 1396149973036613654) (lf 188022797295638) (lf 141304224768237)) (node (node (lf 103914386186381) (lf 125357211287616) (lf 103914386186381) (lf 103914386186381)) (lf 139100905906333) (lf 1008928926708908190) (lf 3326247)) (node (node (lf 125906229502117) (lf 131956697071716) (lf 125906229502117) (lf 125906229502117)) (lf 56630687883271) (lf 57731139051561) (lf 3424599))) (node (node (node (lf 4899020805) (lf 117658213859356) (lf 4899020805) (lf 4899020805)) (lf 16040583343) (lf 14027448463) (lf 141303419347153)) (node (node (lf 5838659603) (lf 11274838056) (lf 5838659603) (lf 5838659603)) (lf 16711606441) (lf 123709622509769) (lf 141304224686305)) (node (node (lf 8191210140627843104910) (lf 15302418532) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115691372703) (lf 9445746397715736690848) (lf 3473717)) (node (node (lf 127005875314855) (lf 138555109113976) (lf 127005875314855) (lf 127005875314855)) (lf 8486466157489704943750) (lf 132506789388457) (lf 3506535)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (lf 11342766217) (lf 8560226109437932765320) (lf 62129722662989)) (node (node (lf 87420906365063) (lf 123155906297886) (lf 87420906365063) (lf 87420906365063)) (lf 132504104607919) (lf 101553901283135817486237712) (lf 991317)) (node (node (lf 1543675913) (lf 123157382692916) (lf 1543675913) (lf 1543675913)) (lf 9224227824150620029082) (lf 16980385997) (lf 3416479)) (node (node (lf 123705863954589) (lf 136352864600136) (lf 123705863954589) (lf 123705863954589)) (lf 565315) (lf 13208364209916567142438) (lf 3547567))) (node (node (node (lf 10000375941) (lf 10939924496) (lf 10000375941) (lf 10000375941)) (lf 1053944579064430754) (lf 1679437) (lf 7584211047)) (node (node (lf 1204243) (lf 548899) (lf 1204243) (lf 1204243)) (lf 12282388627) (lf 132506252353681) (lf 17249018103)) (node (node (lf 102814874558611) (lf 126456051843126) (lf 102814874558611) (lf 102814874558611)) (lf 103916399665309) (lf 6510338079) (lf 3473689)) (node (node (lf 1351717) (lf 136353804124246) (lf 1351717) (lf 1351717)) (lf 125907840344261) (lf 57731273498665) (lf 3244363))) (node (node (node (lf 10134610055) (lf 138548129792016) (lf 10134610055) (lf 10134610055)) (lf 8707709976289488437388) (lf 5436465223) (lf 62129856913489)) (node (node (lf 5704491029) (lf 1925155) (lf 5704491029) (lf 5704491029)) (lf 1396149973036613654) (lf 119311441748167) (lf 17249050813)) (node (node (lf 12684861581) (lf 131954281152576) (lf 12684861581) (lf 12684861581)) (lf 35738356244535) (lf 1585320401457250336) (lf 3457321)) (node (node (lf 8412490009117514285188) (lf 15772467302) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 118211393167559) (lf 66527500509225) (lf 3318163))) (node (node (node (lf 4899282953) (lf 10469859356) (lf 4899282953) (lf 4899282953)) (lf 35737416622121) (lf 16040845519) (lf 9445818464107209818288)) (node (node (lf 3691175943) (lf 117659019165736) (lf 3691175943) (lf 3691175943)) (lf 16711688361) (lf 123159866687688) (lf 141303956250817)) (node (node (lf 2214846493) (lf 1925187) (lf 2214846493) (lf 2214846493)) (lf 864796144299327662) (lf 13134568226422339960868) (lf 3408183)) (node (lf 127005338427527) (lf 57729796874309) (lf 136905372803273) (lf 3342701)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (lf 15637749897) (lf 647245) (lf 139104396091621)) (node (node (lf 113811198713999) (lf 15771877406) (lf 113811198713999) (lf 113811198713999)) (lf 106114751766673) (lf 132506252353743) (lf 1024053)) (node (node (lf 153933775552532) (lf 15772057652) (lf 153933775552532) (lf 153933775552532)) (lf 68723839311931) (lf 123159933714588) (lf 3547567)) (node (node (lf 106113677893777) (lf 15301640276) (lf 106113677893777) (lf 106113677893777)) (lf 1728707) (lf 127008828350631) (lf 3342661))) (node (node (node (lf 13221798021) (lf 105562780467216) (lf 13221798021) (lf 13221798021)) (lf 7315267629) (lf 12249124497688531337228) (lf 7449927759)) (node (node (lf 10403094675) (lf 13422362659) (lf 10403094675) (lf 10403094675)) (lf 33538661720085) (lf 14430134419) (lf 1153058410315186392)) (node (node (lf 981886983818403986) (lf 136351656640566) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557138589) (lf 123710025195735) (lf 3326235)) (node (node (lf 55528894308389) (lf 15033262176) (lf 55528894308389) (lf 55528894308389)) (lf 918844288368394372) (lf 66527500755017) (lf 3359055))) (node (node (node (lf 13355901063) (lf 92369446043676) (lf 13355901063) (lf 13355901063)) (lf 7449485359) (lf 7449731143) (lf 13577312605488510992464)) (node (node (lf 83418980840616371454885892) (lf 16107462768) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819292327) (lf 135804250415255) (lf 25636487262)) (node (node (lf 122606352326799) (lf 13423370312) (lf 122606352326799) (lf 122606352326799)) (lf 4362592311) (lf 15101321433) (lf 3195179)) (node (node (lf 30239321546759) (lf 16107044971) (lf 30239321546759) (lf 30239321546759)) (lf 118210990497927) (lf 128108608659625) (lf 3473761))) (node (node (node (lf 110512261177481) (lf 138548935098396) (lf 110512261177481) (lf 110512261177481)) (lf 35737416605737) (lf 1712209) (lf 2023651)) (node (node (lf 47832447049751) (lf 11275165736) (lf 47832447049751) (lf 47832447049751)) (lf 136352328220840) (lf 1794139) (lf 1157563658807279808)) (node (node (lf 6509830175) (lf 16643981379) (lf 6509830175) (lf 6509830175)) (lf 1441187619047702560) (lf 1062977070778040516) (lf 3522871)) (node (lf 1384489) (lf 12101424440460528091144) (lf 8855486620552901755048) (lf 3375473)))) (node (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (lf 1433773) (lf 1794253) (lf 139104396091565)) (node (node (lf 82209907429036952849072136) (lf 11274616867) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132504104607889) (lf 132505178579145) (lf 16712130791)) (node (node (lf 32437673631771) (lf 105565330604086) (lf 32437673631771) (lf 32437673631771)) (lf 35738221912093) (lf 53332690034775) (lf 3457297)) (node (node (lf 864779649745649808) (lf 16107044948) (lf 864779649745649808) (lf 864779649745649808)) (lf 55530505183301) (lf 8781695141208057757862) (lf 3342663))) (node (node (node (lf 4764803079) (lf 9664364560) (lf 4764803079) (lf 4764803079)) (lf 12685025453) (lf 14027432077) (lf 132507192058031)) (node (node (lf 14161240211) (lf 14362001443) (lf 14161240211) (lf 14161240211)) (lf 12148056213) (lf 186922681532436) (lf 1135045110511911098)) (node (node (lf 10477894764999764770828) (lf 109964048269376) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 139101174472861) (lf 123710025097375) (lf 3227941)) (node (node (lf 99517413531813) (lf 138553498501216) (lf 99517413531813) (lf 99517413531813)) (lf 56630151028807) (lf 62129454227529) (lf 3424597))) (node (node (node (lf 2751537159) (lf 10469531676) (lf 2751537159) (lf 2751537159)) (lf 16040468655) (lf 100949364644900102929432590) (lf 13577312605488242360368)) (node (node (lf 98966516703378) (lf 16912769148) (lf 98966516703378) (lf 98966516703378)) (lf 12953510069) (lf 9076798002144061571222) (lf 210014103650366)) (node (node (lf 122608365592727) (lf 14362894422) (lf 122608365592727) (lf 122608365592727)) (lf 4228341791) (lf 141302345490593) (lf 3326251)) (node (node (lf 56628540137479) (lf 16912449643) (lf 56628540137479) (lf 56628540137479)) (lf 127007486173319) (lf 136904835915945) (lf 3539301))) (node (node (node (lf 42333143965709) (lf 98966650126366) (lf 42333143965709) (lf 42333143965709)) (lf 35737416572945) (lf 53331750395977) (lf 2056403)) (node (node (lf 118208171532435) (lf 138549740404776) (lf 118208171532435) (lf 118208171532435)) (lf 1414164371881811994) (lf 1794203) (lf 3219847)) (node (node (lf 6509830173) (lf 13422461000) (lf 6509830173) (lf 6509830173)) (lf 17248559295) (lf 1062977070777794724) (lf 3309885)) (node (lf 57727112224777) (lf 12101532530700077006856) (lf 893035) (lf 3482023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10624f4c3c10989 0x15542a884830a3e 0x27b640587d493d7 0x27c62a889ef8e5a) (w 0x11d24f9c3630db5 0x4e429f816900ae 0x4e6114825b04be 0x1ca438c87c30995)) (q (w 0x20743e149f58236 0x16324fcc7a113ef 0x27ee3e487130fca 0xf042dd81d90996) (w 0x27fe40e876c93fb 0x280e1658a018e52 0x281e06a8a05822e 0x12504c52f13e5))) (q (q (w 0xb22505c05f00ca 0x874506c36103a6 0x1c0c39e87590376 0x1437c87010df6) (w 0x283e07981168377 0x29a508c62f0db1 0x284e21680890122 0x131c50ac9f70e51)) (q (w 0x1c4441086da942f 0x3dc1654a198f8e 0x137c35283e49437 0x207440d4a1d89ba) (w 0x4a406c8150943f 0x288e50c84c69443 0x138a512c0f70a6a 0xf3c26ec4dd0cf2)))) (q (q (q (w 0x206c36e44e38a76 0x185c48846798e32 0x265a513c919123a 0x28a64cf89a30c2e) (w 0x28ae37286e31289 0x28b61b28369045d 0x26f444d819512a1 0x28c640c8784945f)) (q (w 0x206c519c81d0fa1 0x1b6a51bc553146b 0x28e63c187191036 0x1f2251dc5b10cbd) (w 0x1b7a51ec7e50ffe 0x1b7e3f187111042 0x1f0a51fc8190f79 0x29062628a339466))) (q (q (w 0x1f6233cc6790fa1 0x290e3c587d98fb6 0x28c43b24a458aa6 0x29261ea84e0948f) (w 0x1552525c53d09bd 0x29363de870f0fa6 0xdea527ca370db5 0x27141174a51948a)) (q (w 0x6fe0d381bf0386 0x1b6a529c3d709b9 0x20743c14a5586ae 0x296635d830e94af) (w 0x1c6452dc78306f1 0x297e36c8a5d9036 0xb24530c9ff0f05 0xde2532c37914c7))))) (q (q (q (q (w 0x1db41644a6786ae 0x29ae1a6837894d3 0x1f84536c81d0fed 0x1ec2538c65f14df) (w 0x87420c875d0f9e 0x116622c84c494e7 0x12fa53ac3d70031 0x4fc39c87110f7e)) (q (w 0x874386875e827f 0x1efe31786dc8ebf 0x2024388878714cd 0x104421c841294ef) (w 0x29ee40c876494f3 0x25e646d89790031 0x206a53ec3d709c1 0x297436e4a7f94ae))) (q (q (w 0x2a0e52e86da9503 0x29d2523ca4706f5 0x1a1c2704a75872a 0x20264058808950b) (w 0x14f426e4a878f0e 0x2a2e40e87e09513 0x10b2546c6170cd1 0x1d7410e4a8f8a1a)) (q (w 0x206e536881a9523 0x11ac3254a6d8db2 0x2a5622186689527 0x11a427c84410859) (w 0x18b436e4a978ace 0x1c643f085889533 0x284254ec62f1537 0x1f0c2634a5d94ba)))) (q (q (q (w 0x6254fc7d10e32 0xaca443c87b110e 0xbbc17581f30452 0x29841bb4aa18352) (w 0x2a9634d89849547 0x6dc1408a470571 0x2a9e1ab8376948f 0x2992554c4fd0d11)) (q (w 0x26b4555c3570502 0x140435f4aad8dc2 0xb1a280c22b0452 0x1c6453442c794c2) (w 0x2abe1ab8a6494d3 0x1db4558c3570591 0xb2255ac7191567 0xc6c55bc3571546))) (q (q (w 0x205e51888169573 0x1d943a5c8190e95 0x1d3440587869577 0x11a42818544957b) (w 0x1f32281c16902c2 0x2afe3bb84cd0e2e 0x1a22560cab50f05 0x60455b4ac38d7a)) (q (w 0x2b1e29384c4958b 0x1dd438a87cb0989 0x2b261ab85270592 0x20843e3c80b0f8d) (w 0xdea566c4c51597 0x1f0c2624acf8636 0x202c3d24ad18e32 0xff456ac7d515a7)))))) (q (q (q (q (q (w 0x1dc256cc55315af 0x2b764108adb9016 0x1c0256fc6db0592 0x143ac8ae1900a) (w 0x15ec124862895c7 0xd0c1174ae58aee 0x2ba6405874c95cf 0xcc45734aeb8ff6)) (q (w 0x1457087ae95cf 0x20143d74ae18832 0x1ef440c87a295db 0x29a653487a095df) (w 0x15e2578c6210aed 0x1aec3444af38c42 0x62c0b44af58562 0xccc1a3822e95ef))) (q (q (w 0x2a3e28a8a8e95f3 0xdba57dca350db5 0x2bf60b48163060e 0x1c2a57fc9ff0f41) (w 0xaac060470b8e1a 0x2c0615686888e1b 0x1c44410863b0db1 0x2b7c164852b0ee2)) (q (w 0x2c0e1b886f68ee3 0x2a8434485070d7d 0x59c0b480b909b2 0x1f642a64b0580b2) (w 0xe6c2bb4b07904a 0x1f2e3ed87ca9613 0xb4c1784b0b8eea 0x6dc1014b0d8576)))) (q (q (q (w 0x2c4635c8688961f 0x2c4e297836315bd 0xdda58ac4870aa5 0x2c662a88b179486) (w 0x24fa520ca410aa1 0x155258dc9470746 0x90c3344b1d890e 0x28cc2a84b1f8ce2)) (q (w 0x2c8614083789467 0x2c8e3348b1f0c55 0x2c962028671133d 0x2c9e12c820d03e5) (w 0x132c594cb0b0599 0x1c5c3d54b2b81e6 0x2cbe2938b2a965b 0x2cc64a08ac9124d))) (q (q (w 0x1542599c1d10776 0x1f6c3d44b358fa2 0xff459cc751166f 0x173424382071677) (w 0x2cac48f4b3d8502 0x1cce38b87329657 0x12342a94b3f823a 0x171c59d82049683)) (q (w 0x2d0e06788589677 0x2d1638187010009 0x2d1e25f8aef07ed 0x12fc102874b0f79) (w 0x24fc3a5c3a30b8e 0x9641c54b49928e 0x27c408e4b4b84c2 0x19c421e862a969b))))) (q (q (q (q (w 0x1bc59e4b4f8cd6 0x23cc4a389c716a3 0x2d562e383fa96a7 0x2c825abc12b02c9) (w 0x26345acc18706ae 0x2d6e475893f124a 0x2b241ab8b2111dd 0x1a408d4b21830e)) (q (w 0x2d7e21c83b696bb 0x2d7a5b0c0e1059d 0x2d7e2bc866d006e 0x2d525b1c4b51585) (w 0xe8c4884b5580de 0xe8c4924b659212 0x15ec5b24b67925a 0x2d7c2bb4b698736))) (q (q (w 0x1d364f6874c96bf 0x1dda3a9c7170ea5 0xd5c53449ed8e2e 0x2db60f2822e96d7) (w 0xff25b7c34d0db1 0x1bc5b8c4870b9a 0x98c095822e96e7 0x5fc0b4816510b2)) (q (w 0x1daa5bac1a902da 0xe944c2476b8e2e 0x2b8c10e43a98752 0x2dde56a855495c7) (w 0x1bc4818b3d1231 0x2dee1cd857a96f3 0x121c1fa4b7d835e 0x1d663ac821c96ff)))) (q (q (q (w 0x271a5c0c06f07f5 0x2dc41fd8b838b8e 0x1ebc20c4b8580de 0xca6194822e8f5f) (w 0x2e1e1a0832f045d 0x1f5c3fec7ff0ff9 0x2e2e2aa86611713 0x16fc2aa8ad507e9)) (q (w 0x23cc5c6c4870746 0x2e4634c89ca971f 0x16fe1d185bf07e9 0x8bc0f986bb1601) (w 0x19c458f8259041a 0x12dc57a4b1f8352 0x1d9440c872a95eb 0xdc22083b68ecb))) (q (q (w 0x82c5864b938aee 0x2e563108b92961b 0x18745cbc69916a5 0x1d2a5ccc37103a2) (w 0x23ec439806f019e 0x10ec3348b53171a 0x2e6e1dd8395151e 0x2e7615e82450399)) (q (w 0x10b45ca8b991735 0x2c3434486b90c12 0xeec1ca8371030e 0x2e6610581af03a2) (w 0x2394067806f1691 0x87c0f94b4990ba 0x6a417582e5039a 0x2a3c5a44b9b8416))))))) (q (q (q (q (q (q (w 0x2e743698b9b0c12 0x6bc0e881a91726 0x1a644a34b498416 0x2a825cfcb9b173b) (w 0xaec58681cb0012 0x1ae43448aa185a6 0x9245cf8621085a 0xe545cc8b490c06)) (q (w 0x2d2610580590352 0x2a8610581a91541 0xa041018abd16b5 0x26144c6893f0b82) (w 0x2e5430e81ed1736 0x1ae435d842d045e 0x6a41248aa10d12 0x23ac4c581af03a2))) (q (q (w 0x2612550c69f0416 0x2a845c98b958d32 0xe5435b84cf1692 0x16642ca80590d3e) (w 0x2a861ed83d50b2e 0x2d263d587530409 0x2dc25c9cb850b8e 0x253c03785cd1692)) (q (w 0x2de25a4c93f11ca 0x1a744704b798d3a 0x24225bccb791733 0xb8c5bc8b9b8d3a) (w 0xeec0e883d50416 0x2634555892496f3 0x1ec0534aab91d6 0x2e7e01b8439088a)))) (q (q (q (w 0x1d441d18b3707e9 0x171c053820508ee 0x73c5a9802b0062 0x9fc4258b9f0aee) (w 0x1bc5a88935155e 0x6bc5a481871556 0x2e345a94ba18776 0xa144188b9f0aee)) (q (w 0x2e8447d88e3155e 0x87c13182591556 0x1ae42168b7903e6 0x1a7c1ca86890c12) (w 0x165c2ca80590352 0x2d240c38b0d07b6 0x2a8437286e10416 0xeec0e883d5035e))) (q (q (w 0x2de65c788ea9557 0x2e525c7c0cf10c5 0x61c1dd8b7916a2 0x2e7e0678872972b) (w 0x271c0378a8f0e96 0x2e544c688fb13b2 0x12dc00c80370aee 0x1640d483951556)) (q (w 0x2d241ed85970b2a 0x2a8437286e10416 0xeec0e883d5035e 0x2aae34c89c68e97) (w 0x1e3433087171005 0x2d6c14085c1091a 0x2e5c4758985107a 0x98c12c80a71556))))) (q (q (q (q (w 0x10f40e682e303e6 0x10b401580310c42 0x1a2425b84b50032 0x180c30586c70492) (w 0x82c5868b490e96 0x6a434f83bb072a 0xf542cb805903a2 0x1b8437281af07b6)) (q (w 0x2b045ad41cd9542 0x2e4a3a5c93f124a 0x2a860378b530746 0x2442555c69d1231) (w 0x240a560c6990d3a 0x2ac44804b0d8d3a 0x1f4438c876d0d3a 0x281a5c9c1870aaa))) (q (q (w 0x2c325cac0eb06c6 0x83433884771726 0x79c0e88aab0dc2 0x289a5c9c5950b32) (w 0x2ad43944b978d32 0xbbc1768b929743 0xfdc5bd89469727 0x2dee49f84870b7e)) (q (w 0x5fc4a68a8f10b9 0x1ffc3d34ba3830e 0x2dec5d3c72f174b 0x1f5458e4b7b823a) (w 0x2d0a5d4c72d0e22 0x2f41594b4381aa 0x2eae042824e817b 0x15e25d6c69d1201)))) (q (q (q (w 0x2e9c08e4baf8d9a 0x16fc5d381169763 0x2404496848701aa 0x2cb42df4bb3924a) (w 0x24244888777090e 0x2ecc1ab8a07059e 0x2bfc1664b2d830e 0x247c4a384870b7e)) (q (w 0x3845d78b2d127e 0x16fe1dd8395143a 0x6401c8a8f01bd 0x245c1ca80590352) (w 0xed45c6891081bf 0x641dd808301be 0xe5402c8ba30352 0xa1455740839212))) (q (q (w 0x245c21680831066 0xe545d181d10d3a 0x12dc25a8bad161a 0x165402c81d10b7e) (w 0x79c1ed83d50b2e 0x154c55a87d08107 0x5dc5ca40df830e 0x37c48188830b7f)) (q (w 0x123441e4aff975a 0x29c57f8b2d890e 0x12c421685410136 0x2bcc30183b70066) (w 0x147456085790af6 0x83c17686b30106 0x7442a48395041a 0xf6c1ea859700b2)))))) (q (q (q (q (q (w 0xbbc0f281e7039a 0x20e5c9864d0b2a 0x24245478ab910c5 0x7444c5893f124a) (w 0x293652684be8137 0x121c5a1869d16d2 0x2bfe1888ab69573 0x1824499894d0da6)) (q (w 0x26c55c8a8f0c06 0x2e4c04182ed1746 0x7441ca81e705de 0xf6c1ea85970b2a) (w 0x2d444714083839a 0xe54547409b923e 0x1c3c3de84be9573 0x15ec3e9839b0e1f))) (q (q (w 0x215c0678b790aaa 0x2de6243818716a2 0x1bc0bf80cf16f5 0x2e365bc88e510ba) (w 0xb0c0f9822b1571 0x7445c680590352 0x1e1c1bc4b8d8776 0x2de41ed8ab89727)) (q (w 0x23e42ca859707aa 0x2ae61dd81d116a2 0xeec0e88b8d0135 0xcc25880ac8137) (w 0x15ec57983b7005a 0x6dc136883716a6 0x2d24103816d030a 0x15241ca80d516f6)))) (q (q (q (w 0x1c543a885cd0c9a 0x23940378b710f52 0xb8c4814b498776 0x74455c809b1692) (w 0xf6c1ea85970b2a 0x21fa04dc083039a 0x5a255cc17716ea 0x14bc5a1887f032e)) (q (w 0x20cc55c8553023a 0x1cbc3a882070506 0x1c4438987150faa 0x2dc43d287a70f52) (w 0x74447085cd00de 0x2ea408e4711890e 0x1bc03588308e27 0x5a40c887130f4f))) (q (q (w 0x238c5ca887c9573 0x1bc5d88b709693 0x35455c8b4916eb 0x5a419f88509573) (w 0x5b40bf81771696 0x98c13087111572 0xb940f9821f0456 0x1adc26984d505d6)) (q (w 0x1a7c1dd809b0dca 0x20c2ca80590352 0x5dc0b488888137 0x27bc2aa471182da) (w 0x12345bcc11d1573 0x5a40c8883d00d2 0x9843888b951112 0x7cc49280d504c6))))) (q (q (q (q (w 0x135417582e51212 0x6a437286b709a6 0x282a5bdc8eb00b2 0x1d2a5c6c7030e02) (w 0x188c2bc474b8c9a 0x1d2c1718b9a9747 0x16540418b7b03a2 0x26e04d83d50d3e)) (q (w 0x1f723a5c0eb059d 0x2ac43bb85550e2e 0x2e540b588888e2f 0x24fc1758909017a) (w 0x10b435c86890e2e 0x964388866b0c3a 0x2494114826304c2 0x11dc0e881a903e6))) (q (q (w 0x1c464c586e1163e 0x1a2435c843b0859 0x133c58f871105a6 0x1b8435b84d309aa) (w 0x1a7c1ca898b131a 0x165c2cc859500b2 0x2c7a388c3db07aa 0x2a823bbc0590876)) (q (w 0x2464550cb53036e 0x10b4579877711f6 0xb4c34486090d72 0xe5435982e505c6) (w 0xe5450e81d10776 0x16642ca80590d3e 0x2dee1ed83d50b2e 0x24642168af31541)))) (q (q (q (w 0x1b8417189d911f6 0x12d426786b70dca 0x2a825cdc3bb072a 0x246434486c70af2) (w 0x1b8417182d311f6 0x1b1e0e886b70dca 0x1b1c26984d516f5 0x74434f83bb1736)) (q (w 0x1b1e1ed85970b2a 0x3541648a010239 0x33c54788729543 0x2dec5d0811c96f7) (w 0x1bc49a894f030e 0x6d40dd4b7b91f6 0x2dec1758aaa8377 0x2da45ca889096f7))) (q (q (w 0x2d244704b698746 0x2d1c5b48b669693 0x2d0c0b68b4900de 0x5ac3688a8f1696) (w 0xeec1ca82eb017a 0x984131822b0452 0x2f602c81a903e6 0x21745a3c0cf168d)) (q (w 0x2d1c42d4b499636 0x2d1e5a4871716ce 0x1bc472871711c5 0x5fc42e4b47968e) (w 0x2a3c5a38b49830e 0x10b435c8689017a 0x19ac23b861d0c2e 0x13543598b7b163e)))))))) (q (q (q (q (q (q (q (w 0x1a7c1dd839509a6 0xf6c1ea859903a2 0x6a40f982590456 0x26c38886c700b2) (w 0x16542cb81cd0106 0x2acc38c8b34817b 0x46a5b3c187168f 0x2dee1678b699402)) (q (w 0x147450e8b9581c2 0x61c1ab806f16ce 0x1b844a7893511f6 0xe5405e86b70dca) (w 0x165402c81d10d3e 0x1c4436383db07aa 0x2f60e680830136 0x23ec1d18b6b1709))) (q (q (w 0x1b845a9894f126a 0x10b435b8af30dca 0x8ac05e84b5099e 0x26c38886c703e6) (w 0xeec1ca81cd0106 0x1640e881a90d3e 0x20e1ed85970b2a 0x1caa04dc1d11561)) (q (w 0x74455940bd947e 0x1be400241cd9272 0xfbc2aa46c78df6 0xbb447f806f040a) (w 0x15ec0d7869d123a 0x26441cd83a31396 0x2274096816a8df3 0x46c28e852f01c2)))) (q (q (q (w 0x1bc131826116ce 0x186447f81f3085a 0x7440d48b5f05da 0x24e40c389e11322) (w 0x1c4617688fe8df7 0x21dc37d89cb16aa 0x1641dd8395019e 0x1bc38846fb9322)) (q (w 0x61c4c886fb023a 0x1c4634e891c8df7 0x61c0e886f90df6 0x1e843e8837904da) (w 0x1c6439487490f06 0x165c2cc8595039a 0x61c4f283d507b6 0x1c420e6c93906ae))) (q (q (w 0x7360e686f985c6 0x73437dc2e512a5 0x2ace0c88b04943b 0x12cc55985bf1139) (w 0x19ac3388b4f0c32 0x8a4131826104b2 0xbac0f9891d043e 0x24e435b84d305de)) (q (w 0x6a42a4869f143a 0x165c2cc859500b2 0x1bbc4f083db07aa 0x7364f281cd12a6) (w 0x6ea259c3630e95 0xbac38841bb836e 0xc4c13a8ae28b7f 0x18403380e50632))))) (q (q (q (q (w 0x2a845038ab7155e 0xd5c47f82ed123a 0x16fc4a9818716a2 0xf544c881d10776) (w 0x7344bd88dd13be 0x2d4437d45bf9272 0x7342df81e711fe 0xf5434a80831322)) (q (w 0x1322041c1d10776 0x24e407981cd9652 0x26c417181d10776 0x1ffc3a745bf8106) (w 0x8043a7c72f0df7 0xeec5634a1d823a 0x283c50a84c89543 0x16fc3884ab381e6))) (q (q (w 0x2b8e077811a8b7f 0x1c0c3808a0b000a 0x16fe34a85be8e03 0x2caa381c0f30599) (w 0x20c4a1852703a2 0x282e1dd85bf0dca 0x282c582c2e31619 0x1cb2505c5bf0dca)) (q (w 0x2d3e3c3872d9016 0x149c5204b53822e 0x61c1dd890d16bf 0x2e161aa82ce96d7) (w 0x282c0c383bb16bd 0xbb455688ee9737 0x2dac5cd82e31252 0x74450581870d3a)))) (q (q (q (w 0x24322dfc0830b7e 0x2b1c4944a0b8d3a 0x1db404183bb0136 0x6a4593409b8f86) (w 0x1ef651887bc955b 0x26c1718ac71415 0x26e3e180830776 0x61c1dd8b5f1251)) (q (w 0x15442938a0a9463 0x61c0418a3105c6 0x28c604d87190fa2 0x1a7459082ed1219) (w 0x2ab43388ac9135a 0x1c643c18a310586 0x1640e883bb0136 0x1adc27784050b32))) (q (q (w 0x20c2ca869f0b7e 0x2c1448f409b8a92 0xbac1728bac880b 0x7445974405880a) (w 0x2caa2dfc2eb1416 0xb0c2df89430a4e 0xeec041809b080a 0x11dc38b408383a2)) (q (w 0x249c5a8899f0ce2 0x264c1ea897f11da 0x20c2cc81d10776 0x250459981870b2a) (w 0x20c12c81e503da 0x152459284ee8137 0x165426086b70106 0x218a202c69f0b32)))))) (q (q (q (q (q (w 0xd6c18d888915ee 0x20f4140837906f6 0x11b41e8846911d6 0xa0456788648b7f) (w 0x16fc4ce88ed151e 0x154c243848d1216 0xb8c1ca87830fa2 0x6a40f982d705b6)) (q (w 0x19c08e45bf80b2 0x149c56885be8e2f 0x10140c380830776 0x101604189410136) (w 0x16fe260854909dd 0xdec505ca570f85 0x2a3c432831b158e 0x16fc1e8890b133a))) (q (q (w 0x20c1dd8395030e 0x26c0f982e30d6e 0x1a7c2ca80590352 0x20c4a0840504da) (w 0x10140f38b30880b 0x101604181d10776 0x2192518c3d51325 0xf6c5478ab70636)) (q (w 0x249c277890b030e 0x15241ca899d1282 0x1adc2028a3103a2 0x1a7c17681e70106) (w 0x1ddc2164a578b2a 0x2d44344899f0d72 0x13bc4bf83db099e 0xe544ce894111da)))) (q (q (q (w 0x16540e885490776 0x7cc16985970b32 0x28c452b80590352 0x1adc041809b080a) (w 0x6ea04dc5950d3e 0x394077835d04f2 0xb341648207040a 0x1c6438a876d0ea2)) (q (w 0x17345b887a10f52 0x6dc59d41bb80de 0x2c7c33584771452 0x133c03781bb133e) (w 0x2cbc518899312fe 0x266c47689271216 0x7cc11588bb12b2 0xbbc17582e5155a))) (q (q (w 0x1a7c1dd86b70136 0x165402c81d10352 0x1b0404185970b32 0x121c3e885548137) (w 0xf543b6897f0e32 0x2b241ab89930592 0x267c0e883bb124e 0x1b944a081870dc2)) (q (w 0x21920ddc0830136 0x1e0c1bd831b151e 0x264c55087c30e32 0xa044bf83d507a2) (w 0x6ec0f388ed16a2 0x7441dd83951216 0x61c370899f133a 0x20c04d86e51282))))) (q (q (q (q (w 0x264c1ea897e8377 0x249c4768ac916a2 0xeec0dd82e305da 0x267c372894103a2) (w 0x26e041809b0dc2 0x154a0ddc1871481 0x1a6c49644058ca6 0x166634d89468b2f)) (q (w 0x46a38ac7c30991 0x1f0e1bd8777969e 0xd2a518c06f0235 0x265a1a5c24b0606) (w 0x11444f54a418d26 0x1c643e885550aa2 0x872228c0f30e2a 0x1d741bd8321062e))) (q (q (w 0x1ec438c87090f06 0x264c07984510e2a 0x2d44140897f07aa 0x266c4ac88bb0776) (w 0x1fc43b84451830e 0xc5c10e87570dfe 0x11441ab8ab70642 0x266c45d81d10b02)) (q (w 0x61c04d80831346 0x23b40d481f304a2 0x164171892705da 0xbac4a044518106) (w 0x268a228c08308a2 0x242c04d86ff8d2e 0x472041c08308a2 0x1db4166409b81a2)))) (q (q (q (w 0x21405444518e32 0x1c565d3811a8e13 0x1b6a38cc29b0151 0x15523abc35b0a5e) (w 0x20743d0475d9486 0x1fc634e89a28ee3 0x12c24f5c69b132d 0x10fe05580a3087e)) (q (w 0x1db4521c81d0e91 0x295e37086708edb 0x2502512c3631449 0x2a863728a8f8d3a) (w 0x264a564c69d124d 0x2dc0b14acf8d3a 0xc34185868895ef 0xc3634a89268617))) (q (q (w 0x1322582c27f06f5 0x242a168c2d11616 0xcd41944b0b8d2a 0xb1e16383788653) (w 0x15ec19ac4430af1 0x2c8659c83fa963f 0x2c96067817d1565 0xdea593caeb040d)) (q (w 0x5a44474b2b96a6 0xc8c0be837a965f 0x14d41ad86da9663 0x19c421e866a9667) (w 0x3ac5b4874a9673 0x1d3c08e4b3b86ae 0x1bc2e6820716a3 0xf6c1e884ee96a7))))))) (q (q (q (q (q (q (w 0x2dae037820696d3 0x29b432c4b9b8b9a 0x2e86067885a94db 0x29ca5d3c62f0dad) (w 0x2082090c11f0242 0x15a42d04ba99016 0xffa5d6c69f0ba6 0x14ec26d4aef95de)) (q (w 0x12d429b84da975f 0x40425b84e09767 0x4044bc4bb58d52 0x2ee629a8a2e976f) (w 0x20f603780691079 0xca619c89e10651 0x8ba5ddc7db0fcd 0x1322195c32b0676))) (q (q (w 0x1ea219dc58f147a 0x11ac32447a99776 0x19645378588947b 0x2eee4fc83fa94df) (w 0x1fea5dec5690b39 0x1f8c32c8bbf9016 0x2f0e3fb865e9783 0x18bc3068bc10b15)) (q (w 0x2f1629a89f29783 0x19625e3c62f0b11 0x1b7c2c54bc98c5e 0x262c2f789d89797) (w 0x2f3e30586d2979b 0x1f925d4cba90fc5 0x14f42b347e58ffe 0x125c29d856697a3)))) (q (q (q (w 0x290e52187e097a7 0x2f564bf85ef133d 0xffc3308bbf0f49 0x201a3d2c06d0916) (w 0xeec2c64bbf93ee 0x2f66095830e97af 0x268a5edcacb098d 0x1b4a5eec68b0d1e)) (q (w 0x1b4c4f04bdf8c2e 0x267c317899897c3 0x26b41e0898c97c7 0x14d45ed8bc497cb) (w 0x2f9e02685a0978b 0x125f4c48b07fd 0x1f4090470b8e16 0x1f60b881410286))) (q (q (w 0x15f2090c6951341 0x1b41ff41418486 0x2fae1e082d082e3 0x5a25f6ca251135) (w 0x23c0554bef8126 0x2fce1ec841297e3 0x2fd641287cb0999 0x2fde140827f1095)) (q (w 0x1e325fcc3030d11 0xf042c6478d8f1e 0x14d45ed8b3297f7 0x2ff611e82a297b7) (w 0xcea5ffc09508e9 0x267a19dc62f0782 0xfea600c83f0506 0x3723b8c7e10ee2))))) (q (q (q (q (w 0x1f8a3f0c00f000e 0xebc2bb47e39016 0xcb4117480b8c32 0x15a42cd4c03867a) (w 0x301e141894e980b 0x2bb43c94c09906e 0x26321d5c3ab0832 0x15f23c9c5cf0b96)) (q (w 0xe8c4e54aed8cfa 0x91c0e74c0b9322 0xaca606c1a70062 0x182435f42b38356) (w 0x192e302864a8d7f 0xf9a322c6050c89 0x181432343e7872a 0xf961ca83e48c8f))) (q (q (w 0x12ea1f1c39507c5 0xe4c1dc44bb872e 0xede1c983b68773 0x7ca271c4e709c5) (w 0x6a40fa41f38352 0x1926302864883eb 0x18a2313c6030c4d 0x180c31546298c06)) (q (w 0x73e0d381ce8c57 0x2a4a0e5c1a70395 0x1b2c1a54a938c0a 0x28f63028a3c8697) (w 0x184a30ac5ff0c29 0x17fc30846138bfe 0x78e0d281e28c23 0xeb20f0c1a503c1)))) (q (q (q (w 0xe441e443ad871e 0xf361c883cc8793 0x18ea1e5c3910795 0x68c0de463b8c02) (w 0x303e2d68bfa837b 0x2cea54bc393152d 0x16a45e04b3b82ea 0x116629984589783)) (q (w 0xcea3d2c2830f49 0x97409c433b8b66 0x9760098a128273 0x12383c7070009) (w 0x1c1400246fd8dfa 0x1c163aa821c800b 0xbfa10ec75b0439 0x1eb420c42ff8ef2))) (q (q (w 0x1d6e3d884188eab 0x10da20cc7b30831 0x1edc22f44378f6a 0x206417f445f903a) (w 0x10de40c843685ff 0x1cc238fc7ff0e3d 0x1f6c39d47318fb6 0x1c863c787208e77)) (q (w 0x1d52382c8130e09 0x205437e47559026 0x1cfe402873e8dfb 0x123bcc8050f35) (w 0x1fcc10e40058fe6 0x1c963e78724843b 0x1e723c7c7cf0f29 0x1f3c38347958f9e)))))) (q (q (q (q (q (w 0x1d6e3e7875a8e0f 0x1cda3a1c7810e85 0x1e043a347378f02 0x108e21180188e8f) (w 0x621cbc3970031 0x22c400c43938726 0x1e6e4b880188f03 0x621c6c38d0031)) (q (w 0xe6400c4395872a 0x107620e80188733 0x62214c4290031 0x259c00c479d91d2) (w 0x1ec64ab80188f5b 0x623d9c95b0031 0x25f400c47b5927a 0x1f3e4ba80188f6f))) (q (q (w 0x623edc95f0031 0x25ac00c47f39246 0x20164b180188fff 0x62409c9070031) (w 0x218400c48159076 0x5e00b842c8033 0x10b240cc8b50859 0x4c216400d801a)) (q (w 0x10b646988188027 0x1e6a0d0c1a10f01 0x22cc1c6478191a2 0xe660d68398871b) (w 0x1eb23cdc8a10f39 0x22e43d8479d9192 0x1ec645e87b28f5b 0x1eda3d9c8ad0f69)))) (q (q (q (w 0x235c3e747b591be 0x1f3e46087da8f6f 0x1ffa3edc8a90fe5 0x231440247f3919a) (w 0x201645288128fff 0x62409c82f1029 0x17343d2401990aa 0x4e600781388f4b)) (q (w 0x25e212ec00704b9 0x27740068013002e 0x206635385a0902b 0x27b4165481d83ce) (w 0x286a41dc827105f 0x2a1c1bb485586c6 0x12a42f9841290c3 0x1a3c34689969163))) (q (q (w 0x24241e08912916b 0x2464317891291d3 0x24642de8910920f 0x82457586608b7b) (w 0x248e1418069091a 0x2c7249ec62d0db1 0x33c25f4957830e 0x257e24383fe92b7)) (q (w 0x47405ec0bd097d 0xffa4b3c0cf12c7 0x120c5c5496b96ee 0x18b432c49718c1e) (w 0xa3411749758c16 0x3945a2497d852e 0x286e0ec858a9427 0x2bae4cc8a878c5e))))) (q (q (q (q (w 0xd7410181b31521 0x1b6a5bbc361058a 0x120c20c4c118a42 0x183c20c4c1388fa) (w 0x304c2a986610a56 0x1c2c3838b771822 0x45c032805f01ca 0x3643d84b77823a)) (q (w 0x305e33f84e0982b 0x154260cc0cb0239 0xaa45ec45238a46 0x306e1c5897d0d76) (w 0xb1608d82c5040d 0x307632f86d50aa5 0x268260fc28106f5 0x180432c4c21916a))) (q (q (w 0x68c1014c238bfe 0x1ccc4014c25834a 0x12dc07f80c0984f 0x36409482ab1853) (w 0x30b603989789857 0x22d4617c6991391 0x27744be884c9863 0x1ccc1624c3391b6)) (q (w 0x200c60e42c58ea6 0x1c9a60ec2c50fba 0x308207dc0fb000a 0x1fb430a47279862) (w 0x3bc3854c358eb6 0x47408d80d30192 0x3940648116986f 0x19402f870a9873)))) (q (q (q (w 0x30e661c8c371877 0x155261ec52b0831 0x310661c8c3f9826 0x3044621ca350aa1) (w 0x18cc20c4c458a42 0x1ff4330865f0c1e 0x30e46208c130fae 0x312607282ca988f)) (q (w 0x81c0dc81d70e16 0x30ee6248c3b0412 0x27fc3ea8c3f0df6 0x311c394872f0e5a) (w 0x313616f89369897 0x45a627c5210aa1 0x189a071c0c901c6 0xb02628c6d3088e))) (q (q (w 0x1cb46234c53835e 0x30fa623cc450f0e 0x8743be4c55989e 0x14391421d864a) (w 0x1c2c6278c12800b 0x17c0328b77018a 0x20dc0c5885c8e47 0x39406281168efb)) (q (w 0xb145c6875898af 0xc7c1bc834f06a6 0x1d4c612878d06f6 0x16325c6c73318ae) (w 0x14bc36e4c5983b2 0xd5c49d4c5b86c6 0x27b43a98c3a98bb 0x46c0778b4498bf))))))))) (q (q (q (q (q (q (q (q (w 0x315c5bb87230196 0x1ebc61d87750e62 0x317c413848308fa 0x1552391cc4f1826) (w 0x20525bbc8010fb2 0x137c61dc5430a82 0x31863ee855498af 0x2a1a631c0c50e0d)) (q (w 0x1eca538c62f14e2 0x31960068013002e 0x2682633c56d0cc1 0xe8c1ff4c698d32) (w 0x1d40564c6b80de 0x1cc5f84c6d8102 0x31be305865697e3 0x1b6a638c4830aa9))) (q (q (w 0x3a408d435f86be 0x3bc50940e980be 0x65c0c6882a9427 0x14bc2028c5a98e7) (w 0x31de07582ca98eb 0x31e607583630595 0x1ca2529c10514a5 0x29044d14c7b943e)) (q (w 0x31fe1a6838a98fb 0x137253ec10514f9 0x2fc44bc4c818a86 0x1a4c4e44bf198da) (w 0x3fc08289789907 0x2ede0848bb6990b 0x95612a82570db1 0x321e16082a705e9)))) (q (q (q (w 0x123e24787550f71 0x1ee61c8838f16a9 0x6a4302826515cd 0x6940d182049913) (w 0x1600280d69917 0x472021c0430b19 0x1622646c06501a6 0x1c2a22ac45508b6)) (q (w 0x6e408e811b0162 0x10402141fd83fa 0x116e39988108087 0x28b2647cae70581) (w 0x180436b4c918c3e 0x116e22d86ac9927 0x166a64ac4ad0cd9 0x1bc1fe4c9787aa))) (q (q (w 0x154c22986d69933 0xd441bb4c9b8a56 0x160588004993b 0x472058c0370725) (w 0x187c0e74c9f80de 0x2b8e02f8ae29943 0x265a651c0210409 0x4c3ce4ca58d1e)) (q (w 0x822653c00d002e 0x45a654c1b900ca 0x1bec1034cab88b6 0x822657c72f195b) (w 0x203a658c11d0e9e 0x237c1944cb3966e 0x69c05843298672 0x32d608382dc8163))))) (q (q (q (q (w 0x38465bc51d09b9 0x31964a68c649973 0x32de07083bb196d 0x32ee04a849b0151) (w 0x126c31e83db08e9 0xe5265ec543012a 0x38c5704cbf802e 0x2b86646852301d2)) (q (w 0x2f62660c00d0f39 0x32443394cc38d76 0xc5c64e4c918716 0x9bc13b8a90993b) (w 0x18fc0f6859c998b 0x3400987ce998f 0xffa664c9ab002e 0x332e2a98ad595aa))) (q (q (w 0x166a5f8c18b17e1 0x81a666c4e50d06 0xd4c667c379157a 0xc8c43a4cd183a6) (w 0x33563c6837699a7 0xdda56bcad70aa9 0x31243804a399472 0xe7c4f687330f5e)) (q (w 0x15544b587dd074e 0x472380c06f0b8e 0x143440a4cd7969e 0x1b7c50d4cd98a2a) (w 0x336e4ff82ca8dbf 0x337e1bc8cdd8f06 0xf32670ca43040d 0x2a2c50d877915c6)))) (q (q (q (w 0x1f4436a87af0e66 0x1554380839f0fba 0x1bc2e38ad712d6 0x812380c5210a56) (w 0x7641024ce39486 0x3ac501811a99cb 0x338c2c64ce786c6 0x3bc38583c90372)) (q (w 0x822671c1d901ca 0x1b5450d4ce98df6 0x1ca44ff8a8b059e 0x338a675c1d90236) (w 0x338e3d784190ef2 0x33b614f81910715 0xa7c25681911921 0x115c2c64c918dd2))) (q (q (w 0x286e0ec85af1436 0xf22677c62d0dad 0x30e450d858d0f3e 0x1f743e887331516) (w 0xeec26e4a1b83b2 0x28042594cf181c2 0x2b8a679c0eb0236 0x33d63ee8a1b0e66)) (q (w 0x33de2ed83d50825 0x33e6249849f1029 0x2f5a504cadd1411 0x1a644bf4bd79516) (w 0x33f635d86d299f7 0x27b41bc81f90965 0x310c36d41f98f1a 0x34065008c4899ff)))))) (q (q (q (q (q (w 0x1ebc20c8b451872 0x33ee67d89849873 0x1a544e54d0380de 0xde2683c6e11a0b) (w 0x187c3694d0999ae 0x295a685c22f15ce 0x2d12686c62d04da 0x38e07480e3191a)) (q (w 0x24b4074c699124d 0x344639382e31a1f 0x2502689c39b07f5 0xb8c48f4d15973a) (w 0x34661a288709a2f 0xb2a68dc0130161 0x347e4ff8d1d86ae 0x27b43f44d218e52))) (q (q (w 0x14ac290875a9a47 0x2b8c0fe82049a4b 0x7f6399875318be 0xb3a62fc26f19a1) (w 0x14843d74cd19402 0x284c56f8d278a56 0xd5c5bd83a7073e 0x11fc53483fe9a53)) (q (w 0x29a669483570b8e 0x15bc309823b156d 0x284c0fe81b90fbe 0x349469384190fda) (w 0x171c295852114d2 0x2b7c694835716f6 0x340408d41fd86ae 0x15422b7ca13168a)))) (q (q (q (w 0x11e456c46138fb2 0x304436e87af08ae 0xe7c2b78d271886 0xe7e1ab85c7074e) (w 0x1e841d3ca1f0db1 0x1de431d83cd16aa 0xd5c6928d270fea 0x11fc38047df8a56)) (q (w 0x7642e38c5f0fbe 0x1c060fe81d7073e 0xbe43ec8c4f14e5 0x18fc36e822f104a) (w 0x19cc338861f0c5a 0xddc1bc823504da 0x1fb6309878a8fbf 0x11dc23c847f0fbe))) (q (q (w 0x17641cf87011996 0x7f40ec81d71332 0x1a4c4d186e118be 0x266c4ac85c706ae) (w 0x22f44cb88bb133a 0x2504326872712fe 0x30e20fecd111a06 0x34c61c442f885e)) (q (w 0x25ac4b1847908fe 0xf6c2d14701988a 0x2ad43a44a698c7a 0x6f462fc2051887) (w 0x259446386c70e7a 0x258a680c0ef01ca 0x9dc68083a501a6 0xad41ab8b7b199e))))) (q (q (q (q (w 0x37c2958c389a03 0xd5c1f783a9073a 0x27140098cc087df 0x18f41ed8ccc9983) (w 0x272c28685151982 0x259c4358c2b0d2a 0x224407080ef07de 0xd5c6798c4516f6)) (q (w 0x34042d385bb1382 0x259446389c30d42 0x115c33c43ef930a 0x349c23c8ad90aa6) (w 0xea41ce856f1872 0x231c4e18701188a 0xea61ab898512ca 0x143428a8a691981))) (q (q (w 0x21ac61586951396 0x47407580cf1122 0xde43c3872d0236 0x17641ab83a903f6) (w 0x7440ec81d71382 0x1c9c350869907de 0x344468181fd173a 0xfbe28e8b4683fb)) (q (w 0x1e0c2d18a1f1531 0x11fc35b87df09a6 0x332c370847708f2 0x171c1cf85d91346) (w 0x266c4ac89990d26 0x1a844bf88bd133a 0x6940e881d303ae 0x1c9c1f781d906ae)))) (q (q (q (w 0x340c4a089970a3a 0x153a1cfc1fd1a22 0x11e461c454f88fe 0x1f6464685530a9e) (w 0xde43c3878b0e5a 0x25944c283a903f6 0x6940eb86991386 0x14741ab8c4507de)) (q (w 0x15042a18c6483f7 0xe7c0fd8b9c8753 0x7ee6818d1103fa 0x16bc0ec8ce10b19) (w 0x1cb43ec8ae083fb 0xde431987870f16 0x17345c1439f9502 0x153e3a7811a87df))) (q (q (w 0x1bc4bf456f840e 0xd5c6238b5a8e03 0x262445b82c303ee 0x170449f828112aa) (w 0x2614380874f931a 0x1c8c00247df80de 0x25544c488b70aaa 0x4743a785c11952)) (q (w 0x2ba43fe87d90236 0x1e243c581d70e5a 0xd5c5ad8ccf0f0e 0x24fc4c682810b82) (w 0xb0c0fb82b5130a 0x1a644cf40058fbe 0xb141bc4723938e 0x1d3e3ec8956858b))))))) (q (q (q (q (q (q (w 0x1c8c1408a670f16 0x252c49d8c5494d3 0x121c1ff8ba50fae 0xffc3d58733186e) (w 0x253c4a08b1b090e 0x1f7c53488ab1276 0x7ec688800507de 0x1f743c682c4800b)) (q (w 0x12c20fdc2810aa6 0x12142aa42c588c2 0x33ac0778ce31436 0x33d42a8852b0a42) (w 0xa64147822e890b 0x4744f785528533 0x139434185a08fbf 0x1c9c17580049437))) (q (q (w 0x29a656a854c800b 0x2b5617581871a29 0x21aa002c727000a 0xf5c65f4ae18d32) (w 0x1a4c44e4b1b879e 0x222a5a3c8910dc2 0x1cb43ec8c111882 0x1e0c3c3878b143e)) (q (w 0x2264140835706f2 0x21e444a8885168e 0x2d1e17188831102 0x2d6e1608c0d02a1) (w 0x2e0e4228693109d 0x316261bc6991259 0x1fa44ea83bb0b5e 0x1740fc8cf70826)))) (q (q (q (w 0xd8c349895319ce 0x311e68389969873 0x30e42568699107d 0x13ac3708d0f188e) (w 0x145a386b105c6 0x4c3db4c398e4e 0xe7a62ac9d9002e 0xd6c2e0828112e2)) (q (w 0x24d44908931114e 0x14bc48f8927125a 0x7e43ee8550873f 0x7e61b1852f19ce) (w 0x311463a8c7b1881 0x27b463c497186c6 0x25c64b887dd18eb 0x312e62285c11895))) (q (q (w 0x25044a78971128e 0x7e4455893b1296 0x30e40fcc39f06c6 0xe7e3938b4705c6) (w 0x10524b8cc130cbd 0x136a5a3c4a10762 0x104a61cc3cf0a86 0x32fe1eb8c7b80e6)) (q (w 0xf3c666c4950825 0x338e03a8515001a 0x33ae53c83b90821 0xc8c3db86e10f69) (w 0x1e0c1bc83770502 0x3fc3d9835719b6 0x336e35084e101c2 0x33de3ce86930f69))))) (q (q (q (q (w 0xe540d58b110859 0x1d42094d018732 0x9940f94d03895a 0x2e0a683c5a10b36) (w 0x542681ccf71a06 0x31b40968291170e 0x21940068d298316 0x34ae256800b133a)) (q (w 0x2e4a696c69313c1 0x34a46604b938e5a 0x34ac34c89c510d6 0x10541d880350066) (w 0x2e0c00584ad00ea 0x346968cc09707 0xf3c5c18cf69a53 0x1a4c43b4b839a06))) (q (q (w 0x1bdc5c18c2b10d6 0xa046254b838a92 0x1e043db83571a57 0x1ecc3ce81a1071a) (w 0x143467141a18f62 0x2674432883f0f03 0x342a084da9a5f 0x293a698c6070d06)) (q (w 0x32527c4db0a3a 0x1a1c25a82c11a32 0x125401b8035149e 0x104c53c841108ee) (w 0x2fdc6254a4f80ea 0x212c4228839108e 0xd5c5278d19905a 0x20dc3c0885c949f)))) (q (q (q (w 0x1d45a34781929a 0x214c6958872968f 0x34ce1ab886f10be 0x233c4b78d2b13b1) (w 0x34cc2868ce30bfa 0x14346604ce386ae 0x34645a38ce310d6 0x1e041ab8a4f079e)) (q (w 0x21923c0c1a11a5e 0x30ac42e886b1a66 0x1a845c186e10f02 0x29e23c0c6b109d6) (w 0x267441f801300e6 0x2e0e2568412949f 0x1a644224ce380e6 0x312a697cce31a33))) (q (q (w 0x211c5fb8d3386ae 0x212c42288479072 0x33ac0398837105a 0x12d42a18a4f1a5e) (w 0xf5c0828a7d09ba 0x293e27586a1000e 0x2466dc4b719b5 0x1b8452784eb1a06)) (q (w 0x127c42480169a07 0x1741cd8415095a 0x1ccc51f811d097e 0x15042a887dd0fa6) (w 0x12dc07f84df0a3a 0x34a625a8d289a5f 0x1544070851d09be 0x28fc39987d3022e)))))) (q (q (q (q (q (w 0x10541cd84bf0f82 0x34642568075168e 0x31f40678d2f19ee 0x1a843708d03079e) (w 0x68263eca4f09d6 0x17045384cdb99b6 0x25044cf89990502 0x33c5264a71932e)) (q (w 0xe6c6988d0714e2 0x104c2088477092a 0x29360fb8075168e 0x212c4228847107d) (w 0x336a423c837105a 0x293627586a1149a 0xd5c2e0862f0dbd 0x265c4a0899f1332))) (q (q (w 0x233c69589c48dbf 0x5c62a83571926 0xe3c20a84a10752 0x47425f805d0736) (w 0x1f443998a3f143e 0x33c2a887dd0fa6 0x137c28e85410dbe 0x6860d084b701fe)) (q (w 0x17045438b8d0fd1 0x25044cf89990502 0x1b7e4cb899b12b2 0x270414081d9155d) (w 0x29c61ea8699138e 0x1fa45c6c7331881 0x170427b8a8719ea 0x252c4a78c651292)))) (q (q (q (w 0x29c44a388ab1276 0xf3c0d08b470dbe 0x31f44238a4d07aa 0xe7c6888a4f0f02) (w 0x1427583e90d42 0x68639386b105c6 0x102a1cfc07919d5 0x124c36fc413005a)) (q (w 0x138426e84b50a8e 0x1e061cf80090216 0x9fc0fe8ce71125 0x764589484780d2) (w 0xf5442388831292 0xee420548478776 0x151c20d84931127 0x12427084dd096a))) (q (q (w 0x211c3c0800719d6 0x1a840fb8549188e 0x34ca3c0c09d09d6 0x21e444c888b04fe) (w 0x220c4488885112a 0x14688878103f2 0x68439386b105c6 0x1e061ab8cde83f3)) (q (w 0x333a423c4e101c2 0x21e61ab81d90b5e 0x34a442348959332 0x136a423c00904fe) (w 0x211c1d48c65096a 0xe7c36f8493093e 0x265a1d4c09d03ee 0xd5c5414847912a))))) (q (q (q (q (w 0x16bc242489584fe 0x24ec4a589411292 0x2254242c9471156 0x1a0c025851d0b42) (w 0x41453e8ceb09ba 0x1a41f483a9000e 0x25942178cc08753 0x12d434c89c3118e)) (q (w 0x323407084df096e 0x1e1c396811b15c6 0xd5c295852106f2 0x9fc44a88470a3a) (w 0xf541e7848500d2 0xfa435086e10752 0x301a1d4c06909d6 0x32e42a9442f84fe))) (q (q (w 0x1e2c39687d90236 0x11dc1ab83790f0e 0xe7e0fb839f0dbe 0x1a42e0848d03f5) (w 0x121443c89d0890b 0x1a0c025851d0b42 0x41453e8ceb09ba 0x1a404e839f000e)) (q (w 0x1f64620409d885e 0x31143c3878b0e5a 0x271c4cb835706f2 0x2744e188c712ca) (w 0x3074625409d885e 0x25044a785c1091a 0x251c455893b1296 0x312a1cfc42f00d2)))) (q (q (q (w 0x27444b489cd1196 0x31044e3448583fa 0x12144e188c712ca 0x1e1c3c5872d0fb2) (w 0x211c1ab8379188a 0xe7c04e83bb07aa 0x7e468883a9085e 0x1a8435881a100d2)) (q (w 0x276393800509d6 0x6861ad852f1501 0x333a0fcc1d9058d 0x27b4558439f83b2) (w 0xea60ec8a870fd2 0x309461189691895 0x2a2c57487fd150e 0xde43c187870f12))) (q (q (w 0x2e32242c28106ae 0x2a1c67a87e9189e 0x211e4a0894f1292 0x1d41d884a10819) (w 0x21e669182ce8763 0x27435b85ef0e45 0x1c9c350800509d6 0x12144b28c40912b)) (q (w 0x30446128c2315d6 0x1cb457487fd0fb2 0x1e243c58a8b143e 0xd5c1bc87830f0e) (w 0x34442d388950502 0x13ac04e86b70bba 0x121639386a1000a 0x22ac49d894b108d)))))))) (q (q (q (q (q (q (q (w 0x17746888485128e 0x27435b85a70bde 0x1427583e90d42 0x13f435f40058e4e) (w 0xf5c08484dc813b 0x13f625b8396890b 0x211e2a88a350dad 0xbac00248958c5e)) (q (w 0x163938ad50e4e 0x293614880930151 0x2a02527c6991325 0x1f8c3c34a7186b6) (w 0x1a1c1604a838b16 0x2bae28e884695ab 0x2d1e60682ab0581 0x14527ca4f134d))) (q (q (w 0x301e075888c971b 0xf32606c4650c91 0xeec26d4c1d8f3e 0xfd403083cc9883) (w 0x11542a943cd87fe 0x311e02283c888ab 0x1c1c50981df0599 0x1622625ca910eb2)) (q (w 0x113e22a8453089e 0xe441c783f512a9 0x2ac01380a887eb 0x1156296855288a7) (w 0x1afa296c0eb1709 0x2ec25d4b858612 0x146c20f851898ab 0x146e3ec880e8a33)))) (q (q (q (w 0x2a405580270111 0x31f60c08550804f 0x14fc65cc4910acd 0x11240a680889983) (w 0x2940558241005e 0x336e23483e68893 0x2ed2536c60d14d9 0xdc0e74cdf87aa)) (q (w 0x2f9e0258be699cf 0x2b6267ac6190afd 0x2a7c2a84cf78782 0x340e5bb865e953f) (w 0x15e2688c51d14a5 0x23ea68cc61b038e 0x20c2ce4d298b92 0x15a42bc4d2b8b36))) (q (q (w 0x174c2b485769a5f 0x23aa699c60b1a63 0x2ea42c54d3589d6 0x34e61d1895a9a6f) (w 0x1a7c2e985691a55 0x34f607984c69a77 0x18cc1de845908bd 0xf54205445993ee)) (q (w 0x206c32b445f89d6 0x35060358be89a7f 0x19ca6a1c7a107f9 0x2b2c5d34d458952) (w 0x1b626a3c4c71597 0xe8c25f4ba99752 0x352e25485669a93 0x6941644d4d89ce))))) (q (q (q (q (w 0x354607984c89a9f 0x12bc1fb806b1071 0x354e1c7839108ee 0x25926aac5690d11) (w 0x1a5c4bd4d578d36 0x1a544ac4d598dc6 0x25626aec97b1ab7 0x1a544bd4d5f8d3a)) (q (w 0x259e0bf89669ac3 0x33c0bf80bd022d 0x358e34e8904817b 0x45a6b2c2ed1209) (w 0x61c08b4d67819a 0x46c03788e69ad3 0x1a4c4b24d6b85da 0x35be1aa83789adb))) (q (q (w 0x28626b8c0cf1565 0x24126b9c52706ae 0x358c4ac4d758d2e 0x35e63168d3a9aef) (w 0x3dc599853517e9 0xe446a84b338722 0x35ee2938c7c97eb 0x2a9a6bec82f0f99)) (q (w 0x35fe18d8aa78302 0x2efe6a88bbf0d59 0x166a6c0c4a912a9 0x149c50c4d8387a2) (w 0x325a50cc391158e 0x32cc1fd4d858d4a 0x5c006838c9b0f 0x25bc21d84971b13)))) (q (q (q (w 0x363634789589b17 0x363e2b3846702d1 0xe3c1c885cf07f5 0x29263528a489b23) (w 0x1ab26c9c39118b1 0x1bc2e78d911966 0x36461ea84109967 0x3602449c6df1125)) (q (w 0x2ea42c44d539aa6 0x3cc6be4d818c5e 0x365634d89049afb 0x239c50c81c91719) (w 0xd1406d82ed0582 0x259250cc93b06ae 0x12642b34d978d32 0x366e50a81169b33))) (q (q (w 0x3545594d9d8992 0x259434c89589b3f 0x25846be8ac69b43 0x13326bec3570722) (w 0x13a452544cd9b36 0x366e34f86b69497 0x174c6ab4da38bba 0x1e1451f895a9b4b)) (q (w 0x36a6592885e9b4f 0x36ae4b48d9311cd 0x364a6bac2eb1ae9 0x33741bb4dad8b76) (w 0x36c60bc85509b5f 0x2d526c0c3911b01 0x1ada5aac7e7166e 0x366a6d9c69f0bb2)))))) (q (q (q (q (q (w 0x35d44bd4db58ba6 0x35b62e98d6c9aeb 0x25ea6dbc3571421 0x64c2b34db98d26) (w 0x20e429684af110a 0x17dc3f4827f13da 0x16046c981d903fa 0x25940fb85a70722)) (q (w 0x136c02b84de9b77 0x364c6b689689b7b 0xe445bf4d6d9516 0xf7426e4b7f871e) (w 0xbb46b14dbf820a 0x36062da8d809ac7 0x192239dc73b0ee9 0x16842cd81ef08de))) (q (q (w 0x358e6b188e69b83 0x4a6e1c4eb0d6d 0x138426e8463096a 0x1a84275841314f2) (w 0x139253cc04b00aa 0x1bb435b4dc5820a 0x37046e3c6a109d2 0x168402a84e909ba)) (q (w 0x15e26e0c6a107c2 0xedc2bd4dc98c2e 0x35d63728d749b97 0x37361fd89f91aa1) (w 0xbb447385cd00de 0xb2a6e7c38f0722 0x1a7448282eb18ba 0x3cc5fa87cd13da)))) (q (q (q (w 0x373c4b94c5d92b2 0x374e15e85789ba3 0xbac2898da91275 0x1ac08d4da98722) (w 0x36061ab8d809bab 0x2b1a6d4cda912b1 0x1a3c4bb4dd78722 0x19d433f8dbc9bb3)) (q (w 0x55439d82ca9bb7 0x1cee0be837682ab 0x362a6eec53d14a5 0x4c6c44d8b8026) (w 0x33f630b8cfc9b13 0x362e24b896f1b15 0x15ea6c4c96f1b11 0x14ec6c44ddf8ad2))) (q (q (w 0x2afc42a4de18a6e 0x143c6ae485581ee 0x25546d68968957f 0x35b26f1c5ef0bb2) (w 0xe3c25f4d6d8b4e 0x13740708d6a9bcb 0x37943e0873307b6 0x25640678bf512ba)) (q (w 0x35b44bd85091b12 0x25a42ee895513ee 0x5f454585a71b26 0x36e26b5c2eb1276) (w 0x37846b5885f0a26 0x17744aa8dcf12ba 0x364c4b485d312ca 0x25946ca8a8b0b4e))))) (q (q (q (q (w 0x24846c989690ba6 0x2a2c55f8d8d12ee 0x2f1c4b44d6b8b4e 0xe446b588e70bbe) (w 0x169c5458d8d12ee 0x35b60798d1c9ad7 0x239c6c9c2ef1276 0x25a4317859103b2)) (q (w 0xe44350869f12ba 0x2f1e2d48bc68b23 0x2a2c6b585910d6d 0x36344bb892113fe) (w 0x36346cd89769ad7 0x1dd43e58bf49b2b 0x1a844ae89210b22 0x16466c689770d6e))) (q (q (w 0x364c47381d90e05 0x24842c887e913da 0x25dc35b86a112ba 0x16466ca89691b1a) (w 0xbac4738d811275 0x355a381c90505da 0x36344bb8d578bd6 0x2f444ae4d938b22)) (q (w 0xd8c44280f3032a 0x76449d82c9059a 0x27b46c988e71b02 0x169c31785890fd2) (w 0x1c0c49083910b22 0x1c0e4908d8d12ee 0x364e142848b0cbd 0x25544b287b911cd)))) (q (q (q (w 0x25a42ee85d30bbe 0x35ac3d085910e06 0x22122c8cd8d12ee 0xe4429c870390aa) (w 0x14fc38147b98a3a 0x14741c887b91b12 0x2552381cde112ba 0x17bc2f18dbb00de)) (q (w 0xc8c0c7885e8f73 0x25ec5998ab7110a 0x1ee46e3895d1b52 0xbac473893b03b2) (w 0x159c6bb816d05da 0x25cc6d989690e06 0x36344bb8abf0b22 0x92c31445919242))) (q (q (w 0x16443718d5c8e07 0x365a2c8cd8d12ee 0x36b40e88969175a 0x1e843a98a8b040e) (w 0xa0c03683f90f56 0x11844b989551072 0x36246c584910932 0xe3c1c8850912b2)) (q (w 0x1b8c35b85a708ee 0x356c4bd85911242 0x33821fccd8d12ee 0x17341418dad00da) (w 0x12644b989551072 0x14246c48d8b0922 0xfe434f896903b2 0x25dc4908d5b12f6))))))) (q (q (q (q (q (q (w 0x1ada1fcc5911b1a 0x25dc17689051aae 0x1ee61fc88e71b1a 0x25dc3dc8d591ac9) (w 0x1ee61fc88e71b1a 0xfd241cca9d0f41 0x16243f3c7e7166e 0xe441f488558b66)) (q (w 0x221634f89690c5e 0x362434b850912f5 0x25541768491120a 0x239c2c88477110a) (w 0x36344bb87b907f2 0x362c2848d5c87f3 0xfe62c883f912e6 0xfe23dccad30f0d))) (q (q (w 0x2e8a1fcc5910876 0x1b4c117867d047a 0x19cc12f8ae719fa 0x354c30b85e30cd2) (w 0x3744371896f1166 0x24146ae869912ca 0x35443e48ba50d3a 0x13b44ae895912aa)) (q (w 0x36344bb83f909d2 0x25821fcc9210722 0x2e942d383f916fe 0x17d42ee8daa8b23) (w 0x24843f2859112aa 0x2fd45c645918b4e 0x22161fc89611242 0x239c4b2869b120a)))) (q (q (q (w 0x16443e485f50bd2 0x16443e48884953b 0x1f263f38dac8b23 0x24842c885d312d2) (w 0x2a744aa84870b4e 0x1f222c8c3f912c2 0x2a744aa84870b4e 0x1f2649083f912c2)) (q (w 0x24143e48da512d1 0x20e41fa45918b22 0x255424385a70722 0x25a41fc8961153a) (w 0x16462c888e70bbe 0x24ec4ac81871b3d 0xe4417682ef120a 0x1f261fc89611242))) (q (q (w 0x24141758b591275 0xfe44b089590d3a 0x2fd43e6878d1242 0x1f263e488e71242) (w 0x18b43f3c2810cbd 0x25a41758d3b1276 0x200434e8dad120a 0x36843d08b371516)) (q (w 0x24841c885cd16e6 0x25842758955090e 0x1adc4ac8d6307f2 0x16443e4895d0d42) (w 0x19343608b028b23 0x24ea41cc3f90b22 0x20e62c888391aea 0x15a45d68a791a0d))))) (q (q (q (q (w 0x25bc17688e7000a 0xf5435083f912c2 0x1f246bb85dd12ba 0x341c53c85a0800b) (w 0x1f262ee83d50d42 0x221647382ed1aed 0x24ec00289691b02 0x164441c897b0dca)) (q (w 0x18bc42a40059242 0x1b6242ac9550722 0x29e649088e786ae 0x29e43168d3b1b41) (w 0x24ec1fa87a1143e 0x121c42a89690dca 0x20e44bd800512aa 0xfd61fc89610b22))) (q (q (w 0x1b722c8c0e10595 0x17344424839946e 0x16002895507ea 0x35721fac5690f91) (w 0x25cc2f786b70dc2 0x215627586a1000a 0x21544ae83f91af9 0xbac6bb48559242)) (q (w 0x248242ac8551276 0xd146b0495d98ba 0x15dc50c83b694f3 0x14545ef867d0d02) (w 0x29e434a897b0c2e 0x1a744828b8d05d6 0x259c42f800512e6 0x24841c7895d12b2)))) (q (q (q (w 0x255403783f912c2 0x1bbc1784a1990aa 0x35a53cc00512e6 0x4741918cc50e4a) (w 0x1ccc64e837706f2 0x44b688af0f1a 0x35e44b440018006 0x1fa44138dad0db2)) (q (w 0x24ec1ab885512aa 0x286453c8b8d0dde 0x25741fc896103ee 0xe490800512e6) (w 0xad400186950001 0x25ec1ab818714f2 0x286437786e11276 0xfe44b0800512e6))) (q (q (w 0x21544aa806f03ee 0x1dc46f140019242 0xe4403780010b4e 0x144b98921071e) (w 0x3764442885512aa 0xe65989548003 0x1633984650cd5 0x19aa000c00112b1)) (q (w 0x6041bb40d78c82 0x1c96294855087f3 0x137a3b8c1f30b39 0x1a0c2bb4855896a) (w 0x22be12f864a910b 0xb72490c4a90829 0x1aa416e493b94d6 0x258620f854692bb)))))) (q (q (q (q (w 0xc3a4b4c2470395 0x110c1dc41318262 0x1ec24b6c40b0dbe 0x2674009800d002e) (w 0x137c1f084fc9433 0x192227ec6a509ba 0xd41dc4a6b84be 0x2a763538b0094f3)) (q (w 0xdc55fc441076d 0x15dc581c5791603 0x13b42b486171667 0x1764376869f0d6e) (w 0x2dfe01b81ca96b3 0x15e4122c577048a 0x31761a2885c97eb 0x1ab25ffc49517fd))) (q (q (w 0x2d457b4c9d8b92 0xc1e183813695ef 0x32ce248849d0025 0x33862db85c913a1) (w 0x27fc6a9c0f30595 0x1896312857c9aaf 0x3566558876d1849 0x1bb446a82810b82)) (q (w 0x149c2634d5b834a 0xb343ba87cb1abb 0x2e346b1c0f31ac3 0x15ac0d28d5b1186) (w 0xb8c45382eb1156 0x35626adc2ed113e 0x169c2f788d50502 0x2e0c4164d59834a)))) (q (q (q (w 0x9fc02e83bb11aa 0x3094102858d150e 0x16bc3b986fb0fca 0x1adc34f88cb1562) (w 0x68c0d28d5b1ab2 0xb8c45382eb1156 0x22fa5c1c2ed113e 0x13b427588c31ac6)) (q (w 0x69417188a71706 0x1dd43e584c69707 0x290e521858a9ab7 0x322a6b2c2811736) (w 0x17a445b806f0a9e 0x121c56b4d6b8b4e 0x1a413f8d0895af 0x2fee0d28bfa9a13))) (q (q (w 0x2f6a6bac68f1175 0x7b45de4bdb81da 0x35de6ba88d8977b 0x149c36b4d7d85c6) (w 0x3626034811c9b03 0x3092532c1a514c9 0x185c6974c258502 0x1dcc3f2858a9b17)) (w 0x1b1b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,109959283499049),(2,9445818463007429746864),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(19,515044718053547161499015979150),(33,1612345848115683335),(62,3166850110876437549465608523531967169692860433),(65,1121523314164293729),(77,1261037034869424133),(78,16913490106),(88,108312969494662),(94,436895897662758934),(107,77380144848956864486310063),(111,3579091732649453477926),(113,983009019136208714960434626591),(116,12214640694),(125,1744450650320982405170890815881220),(144,16644022392),(152,75564874335441879278280851),(156,4564081965550534640428572447301767),(159,25692182568136027200978956),(160,8449626707038779580580),(170,28412044404924499362005014),(184,99135754491495030840434705),(208,4058720581117305683999),(221,436900846740488257),(222,10773348927599370608644),(223,6863004042621361627236),(229,810742502202318980),(230,391851654179504150),(231,1026915284316102788),(240,10847144907794660253702),(241,10847144912193109417990),(249,819750800968704134),(250,1035923583082487942),(252,255035295425001063863829135382),(253,18777455051249496808386898365258137608),(254,31133566412661804285370376),(270,2515281252579394438835855339831324),(290,584377824689863841435209760933),(298,25635987503),(302,38884340957047103400135936313234882695),(332,8892384591956164354210),(345,837769598330101906),(354,8855446076609772716231),(355,19647332212727234408218646),(360,3210048754887929675798),(383,1878035133500973082),(387,981889732597473426),(389,1108009767241474203),(390,12214837302),(404,869298644079460476),(405,8633945525139679756445),(410,8560320698774472663204),(413,4169428079253632892950),(421,1130533811484336284),(431,210013029621791),(454,80273342496835),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(463,2109625634075198725154377962881032),(467,27716862014),(468,4169432591648816554025),(469,2150183033198643116711202311913476),(470,11953940565911115702276),(472,7969916788280344584325),(475,112163609419908),(476,125358017388676),(484,12027664488512367419398),(485,12027736546106405347334),(486,6653437518339196800118881595760708),(497,963883583378350214),(498,1035941177416278150),(499,1035945575865442438),(503,1080989261941514281),(506,616564870247994037285955223720),(508,11806353092076257116189),(514,106389641590200916993515552),(524,15053020595190753755202),(526,923326993851793540),(529,932334193106534532),(532,986377388634980484),(534,119860593524899),(535,1080969466973855761),(539,15385070990219155111948),(543,4868332964281059952614886513688712),(548,7674566192526900969608),(551,108211847831768195266109472),(552,227052842434582),(553,7674638256168252850309),(554,12986944721041146249247),(556,124825760262757319745069129),(557,18858582120),(559,75264192600710592740270276),(578,8191327264457543311495),(583,2271892346101135253292025345753104),(601,170427993604127),(605,119861130453138),(614,3468379737510031573012),(622,999917878962077846),(625,1013428127551529110),(638,69823657410009289765077124),(640,138555311251631),(641,554661822473859659052858130574),(652,16913268892),(653,3088737),(657,1585320401255530527),(662,1396151622304055327),(679,163279624388616),(695,31433842382079912250097672),(712,170434436251703),(715,125356539822133),(716,125357210992693),(734,8855464075059792781364),(735,119310434181207),(776,13429788193594314358828),(777,235851754487840),(778,13429788191944442740780),(786,8449626711987856973988),(787,1080994217999302828),(788,1135039063399170220),(789,1135037413527748780),(797,13503521126143398363182),(802,131957436235982),(803,131957436235950),(804,131957436039342),(805,131407076245678),(828,194071185047614),(863,138555311210682),(867,14351864145614343290884),(879,8560262142083443769477),(892,1135044007576961109),(893,3481897),(894,14499438098204019703812),(895,16912121909),(896,109956800258057),(897,1135039063399170237),(898,14352044302795457003554),(899,14942159955973048942596),(900,62870636653085369849487502),(901,15089733908562725355524),(902,7748447747163028619411),(903,229253879201812),(904,138550545711189),(905,4169401049956535664648),(906,180871810433032),(907,1261048029985800197),(908,72845455256526777146785932),(911,3481873),(912,3547409),(913,16107995248),(914,1585320400987095071),(915,2031844),(918,3449113),(920,3514649),(921,3547417),(923,3350811),(925,1441187619047702557),(927,3252517),(929,3350821),(931,3350823),(933,1396149973036613663),(934,2892073),(935,1932106369059070017),(937,3547433),(938,14352044320389790793794),(939,210013230997535),(940,14610298719827390726178),(941,14942340130748496445506),(942,176478126473248),(943,15089914065743839068194),(946,2531609),(949,3547445),(950,2548009),(952,4990062092083231716626004767473798),(955,176473763921928),(956,3252551),(958,7084274891259944075280),(960,292764215570333718),(966,3547457),(967,3318085),(969,1080973869852729385),(970,3318087),(973,756685010740740136),(974,1026900988382969956),(978,4169450589554852831249),(979,92368641007625),(980,2941257),(982,900800198816596040),(983,14610298737421724516418),(984,80273342496852),(985,864771401797632064),(986,1134987379439861884),(987,1080944183911415920),(988,2695489),(990,2793793),(991,1720437186975481918),(993,2398346971950310670344),(995,3449175),(996,616564870247980526487073112232),(997,3514711),(999,963850593599782998),(1004,3514721),(1005,819735405523927094),(1007,3579091732647238598664),(1008,10470203527),(1009,3449191),(1010,3481959),(1011,111225344864159681416273961),(1014,176478126587936),(1016,16912449589),(1017,1035908187637710950),(1022,3481969),(1023,1008886589873487968),(1026,810728206269186100),(1028,3449209),(1029,8892375604550803497161),(1033,657604719426961424),(1034,1117012568181407864),(1035,3121473),(1036,8560329705973257527462),(1037,3137905),(1038,8560329705973257527465),(1047,238048428613654),(1052,4058720597062372016160),(1053,210560637919254),(1054,109960826789897),(1059,60479649857568),(1066,9076798003793396162710),(1072,1697892797807820832),(1084,1616826354777767958),(1090,1062977070777917636),(1091,711649014467035166),(1097,70126110225837986101665990),(1098,508963389252026400),(1111,131407076245681),(1112,72846082639502610793832584),(1114,1867897),(1139,210014103412791),(1140,8486403092793753395252),(1155,1080990366486618164),(1168,72846340934460285912645768),(1169,34156139369260885760835601),(1181,6490980194982786978697902001881120),(1182,25637543998),(1195,1585329197751541825),(1197,186922681532445),(1198,7932955736241568268438),(1199,99136086640987943144554504),(1200,1008928925903593630),(1201,382843353869484040),(1203,436895897662758920),(1204,810740302977540228),(1205,31435650338658765123092488),(1206,71637415128356456089854150),(1208,67798091991572551582523688412303081520),(1210,13577880128860883583024),(1212,1116972980930379896),(1214,8633945523490613641361),(1268,1540287703718486089),(1269,15301509173),(1270,3547447),(1271,2892057),(1272,154487894032416),(1273,210013029589023),(1274,3468379737510031573000),(1275,3383639),(1276,2810185),(1277,1544791853705510950),(1278,31133308234815862091358230),(1279,3383607),(1280,2547993),(1281,154485544902678),(1282,279253415614398484),(1283,3136225745947647541270),(1284,170980568129567),(1285,2810177),(1286,170427993677865),(1287,1261055728110796820),(1288,210014305050686),(1289,14647012062339642089476),(1290,2810137),(1291,154487692648470),(1292,119860593524820),(1293,609136625549340423124380074134),(1294,14508622639546173476732936),(1295,3383679),(1296,56826191963905616159858828),(1297,51682885484566),(1298,5838921759),(1299,8744567407048492089396),(1300,1067421288924741716),(1301,1157564209166024768),(1302,8633945526239057166495),(1303,9150310206077084893214),(1304,1261048030589878294),(1305,188572754493472),(1306,3137889),(1307,1724931989905735712),(1308,423374103261970464),(1309,111225640025578959729721392),(1310,131957435981998),(1311,3416405),(1312,15301845076),(1313,1337629569448730662),(1314,1445708813008764960),(1315,279804976653788186213557207060),(1316,8523368657784919367830),(1317,75264709082523058977366166),(1318,72845455265533977341075596),(1319,15302574166),(1320,29319919473864323226796064),(1321,8191327264457543114887),(1322,210013029670967),(1323,76473745654672370307825840),(1324,9334908288592877338778),(1325,1855518784765689888),(1326,4169428067158266871840),(1327,495431697299800096),(1328,2629943),(1329,176475777458214),(1330,2398355982998929956896),(1331,1441187618577842208),(1332,31435650401713008532815880),(1333,131957436039345),(1334,37783101322570960462135344),(1335,34156213174255431560249392),(1336,4058707070318423572511),(1337,2150158270771006118241827568320546),(1338,7933005284632488460420),(1339,1697892797337960480),(1340,125358017388693),(1341,3416373),(1342,74356907868128918866485383),(1343,3137857),(1344,4058707070319363227680),(1345,1445715960505622566),(1346,9076770979995400429718),(1347,13208377720715449131049),(1348,8302007728899599098006),(1349,3383655),(1350,77380587593335931865440464),(1351,12885426229),(1352,14905446625006743552034),(1353,131407076188334),(1354,77380144857964063808397509),(1355,633896030576569881606447734944),(1356,210022760693822),(1357,1860047126223708230),(1358,9224412492627606724791),(1359,436900846740176918),(1360,1157564209165762613),(1361,1400655222401368096),(1362,125357747929141),(1363,11806353092076122857501),(1364,1108009767845642418),(1365,131953475846229),(1366,100067437764742),(1367,292764215570382880),(1368,170428664832038),(1369,391851654179454996),(1370,227053513662502),(1371,292766964819214368),(1372,154487893917728),(1373,2531625),(1374,2629929),(1375,13423386756),(1376,15302295637),(1377,9076816018191502762162),(1378,3578961117264472227869),(1379,188022998622278),(1380,12214255669),(1381,188573828309086),(1382,210562785665094),(1383,14362001461),(1384,227055460081734),(1385,3449161),(1386,950362887616233620),(1387,34155991763769906499420168),(1388,257520848090832965900962103304),(1389,3449143),(1390,3137847),(1391,51681207705638),(1392,125354795245596),(1393,1261038134985228295),(1394,623994323983129723818510745796),(1395,9335106447525834768546),(1396,3449129),(1397,122602929266720),(1398,1130533264211607716),(1399,12581147876616525348872),(1400,9335097462319832735940),(1401,9335097462319832735908),(1402,9335160511064610136211),(1403,8191075032088595030158),(1404,9335106447525364908189),(1405,23690199102),(1406,549703412597448901392638066830),(1407,851216067392225312),(1408,13423386789),(1409,8707908163813707940037),(1410,11806208974137992675345),(1411,210562987049040),(1412,1062977070778040389),(1413,12080619572),(1414,105565196558400),(1415,89464348029142593159110694),(1416,9335160511064878760114),(1417,53330005245983),(1418,12987016787982039982112),(1419,1589806406750928928),(1420,3579091724402914983968),(1421,579421832775745762476176982148),(1422,1585329197751541792),(1423,1044961022799618212),(1424,10957834394281592782856),(1425,5192920853161189796119410466488524),(1426,3210116313281057972253),(1427,13614165527149926465544),(1428,188569935462422),(1429,2398346971950310670356),(1430,900799097895395409),(1431,554664239993322381496915066910),(1432,1441220604597764125),(1433,1062977070778040520),(1434,226505905651744),(1435,3514697),(1436,9445818464106941358256),(1437,292764214899236872),(1438,279803768023161519357078847496),(1439,238046415061000),(1440,12987016787982039646225),(1441,98966516178965),(1442,14647012050793696116740),(1443,68915708509049479213768845),(1444,105563586043937),(1445,9445602263833211363488),(1446,436900843049091080),(1447,2629913),(1448,163279624372232),(1449,34154847844943360432537620),(1450,13245217148622695071785),(1451,67102393593621030745907350),(1452,9335174030110903541985),(1453,4624854909797813294788254985568404),(1454,1261030437799772177),(1455,53332152991776),(1456,1396198901773951014),(1457,9076816018191838306482),(1458,8412616116498780954676),(1459,436900845263970342),(1460,1040454673789214919),(1461,10920940906132697063462),(1462,70730683680981960566825122),(1463,25637150830),(1464,99136086609449551411879944),(1465,12101573072442572193833),(1466,34155733401264832295206932),(1467,202866405539872),(1468,436893146467696648),(1469,2287643984012358369288),(1470,1044961022798503973),(1471,887308094182588581),(1472,12101532526851584983081),(1473,1121506820281376803),(1474,138555311210687),(1475,8633927506343123763357),(1476,3023201),(1477,34156139369260888378179616),(1478,1026920227353051177),(1479,900805693085909013),(1480,138553766936661),(1481,1265547233580154912),(1482,5571195963676301721608),(1483,8744567407048491966516),(1484,98967321485352),(1485,10920981438529343397926),(1486,125357211164736),(1487,1080949679992774677),(1488,819740899793092629),(1489,9335097462319832473764),(1490,3481929),(1491,210014305050718),(1492,24092983358),(1493,71333560125763489279221905),(1494,1121523316177813670),(1495,74357239914028594649227462),(1496,180871810416648),(1497,9076811514592278274246),(1498,972895730301067411),(1499,9150553435095270719608),(1500,74959341208183481526050880),(1501,12654934849062871531528),(1502,74357719601440902503391407),(1503,544992735355519031),(1504,4612194981816907989030),(1505,15200626083974682902576),(1506,47832447049750),(1507,1612350795918647366),(1508,13577312604388730921008),(1509,4058752127208505458726),(1510,1121525515468800072),(1511,1153060609606516845),(1512,77379554463065167451390111),(1513,77380144799408473029337248),(1514,1121524407836770376),(1515,1860096054491144230),(1516,75564874335441879278280861),(1517,5839003679),(1518,2064505),(1519,9445872513900143747260),(1520,9445858995404277252220),(1521,131956831281236),(1522,8855401035659521876039),(1523,9076843046387410083975),(1524,99136086640974748669059080),(1525,31133049917342388060471318),(1526,1116979577060253751),(1527,67102393539577835217404049),(1528,5030552625516973389041000359534712),(1529,70126220906302428157116551),(1530,71335183677961894706446504),(1531,1080943079768596521),(1532,9076816013242291151026),(1533,13208337187767973388323),(1534,8855301943827497287845),(1535,71939277553794800009076881),(1536,1080943081043664937),(1537,9335106449725394895010),(1538,9076870068535266418886),(1539,963857187447693335),(1540,8855301925678172479529),(1541,9298185943824139460677),(1542,131957436063918),(1543,13208332683068834390054),(1544,210013231210558),(1545,123314603042287727034376258),(1546,6678428501746964791380),(1547,9261373529272213880982),(1548,1261025489796005893),(1549,2854839790051077604077932049247307381865685137),(1550,15053002578593220976646),(1551,11806425149670160670752),(1552,16644866132),(1553,1657386792460812336),(1554,10920981455572914479139),(1555,3023129),(1556,7932901679850289528979),(1557,968373436358566035),(1558,74960817064829909455634552),(1559,136354743648341),(1560,16644866133),(1561,9150454357554480742416),(1562,2515288693821595319438654726225964),(1563,125356540076086),(1564,74356907868128919269482655),(1565,9150589481488032718968),(1566,123314344747337198942650434),(1567,1010265461698437987236273733664),(1568,9076798002144061571143),(1569,163281839251494),(1570,53332421361696),(1571,12027664488512367419431),(1572,170428463505427),(1573,421967749342159459622661945971800344248324),(1574,1116998822607650870),(1575,193520556793888),(1576,77380587633869427754631340),(1577,846776247694557221),(1578,119861130453143),(1579,5030646713494869977243921834754168),(1580,13208337187766832390185),(1581,1720435537305067551),(1582,9334917296341484306460),(1583,31434469634430462828249096),(1584,237501021814816),(1585,122406174359337265258348548),(1586,981897982156210240),(1587,911158024905821670478988050469),(1588,16643981413),(1589,99135754586077220890550313),(1590,62871559003799854209179781),(1591,13577871053491706593360),(1592,1585329197751574560),(1593,869283249304879120),(1594,29058588703),(1595,170428463505439),(1596,20804198431),(1597,70125667467947571359654023),(1598,1585320401457127453),(1599,9445602263833278414911),(1600,7969961827575153287318),(1601,136354743689336),(1602,9150553421901131186296),(1603,74960485212607560323203220),(1604,1139542110049312935),(1605,1333122667058061320),(1606,1261054627659644933),(1607,626468388717372965990725599380),(1608,42041724006838508032711102438137127057),(1609,25636462686),(1610,72846562344937562421198993),(1611,74357719601440902302326985),(1612,12101532530700077023273),(1613,1720568578212225056),(1614,206716307120201),(1615,1261048030589878292),(1616,76473450488747290592059524),(1617,89464347758918367367462917),(1618,15301812324),(1619,8634103167071704154212),(1620,10920940921525859852293),(1621,544992731664138260),(1622,15680200863405396246536),(1623,10367538570177045381128),(1624,31433842382078812738453512),(1625,8634089656273023344775),(1626,74356870862035935812698271),(1627,972895723387936791),(1628,77379554490087314904653984),(1629,72845418376549429549342860),(1630,8892371093253319286929),(1631,70125667499476617243271303),(1632,77379554463060768935116959),(1633,76471568700152851159310493),(1634,122105418783587037975224354),(1635,74357830281905344559374511),(1636,981902380337037398),(1637,257520848090832965900827885576),(1638,70125667463443971732283528),(1639,257511175503540295367743766536),(1640,1265545583842869270),(1641,9150287690829337731133),(1642,1950094376940568608),(1643,176473763905544),(1644,1139547058992291960),(1645,1035950524204638342),(1646,176475777458198),(1647,8523368657784315240595),(1648,1080990362527146057),(1649,72846340893919642727358599),(1650,89464348038150891455676424),(1651,1026929028479910053),(1652,15680200863405396230152),(1653,70126110225834137407783044),(1654,77380144655278989489987729),(1655,25637544030),(1656,999917878961037335),(1657,247718872374042632),(1658,8892375604549394137252),(1659,2109625643747786017824911181217800),(1660,9150670547930928717944),(1661,15302459464),(1662,9445872508951535780027),(1663,53332622688288),(1664,5132058759699407531524040141357188),(1665,34156213156237183216386080),(1666,138553766740053),(1667,609136625549358428175966994566),(1668,2398355975301274697745),(1669,5192923331761462141452026243301538),(1670,76473745654669070161535025),(1671,15302311990),(1672,7969961824274000961631),(1673,12101951378659562012680),(1674,15302393920),(1675,1121501872478748726),(1676,8892375604550803300525),(1677,70730204155725630730969234),(1678,170428664832022),(1679,227053513662486),(1680,154485746229270),(1681,2941239),(1682,14942340134597927993410),(1683,14610298741271156064322),(1684,8855193826645483528232),(1685,75264709141079201391853665),(1686,16913358949),(1687,1062977070912282788),(1688,1121526065091354820),(1689,1121523316177797229),(1690,9187455948035270967336),(1691,1724939137402593318),(1692,1531279404348022813),(1693,1121527164602982497),(1694,188022797295671),(1695,14130714927699797540944),(1696,12101573076290862874641),(1697,15200585535083281694728),(1698,77380144848956865694474416),(1699,508963389050642454),(1700,1531279404348022804),(1701,77380144799411771631280288),(1702,77380144799411771564171424),(1703,170428463505443),(1704,188022327394359),(1705,170430141284407),(1706,9224480049372071608498),(1707,227054990114871),(1708,75264229359008277697208355),(1709,170980367065110),(1710,188022998622230),(1711,548917),(1712,436896996302045206),(1713,53332152868902),(1714,279807698175922022659249217574),(1715,1261037034869596182),(1716,1261061226339942420),(1717,75264229485095871781797910),(1718,170430141308983),(1719,11806208971389683367967),(1720,3210116313280386695197),(1721,1544788004341030967),(1722,991267),(1723,2031651),(1724,1121523316177100897),(1725,1585320400987365405),(1726,12282404899),(1727,11806353092075787296797),(1728,210014103674967),(1729,74357719601440902302261449),(1730,8781695141208057897161),(1731,13909313446075121041416),(1732,1261030437799755793),(1733,9335137996366082252964),(1734,1400679964231917606),(1735,5192853998655858964055549866664086),(1736,70126220906306276448305288),(1737,111225344864159680946511889),(1740,77379554490087314904318097),(1741,1153058409375654104),(1742,391851652635869204),(1745,1153058409308422345),(1747,176477321068573),(1751,2398355985748178763798),(1752,1585320401457127455),(1753,1153058409979633880),(1754,1153058409308528856),(1755,1720437186975244343),(1758,9076798002144061571207),(1759,8191327264457945768071),(1760,75264192600716641195188359),(1761,9445854497302006915273),(1762,74357129229057803179778183),(1763,1121528813937500375),(1764,9335137996365948010660),(1765,70126147164359930502480004),(1766,31435281372250444273213448),(1769,8707908163813707849909),(1770,1261048029985816593),(1771,188022998622275),(1773,1130525566757953671),(1774,8302007728899800424583),(1775,1044962122512498852)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695528,get4 s2695528 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695528 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18bc45b85ef11a9 0x169c0d2858b17f6 0x36563718d7697f7 0x365e2e582e9113d) (w 0x367e6ba82eb11b1 0x15dc28781c9076d 0x231c2b486170af2 0x17342e388cb11aa)) (q (w 0xbb444f88b70b76 0x36866ba88d90b4e 0x232c6d2c5b511a9 0x231c33a869f17be) (w 0x36842768b830d6e 0x36542d382ed113e 0x36926d0cd7511b2 0x1a7c2bc88cb0c2e))) (q (q (w 0x2e0c35b88c70cee 0xaf4176889f09da 0x35d446c85a71b42 0x362c4634b839b2a) (w 0x17342e388cb11aa 0xaf45c188b70b76 0x169c176889f1b42 0x317a463cd7511b2)) (q (w 0x227c46381a3034a 0x229c6cf88ab05da 0x2e0e6ba88d91afa 0x22fc0b68d7110a5) (w 0x1a841dd8a970a26 0x1adc20984151176 0x22dc41684ed0956 0x2e0c02e806f00d2)))) (q (q (q (w 0x229c46782ed113e 0x35d446c8d951afa 0xbac6ac88aa905b 0x229c4168d7511b2) (w 0x1bc62f482d9afa 0x231c41688b71707 0x35f445381a3034a 0x20b417588aa905b)) (q (w 0x227a416cd7511b2 0x35d446c882d05da 0x231e59484c6905b 0x3cc4168d5d1185) (w 0x1dd43e58d7d114e 0x229c0d280f3059a 0x1a846e14c5f9afa 0x317e62f88bf1ab3))) (q (q (w 0x317c45b85bb1705 0x22ac0d181a51196 0x229c176889f05d6 0x341db4b839afa) (w 0x145431e850d0aee 0x33c46a88530c2e 0x1cc4645811d0b9a 0x233c3b987750df6)) (q (w 0x20b44618d3b0ad2 0x214e45b806f1176 0x2ac2467c1c71745 0x22fc5c684eb10a6) (w 0xbac4558187034a 0x20b446182ed113e 0x1a7c35b8d7d114e 0x229c0d28d631706))))) (q (q (q (q (w 0x214e41688c31afa 0x22dc2ee8bfb1195 0x1bec3f2820500de 0x69407982cd0ee6) (w 0x169c176889f0346 0x68e6be88a710a6 0x2cf46b58cb703f5 0x22dc46a806f090e)) (q (w 0x2e340c385e90bc6 0x22fc35a82eb1156 0x227c42985a70346 0x35f445381a505da) (w 0x68e6bb882d1186 0x19220d2c1c915e5 0x309444f41fb88e6 0x1b8417688ab11aa))) (q (q (w 0x201c35688d90dca 0x68c3b989ff0df6 0x22de2b48c9690a7 0x34da45fc7e30b15) (w 0x22aa465ca110c5e 0x35f445383571b3e 0x35f445388531a9e 0xa040c38a6490a7)) (q (w 0x1b8446a82ed113e 0x68c41688c31aee 0x20b66be88a706ae 0x1b9446a8d9711b1) (w 0x22aa0d1c1a30dd2 0x68e42981a3105a 0xeda416cadd0db1 0x14745d348538886)))) (q (q (q (w 0x237434a88ba913f 0x12242aa41a38346 0x22ae07084e4914f 0x1674461c46b07c5) (w 0x23663168d8091ab 0x34ea392c1770e49 0x13b435b48d991b2 0x2996293854c91bb)) (q (w 0x154a59ec6a71779 0x1a7445d4b8388ee 0x192a0d1c1a31146 0x228e335867308ca) (w 0x145445dc037076d 0x19ca5dec5790aee 0x19aa5fdc61d0946 0x30961bd862d04da))) (q (q (w 0x377253cc44114f1 0x16ac0214c5f89ce 0x322e34f8d2a8087 0x3552525c6a11495) (w 0x16d45434c978d3e 0x4e62128138950f 0x30d2635c5c718d5 0x5e40d04c358bfe)) (q (w 0x32de0c18d088343 0x306a22cc53308b1 0x19dc2d14c1b831a 0x11ec22c459f8b3e) (w 0x168e19f8c1a88b3 0x306e2dc85c51381 0x342647e80771099 0x318e0d180cb18c5)))))) (q (q (q (q (q (w 0x81268dc0171a35 0x19ca695c1db00be 0xb3269bc61f0536 0x25240e188e503b2) (w 0x251c30b8d310afe 0x27b425f86990736 0x131c3e28a3f0f9a 0x353e293891f01e6)) (q (w 0x17bc17184ed128a 0x35564a084eb1286 0x322a6b1c51310b9 0x14344a48c650c7a) (w 0x145434282cd03b2 0x25041718d4e9ad7 0x15e26a7c513128a 0x35d630b8bdf0cfa))) (q (q (w 0x30c15f8d4f171a 0x251417688e5068a 0x2ef26a7c6e10a26 0x2f7c35b867d09d6) (w 0x250c5c686a10c2e 0x251417688e5068a 0x19a26bbc6e10a26 0x15dc5de86410812)) (q (w 0x19d433e822f0d6e 0x185c67e8bdf038e 0xb045ce83450dc2 0x131c3e689ed1ad6) (w 0x353c6bb852701e6 0x23941a2894d115a 0x2504171891f05da 0x14546328513128a)))) (q (q (q (w 0x3cc4fe4bbd8a1a 0x25245c6893f0a4e 0x2ef42ec85e30bde 0xbb417188e5123e) (w 0x34524fec513128a 0x3cc68b4bbd8bc6 0x285650a8d509a2f 0x3cc03783c10232)) (q (w 0x2ca60798b289a9f 0x1741cd816d12c5 0x12a4209840b0ace 0xeec28e8527128a) (w 0x35545948d51098e 0x33c0ec8d4f127e 0xbb447289fd10ba 0x2ef4171891f01e6))) (q (q (w 0x2e72594c9410dc2 0x1adc6aa84ef16b2 0x130459489490d3e 0x27f442e8941019e) (w 0x2f7a594c6e1177a 0x15dc2bf867d057a 0x185c03789670736 0x25146aa8b8d127e)) (q (w 0x250c3508dc70d6e 0x33c17688e51652 0x2ef44fe885d1282 0x39c26449fd8dc2) (w 0x285c08b4b298782 0x2d6617d82c8942f 0x4625cec3c10b11 0x27146534bbd81e6))))) (q (q (q (q (w 0x35561e084c8994f 0x303e6078d230599 0x2712691c2330379 0x12244254d6b8d26) (w 0x1a344bc4d77890e 0x1a344ee4d7d8f3a 0x5c4094d8b938a 0x36564248013001a)) (q (w 0x195c32f82371869 0x28de51b8ba69b2f 0x33761ab8cdd06e9 0x367e024804d09b9) (w 0x368635283d51765 0x58a6d2c5310dad 0x1e7c1e54da98326 0x14c42998a728797))) (q (q (w 0x5d408d4dab8346 0x1b8435b4dad81da 0x68c03e4db98d42 0x1b1e0d186c680fb) (w 0x1c2a37ec1a30df9 0x68c5a2470b8346 0x1c1e0d18706968b 0x1d7a548c1a31521)) (q (w 0x68c3ac475f8346 0x1c160d187048eb3 0x29ca07dc1a301f5 0x68c6624a738346) (w 0x8760d1821c998b 0x284a071c1a301c5 0x68c6254a138346 0x268c370899e8347)))) (q (q (q (w 0x1c1c3a281e09897 0x22de2ea88b69b77 0x1d5c66accd5104d 0x2f2a3abc17906b6) (w 0x1c6a5e5c62f0b52 0x197a038c0710d8e 0x3cc50b471b890e 0x1ffa6e7c0cf1b87)) (q (w 0x26e400b800d0026 0x376638584189ba3 0xddc1bd834f1989 0x1aa408084de9bbb) (w 0x1ae428b4de1896e 0x3344324de38da6 0x2db26f3c0d51bcb 0xf9426e4b6d8352))) (q (q (w 0x90c1c54de989fa 0x3b450b4deb8496 0x8a41a44ded82ea 0xf842d04def843e) (w 0x1eba0f4c6a503d2 0x18ea6f8c5250a3e 0xe746ec425784ae 0x37ce57488208c77)) (q (w 0x16d40ec86d90406 0x1a2c4f04df58c5e 0x180c30486d29bef 0x22ee45d85789bf3) (w 0x181c30184210aee 0x37ee0e885a48843 0x37f62ce80590b35 0x26726ffc6070c0a))))))) (q (q (q (q (q (q (w 0x303a700c9dd0d1e 0x1a744ce4c0f83b2 0x38160ec82c89c07 0x1d2a703c69b194d) (w 0x287c508474b83b2 0x262c2f485789c13 0x180c1018b9b035e 0xce43694e0b8c0e)) (q (w 0x1a2c34889e1122e 0x38364ee86030c12 0x81a707c7330231 0x1a6c48b4e1183b2) (w 0x37e270ac2eb1c27 0xca46fc4e178dca 0x2782194c22b13c2 0x385c48b8e198d2e))) (q (q (w 0x11421c0c38105d6 0x1a41034e1781e6 0xf2e38583ca9c37 0xe061c383811c19) (w 0x245a706c035076d 0x6bc2bc4e1d8d3a 0x15e45bf85769c3f 0x181c30182251c43)) (q (w 0x389602a81f29c47 0x26e437684af0cd1 0x181c30186051916 0x19a43738df69c4f) (w 0x27743018605095e 0x89415082a31c4e 0x2daa6fbc3810456 0x173c35688110ea6)))) (q (q (q (w 0x1e02714c3d51316 0x4da07bc0f702f2 0x225c0b4816b0316 0x3c02a805101ee) (w 0xdbc0f989ab0a8a 0x167c35386a51266 0x109c11686050b36 0x26e413686070856)) (q (w 0x8ac11282a11bee 0x1e0207bc381129a 0x132a213c18701e6 0x109a215c5271ae6) (w 0x25346fb89b904da 0x1dc2265c3811266 0x132c4d586a507c2 0x3dc303822b0c0a))) (q (q (w 0x151671189c48997 0x277447c826d1c51 0x89415082a31c4e 0x74407b83810456) (w 0x181c26586a70b3a 0x6ec4a644cb8c0a 0x26ac1c085270776 0x3dc6fb89b90996)) (q (w 0x6ee34689c481ef 0x3dc2ec85d11b15 0xe0411582250546 0x27140df857881ef) (w 0x181c301822d0456 0x6fe348868d122e 0x175c0dd44cb81ee 0xf8a0ddc0f70996))))) (q (q (q (q (w 0x1672265c4e909da 0x277434f85df041a 0x3dc30386050376 0xd6c0ba837881ef) (w 0xc4c18c875e8377 0x26741768e1c8ee3 0x6fe0df89dd0f03 0x1bb44dc84271719)) (q (w 0xa8c13682f10d6e 0x2534161822b044a 0x37a4eec8f90702 0x11dc25789b90a4e) (w 0x1a8435789ab0cd2 0x180c30289dd01bf 0x8ac11282a30542 0x253407b89cf03b2))) (q (q (w 0x37a4eec8f90702 0x338a06fc6030c0a 0x12dc1cb842107ae 0x1bb44dc84271356) (w 0xaec06f86b70d12 0x15dc2bc8e23006e 0x234c30481d913ba 0x253413686070c06)) (q (w 0xa8447c80f7139e 0x8ac1c082250546 0xa8c3708e1881bf 0x245c1158381044a) (w 0x24cc35182e30d6e 0x271206fc1bf01be 0x245c71188d38d36 0x1bc66749dd85c6)))) (q (q (q (w 0x24cc0ec8357030e 0x262c2dd89dd19c7 0x19a425784ad1372 0x9b430186050d66) (w 0x23e407b89cf129a 0xe0411282a30542 0x149c67b42a18456 0x6fc15080de93bb)) (q (w 0xc5c1908a7281bf 0x37e06f8e00837f 0x1d62150c18706f1 0xb8c70943178e7e) (w 0xa8c2f189c50643 0x37c1158381044a 0x9b403781fc8e7f 0x24ca67bc0f7139e))) (q (q (w 0x271447c8cf70e7e 0x19345e683c10bc6 0x8ac1c082250546 0x33de07b89cf01be) (w 0x1bc48b80d512c5 0x27141d18187171a 0x9b439f8ce28747 0x23e42d380f7139e)) (q (w 0x894151864d179a 0xe044a680df0456 0xa8c2f188d28e7f 0x37c1158381044a) (w 0x225c0708a8891a7 0x1d244ff874b059e 0xd5c0fe82070776 0x245c171893303b2)))))) (q (q (q (q (q (w 0x26e4274806f11a6 0x271467b89ab0e7e 0xa8c32685e3179a 0x9b4115822511f2) (w 0x3dc4e78381129a 0x37c10a80df0b4e 0x3de037820881bf 0x1824188831d17c1)) (q (w 0x37c70042158c06 0xade15b837a81bf 0xe0630386030af1 0x151239fca43161d) (w 0x151617182e70642 0x1a7c2ce8dff03e5 0x2a2c54389cf11a7 0x3340db82b90ec6))) (q (q (w 0x388c47c8871138a 0xca4177833f122e 0x19ac4ec86070456 0x24cc301860501be) (w 0x27846fc83110a8a 0x149c6ac89aa8653 0x273c4c5862f0dba 0x27643038c8b163a)) (q (w 0x180c30280df0cd6 0x1a8427486b69513 0x21c40678a0f1356 0x2a244dc8513133a) (w 0x1e2c50f872d0fb2 0xc441bb87830f0e 0xca44a683571bf2 0x2a264f085451266)))) (q (q (q (w 0x5f44dc851310e1 0xca44a68a89030e 0x1814469432993c2 0x245a115c6070456) (w 0x2a2617588d38d2e 0x234a551caa31aa5 0x2e32587c32905da 0x2ba41678e0b01e6)) (q (w 0xde43c1878713fe 0xe025f0c281030e 0x2f046fa89c5035e 0x8ac14089cf03b2) (w 0x25341ab8b0f11f2 0x19ac4ec83291512 0x24cc301860501be 0x2a244f043298a8a))) (q (q (w 0x2e722a2c3290dca 0x20ec36e4a899516 0x2c3e29380f306ae 0x23e40ec85b517c1) (w 0x273c37089d905da 0x181437189b91916 0x253419483570c0e 0x2f064ce8e1d0a8a)) (q (w 0x3494609860f1715 0x2a443af88470a42 0x1cfc189831903aa 0xa042da89c5148e) (w 0x245c47c8e2301aa 0x2f0449982e305ce 0x273c3178187133a 0x1b844dc89d91916))))) (q (q (q (q (w 0x181c2fe86050dc6 0x15144a6832912de 0x3552307cd2d0bfb 0x161c56f473f93ee) (w 0xd5c58785270856 0x34445b3442b81e6 0x12dc44b84210162 0x10ac0ec89ab1626)) (q (w 0xaec49988f90d12 0x253430482e305da 0xca435986af0a8a 0x15dc3028c8b139e) (w 0x27141c086030c0e 0x17f44f088d30c1e 0x181e1408df48843 0x8ac47c8357139e))) (q (q (w 0x253417182ed1266 0x26e437689d90a8a 0xe040d783290842 0x2784469860f138a) (w 0x3cc19d422b8bfa 0x1f1c4f4432983b2 0xcee2938d811042 0xe062978177146d)) (q (w 0xdea210c48714c9 0x149c44a45458fda 0x182657187068bfb 0x2e9a307ccd706f5) (w 0x1f8c5ce46af959a 0x1abe1e086ae8d67 0x27744a683a31339 0x19bc23b85a7030e)))) (q (q (q (w 0x37c30186b10c0a 0x27140378e15129a 0x23e42ec89cf0bc6 0x8ac5e689d90be2) (w 0x1e1451f8d388747 0xc44438837b133a 0x8ac3588df90a26 0xe7e1ab839e912f)) (q (w 0x6dc1bd8abd0411 0x24cc1718917042a 0x212413f8183073e 0x25341d189b9095e) (w 0x273c4e2806f1c2a 0x17642f1866f11f2 0x18144ec8bcd0be2 0x1ac42d380df0c06))) (q (q (w 0x380c48b40df8456 0xc8449941b785d6 0x262c2ee89cf150e 0x1e2c54587d9163a) (w 0xc440c3837b0f06 0xa0411586b11bf2 0x6dc4a6878111f2 0x2a1c4e7421581be)) (q (w 0x262c3c185dd1516 0xb8c44b837b1266 0x144c438834902fa 0x8b411282151372) (w 0x8ac3588df90622 0x25343c088f90502 0x1c6a10ac0df036e 0x24ca190c9571712)))))))) (q (q (q (q (q (q (q (w 0xd240be82e3073e 0xc844dc851310e2 0x273c4c5862f00de 0x8544e285d30bd2) (w 0x37e43c088f90502 0x1ac42d3822d044a 0x6dc4a680df0456 0x8ac2e98d6a842b)) (q (w 0x34b2112c21513c2 0x37cc5cd422d842a 0xa041ab81d91422 0x284453f83748643) (w 0x24cc17188d28693 0x27142f4898b0642 0x8944e7822b045a 0x8544f0878111f2))) (q (q (w 0x37e0db894d01be 0x1d620dbc05307c9 0x39408b42159426 0x14ac31b86d6844b) (w 0xf0429884c48457 0xe7e3838cc4845b 0xe8e0d982770411 0x155206fc0df1c01)) (q (w 0xd4436c460388fe 0x1ac603287068c0b 0x2d123c0c06f07fd 0x203a424c75903ae) (w 0x3c438546138c26 0x304c2a9487181ce 0x197c11b8656912f 0x234e50f8ba6846f)))) (q (q (q (w 0x2a4247cc9f71a79 0x163a48bc35906a2 0x744167493383a2 0x218643086ac929b) (w 0x15324b7c23b0cc1 0x27dc6ae498b890e 0x26ae3838916933b 0x31724dcc0d90181)) (q (w 0x18fc2cf49c58672 0x144463249cf83da 0x1a410449d98a16 0x2786022820493bb) (w 0x275a51bc21b03c5 0x348c1034a658cae 0x161c1674a7f840a 0x185c2f28672959b))) (q (q (w 0xe941de8dd895bf 0x2e2e0f885a096cf 0xae25e0c01d1945 0x1b6a5e6c1b10632) (w 0x188c2be4be186ba 0x328e17d86da98bb 0x338e13c82710eb1 0x218a67bc51310d5)) (q (w 0x15fa688c9830a26 0x2512691c6170bca 0x323c4a94d2d9ac6 0x323e06f8903115a) (w 0x2d9e1ce83c316cd 0x8124f0c03f13c1 0x278426480410076 0xc6018896893c3))))) (q (q (q (q (w 0x163a4b4c05d040d 0x1e3c3a04d3d83b2 0x35ae33e85769ac7 0xb2a6c0c5d10aed) (w 0x188c0e540f581ea 0x36062b48d809b17 0x24444898a271232 0x8be06f822e9be7)) (q (w 0x2a5a12ec0df04b9 0x37c5164a9781be 0x2be606f8af8945b 0x2b925c3c0df170d) (w 0x37c1954ae581be 0x2c8e06f8b228657 0x2b9a601c0df1805 0x37c0064ae781be))) (q (q (w 0x168e06f85a2801b 0x4a4bec0df12f9 0x37c00b401381be 0x324606f8c90802f) (w 0xa62685c0df1a15 0x37c58d429981be 0x1f2606f87c89637 0x32ca1fac0df07e9)) (q (w 0x37c68d4cb381be 0x37e06f8b6c9a37 0x19825b6c00d1009 0xd4c5484df58502) (w 0x3400b87da9bef 0x37fe00b87b49bf3 0x3400b80130fe5 0x6440c688289c03)))) (q (q (q (w 0x4c5b6477d8efa 0x1ff432c4b6d802e 0x3400b879a9c07 0xe604080389c17) (w 0x37fa6efc5d71bbd 0x2a426ffc00d0026 0x215a709c3130632 0xf0c2644e158646)) (q (w 0x387625585669c33 0x28a70cc0f91c31 0xa541174e238126 0x4ac117428b8516) (w 0xdb41b5822e852b 0x382e0098e0a86d7 0x197a6fcc0131bf1 0x4342a846318c62))) (q (q (w 0xd340b44e278a4e 0xfae1f58d969c53 0x18ea6cbc6bb045d 0x34c385463b874a) (w 0x2d5c1174e2b8192 0x185c6b54b5786d6 0x38b614c838a9ad7 0x38be08180fd12f1)) (q (w 0x177c46ac8d50b41 0x38ce51e859c9c63 0x197a71ac0cf10e9 0x33c4344b899712) (w 0x38e607887069c6f 0x1f2c3ec8e27098d 0x214606788509c4f 0x2e9c36b8d791225)))))) (q (q (q (q (q (w 0x38f60e08ba29c77 0x1a3c17382e11235 0x390631f859c9c7f 0x3542721c50b1029) (w 0x14fc40a49fb93f6 0x391e320866e9c8b 0x131a724c527153d 0x3cc6b9c5271ae6)) (q (w 0x11641de8d429c97 0x185c2f385789a87 0x393e3c688029c9b 0x2642728c62d0b39) (w 0x97c2cf4e538d2a 0xcee317833a9cab 0x35b2707ce0f0f99 0xd44294e5793da))) (q (q (w 0x2752429c57b0af2 0x1a5449c4e598d2a 0x39765c98a0e9cb7 0x397e1e381df05a1) (w 0x26ca730c695137d 0x144400b4e638d32 0x393c1bc4e658a16 0x39a634c89109ccf)) (q (w 0x2e7648989071739 0x34ec698862d18dd 0x216419f89029cd7 0x2e4e5c9811a9cdb) (w 0xde2737c5131c69 0x5f45024e7184ea 0x39bc28988751ce7 0x1a3c4de89e701e6)))) (q (q (q (w 0x3cc34a8d7306ae 0xba41768951126e 0x2eea73ac68f1c7e 0x37325ddce190786) (w 0x2eec7158419077a 0x373602e8b7a9777 0x2b9273bc5330c75 0x2e941fe4e79876e)) (q (w 0x39f62898b429cf7 0x144c42c8b431ce5 0x24040798695123a 0x243c17789031c7e) (w 0xd5c3478e751236 0xbbc4818e3f1202 0x35cc73a868f1236 0x240417780f31206))) (q (q (w 0x1a3c71f8e751236 0x39ce16f88ac9c7f 0x15fa721c5111c85 0x145a73ac619075e) (w 0x143c5b64e7f89f2 0x1a7471f4e818a12 0x3a1603081189d07 0x17b40e283b30afd)) (q (w 0x1ace35988209d0f 0x162a744c6770af5 0x12ec64b4e8b9752 0x3a3e0e882cc9d1b) (w 0x3a4623b826d0cbd 0x34ce32b839b1a65 0x3a4e0c2848d0aa9 0xdda74ac36d05b9))))) (q (q (q (q (w 0x13b46a54e9799ae 0x2cfe59f87c09a97 0xde2718c69f1c61 0x2aa74cc189050a) (w 0x291474c4e9b812a 0x26f2522c48d0312 0x3a764a886eb0a4e 0x11dc1f68413131d)) (q (w 0x2b1c2a9805d0776 0x1ccc4fb87d3023a 0x13c43e087bb147e 0x20521f6c4c10a92) (w 0x37da74fc5090a1e 0xd6c3df434f869e 0x2be414580d69bef 0xa2c00243338666))) (q (q (w 0x179c30b833319fa 0xcce29a8dec800b 0x84c7268bfb0771 0x22c436f840b0422) (w 0xf1c6ce42118952 0x33bc645421381e2 0x2fee33a8bde9163 0x166c0e883bb0399)) (q (w 0x11cc57e41cd8b3a 0x2eb2677c64308de 0x99413382690a06 0x1b45f445038c92) (w 0x17642f189c097d3 0x24b42f189349b3b 0x24942f4892c9bdb 0x3a8e2f48e689d43)))) (q (q (q (w 0x341a281ccef0a05 0x1ff438d48c39186 0x2d760c28b5c9d4b 0xe2c43f834d18ed) (w 0x295c31f8c031922 0x2d74419829f095a 0x131c3e689ed0e66 0x1b94452890101e6)) (q (w 0x285a753c5dd0a4e 0x3a9a754c0ed02ee 0x2aac7418b990d3a 0xa5c35d8c509557) (w 0x39a214bc38b12fa 0x131c3e588251c76 0x2aac34e890101e6 0x2aae17582e50a4e))) (q (q (w 0x65c3998b5d1065 0x373c26388590f9a 0x1a740b6890101e6 0xbac1728b991556) (w 0x2b02555c5271d06 0x13bc35b82eb0ba6 0x152437284c11556 0x31460c28d889557)) (q (w 0x6145a08dcf93de 0x3cc0ec88c69683 0x149c17589131202 0x38ee17588e0918f) (w 0x2aac34e82e5118e 0x383c2634aab9d06 0xeec0e88bac9d4f 0x3ab62ee88dc9d57))))))) (q (q (q (q (q (q (w 0x3a9a6aace0f1aa9 0x18ea707c0ed0a6a 0xbac4874eaf871e 0x1adc1758ea29d63) (w 0x1a743728eb109da 0x3ad61758e7c9d67 0x1540288e29059d 0xeec5d68d0703a2)) (q (w 0x6544ff89f70992 0x46443f851d0e52 0x174c2b48e0f1d4e 0x242448880f300de) (w 0x3ad434c82eb1202 0x24046a789089c53 0x353e75a82eb1226 0x1a747598eb11c52))) (q (q (w 0x2aac172869d1c76 0xcf45bf4aab9d06 0xcf65ef85770af2 0x2aac351869f118d) (w 0x3a0c34e8e3b0d3a 0x14d40b78a16918f 0x33047404b7f81da 0x38a60ca84ed0dca)) (q (w 0x2f1443f4eb390fe 0x2f1607982eb1c52 0x353a714c2eb1225 0x1a8c34f8eb1178a) (w 0x2f141758900978b 0x1a744638aab0d46 0x231e741869d1c76 0x2402294c5291d51)))) (q (q (q (w 0x2372555c2eb05ca 0x33c69648dd8bd2 0x23644a44bc5918e 0x1a644128947174e) (w 0x253c5e285271c4e 0x231c34e890313fa 0x1b5c6bc894891b3 0x131c3e58825174e)) (q (w 0x3a3c5d64bc58a4e 0x132417183bb123e 0x1ca44a489ff13ee 0x24fc03781191aaa) (w 0x251c5e2894511ba 0x3a0c47288d90d32 0x1a7448189fd129e 0x1a744818d17118e))) (q (q (w 0x2f144a348d9918e 0x240c4fe894f0d32 0x236451588c70d3a 0x231c34e89031a2e) (w 0x25240ec8d6091b3 0x3cc74188e50d3e 0x231c46c86a3123e 0x1a42178cac978b)) (q (w 0x64c08b88370e5e 0x1424632442f82da 0x13b42178cc10a1e 0x33c5bf893f1106) (w 0x144c4a7885d0652 0x251434e890313fa 0x7640798bc51456 0x1a7c3518949123e))))) (q (q (q (q (w 0x3a0c46388e511b2 0x231e31e859e885f 0x103a5e2cb6914d5 0x8ba656c04b0772) (w 0x13b44924d1797b2 0xbb45864d4f9256 0x1a747144b0d91ca 0x289c19e4d618d3e)) (q (w 0x16d434e89111232 0x19dc33a85a70d82 0xbbc1758d610dca 0x1a6417582ef1732) (w 0x253a19ec8d9085e 0x7dc2da82f113fa 0x1a7c4a4842f161a 0xcf646c86a3067a))) (q (q (w 0x19c2217c9fd1205 0x14cc1f548d98c7a 0xb2c26384c90daa 0x1a7448d43eb873a) (w 0x2c361d78de293fb 0x35862bb8d8b0af5 0x35e61d981c90af5 0x20942a6864f0dad)) (q (w 0x193e4fb87cb0fa2 0x16826c5c01f097d 0x72455f4e2980aa 0x15e4747c5771c77) (w 0x27244f185690c2e 0xfa42d385c70b9a 0x3ac617488fc9d53 0xebc68d84930ce5)))) (q (q (q (w 0x15e42bb86b90532 0x3ade3c988ea9d6b 0x2f7c67e867d1d69 0x172c4704eb58c2e) (w 0x7146ef4eb99232 0x209c5d34ddf8766 0x278c75a89c89d77 0x169c46d85b50b5e)) (q (w 0x3afe19e89fc9d7b 0x1f60a1807f00f9 0x2cf203fc33913f9 0x38cc2d0414384be) (w 0x3b0e2938a229d83 0x5b46e185271771 0x6142d1884c9773 0x236c5128e491136))) (q (q (w 0x38d416f893701e6 0x3b1e28989bc9d8b 0x3b1a762ce351d8a 0x38d4762834d1d86) (w 0xb7c49b8ec381e6 0x21342d188749d8b 0x370c5a0889b02fe 0x24dc46d85270a52)) (q (w 0x254052452985be 0x142428788150112 0x5ec02e884d0956 0x21d40798dc31d4e) (w 0x2d2e5a58e549d93 0x59c05280b91859 0x2d2c152809502d2 0x205404483d10922)))))) (q (q (q (q (q (w 0x14741c585090a1e 0x21d45bf889b1d92 0x7dc29489bd0a26 0x3ad44f182df126e) (w 0x35e476288cf11b6 0x2fb2152c5d50ad2 0x3b145dc82a5145a 0x27242ea8569119e)) (q (w 0xb7c49b898f11b6 0x246c4e98699067a 0x246c758833d0d3a 0xcf403f833d0d3a) (w 0xb740f68d16854b 0x2d1c05445298d4e 0x205423b809517e2 0x2d1e28685150a9a))) (q (q (w 0x1b5c32786530411 0x1f443e687530a9a 0x387c3e5882513ee 0x2d1c2ea85690d9a) (w 0x30c71a8e490226 0x27dc3e881f713c6 0x1f343998b5d109a 0x2c2425f464f898e)) (q (w 0x30bc2ea85690d9a 0x226c3e28a3f0c9e 0x24dc0798a25098e 0xe1c1c48ebf05be) (w 0x1ba474e89d3131e 0xa9419e86eb137a 0x23f417489fc854b 0xa921c4c33d070f)))) (q (q (q (w 0xa9619e838900fe 0xb321c4c5e51d69 0x278c317864f9b1a 0x76434c89c90712) (w 0xcf475e88db01e6 0xe1c75f833d189a 0x3cc6a34387867a 0x278c74e8ebf189a)) (q (w 0x263c15283870dd2 0x12a456f42a5867a 0xcf403f82a4870f 0x3400987ac80ff) (w 0x1a3c03f42a5802e 0x1d963b282b880ff 0x300a3e2c53f1b1d 0x3afa56fc66b0c7e))) (q (q (w 0x3b0c7534b098d1e 0x278a5a3c0f300de 0x1ff424b84bf07d6 0x205451f89ff13ee) (w 0x142439587290e5e 0x39bc28785670232 0x149c29889bd145e 0x1a645a3851d0a6a)) (q (w 0x13041f484f30d82 0x1bc19e89771612 0x274a1f5c0f300fe 0xa62517c5bb1d52) (w 0xfac626429999fa 0xcf4584807f145e 0x23f41748b0887d7 0x15321f5c33d07d6))))) (q (q (q (q (w 0x3cc26389f70fa2 0x278c4de8487189a 0xfac37486eb1d3a 0x1a3c584807f067a) (w 0xfae1e888c680ff 0x2362463c3af15e1 0x187433948d98926 0x28be34789508c3b)) (q (w 0x14a203fc33d00fe 0x18f46c1433d86d6 0x154c6e78d948a53 0x2bc623b8493095a) (w 0x19ca584c6410cd1 0x38842bc8409047a 0x178c2b48d31168f 0x15a46988d9b1606))) (q (q (w 0x2fd45ef4b038bc6 0x1b8430b86750cee 0x18b43344bb98bc6 0x178c5a3857697db) (w 0x2fc60be8868968f 0x30925fac0070395 0x15443ee88470f1a 0x243c0c386170a4e)) (q (w 0x19f45ef831100fe 0x1a7448488dd168e 0x1b842f18bb90d6e 0x15e2612cac10c2e) (w 0x27f2616ce21047a 0x13bc35b4c25984a 0x331c1174c4d8d46 0x39da663c67d0d76)))) (q (q (q (w 0x2d9c26484c501e2 0x2f7c33e8b32898b 0x2cce2f186170dc2 0x21fc5b3c36b02d1) (w 0x383c239823f01c2 0x2d0c33486731aaa 0x15842b2855700de 0x130462685131d02)) (q (w 0x229437086b707d2 0x2ccc34e891305e2 0x185c2f18bb91606 0xfa403f83711582) (w 0x27f45cc86e1184a 0x2e662e88d2e9583 0x3ab2458c67d1161 0x60c6584c258d3e))) (q (q (w 0x1d6c48b4c4d80d2 0xde464689aa9a2f 0x26ae399878d0502 0x34be078805f1d4d) (w 0x351e46e86a305e1 0x381456ecadd0f7d 0x225e3af88969b07 0x18b43178d3b125d)) (q (w 0x36560c38dc29b1f 0x211a6e7c05f0235 0x149c707cd3b0c5a 0x395648388469c3f) (w 0x61c34c89111c3e 0x78a70fc52700fe 0x8e410082090b6a 0x1c1c1ac8745122e))))))))) (q (q (q (q (q (q (q (q (w 0x3c4087837906f6 0x34c724878b0ea2 0x61c71384270192 0x78e293807f0502) (w 0x1fc1b88d471cd1 0x26ac3f485889a8f 0x39de2da80e70986 0x242470f8d47121d)) (q (w 0x24426a3c69d1582 0x211c34c862d1a76 0x3954371890f0a4e 0x243c293807f030e) (w 0x2b0434e8d470dc6 0x61c03787de9a8f 0x395600388c29c3f 0x2dd23b5c76b1799))) (q (q (w 0x1d4c4b44b75830e 0x3a762438e1e92d3 0x358274ac1ed1d29 0x3aa60038ea7876e) (w 0x183e037817d0c1d 0x206e649881b1845 0x11ec22c86331785 0x2f0e1cd8d6088b3)) (q (w 0x1fa756c2751c25 0x246424385271c3e 0x2464482891503c6 0x32c45be89629c3f) (w 0x2464140885902fa 0x144c2b485d311c2 0x1fc34c891100de 0x387c48789190b9a)))) (q (q (q (w 0x243c73e869d11c2 0x2df634e88e11c3e 0x18ec1fd87a91739 0x1bc6aa80f101ce) (w 0x24642e68905122a 0x39f41f488e91226 0x2df448986af0a62 0xa0422c8e1f121e)) (q (w 0x1a7448c88e10b9a 0x1166560807f1a8e 0x3a5231dc17d148d 0x141425d48e98d4e) (w 0x2a7418780bf817e 0x139c6d042ad855a 0x22de35288b68a0b 0xfaa523c5e51ce9))) (q (q (w 0x1bb46a543eb8bb6 0xe1e37383869583 0x286a294c5db0a51 0x1b046f94a1b8d4a) (w 0xe461c883ca96fb 0xeaa1e5c5cd17d1 0x3e472f43ab871e 0x2e7623d8d4281f3)) (q (w 0x2dfa108c6e70421 0x17cc1084b7f819e 0x5f40378cb08423 0x350e3718c2497d3) (w 0x102a5dec06f1779 0x27026a5c39b0776 0xb8c22c4da18d32 0x1a64707892c9be7))))) (q (q (q (q (w 0x350c4958527030e 0x211a707c92500fe 0x14542868af117da 0x24d2578c6e10c2e) (w 0x1a644968af1112a 0x2bc603f8527030e 0x185c33484ad1069 0x1ccc49a8c510dc2)) (q (w 0x211c3ee862d1b1e 0x24b4578885b1af6 0x24940c386991d42 0x1fc2938e0f125e) (w 0x185c6e98bde95e3 0x1ccc6c4883497db 0x196466088030326 0x1424287860b1bf2))) (q (q (w 0x182c7014dd38da6 0xaf41bd85790f12 0xa043178dd30622 0x19dc5f689350b6a) (w 0x30dc2f488dd0cea 0x2204289885b02fa 0x353c371807f0666 0x383c4978af11256)) (q (w 0x350c7314af1924a 0x374e03f80f31ae6 0x2e6435c83af1a35 0x185c5f685291a62) (w 0x15a42ee869f0dc2 0x341c02a85029a37 0x1a7c1e88bff175a 0x3742281c5690bba)))) (q (q (q (w 0x14540c585030a1a 0x5f472e45039a86 0x210c28e850310d2 0x26ec65b8a230502) (w 0x350c4478dd31a36 0xccc1ab83710982 0x1fc57880f31ae6 0x3cc6b98e629a37)) (q (w 0x147470e88289ba7 0x131c0b6818302fa 0x1dd439887cb141e 0x144c6d081d9059e) (w 0xd5c6e984ed0dc6 0x8ba6d0c0f300fe 0x374e339866904be 0x12b469b834519fa))) (q (q (w 0x210c43486e10c2e 0x28440c1817d1376 0x27b43988827141e 0x23140ec82cf0eea) (w 0x3cc6b98357136a 0x3972701c5e900fe 0x21b44e8817d0502 0x12ac2094e0f86ae)) (q (w 0x5f402e83bb1052 0x283c08c8d510306 0xb3c3ba87310f96 0x144c5f68e0f03b2) (w 0x13b446e86750cee 0x36842f48e030dc6 0x3cc03f83571a36 0x35cc688482995e2)))))) (q (q (q (q (q (w 0x283a688c07f01e6 0x36860be8d1b9406 0xd5c07988291a22 0x374a414c07f15e2) (w 0x2bc633e8493119e 0x20a622c8df31051 0x215a688c69911e5 0x35cc47885131b42)) (q (w 0xb8c471835701e6 0x20a622c882900fe 0x36741718d9b125d 0x1ca44fb869913d2) (w 0x36762938187023a 0x13bc6ce82e31255 0x1b841f4807f0982 0x36861cd89629b3b))) (q (q (w 0xaf442d857f02fa 0x185c59985e30a26 0xfa46ce82e3186e 0x3a726cec06f00fe) (w 0xb8c49589350a4e 0x25d42ce4dd380fe 0x1cbc0e885790ffa 0x2fa408e8b53035e)) (q (w 0x15a4289885b02fa 0x1734037869f0ba6 0x2a243d049758502 0x39c0788eaf07f6) (w 0x1abc6aa862f0a62 0x24b44ba892f0782 0x24d42e68b9d0d32 0x36746e982e31262)))) (q (q (q (w 0x2ef23d0c07f00de 0x1e841ab80f31406 0x278475747a180fe 0x27b43a989f701ea) (w 0x3aba4bac8030fee 0x27fc4fb80f51c32 0x37d41f882090e92 0x15ec30581af12ea)) (q (w 0xa042e6839b0aee 0x17342dd89d081eb 0x25d62e98d1087e3 0x27863d082e311c5) (w 0x23c4544c5271b29 0x2fa603f89e10f42 0x1ca45d689ff1299 0x5f46b88a0f0776))) (q (q (w 0x1a64479851310ae 0x1fc5f4835701e6 0x1fa507c7a113c2 0x215a544c9e11512) (w 0x2784559817d0a26 0x283c47a83c100fe 0x20a43d08a8911e2 0xb9c48047a188b2)) (q (w 0x1e8674187a09053 0x4724f0c1c31c99 0x34f2507c18300d6 0x1e844fe4a899516) (w 0x2fa629c8e449567 0x331c1b582ad045d 0x1a9c47488cf15ce 0x2d7a663c2a70ad2))))) (q (q (q (q (w 0x33e469ec4bf1a96 0x33e62f287a10a1a 0x12b43998c511099 0x21d46bd8d3d0fba) (w 0x27242f283ed19f2 0x1fc0c385270d32 0x174466343ed8f42 0x27a44e48cf993a6)) (q (w 0x47439489f70d32 0x13041f6898f00de 0x149c49b8ab311b6 0x1fc199889b030e) (w 0x26ac3ee43ed8f42 0x34f60c38d7b063e 0x8bc474889513a5 0x205404a81610256))) (q (q (w 0x62c15388db0a2a 0x21d410e82310a1a 0xd3417d83591a7a 0x1fb41bc837b109a) (w 0xfb44f182811682 0x285c44d80e101ce 0x13c40c383331a5e 0x25dc4ed86c10982)) (q (w 0x149c49b8ab3056a 0xfb603f87a1137a 0xfb447e82e11565 0x21d21f6c7a1126e) (w 0x233a278c17d0a26 0x33f45ef822f0cfa 0x1794334825f15ce 0x1a644e483870c2e)))) (q (q (q (w 0x2acc3d088db0952 0x23f23f6c3ed0dce 0x34f62788b41993e 0x131c4f480e119f1) (w 0xfea4f4c8db0982 0xf042dd8b29098a 0x38bc66344c580de 0x274c5cc81c90ba2)) (q (w 0x2e944f48531098a 0x1ca4397889b13ee 0x130447e8d3d0666 0x1fc46d897713b6) (w 0x263c1f689371566 0x1a644e486170fda 0x24dc55982e10f42 0x18bc1c844c58f42))) (q (q (w 0x1aec15643918c66 0x233c573836b045e 0x1754153856911d2 0x2ca611d86588fdb) (w 0x26ac3fe8cc786f6 0x1b5c41388230f1a 0x1fb44e9862f0b6a 0x130450b80e101ce)) (q (w 0x272446d897713b6 0x226c26289e30502 0x23f4697807f0666 0x2acc49b869905c2) (w 0x2fbc5ab49ab8f42 0x1fdc6634b5786d6 0x16243f48a8b0f1a 0x84c14084c31cee))))))) (q (q (q (q (q (q (w 0x345a109c5b50c5e 0x19641bc84330476 0x1cc43fe878b0fce 0x84c08b8b2b0e5e) (w 0x14cc140862f0b6a 0x35e471742138a62 0x274c2b485d50fda 0x226c27889ab0426)) (q (w 0x130417088fd0666 0x1fc46d897713b6 0x278c1f689371566 0x1e8434c89c9098a) (w 0xcce0e8893a8427 0x1cc45a980e10f16 0x23f45a08281142e 0x1abc4e986a705c2))) (q (q (w 0x36aa261c98f054e 0x1b5411c87e70902 0xde41bd835106b2 0x1cc465887fd0f16) (w 0xa0403785cd0e5e 0x25dc4ed88fd1682 0x24dc03f84c305c2 0x263c26289e31566)) (q (w 0x1fc27887a10426 0x346a109c3ed0f42 0x35cc4de835709e2 0x1e84109807f01e6) (w 0x18bc2da864e8427 0x124400643ed83b2 0x3cc68d44c3893a 0x15a47478b98898b)))) (q (q (q (w 0x45a278c6170ba2 0x1144394453382fa 0x236412c81f288a3 0x351a3d0c5db07d6) (w 0x3249dc3e905c6 0x37e24d5c0070f42 0x3cc61b4ab39c96 0x2d046b98c369683)) (q (w 0x216a5f7c07f1683 0x8ba61bc0cf1c96 0x19a44678cc78c82 0x33f45784cf98cfa) (w 0x2fbc5598bdf0c2e 0x30dc1a285150a1a 0x2bc62f786e100fe 0x185c5ef8cfd19f1))) (q (q (w 0x14346e884931cc6 0x2bc471b83450a2a 0x2b12578c5ef0dc2 0x392c4544ac583b2) (w 0x22a603f8af1118a 0x24c447181e31269 0x7bc5d64af18002 0x392c5784bef87b2)) (q (w 0x33e603f88a915e3 0x60c5d681d116f5 0x37444218b6900d2 0x23c42b488c70a06) (w 0xfa46a7835706e2 0xdd411c81bc9a2f 0x1d0437d87830406 0xb3c383877313fe))))) (q (q (q (q (w 0x26d40ec85b501f2 0x398c2b58d1701f3 0xad426086b50a1a 0x26ec47882810002) (w 0x288c28e8a25111e 0xfa46a780f306ae 0x38dc06980c900fe 0x351c49d88a919f2)) (q (w 0x105235ac3e90426 0x187c0e7802b006e 0x124c5ef86d30582 0x1adc55986750cf6) (w 0x1b842f785150a1a 0x2bc461b83450186 0x2fec35b41cf80fe 0xd1437085ef1cc6))) (q (q (w 0x76443c8a869153 0x1a40c18b9290f3 0x210c28180f89567 0x1474731856b1566) (w 0x28945118281111e 0xd5c07988a91376 0x23c449580d30192 0xad400081cf1c6e)) (q (w 0xfa435a8d471276 0x1fc1b882130982 0xd145998b4081f3 0x1fc578807f186e) (w 0x303c4da41cf85c6 0x1b845998db31366 0x20bc3d545039306 0x3d45dd84810f02)))) (q (q (q (w 0x398c2e9856901eb 0xca45ce8531136a 0x140c4dd8a230b9a 0x1bc1a2835701e6) (w 0x26dc71b88f11256 0xb8c00081cf1306 0x1fc07c845909de 0x87207cc2130982)) (q (w 0xddc13782771946 0x8020e7c1870542 0xb7438381d1198a 0xca6070810f01e2) (w 0x1d644e985af0745 0x3c41948b450d4e 0x276c4e48a9f021e 0x6bc47e818712ee))) (q (q (w 0x8042c28b5e8653 0x43c0788707198a 0x61c7244503830e 0x3314104458580fe) (w 0x43c07885030e0e 0x13043f689d30b0a 0x1d4406480d311b6 0x24dc1ad889b06a2)) (q (w 0x1e2c41281cf06ae 0x1b0429380cf1c4e 0x84c03f80d51236 0x27a2281c9db12ee) (w 0x38bc281898f1466 0x226c15383290392 0xd6c1a88359126e 0x6bc0e7834d06ae)))))) (q (q (q (q (q (w 0x20941a289e3190e 0x246c0f1878b0ea2 0x61c06780c91c4e 0x1b0471a80d301aa) (w 0x25dc4ed82130186 0x1fc1b8852711fa 0x3a6207cc0f9137a 0x73e0c4848d0eba)) (q (w 0x78e28980cf15c1 0x84a194c0cf10ad 0x2e820f1c0f903c6 0xde2281c51305c6) (w 0x1bec3c182070226 0x1dcc4ff82810b6a 0x7645f682cf10e6 0x17a443686750cee))) (q (q (w 0xd5c3718d4311ba 0x1ad60ec8bea8b0b 0x288c5ce853101e9 0x15a42e988730b9a) (w 0x1bc35a886d09e2 0x3cc4378585171e 0xd5c1618001019e 0x140c289832900fe)) (q (w 0x78c22c80f90426 0x3d61ab8d8280ff 0x84a0f1c6351501 0x1fe03f80f91cde) (w 0x131a07cc51d0d5d 0x14d41ad83791416 0x274a22cc0ed02ea 0x1b846d945039422)))) (q (q (q (w 0x35471f807e8a63 0x9dc10e407f8426 0x1e4c6948eb68427 0x100421c83b68a6b) (w 0x1fe347807e8803 0x9162b482451731 0x18b416e834d0db9 0x3842d0859f0d0a)) (q (w 0x287c56384c70776 0x161629386a713ee 0x170e2e185ab130d 0x170c4c285b71381) (w 0x24642d889128b87 0x26342d889868c6b 0x1e4e2868a188d6b 0x1b4c30f833d1115))) (q (q (w 0x1fb437082f68fdb 0x1fb44e78af88fdb 0x2b1c07080ed0776 0x3b6293807f098e) (w 0x5400580110f61 0x265c34d890a8fdb 0x22a634d89b2905f 0x2192417c07f105d)) (q (w 0x26de4ca893b8a26 0x78e48b81e31521 0x27c24e7c0e7142d 0xc640f149e98a4e) (w 0x28f42d041e38626 0x78e75681e28627 0x2a043c1839115a1 0xe4629381870542))))) (q (q (q (q (w 0x27c64d08d431329 0x2d1a505c1751135 0x15a429886e10c2e 0x245c3b588269467) (w 0x273c54087070dae 0x17c14081870a4e 0x369444b46d780ca 0x29ec50f87dd179a)) (q (w 0xd6439587290e66 0x1b5c540811d06a2 0x267c14086d78a4e 0x1fc51989591336) (w 0x1dae69d862d030e 0x47244bc4ef0a61 0x26340c3806f13d2 0x2dd47558b5293d3))) (q (q (w 0x1b5a54fc281030e 0x25544c48281030e 0x1dac44b89e9153e 0x13042a48d3b0c5a) (w 0x1b8430b8b028daf 0x225e1dd8d128ed7 0x6bc5d28bad0af6 0x2d4c658872f03a2)) (q (w 0x1bc2e98569023a 0x5f44db49558b9a 0x1dac4cf828112aa 0x1fc36b89f112fe) (w 0x23b41b882f7105e 0xbde03f890b00fe 0x1b5e49382e51281 0x165a417cb890aa5)))) (q (q (q (w 0x45a2cbc59905ca 0x1fc36b459993de 0x121c3ef42f785ee 0x1fc4d047df80de) (w 0x116c08e42f785ee 0x27a603785cf12ab 0x1fc54fc6911215 0x5244be80a8958f)) (q (w 0x15340b084770256 0x20fc50c8527012a 0x1fc3f685150a1a 0x2b460f6822e8fdb) (w 0x245c1bb8ead06f1 0x14fc04a816895c3 0x14242878a1895e3 0xbde56382f69607))) (q (q (w 0x249a5a0c25b045d 0x26743944b4780fe 0x26825c7c1171713 0x21d25c9c07f05ce) (w 0x39ec3974b9d82fa 0x2eee507806b0916 0xbdc03f8b93124d 0x2e4e13e891685ef)) (q (w 0x20761cc83951039 0x2a4217bcac705ed 0xdea5f5c315063e 0x384a5c9c3771726) (w 0x2b865708b930436 0x1fc4854b938e0e 0x303e0798d1e97f7 0x2eb261bc4991431)))))))) (q (q (q (q (q (q (q (w 0x15a40e64ca39c66 0x1a6c36c89970c5a 0x26f4413869f0bbe 0x34746b4835713da) (w 0xdea0e6c0f300fe 0x8ce18c82b90466 0x2b1c03f893b0399 0x348417b80f30a66)) (q (w 0x23e20e6c2f701e6 0x7344a048f98a4e 0xbbc4d041cd80fe 0xa540b34cf980fe) (w 0x9ae232846304d6 0x242c5638cf90399 0xb0c17841cd80fe 0x33e60e682f7052b))) (q (q (w 0xbdc0e682c305e5 0x1fc5de88ec85e7 0x345e1dd8d509a27 0x1fc34d8997175a) (w 0xb340e889f705e6 0xbdc079872913fe 0x346c689897e9a37 0x350c0e6807f05ee)) (q (w 0x1fc4764d1385e6 0xfec0038bc29a37 0xeec23583e30b9a 0x1dac5d6899f0b3a) (w 0x1a7c4d985690ba6 0xb340e88d5d07d2 0x27fc4fb8ba50d36 0x2ef403787290e5e)))) (q (q (q (w 0x1fc07984c11a36 0x344c17982f7039a 0x27c64f889829787 0x7441c58bc51759) (w 0x3cc6a982cd069a 0x1a6c4cb8d3b1ab6 0x177419f8d9b1922 0x25fc445883f10ca)) (q (w 0x5b40bf8177117a 0x1fc08c811700d2 0x2e2429386e501e6 0x2f0c47689f101e6) (w 0xbdc0e6807f158e 0x242c6898cf905e6 0x17c5c941cd80fe 0x44e06380d10226))) (q (q (w 0x46a179c6911341 0x1ca40898ae11c72 0x44e06380d10f06 0xbca17bc18710c1) (w 0x4345c942f380fe 0x27c606380d101e2 0x27d2563c07f1275 0x2daa1e1c0610786)) (q (w 0x3c46e74ae183a2 0xf0e07883c29713 0xbce03f82f31215 0x201a5c9c0f31ab9) (w 0x23e44034bc39a3e 0x1fc1738926978b 0xadc1044c9185e6 0x26342e08984856f))))) (q (q (q (q (w 0x1e344f843ef87de 0x332c2a9838f0fba 0x4340878527090e 0xb94495410d8b9a) (w 0x33e617289349997 0x334689c07f136d 0x348606689b69a37 0x802086c10d1339)) (q (w 0x1e1c48b8ae90362 0x43c4f887070722 0x16140e8899d01e2 0x44c086897f0bba) (w 0x3441408d1b030e 0x266c4ac8927018e 0x43603f899f11da 0x161445882d301d9))) (q (q (w 0x17641b889f7143e 0x61c59a852705e6 0x1b5c0868d130a4e 0x1fc49388bd10ca) (w 0x32440e680cd05e6 0x1fc69081cc81db 0x10844ce87d0821b 0x28b2089c07f133e)) (q (w 0xe460cb837d0e12 0xa5c5a58e251759 0x2541c8838b0fda 0x286423b888b16d2) (w 0x1454286854d0e4a 0x1f445ae883f032e 0x17746cd88f90e52 0xcfc476811312fe)))) (q (q (q (w 0x35cc4a082ef0dca 0xbcc08685490a4e 0x22f407682c301e6 0x734066807f10ca) (w 0xa7c46c8792821b 0x14544768b5d107e 0x13bc4a0872905de 0x26dc2a48d7311f2)) (q (w 0x43429886e10bb2 0xbcc03f84c110ca 0x3b407981cd019a 0xddc1a88cc481db) (w 0x3b45fd410d86f6 0x1e343a982b681db 0x327428d89568227 0x121c1408a50832f))) (q (q (w 0xa041428830839b 0xa5c5fb88fa852f 0xbce04780a4856f 0xe461048abb0571) (w 0x19ba228c451022d 0x33450b451b88c6 0x1b5e079817f0b0b 0x91630b85d10489)) (q (w 0xff2384c7650239 0x11bc33747158e2a 0x263c0378dac8e4b 0x1e4e0bd8dd48ecb) (w 0x1fb60ec83c113f5 0x36b235acce10d69 0xa52458cd570e52 0x10b41cb429586e2)))))) (q (q (q (q (q (w 0x26342da898691b3 0x16cc47a43f187e2 0x27c61f888fb11d6 0x46243cc36310f1) (w 0x187c33749fb8186 0x29461ab88b0942f 0x1ca42cf89f71a2d 0x3cc5bd811b03a2)) (q (w 0x1fb62dd87ec9577 0x19246b0841b076d 0x166c6838265000e 0x15a42e9869f175a) (w 0x32465f58ddc966b 0xd4c670c26f06f1 0x149c3094c919922 0x33861ac8ce09a27))) (q (q (w 0x249268bc291045d 0x37ac3134d1b81e6 0x344e68986ac8c4f 0x31fa4e2c9c51cd9) (w 0x7643274c7f84da 0x9f41a74d218c5e 0x21c2694c37b06ee 0x19460c4d2f80ca)) (q (w 0x26e032809a9833 0x34f618f827706f5 0x15f42bf85690bf5 0x8241cd860b035e) (w 0xa0c03681710cc2 0x1254705406d87d2 0x149c46941718942 0x19860c38d128bf7)))) (q (q (q (w 0x39c2689c62f1b49 0xd4e6948beb06a6 0x18045324d478eb6 0x31c46a34a658bfe) (w 0x353e0798d669a97 0x354e06880c70e15 0x15da6aac4951d35 0x10e6258843d0872)) (q (w 0x2e0221ec1d9156d 0x21c43cb4ab78782 0x356e6318bea9703 0x358620a804d0815) (w 0x273a6b3c51d11a5 0x127c0064d7b818e 0xa0c4ee44938926 0x1ab46078806893f))) (q (q (w 0x318c38b870693bb 0x1ab41408a768e2f 0x24fc357894e94ef 0x27d2357c5271292) (w 0x17e078805f078e 0xf1e0c383c116bd 0x8225afc35114e5 0xa044af8df50ada)) (q (w 0x1ff45d286fb090e 0x360e1ab88e28adb 0x2e6a6cac2eb01d9 0x1cc437d878b0666) (w 0x1682199c2810e5e 0x29922f0c3d50bc2 0x266a532c9d7090e 0x30126cec9db0d1e))))) (q (q (q (q (w 0xb8c6ce4c058c7a 0x369614081a09b3b 0x367448a869d1335 0x17742cd4d9d9262) (w 0x21260e988489b57 0x36b64df86ed13c9 0x7ca6e7c5cd0e35 0x374e2ce859b00b2)) (q (w 0x1e0a6eac2db0b39 0x99c1b74c0f981e 0x60c0ba882a86df 0x220c0b988369057) (w 0x1fc48641739056 0xa0c5a9482b9216 0x20fc035897e9bbb 0x230403f87b09bd7))) (q (q (w 0x37d617289a09be7 0x136a701c2e511b5 0x2a7c6fa4e0f879e 0x1a344d74df585be) (w 0x387634789789c33 0x26ba70fc46b0cdd 0x139c7074e278d1e 0xb7c4fe4e0f8a76)) (q (w 0x1f24fecdf505ca 0x1f61888c0304a2 0x3784128c6df072d 0x12441e78e0f090a) (w 0x121629d86a909ce 0x15a42d281a915a1 0x1e9c41e88ea95a3 0x139c29d8cb89c67)))) (q (q (q (w 0x37d434789fc9973 0x308403f8e2693fb 0x26bc2e289a69843 0x172c4cf4df591de) (w 0x332403f8a189c4f 0x136c34185a49c73 0x1a0c26d4e3f8d4a 0x2012722c57b1d12)) (q (w 0x4c1f24e4d8d3a 0x1a3c49b4e5d88c2 0x39b6347891a9cbf 0x3a7a6ccc53b1b31) (w 0x1a744d04e718d1e 0x39de34888049ceb 0x42a73dc68f1431 0x142473d4e7d8a7a))) (q (q (w 0x136c73e84e09cf7 0x108c73d88150d42 0x139c2848b1b13fa 0x31e456d87389cf7) (w 0x38d443a884d00fa 0x268449b89db1136 0x1a3c54f407d8002 0x144c4fe807d0e73)) (q (w 0x15cc03ec6d30672 0x1a8420684130772 0x5b40ce8ddb1b3e 0x113465c853b1c1e) (w 0x39ec62f8cb30026 0x1bac27385091636 0x138c0ca810a953f 0x39ee008842d1972))))))) (q (q (q (q (q (w 0xee42b985e900f9 0x6746cf840d0826 0x113465c853b02da 0xe5c62f8cb30026) (w 0x39ec58d8a9f0cfe 0x1bac273850913fa 0x2a7e33a8c1680fb 0x3403ec50f00f9)) (q (w 0x42a60bc509002e 0x39f603e8e7b800e 0x3a0e29586330db9 0x1ccc0698d8b0239) (w 0x362e3e98a3f0fba 0x7608d801d022d 0x3a261538e2f05b9 0x7142bd802d0431))) (q (q (w 0x15a42e9859a9d1f 0xcb40984e958d3e 0xfc2c641318d76 0xf6021811b007a) (w 0x12dc15781010181 0x10e12982c8807f 0x94e33d868709b5 0xcb61ca839709b5)) (q (w 0x1e7274dc6ed1b65 0x2d1c4944e9d8d36 0x3a863478940968f 0x1852036c48b00d9) (w 0x15ea756c75f0fde 0x60c5824eb18ba6 0x14cc39f87289d6b 0x1fc4ca473f819a)))) (q (q (q (w 0x3af65c688ee9d6f 0x6b42d04ebf921a 0x33cc43f4ec38352 0x1a941ea8ec29d8b) (w 0x5b45604ec99182 0x3b36349879c9d97 0x328a767c2810f35 0x185c5cc4ca38ba6)) (q (w 0x6a400888d49da3 0x1a3c45e48d5835a 0x3b5634588de9da7 0x10b276bc6210af9) (w 0x185c2be4ed9896a 0x163a76dc1ad034e 0x22f276ec1df078a 0x14746204edf8d3a))) (q (q (w 0x3b8634c88bc9883 0x22f2771c69511bd 0x2c7a772c8df0d2a 0x3ea58fc1ad034e) (w 0x1f6458e4ee7808a 0xd5c774ca11104a 0x1c6a776c1871dd7 0x2c7c3144e679cce)) (q (w 0x1ee41bc4eef8af2 0x1ee60c3828116e6 0x54005819712f1 0x3b646804ef18022) (w 0x1f3c35285a507b6 0x18b43178527119a 0x6a4008800b002a 0x3b3c7334d01835a))))) (q (w 0x3bb43ed82e71d9f 0x4400580150b66 0x236c3f9862f030e 0x4400a800b032e) (w 0xeec3dc879a9db3 0x542ce85a50bbe 0x6b40d480110016 0x1ddb))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,109959283499049),(2,633901773564567407697119690909),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,153933775552517),(19,515044718053547161499015979150),(24,98967322140813),(28,59243416400319521383055493),(30,886449697400285797700587487239),(31,968374535534575763),(33,1396149973036703791),(47,3800452665380647993351),(54,4103783616181501405210665080128691321323200529),(56,178283314408939000453610389508),(62,76472860093842898354847876),(63,16979255381),(65,1121523314164293729),(77,1261037035473600517),(78,16913490106),(88,108312969494662),(94,436895897662758934),(95,14363025563),(107,77380144848956864486310063),(111,1040433780048076967),(113,119996218156275477900427295),(116,12214640694),(118,139103724535895),(122,4169428083101386858537),(123,10920940906132697063460),(124,1004364846223515721),(125,212945636025492529259076435972),(134,122113314174702019414401056),(137,8782540869556344792471200375939080),(144,16644022392),(152,76471679389624492671361171),(156,557135889458790364289495687303),(159,25692182568136027200978956),(160,8449626707038779580580),(161,8560329707621518287023),(170,28412044404924499362005014),(184,8043721778971679006760),(185,105563720646689),(203,544997683828957249),(208,495449289687171103),(209,51509735027119074660969475826635653124),(210,76473118411324069772697733),(219,1035941177416278159),(221,175926222913567),(222,10773348927599370608644),(223,2535563670948496279326200072478766),(229,810742502202318980),(230,279803768797938281253037219872),(231,508960088569397265),(240,10847144907794660253702),(241,1000289707808124493122297569312),(244,8560329705974398263431),(249,819750800968704134),(250,1035923583082487942),(252,255035295425001063863829135382),(253,131957435777167),(254,31133566412661804285370376),(264,626470505997975950500354900137),(265,20605184031034826472979033346835554332),(266,262463237744594295481530769412),(270,307041168527758110209454997532),(274,1261038134381150227),(277,210013633912911),(278,1540287703517159497),(279,102266259734690),(281,96725429056282854917668884),(283,13577312605488242360365),(290,76473450461726243993059496),(296,4706053881922670558173258484695174),(297,999917878962077875),(298,25635987503),(299,13503521126143398363185),(302,4422080338314117699579800034803847),(309,284510456374389121731173684360022534103182),(325,1085469776657326242),(330,98967321321527),(331,756683909819277361),(332,633901773564567400001813487778),(336,1441205211435089968),(338,981897982156275784),(342,619039843447665078387598647479),(345,837769598330101906),(347,1080956279209861169),(354,8855446076609772716231),(355,19647332212727234408218646),(360,3210048754887929675798),(377,62870046294216368882516103),(379,4464580493529634553916),(383,1878035133500973082),(387,981889732597473426),(389,1108009767241474203),(390,12214837302),(393,609139043696172602356328153254),(395,1319612968828518444),(400,4169428071556514766889),(404,756690505009790997),(405,869298643609600157),(406,609133602681357510002217107588),(409,46694123277847525458624714634812530720),(410,8560320698774472663204),(413,508963389251969097),(414,41543060570417834259477853543242899606),(420,4169428067158266970160),(421,1130533811484336284),(423,14905446628856175190060),(425,1000352269977598010409147957277),(431,210013029621791),(437,860288145685758111),(439,1076465876877131958),(448,508963389251911711),(451,9335137994716411928752),(452,633901773564567404400195633314),(454,80273342496835),(456,257509664014224383754369138696),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(463,2150098845719447346883892655210500),(465,89464348029149190027550728),(467,27716862014),(468,4169432591648816554025),(469,262473514794756239832910438404),(470,11953940565911115702276),(472,7969916788280344584325),(475,112163609419908),(476,125358017388676),(481,423386198627844103),(483,463924093772177473),(484,12027664488512367419398),(485,12101573059248096878609),(486,6653437518339196800118881595760708),(497,963883583378350214),(498,1035941177416278150),(499,1035945575865442438),(501,1085494517682479270),(502,508963386433019926),(503,1080989268317118505),(504,1080990367828746281),(506,75264155698215245596508328),(508,11806353092076257116189),(512,114912321380484),(514,106389641590200916993515552),(524,15053020595190753755202),(526,923326993851793540),(528,1585329197751656521),(529,932334193106534532),(531,436896996973273136),(532,986377388634980484),(533,463924093772111927),(534,119860593524899),(535,9335174030108284944436),(539,15385070990219155111948),(540,594281345004146902877802709192),(542,3800322046148986871840),(543,4868332964281059952614886513688712),(548,7674566192526900969608),(551,108211847831768195266109472),(552,247718872373968916),(553,7674638256168252850309),(554,12986944721041146249247),(556,47833118277663),(557,18858582120),(559,75264192600710592740270276),(578,70125999540869394259697826),(583,2271892346101135253292025345753104),(585,1085487370991116421),(591,10920981455571303825425),(601,170427993604127),(605,119861130453138),(609,1013429776953188485),(610,391847256132943892),(613,9187491977934352736390),(614,3468379737510031573012),(622,999917878962077846),(625,1013428127551529110),(632,9335137995816191983797),(638,69823657410009289765077124),(640,138555311251631),(641,14094429491473576501310),(642,1040455223679312073),(652,16913268892),(653,77380144857966263838302384),(657,1585320401255530527),(660,9076883578784056991945),(662,1396151622304055327),(664,1139547611097522392),(665,1261043631737978900),(666,1080973873006977129),(674,3579091724402780667936),(679,163279624388616),(694,8620303887436636415292257262182408),(695,31433842382079912250097672),(706,3468379728164182794262),(712,170434436251703),(715,1121521655836229685),(716,194065949966356),(719,1071984270166769830),(721,5192923314532387405344066262769809),(734,8855464075059792781364),(735,119310434181207),(737,1035953272043544681),(752,74357461319993474833260710),(765,1860048775423991895),(766,508963389251969056),(769,1585320400316342304),(770,210014103412795),(771,34155954726160522683949092),(772,1002816059063748984961822244868),(775,22065294554938933353095188),(776,13429788193594314358828),(777,207264452165664),(778,13429788191944442740780),(782,77380587593332631719747760),(786,8449626711987856973988),(787,633897844408075202315341512864),(788,1135039063399170220),(789,1135037413527748780),(792,111225344837137533896097839),(794,8855473082259047522356),(797,279804976653788186213557182484),(802,131957436235982),(803,131957436235950),(804,131957436039342),(805,131407076245678),(807,4058752127205888016406),(816,544992736026746945),(828,194071185047614),(855,72544035579977141976752192),(856,14942159959821339664390),(857,14130701413602044862537),(858,1080990367828877417),(863,138555311210682),(867,1751936540138848260),(875,3579091736497073070109),(879,8560262142083443769477),(892,1135044007576961109),(893,3481897),(894,1769950938648330244),(895,16912121909),(896,109956800258057),(897,1135039063399170237),(898,1751958533056086060),(899,1823994134176776196),(900,2213847999418753777672),(901,1842008532686258180),(902,7748447747163028619411),(903,229253879201812),(904,138550545711189),(905,4169401049956535664648),(906,31435023117833409923301384),(907,1002816059322052936641653391366),(908,72845455256526777146785932),(909,111225344864159682557190192),(911,3481873),(912,3547409),(913,16107995248),(914,77380144848951916751347888),(915,2031844),(918,3449113),(920,3514649),(921,3547417),(923,3350811),(924,1474681),(925,1441187619047702557),(927,31133049917344037193621526),(929,3350821),(931,3350823),(933,11437445230550092947487),(934,2892073),(935,1932106369059070017),(937,3547433),(938,14352044320389790793794),(939,53330676514847),(940,1783483730447679532),(941,14942340130748496445506),(942,176478126473248),(943,1842030525603495980),(946,693321382779867170224564674591),(949,76473745654668521815572648),(950,2548009),(952,15089914069593136472110),(955,176473763921928),(956,3252551),(958,725166955476254736),(960,12101532530700077006889),(966,3547457),(967,3318085),(969,1261048029784490001),(970,3318087),(973,756685010740740136),(974,1026900988382969956),(976,633898146418074599845939970182),(978,4169450589554852831249),(979,92368641007625),(980,2941257),(982,900800198816596040),(983,14610298737421724516418),(984,80273342496852),(985,864771401797632064),(986,1134987379439861884),(987,1080944183911415920),(988,34155733401264833906065449),(990,2793793),(991,1720437186975481918),(993,2398346971950310670344),(994,633893310161393813069164175510),(995,3449175),(996,75264155684704446714396840),(997,3514711),(999,963850593599782998),(1004,3514721),(1005,819735405523927094),(1007,34155733495842073737429012),(1008,10470203527),(1009,3449191),(1010,3481959),(1011,111225344864159681416273961),(1014,463918595274367017),(1016,16912449589),(1017,1035908187637710950),(1022,3481969),(1023,1008886589873487968),(1026,810728206269186100),(1028,3449209),(1029,8892375604550803497161),(1033,657604719426961424),(1034,1117012568181407864),(1035,3121473),(1036,8560329705973257527462),(1037,508965588745044016),(1038,574474000446768720772995268740),(1044,1121495274603593780),(1045,139102583685172),(1046,20871757886),(1047,279807698175895012607363776544),(1052,4058720597062372016160),(1053,210560637919254),(1054,109960826789897),(1059,60479649857568),(1060,2150098843603716459575852614696964),(1064,711654508736004117),(1065,8560320698774136848533),(1066,9076798003793396162710),(1072,4464580475937247166496),(1080,1842020080779714564),(1084,4169428061659299307542),(1090,1062977070777917636),(1091,711649014467035166),(1097,70126110225837986101665990),(1098,508963389252026400),(1099,12101960436988187844616),(1103,210021687107687),(1105,77380144848956866029813934),(1107,1585320400047570961),(1108,125359358738485),(1109,9076798001593970114583),(1111,131407076245681),(1112,3210026236889792765960),(1114,1867897),(1115,1071983720276877513),(1117,71335183677961895713243333),(1119,1896075923242672166),(1121,40878608940755437874414784485063458950),(1123,9335097462319832735945),(1125,508963939410231334),(1127,9335097462319832539309),(1129,227056735281246),(1130,9076843046386605293731),(1132,65894242622850078675615876),(1134,9445854497301805670601),(1139,210014103412791),(1140,8523220018653901873302),(1148,227055661408311),(1155,1080990366486618164),(1163,1819512527936544812),(1168,72846340934460285912645768),(1169,34156139369260885760835601),(1177,13208620918393929523270),(1181,139103321096220),(1182,25637543998),(1190,1396207697866973206),(1194,544992731664121864),(1195,1585329197751541825),(1197,186922681532445),(1198,7932955736241568268438),(1199,99136086640987943144554504),(1200,1008928925903593630),(1201,382843353869484040),(1203,436895897662758920),(1204,15975497418159247663142),(1205,31435650338658765123092488),(1206,71637415128356456089854150),(1207,111225344837124888237309997),(1208,67798091991572551582523688412303081520),(1210,9187528014425402023976),(1212,1116972980930379896),(1214,869296994543485073),(1221,1585329197751713865),(1230,227055661408278),(1237,5192893615457272963828807028244613),(1243,139094664052764),(1244,63475284052849770200481939),(1250,1139514613868953628),(1255,423386195876282387),(1260,1013423178742210624),(1262,544992735355478071),(1264,9335137994716478873769),(1268,544975689837969428),(1269,15301509173),(1270,3547447),(1271,2892057),(1272,1080990367829262441),(1273,210013029589023),(1274,3468379737510031573000),(1275,3383639),(1276,2810185),(1277,153941627289608),(1278,1581239),(1279,3383607),(1280,2547993),(1281,154485544902678),(1282,279253415614398484),(1283,3136225745947647541270),(1284,170980568129567),(1285,1116979577060073505),(1286,170427993677865),(1287,1261048032200392721),(1288,210014305050686),(1289,1787965339640979460),(1290,154487222747191),(1291,77380587593335930254393517),(1292,119860593524820),(1293,70126220933327874010955926),(1294,14508622639546173476732936),(1295,3383679),(1296,56826191963905616159858828),(1297,51682885484566),(1298,5838921759),(1299,8744567407048492089396),(1300,1067421288924741716),(1301,1157564209166024768),(1302,869299742987010207),(1303,136352327442496),(1304,1261048030589878294),(1305,626472924403044530714580517032),(1306,3137889),(1307,10847144912193042309126),(1308,423374103261970464),(1309,111225640025578959729721392),(1310,131957435981998),(1311,3416405),(1312,15301845076),(1313,1337629569448730662),(1314,4169401061503622692881),(1315,1085493418036633764),(1316,8523368657784919367830),(1317,9187491976835109216406),(1318,72845455265533977341075596),(1319,15302574166),(1320,391848905400377352),(1321,8191327264457543114887),(1322,210013029670967),(1323,76473745654672370307825840),(1324,9334908288592877338778),(1325,1855518784765689888),(1326,4169428067158266871840),(1327,495431697299800096),(1328,2629943),(1329,176475777458214),(1330,13577884560991651110985),(1331,1441187618577842208),(1332,31435650401713008532815880),(1333,131957436039345),(1334,37783101322570960462135344),(1335,34156213174255431560249392),(1336,4058707070318423572511),(1337,262470492037476332793191841836),(1338,7933005284632488460420),(1339,36574175475913289959284768),(1340,15302434965),(1341,3416373),(1342,74356907868128918866485383),(1343,6004316231099598000573751083728900),(1344,4058707070319363227680),(1345,1445715960505622566),(1346,9076770979995400429718),(1347,1612350795918270505),(1348,124825649627337669183201321),(1349,3383655),(1350,77380587593335931865440464),(1351,12885426229),(1352,1819512527466643500),(1353,131407076188334),(1354,77380144857964063808397509),(1355,77379554463061318557016224),(1356,210022760693822),(1357,1860047126223708230),(1358,9224412492627606724791),(1359,1130522268155822230),(1360,1157564209165762613),(1361,3210026236890128506912),(1362,125357747929141),(1363,11806353092076122857501),(1364,1108009767845642418),(1365,136902150111284),(1366,100067437764742),(1367,292764215570382880),(1368,170428664832038),(1369,2398355979150169391121),(1370,227053513662502),(1371,99135754595085519187116073),(1372,154487893917728),(1373,589329584920166268654061879304),(1374,2629929),(1375,13423386756),(1376,9187564039927510933664),(1377,9076816018191502762162),(1378,31133418816193965720936477),(1379,139103321120796),(1380,12214255669),(1381,188573828309086),(1382,93695846661227923003334678),(1383,14362001461),(1384,609138438938101360918879723692),(1385,3449161),(1386,950362887616233620),(1387,34155991763769906499420168),(1388,257520848090832965900962103304),(1389,3449143),(1390,1400681613432176702),(1391,42540427911505465924779328036943560866),(1392,10921224649953329414185),(1393,1261038134985228295),(1394,76171182117838041390874820),(1395,1139514621721690274),(1396,3449129),(1397,122602929266720),(1398,1130533264211607716),(1399,12581147876616525348872),(1400,68009715161141307633746065),(1401,9335097462319832735908),(1402,9335160511064610136211),(1403,8191075032088595030158),(1404,1139514621251829917),(1405,23690199102),(1406,549703412597448901392638066830),(1407,851216067392225312),(1408,13423386789),(1409,139103322095700),(1410,11806208974137992675345),(1411,210562987049040),(1412,77380144848956864553672879),(1413,12080619572),(1414,5192923327529779005915306239951004),(1415,495449291163705399),(1416,9335160511064878760114),(1417,53330005245983),(1418,12987016787982039982112),(1419,1589806406750928928),(1420,3579091724402914983968),(1421,65894390187793823386845316),(1422,1585329197751541792),(1423,127558718431395),(1424,10957834394281592782856),(1425,633901471333153050184327495884),(1426,3210116313281057972253),(1427,13614165527149926465544),(1428,111225344864159680141066285),(1429,2398346971950310670356),(1430,900799097895395409),(1431,554664239993322381496915066910),(1432,1441220604597764125),(1433,9335174030110769086652),(1434,42041886280970316519093352481670201512),(1435,3514697),(1436,9445818464106941358256),(1437,292764214899236872),(1438,8781695141208258961583),(1439,187468880183304),(1440,860289795288826018),(1441,98966516178965),(1442,1787965337157812228),(1443,139102583701558),(1444,105563586043937),(1445,5192871332535827907674167399800992),(1446,436900843049091080),(1447,2629913),(1448,163279624372232),(1449,34154847844943360432537620),(1450,13245217148622695071785),(1451,4503148070054836992469201363058833),(1452,1396149423549374502),(1453,4624854909797813294788254985568404),(1454,1261061224729329681),(1455,2150158270771006118245676999884844),(1456,1396198901773951014),(1457,9076816018191838306482),(1458,8412616116498780954676),(1459,549700692145365843807275499662),(1460,1040454673789214919),(1461,10920940906132697063462),(1462,981897982156111924),(1463,25637150830),(1464,99136086609449551411879944),(1465,12101573072442572193833),(1466,34155733401264833905893396),(1467,202866405539872),(1468,436893146467696648),(1469,2287643984012358369288),(1470,76471790025011701868167220),(1471,47834460315677),(1472,1463717712080592900),(1473,1585381974309847072),(1474,138555311210687),(1475,851279847053607069),(1476,1261055727171272711),(1477,74357498236005667501957255),(1478,1026920227353051177),(1479,436896994758410260),(1480,138553766936661),(1481,188022998622263),(1482,5571195963676301721608),(1483,8744567407048491966516),(1484,1085497268072390820),(1485,10920981438529343397926),(1486,1116978477548445729),(1487,1080949679992774677),(1488,819740899793092629),(1489,9335097462319832473764),(1490,3481929),(1491,210014305050718),(1492,24092983358),(1493,71333560125763489279221905),(1494,1121523316177813670),(1495,74357239914028594649227462),(1496,180871810416648),(1497,9076811514592278274246),(1498,972895730301067411),(1499,9150553435095270719608),(1500,76473745681695617137934504),(1501,34155991655681865839443985),(1502,10330568534580795875348),(1503,544992735355519031),(1504,10920940888539839766533),(1505,207262304362518),(1506,207264452108343),(1507,1612350795918647366),(1508,13577312604388730921008),(1509,4169428086951623770150),(1510,11363487112520941248532),(1511,1153060609606516845),(1512,77379554463065167451390111),(1513,77380144799408473029337248),(1514,1121524407836770376),(1515,1860096054491144230),(1516,75564874335441879278280861),(1517,5839003679),(1518,2064505),(1519,9445872513900143747260),(1520,210013029621815),(1521,131956831281236),(1522,8855401035659521876039),(1523,9076843046387410083975),(1524,9150598493085333971064),(1525,14905446628856040898589),(1526,633901773896662857967342469301),(1527,9187519006128850985095),(1528,1008892084880941089),(1529,70126220906302428157116551),(1530,810742502202318983),(1531,1080943079768596521),(1532,9076816013242291151026),(1533,139100301221940),(1534,8855301943827497287845),(1535,71939277553794800009076881),(1536,1080943081043664937),(1537,1139516821281816738),(1538,74357830281905344760897734),(1539,963857187447693335),(1540,8855301925678172479529),(1541,9298185943824139460677),(1542,131957436063918),(1543,176477455261751),(1544,210013231210558),(1545,123314603042287727034376258),(1546,6678428501746964791380),(1547,76472860093845647872565441),(1548,1261030437799829509),(1549,1035953266741813289),(1550,15053002578593220976646),(1551,11806425149670160670752),(1552,139104865779926),(1553,1657386792460812336),(1554,1153058409308496073),(1555,3023129),(1556,7932901679850289528979),(1557,968373436358566035),(1558,71335183677961894102442152),(1559,136354743648341),(1560,16644866133),(1561,9150454357554480742416),(1562,307042076661112988414421516332),(1563,8302016732800721494100),(1564,74356907868128919269482655),(1565,9150589481488032718968),(1566,123314344747337198942650434),(1567,1010265461698437987236273733664),(1568,9076770979996205047879),(1569,163281839251494),(1570,53332421361696),(1571,12027664488512367419431),(1572,170428463505427),(1573,1157562001754292308),(1574,31434469602905265302306833),(1575,193520556793888),(1576,1261061224729313297),(1577,846776247694557221),(1578,119861130453143),(1579,5030646713494869977243921834754168),(1580,13208337187766832390185),(1581,1720435537305067551),(1582,9335083949869669654692),(1583,1013428127148531847),(1584,237501021814816),(1585,1823994134915096582),(1586,981897982156210240),(1587,911158024905821670478988050469),(1588,16643981413),(1589,12101519022650443767849),(1590,62871559003799854209179781),(1591,13577871053491706593360),(1592,1585329197751574560),(1593,869283249304879120),(1594,29058588703),(1595,170428463505439),(1596,20804198431),(1597,70125667467947571359654023),(1598,1585320401457127453),(1599,9445602263832203878449),(1600,7969961827575153287318),(1601,136354743689336),(1602,9150553421901131186296),(1603,74960485212607560323203220),(1604,1139542110049312935),(1605,9187550532977523703905),(1606,1261054627659644933),(1607,475422778704764485921533329460),(1608,1000352269719158940293994381341),(1609,25636462686),(1610,72846562344937562421198993),(1611,9224493560170953719986),(1612,12101532530700077023273),(1613,1720568578212225056),(1614,206716307120201),(1615,1261048030589878292),(1616,76473450488747290592059524),(1617,616568497357503289397765062822),(1618,15301812324),(1619,1026940575633997924),(1620,10920940921525859852293),(1621,544992731664138260),(1622,4706083591576771468636294841688196),(1623,10367538570177045381128),(1624,31433842382078812738453512),(1625,1013429776953188487),(1626,74356870862035935812698271),(1627,292768063391170577),(1628,9445746393866841956512),(1629,72845418376549429549342860),(1630,8892371093253319286929),(1631,70125667499476617243271303),(1632,77379554463060768935116959),(1633,76471568700152851159310493),(1634,14905446628855839596585),(1635,8892407117650882560162),(1636,981902380337037398),(1637,1121519465470361654),(1638,70125667463443971732283528),(1639,257511175503540295367743766536),(1640,1265545583842869270),(1641,9150287690829337731133),(1642,1724914395572043808),(1643,176473763905544),(1644,1139547058992291960),(1645,1035950524204638342),(1646,292766964819296278),(1647,8523368657784315240595),(1648,1441187618040913952),(1649,14610330271413866733609),(1650,89464348038150891455676424),(1651,1026929028479910053),(1652,15680200863405396230152),(1653,70126110225834137407783044),(1654,77380144655278989489987729),(1655,591805161882311353947127013526),(1656,999917878961037335),(1657,247718872374042632),(1658,8892375604549394137252),(1659,1139536065150615580),(1660,1121528261563514934),(1661,15302459464),(1662,9445872508951535780027),(1663,53332622688288),(1664,76472085096356237915463775),(1665,34156213156237183216386080),(1666,138553766740053),(1667,609136625549358428175966994566),(1668,9150490359409638965264),(1669,633901773896662832675353378978),(1670,76473745654669070161535025),(1671,15302311990),(1672,125355600551976),(1673,1720437186975457367),(1674,15302393920),(1675,8892168410377017901201),(1676,8892375604550803300525),(1677,900819986871287831),(1678,170428664832022),(1679,227053513662486),(1680,4169432591648145350678),(1681,9335137994714801275044),(1682,14942340134597927993410),(1683,14610298741271156064322),(1684,1000352269977598010409483690016),(1685,10920940922624901677063),(1686,1139516265283977244),(1687,15089828501748629823497),(1688,1121526065091354820),(1689,7464543298107294035887320063410245),(1690,9187455948035270967336),(1691,77380587593332631719485585),(1692,1531279404348022813),(1693,1121527164602982497),(1694,11806208965891655467037),(1695,14130714927699797540944),(1696,12101573076290862874641),(1697,1139547610426384585),(1698,77380144848956865694474416),(1699,435580207154399965940830382033066233430045),(1700,1531279404348022804),(1701,3925366735148544090211014647609288722236047389),(1702,77380144799411771564171424),(1703,10330568524685056933917),(1704,188022327394359),(1705,1842008535035191302),(1706,62569327548896197049720968),(1707,227054990114871),(1708,1153058409375523017),(1709,262463238002875734110222065670),(1710,188022998622230),(1711,548917),(1712,8560262142083443753095),(1713,2662693),(1714,279807698175922022659249217574),(1715,227064117338215),(1716,1261061226339942420),(1717,9335183037310225391812),(1718,170430141308983),(1719,11806208971389683367967),(1720,3210116313280386695197),(1721,436896996973273110),(1722,77380587593332633128894628),(1723,1080943081916342345),(1724,8560320698774204096645),(1725,423386197285666835),(1726,1117018061712441476),(1727,11806353092075787296797),(1728,1085497268072390852),(1729,819747495520755752),(1730,8781695141208057897161),(1731,13909313446075121041416),(1732,1261030437799755793),(1733,194069506818053),(1734,1400679964231917606),(1735,75264081699513687138377782),(1736,70126220906306276448305288),(1737,111225344864159680946511889),(1738,1139547610426122327),(1739,1139548706112372898),(1740,77379554463065167384281233),(1741,1153058409375654104),(1742,876598),(1743,999917878961578119),(1744,887255857983815688),(1745,1153058409308422345),(1746,4169459609948045778975),(1747,176477321068573),(1748,68010268423848631332905102),(1749,75264709141078651300290758),(1750,9482761497890326970464),(1751,2398355985748178763798),(1752,1585320401457127455),(1753,1153058409979633880),(1754,1153058409308528856),(1755,1720437186975244343),(1756,9335174030110970544343),(1757,252559716987521837668862312452),(1758,9076798002144061571207),(1759,8191327264457945768071),(1760,75264192600716641195188359),(1761,423386197419884564),(1762,74357129229057803179778183),(1763,1121528813937500375),(1764,9335137996365948010660),(1765,70126147164359930502480004),(1766,5054687129612434276374),(1767,111225344864155832655675433),(1768,1008926177124515936),(1769,609138438975003871658447847592),(1770,74357719601440902302064791),(1771,188022998622275),(1772,262470492037476332790507159556),(1773,1130525566757953671),(1774,34154847813416513370750993),(1775,1040457421494231173),(1776,999917878961954963),(1777,77380587570810235267809436),(1778,85767544545301),(1779,10469416981),(1780,4503229787095005882048728666259588),(1781,109960827142153),(1782,9187527987483609169974),(1783,864795044384989340),(1784,119687567288493311217205314),(1785,9335016361237287059588),(1786,9150611998933997396054),(1787,14093821435703147896863),(1788,981897982156128310),(1789,9076870067985174806567),(1790,9076870068535266394247),(1791,1135026966690889852),(1792,1035947774888738918),(1793,106115154337912),(1794,1396172513494884393),(1795,1026940575633997877),(1796,227056735281214),(1797,981897982156013608),(1798,112163609419925),(1799,9076811512392852299977),(1800,89464348038150891925479432),(1801,14905446628856040955950),(1802,6198808639032118452264),(1803,227054990057510),(1804,136353803968598),(1805,10920940892388331929617),(1806,1116972980930379861),(1807,77380144848943670346965168),(1808,71335183677961894102401192),(1809,53199193144132843315757192),(1810,819750800968704151),(1811,1080930438069518377),(1812,74357498236005667501695111),(1813,1842018981268070406),(1814,633898145016045481903791554720),(1815,9150409306713055330424),(1816,616563963369094323334083297414),(1817,109962438246409),(1818,1116978477548609557),(1819,1008892084881104917),(1820,1139530566855147724),(1821,1031434279052550309),(1822,9335097462319832473769),(1823,71939609662750368669941926),(1824,74357830281905344559308966),(1825,1117016416471720056),(1826,574473397422916649530787659940),(1827,77380144848943670346776751),(1828,53332152680470),(1829,53332152950839),(1830,810728206269186133),(1831,3023169),(1832,9076843046387410321519),(1833,138551887568968),(1834,40878608940755437874414784485063458949),(1835,238050106417207),(1836,138553900974165),(1837,138550679609398),(1838,8486484173537817460935),(1839,136351656353846),(1840,138553498271829),(1841,125359358738517),(1842,123708883837075),(1843,2292184663456931848695686485114912),(1844,125356405858356),(1845,7464543298107294409687738402742352),(1846,136351522136116),(1847,9335169517707732885525),(1848,1139547060267761749),(1849,100617461981248),(1850,16643981365),(1851,810728206269186169),(1852,623994323909329235074046558340),(1853,819742003734659205),(1854,5132006767728730303081102806540434),(1855,123160269258908),(1856,1139534414608760884),(1857,1720437186572705854),(1858,1261048029314711559),(1859,1062975419631083653),(1860,5030646705635671427502834873041016),(1861,495453140528119846),(1862,619045283798388354345298444434),(1863,70126147164344535259332741),(1864,13577744987886713684072),(1865,193521630584849),(1866,1121527164602982598),(1867,2398355985746635161608),(1868,11806425167262682431505),(1869,1121528813870391512),(1870,1026900988382969909),(1871,1139547060267761784),(1872,12885893184),(1873,9187527997933532913716),(1874,128452537793668148296753200),(1875,5132024103121443053809331965591684),(1876,5132024103121443053809331965591687),(1877,1121523316176773159),(1878,307042076882518952194490089516),(1879,262470492295739760873408970758),(1880,9187519006130528878756),(1881,626472923812613592574434115614),(1882,1441187618913329169),(1883,139103254085719),(1884,8855247895680609230900),(1885,237502095745118),(1886,8412679167448890220630),(1887,8412679160297299820596),(1888,74357793388417197140197542),(1889,1108013067185733795),(1890,54407491301512174438187016),(1891,1139547055703654496),(1892,1044962120633180246),(1893,9187564039927510933537),(1894,1026900988382969981),(1895,1873461343846100659224384013202932877488537632),(1896,1139543212379906212),(1897,1335417),(1898,16912769145),(1899,9335083949870273822884),(1900,69519248775369295965724734),(1901,1139543212245418147),(1902,108202919607636518232317959),(1903,1335349),(1904,1335397),(1905,16912769109),(1906,2064547),(1907,1744463033348890628116720985980932),(1908,4169428084751191228448),(1909,34155954870281758744961056),(1910,41377211430897285035126569580284616766),(1911,623994323909329235071898779811),(1912,9150319209428116119617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695528 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x542d385df1d9d 0x3b3e0c380110016 0x3b3c779ca3d1d85 0x1a8476c8eed0c5a) (w 0x5432685270f9e 0x236c11380110016 0x2a647764ecf832e 0x1efc3f94a998d3e)) (q (w 0x154c3e88a1f1532 0x4400580151d9e 0x65c46d8187090e 0x382670487829533) (w 0x89c0d68ef31915 0x32d443d4ecf8d3e 0x541ab835b0fb6 0x6a4008800b0356))) (q (q (w 0x233434f887b869a 0x2c7276cca991de2 0x1e74037856d0fae 0x38c42d385d30f36) (w 0x233434f8ed911aa 0x6a4008800b002a 0x3bc40c383e9035a 0x1a8443d48d58676)) (q (w 0x5400588d50f9e 0x235654c8ef10022 0x4446a8e731ced 0x1f6c701800b002a) (w 0x22b4008800b002a 0xbbc4504a9991aa 0x69c1108eee9c07 0xbac4524221835a)))) (q (q (q (w 0x3b4c46d88d5115a 0x39ce46987f29c63 0x545b983bb175a 0x380c0d480110016) (w 0x15343e887d515a6 0x236c46a88ad090e 0x3b3c4664e779da6 0x3b3e32685a70b66)) (q (w 0x2c00a8e771d39 0x1b62718ce310022 0x1a643ce4e7786ba 0x22f4008800b002a) (w 0x380e0378e029da7 0x4400580151c39 0x22b47018ed9917a 0x39408c48d591aa))) (q (q (w 0x3b741ff8eaf1c56 0x1fec3998a8b15a6 0x340432b88030fee 0x69c2be860b0c42) (w 0x121c46888b3035a 0x3b3c46a88bd1532 0x3b6429585211da6 0xfa455f4a999c62)) (q (w 0xe741ff4e038016 0x2a643fd841915a6 0x121c46888b30cae 0x148476788d5117a) (w 0x1884680860b0a56 0x174c3f98e310afa 0x6b40d38e030af6 0x2c00a8ed31db2))))) (q (q (q (q (w 0xffe45e8ee30022 0x162246ac62f0341 0x88254cc58b188e 0xbb44504c478bd2) (w 0x380e6238ecc9a03 0x2c00a864d0d82 0x3b641ff88b90022 0x1fc6ac87ce9c63)) (q (w 0x61c6674ecd917a 0xd5c0ec80650502 0xbac3ed879b0f66 0x3b243f982e305da) (w 0x542f488bd00fe 0xffc45c80110016 0x229476c8e3111be 0x2e346804e319dbe))) (q (q (w 0x1e6c14084269a03 0x2c17182ed0fb6 0x3b3e76c8011002a 0x3b7c4528e311a02) (w 0xbac4564d019db2 0x3b6476f88a51a02 0x61c1408cb09a03 0x17740768ec89c63)) (q (w 0x2c00a8ecc9da7 0x2324766c5e90022 0xbac37288050d36 0x3b8e008800b002a) (w 0x3b8c701ce0311bd 0x4400580150c9a 0x3b8e76c83ff1172 0xffc45c8e031db1)))) (q (q (q (w 0x4400580150c9a 0x86403b88129c07 0x2c00a826d050a 0x3bb60d481a70022) (w 0x29861658a610541 0xa0445085f51dd9 0x3bb676c83ff1172 0x3b3c7644a6194c2)) (q (w 0xffc45c85dd1da6 0x18bc4b84ec99db2 0x1c2c46888b31822 0x3940778a1f0ffa) (w 0xa8453087830f12 0x3bb468088b306ae 0x1ecc7018ec90fe6 0x4400580151dc6))) (q (q (w 0x3b2450887f29167 0xa843c18a1f1c06 0x2c00a87b31dda 0x37ca468cee30022) (w 0x1f6c35188d110f6 0x3b8c3d98e031166 0x3b64008800b002a 0x22ce37b8d9a90f7)) (q (w 0xbb4468cedf1009 0x3b64008800b002a 0x2324764822092e3 0x1e6c2da85c1119a) (w 0x44005801512e2 0x88643d85a70c9a 0x25c662386e51d99 0x233434f83131915)))))) (q (q (q (q (q (w 0x22b44b8879d0b52 0x3b6443d85a70442 0x5432683ff1172 0x6b40d480110016) (w 0x6545e84221844e 0x2c1758e4c8627 0xffe45e80150022 0x1e7243dc69f1945)) (q (w 0x54113887b1dc2 0x6a40d680110016 0x2c46842278c9a 0x3b9245cc011002a) (w 0x88611088c50a26 0xb041888a6306e5 0x88400c80dd02fa 0x1e6c1ab81d90502))) (q (q (w 0x22e417182ed0fb6 0xffc3d982270fe6 0x4400581ab002a 0x4445e8e1d034e) (w 0x362200cc00b002a 0x1bc3d642218306 0xffe0838b56844f 0x1ece35084e909b5)) (q (w 0x22e60e885a50fe5 0x221c29e87b31c39 0x1ec41cb839502ea 0x1a543d848c58032) (w 0x234670e87b0919b 0x10a446281871ba1 0x231600c841d0846 0x36ba4b8c0770821)))) (q (q (q (w 0x31ac3cd4a61863a 0x322c74a85df0f3a 0x37dc36e87f30c5a 0x1f443ea8a1f15a6) (w 0x1eb43d884870aa6 0x14bc2a3832d09d6 0xe5421483990a92 0x1a8446280190846)) (q (w 0x2b82531c88706b6 0x3a542d287ad07de 0x1fcc3168ae91b56 0xde452e8a810f0e) (w 0xe541cc864d0502 0x177c40e43ef8032 0xfbc173879a903b 0x298c6e887b30a3a))) (q (q (w 0xe54214888706b6 0x641cb841d0846 0x39ca1f7c6a1118a 0x3b9a40ec019103a) (w 0x2dcc5b5811b0192 0x323403787df0b9a 0x2b4c40e879b0502 0x1f443ea87330ea6)) (q (w 0x1ec424385530fba 0x14742758dd10f5a 0x41c27284e11496 0xe3416183ef02a6) (w 0x107421183950852 0x23142608019072e 0x18b445c41538d42 0xe645408ab50f7e))))) (q (q (q (q (w 0x1e0c50f8019072a 0x46a1c6c35706f2 0xcb407084eb044e 0x1cb41c6851d09ca) (w 0xe5414083790f0e 0x1a844628019072e 0x89e0a987db06ae 0x20121f7cadb0595)) (q (w 0x3843d88a0705da 0xe5c1ca851d09ca 0xd5c35088c50032 0x89c3cd81530fb6) (w 0x1fcc2ef859a8f5b 0xe6436e87bf0c5a 0xfba3dfc019072a 0x2c546e843ef81c2))) (q (q (w 0x1a841f784e109d2 0x13ac2fa897087df 0x20943ec83ef054a 0xa1440987bf1042) (w 0x89c3cd87ad071a 0x1a840a987db06ae 0x108c1ca83930852 0x231400c8397083a)) (q (w 0x1a84468415391a2 0x3240698706844f 0xe362e988d0854b 0x16842cd82650c91) (w 0xfbc1c68e9c87df 0x108c1cc8227072a 0x35f23d6c64d0032 0xe343d6880505d6)))) (q (q (q (w 0x19341cc839507de 0x10740a98c65044e 0xe3600c84290846 0x1ec23d6c2df0fb5) (w 0x31923dfc79d0d32 0x1074211815305d2 0x31923edc0190852 0x1074211815305d6)) (q (w 0x1392409c0190852 0x1ab407088071ace 0xe5440989791a42 0x16d400c8227072e) (w 0xe343f987db0f36 0x108c0a98c650f5a 0x89e00c841d0852 0xe363d787791531))) (q (q (w 0x89c402869d0f61 0x1e6e4f68eba844f 0x1ed236dc83b0db5 0x177468347ad8d2a) (w 0x1fce46687b48fb7 0x107421482271c72 0x1f6a20ec0190846 0x8f40a044298d3e)) (q (w 0x1f6e29b8dbc8283 0xf6c3448507002d 0xd2c2be48138ad2 0x1a544f3434b857a) (w 0x3a22443c07f103b 0x33a245cc8db06d6 0x278c037872f0502 0x17542e8898f0eca))))))) (q (q (q (q (q (q (w 0x2f6c4d747658b4e 0x17344f148c592a2 0x25e6250840e92e3 0x1cf43a28a370379) (w 0x3cc07386c70e0e 0x47408d80410042 0x17340378b6b0412 0xd3c1bc40218502)) (q (w 0xbce03982f28e8b 0x5f43628817183d 0xf4444946c58646 0x62458248178bba) (w 0x153e2a78208940f 0x228a51bc3db1809 0x298e10f823d0492 0x2b6e2f186190aed))) (q (q (w 0x281a570c54110a9 0x136a3aec4890eba 0x281e352859b08de 0x2c16235846f09b9) (w 0x46a58ac06f19c9 0x341a5abc0610082 0xf6c5d74bdb9c52 0x55c0564baf8d4a)) (q (w 0x2e40a84157814e 0x173c07b4c47816a 0xeb621883ac98d7 0x3ac229bc53710a9) (w 0xe245994ca38ad2 0x13ac2f78db899cb 0x340670289d499d3 0x2a42690cb4312c5)))) (q (q (q (w 0x326b3cce11a4a 0x37a58dcb1b079e 0x38f42f0880515ea 0x15a46ef81e90d4a) (w 0x169c2de8eb90c6a 0x15405d825081bf 0xfbc5828a0708ca 0x1a8469d8569175a)) (q (w 0x205a128c3d509d6 0x36ac1f7841b08ca 0x154c32a82a08b7b 0x38468f8afb0f06) (w 0x1a0c26d8a490a3a 0x24040c383570b7a 0x24442e088e105ce 0x193445283d504a2))) (q (q (w 0x246c27586a10b4e 0x20e432a8a808bc3 0x89c3668e868c6b 0x20ac26f8dbd01fe) (w 0x71458d8e448cab 0x12dc1cb88c70766 0x19545298683096a 0x18d428e852f10fe)) (q (w 0xb9c480818706ae 0x16d42d488e11222 0x240c2f08913120e 0x1adc37186e5121e) (w 0x37c48d86a109d6 0x169c32688a51056 0x154c4f78a3081bf 0xc5e18b81bc8bc3))))) (q (q (q (q (w 0x244431ac6991215 0x13744ff8b608cab 0x259a48dc3bb0e92 0x14345b64af580de) (w 0x35f6727865896c3 0x46c00e8e9900e1 0xb9c48080eb1892 0x369400ec90511c2)) (q (w 0x1ccc3f18bc7008a 0x209c410878d13da 0x244c4838df71796 0x24244158ce91232) (w 0x1161ad852f123a 0x167c68f82db1201 0x6841bc862d0f06 0x2e0a5e3c0e106b6))) (q (q (w 0x20cc03b841315f6 0x2f1c140828511c2 0xf542de868309c2 0x1a842b580450bba) (w 0x20ac674891909d6 0xd6c297891d1212 0x24040ef852c808b 0x1ccc470801d05ce)) (q (w 0x209c140878d13da 0x244c4838df71502 0x11448885e904a2 0x33a448c88a506b6) (w 0x14bc48e89091056 0x3ac43c8912803b 0xbbc55585dd11c2 0x13ac35086e50d6e)))) (q (q (q (w 0x11648e8ce91232 0x11448181790039 0x7648e882b1212 0x2e9a0efc1f70529) (w 0x11f454c87791a4e 0x287c3fe87e70906 0x24143c187891516 0x246406f807f122a)) (q (w 0x2474484882b19d2 0xeec54282dc852b 0x1de62c5858903a2 0x120c11d8d67174d) (w 0x2a2c3fb87e70cb2 0x1a8448a89050ef2 0x37c52e8351069a 0x2464140837b09d6))) (q (q (w 0x21e648e882b19d2 0x21e441087e30ef1 0x241c52e834d052a 0x37c27586a11226) (w 0x240408389190502 0x21fc4848ce903be 0xa5648e882b003a 0x292412886830b79)) (q (w 0x41c14a85dd07aa 0x1a8445281df1202 0x24244158ce909d6 0x77e00e887f123a) (w 0xe3214ac3571751 0x1f421c6cc71089e 0xd5c622838d074e 0x24144898907052a)))))) (q (q (q (q (q (w 0x246406f807f122a 0x2384173890119d2 0x2474415890903be 0x89c1d8883281bf) (w 0x150407f8a4516da 0x138453e8c390a3a 0x9442de868309b6 0x24041ab80df07aa)) (q (w 0x77c47082e70bea 0x246427586a1114a 0x2474484882b19d2 0x760c3801d10fe) (w 0x240c3728ea30d6d 0x20ac27586a1003a 0x3aca00ec909123a 0x297a022c91d008a))) (q (q (w 0x37e140817506b6 0x21fc08384e31d01 0x11448182f101be 0x1adc48385f511c2) (w 0x7448786e3184a 0x1a842758ce91232 0x242c484891d1056 0x7643cd82cc803b)) (q (w 0x37e4f68c76808b 0x20a20efcbfb1239 0x3ba400e425186ae 0x126c5b6429584a2) (w 0x29321c6c6711672 0x2db404383a7894e 0x2bf21d8c18b0c82 0xec43258543012a)))) (q (q (q (w 0x1de614e818b071a 0x24445b285ad12d5 0x229428a8b6d000a 0x2ccc734400587d2) (w 0x1f743c683770622 0x247448583e90aaa 0x122d6c01d0912 0x1de4419806b0912)) (q (w 0x7448585810a1a 0x1b8417385f106e2 0x24740c382951232 0x33fa002c1df121a) (w 0xec41c647798a5e 0xa542d689188763 0x192a2d6c251030e 0x2041c683b11976))) (q (q (w 0x16b4419829d0316 0x1407f8105100a 0x21fc2f885810a1a 0xa5448c86e10ef2) (w 0x77c4868187123a 0x106c28b400584a2 0x129c30e42518a92 0xe341288b6c871b)) (q (w 0x37bc3254251853a 0x10946f1866b0763 0x152414e838d04a2 0x2ae450742518b02) (w 0x94441984898912 0x17c40028b43172e 0x61c14a89190dc2 0x74485891d06e2))))) (q (q (q (q (w 0x141778902800b 0x9461f98e6a800b 0x4744ad839b16ca 0x1f5c3998a3f0ffa) (w 0x2d0c58e87dd0fa6 0xbbc481818707d2 0x7424380051226 0xa5648c890b10b2)) (q (w 0x872253c52f1071 0xddc5ac827d04ea 0x16b63c689ed0542 0x19c08e80d31215) (w 0x31245ab82751b76 0x27b439985ad0542 0x7448a89050f1a 0x4ec48c818703ee))) (q (q (w 0xb9c4808357052a 0xa5600282ef1206 0x13f408280ff0659 0x61c14a8c60865b) (w 0x246424382ef1206 0xe345b64295803a 0x1f74453438d997a 0xa7614e838c8b5b)) (q (w 0x34c0778dbb16b1 0x46c13d8273043a 0xa841bb8c49141e 0x16b43c689ed0e66) (w 0x143414e883300d6 0x247448a89050276 0x2df2139c91303ee 0x9ee4ad8d390736)))) (q (q (q (w 0x154412a8d2517d5 0x1f4c15083770c06 0x1eec51f878d143e 0x9cc42c827b0f82) (w 0x242c1ab877910fe 0x193437082e71202 0x177c4818187052a 0x2414002891305de)) (q (w 0x243400e891d122a 0x2cfc13d400583be 0x238400e806f123a 0x2cfa0efc17f000a) (w 0x7400288e100de 0x2aac23283b084e7 0x9b458a866b0ce6 0x6bc3978cb10df6))) (q (q (w 0x2ccc2f1857f023a 0x9cc4ad839b16ca 0x77c2c085bb172e 0xfa448e864d0dc2) (w 0x14470801d00de 0x77e42c8b4302fe 0x2d0c0ef87131231 0x14470801d00de)) (q (w 0x77e485885902fe 0x246448384870fcd 0x1952139c9130b76 0x340c316827b9a76) (w 0x121c00288e10b9a 0xa040c3801d1232 0xa5600288e11232 0x9ec31e851516c1)))))))) (q (q (q (q (q (q (q (w 0xa5648e81df052a 0x27141f48b330ca9 0x247414a81df0276 0x2004637429d803a) (w 0x2dc410f8b371c42 0xb9459a83bb147a 0x18b432a85690ba6 0x24642e6848704f6)) (q (w 0xa54481806f053a 0x7400288e107d2 0x3844555427b923a 0x22fa14ac38b04da) (w 0x1b64480882103b2 0x373a14ec34d06ce 0xa5413687531006 0x21fc0c6829d0716))) (q (q (w 0x246448384870702 0x244c2dd88a519ca 0x1bc0ef833f04f6 0x238400e891d0dca) (w 0xeec5b94295800a 0x1d3c400429d89ba 0x238430b8a2704e6 0x9ec48e801d000a)) (q (w 0x9ce14a89030ad6 0x121c140862f1a05 0x61c47089130b76 0xa4406b8b6c86cf) (w 0x1d7428a88330a1a 0x2ccc2f1831115f2 0x22940c383671232 0x77c00288e107d2)))) (q (q (q (w 0x240c13d891d003a 0x246206bc273052a 0x240c06b86e106ce 0x1413d891d052a) (w 0x1632002c655003a 0x3b1206bc5bb16aa 0x5b416182f1032a 0x9ce2898d2083bf)) (q (w 0x247213dc19317a1 0x3a0448e42959056 0x37721b3c005121e 0x20cc42c8b4302f6) (w 0x77c1b38d990a26 0x178c48c8aab03b2 0x242c00e88e100de 0x1a8427486b70bd6))) (q (q (w 0x1b8c31a8911052a 0x77e48e8005121e 0xc5418f83a5062d 0x5f4658860f04e6) (w 0x245428988591686 0xd6c52e427380de 0xd9e06480fa862f 0xa046b281d504e5)) (q (w 0x24642d381df1206 0x23842c085e3120e 0x1adc2f5890b003a 0x244414a86a109d2) (w 0x1448786e30c6a 0x36d432a401d923a 0x244c076890d09d2 0x1448786e3003a))))) (q (q (q (q (w 0xd8c3a54005923a 0x77e5858004803b 0x9ce334828f0c95 0x16ec5b987a90b1d) (w 0xe061418e1a852b 0x2ab2139c2730ce5 0x1662cd859d00b2 0xc2c34485070d7d)) (q (w 0xa3c6018298871b 0xa663528a36851f 0x15521d8c6191b01 0x1aa427245078b32) (w 0x1845a24599820e 0xd6c36e45ad80ce 0x1ba414745df8a5e 0x14bc0bb8552851f))) (q (q (w 0x175413285a08c3b 0x192435283d50ad2 0x2c145ff46358c8a 0x195620d89608c8b) (w 0xffa14cc5d10531 0x11e42a643ff8316 0x175c0f446698a56 0xd8c41c41e98ad2)) (q (w 0x1de673b8a728e9f 0x137c1dd851d15b1 0x20ec473479b89c2 0x2bec6d847a986ae) (w 0x1f061ab87bb8a5e 0x1ab2400c35705ed 0x349c2a848059786 0x20ae13386489053)))) (q (q (q (w 0x20ce2b485d71c79 0x20ee0198445076d 0x8fe180823f1681 0x1ab242cc68b1345) (w 0x74472848798b9e 0x81c3168dfa90ff 0x462452c2810fce 0x24cc65a48a79c66)) (q (w 0x137c26e86870776 0x1fac30848bf820e 0xbac4a946118e0a 0x1a9c1ec8b8a8fd7) (w 0x240634789e691c3 0x2b0a481c9a305c6 0x20ac2ce49058972 0x241e35382ad05ae))) (q (q (w 0xb72484c2db0e19 0x7b459e890d84ce 0x202c483490f8d4e 0x11ac180801707c6) (w 0x15a4353881905ba 0x12dc33f800f054e 0x5a180c4b90176 0xedc294c6290a52)) (q (w 0xaf42bd85790886 0x15a435382ad0662 0x12dc33f82230012 0xc042ce42ad8972) (w 0x15a435382ad05ae 0x5c40583e2855b 0xb742358a3d0202 0x1af400788190b3a)))))) (q (q (q (q (q (w 0xa9c15686890612 0xc0611486a70ad2 0x15ec2bc84430a51 0xc0448482bf10a6) (w 0x1a2418586bb0d7a 0x15a43538223055a 0xc8c43242ad854e 0x1b144f143019282)) (q (w 0x14a643a895111fa 0xb8c06c89030d16 0x92c30d82c105be 0x71c46785790c16) (w 0x15a40f381ed045e 0x79e1568015054e 0xafc2bc861b1055 0x2d448782dd045e))) (q (q (w 0x11ac1568015054e 0x15a40f3859d1032 0x92c160480b8d4e 0x5a125c1c70af2) (w 0x482481c8c70d72 0x240c04e49078d16 0x40405d83e30d12 0x202c125822f121e)) (q (w 0x79c40c859d08d6 0x1a9c0078015055a 0x2fe204ec2a70ad2 0x1094160822f0976) (w 0x15e41f188530c36 0x2ee00381c91af2 0x192430b8abf0aed 0x167402b83df121e)))) (q (q (q (w 0x1a9c47081f11032 0x1f3a0f3c569054e 0x2740f387b100fe 0x6476888d683cf) (w 0x1a544d842ad834e 0xab446f480b9326 0x190c1f188189207 0xb0457381ed167a)) (q (w 0x1c0e48d7910a6 0x79e153856903ce 0xb043148331045d 0x15e442983b50496) (w 0x7246bc80bb0af6 0x2cf40d481f1072a 0x15a4353859d0b36 0xe4a05dc09d054e))) (q (q (w 0x15ec01a885311c2 0xa9c2b481c70496 0x13ec25d41a9813a 0x15c16e83090d12) (w 0x15a435381f11032 0x2743f9809d054e 0x92e0d4822f03ce 0x18f434484fb0019)) (q (w 0xed416086290606 0x35e42bd857910a6 0x1a9c117824b0392 0x79c05d82a70ad2) (w 0x35e41f141e78352 0x243c40c8057072a 0x15a40f381ed0c86 0x2ee05d809d054e))))) (q (q (q (q (w 0x240c171868b11b5 0x10743db40bb8176 0x173c6c3887883cf 0xf845c5424b80de) (w 0x18f431444fb8d4e 0xb042bc800d0662 0xe4c01a80b1076a 0x185c3d643938ad2)) (q (w 0x72411387b10f6e 0x2d8c1c9857b0aee 0x3b0c0f681a9045e 0xa9c35385a10b36) (w 0x15a405d84fb013a 0x390436586288727 0x12d4117868903da 0xed4160800d16c6))) (q (q (w 0x7242bd857910a6 0xa9c35381a9072a 0xf542b484fb013a 0x27605d839307b6) (w 0x2c0d38b1f1b95 0x2ec1c983d5013a 0x6446b409d8ad2 0x6a615f803e8177)) (q (w 0x174c1c9c68f13c5 0x2c42365c09d0ba2 0xed476b47ad896a 0x1b2c4cf47b7801a) (w 0x1eda365c09d0ba2 0x288443a47b78392 0x5b40be889b0622 0x1e341bc81bb06ea)))) (q (q (q (w 0xa0403783fb0f56 0x1a3c4a888fd131e 0x3da3d5c39b1076 0x226c14081bb157a) (w 0x20664a888fd131e 0xdac38685150269 0x1eac2be81c7057e 0x1a24310834d0612)) (q (w 0x12dc00b82df12ba 0x1eb43db82270202 0x169c15385690d4e 0x2ec2eb85d30baa) (w 0x2742ca83bb0ba2 0x4d636583db07c2 0x1c34344812f0d7d 0x1a9c08084b701b2))) (q (q (w 0x15f2097c2a70ad2 0xe540e483b5088e 0x174405d8569025e 0x4be20f83e1013a) (w 0x1a3c294c52913cd 0x15f43d5c60b0e1b 0x4041ca81c9076a 0x15a435382dd05be)) (q (w 0x2ec2eb85d3054e 0xf8404e85950ba2 0x1eaa484c135025e 0x2742e885d70ba6) (w 0x15f2097c135025e 0x1a223d5c1c9076a 0x1eac11384b7170a 0xa9c2b486a7025e))))))) (q (q (q (q (q (q (w 0x1b2c09a841f07c2 0x15f2097c2df1212 0xa0430749098e06 0x254443a8e35121f) (w 0x307a488c8fd131e 0x245603789138eee 0x1a9c00684b51551 0x4bc1ed82a70ad2)) (q (w 0x204c0d4857c9233 0x246411383b7096e 0x175415385690d4e 0x4bc36583e1013a) (w 0x89e06c870c8353 0x89c1ca80db0e19 0x182c2ba87030582 0xa9c09782df0352))) (q (q (w 0x174405d85d70ba6 0x4be09a83e1013a 0x8e40de8d630759 0xdd46358c99004a) (w 0x203c3c68753166e 0xa0412586ad1022 0xb7c4ae8941069a 0x4d615382b50202)) (q (w 0x1d5427b87b710b1 0xeb4240847b0f22 0x1ab44078b371932 0x25642b4856b0496) (w 0x268409a83950036 0x1b2c09788ed12fe 0xb0c1f083db1b3a 0x174c2ea85a70ad6)))) (q (q (q (w 0xeec2e880bb0bae 0x1322097c09d0b2a 0x941d6879710e2 0x27dc59b8c6b1932) (w 0x2044403880f0ea6 0x96140824b0d5a 0xeec01282df1281 0x25fc4d0899312b2)) (q (w 0x17542d3856b11da 0x4bc04e85d70ba6 0x26bc03f8528804b 0x15f430581358d1e) (w 0x6a60e480db006a 0x1afa113c68f1221 0xc441818227068a 0xe540e481a90582))) (q (q (w 0x15c1f184250176 0xaf41a289088607 0x25443b2889a8993 0x175c2e989af11fa) (w 0xd2a294c68f09ef 0x14a40d782c10992 0x2407e80b5076e 0x109462a86890606)) (q (w 0x15a402b83e30836 0x175c2e985d5054e 0x4bc353809d0ba2 0xb0202bc02505be) (w 0x182c09a80d90992 0xf8c20d83b70afa 0x37209ac009001e 0x89c18882c10352))))) (q (q (q (q (w 0x21340c780a28353 0x2eec121824d137a 0x254444d88b90f72 0x169c47e88c5131e) (w 0xeec2eb85d30baa 0xb7c353809d0b2a 0x15c16e834d0d1e 0xe54029804d0186)) (q (w 0xb7c09a81a901b6 0x1a9c2ca812f004a 0xa9c2ea85d30bae 0x2742e880bb0ad2) (w 0x26bc125898080a7 0x1fc35f40a391de 0x12ec34483090146 0x15f41cd83b7083e))) (q (q (w 0xb741dd80db00a6 0xb7c09a81a900ae 0x1a9c2ca812f004a 0x17542e885d30bae) (w 0x14e2b482a7013a 0xdac34788c51135 0x6a402982c10682 0x174c2ea8569026a)) (q (w 0x4bc2e880bb0bae 0x15c16e802505be 0xa9c353809d0b2a 0x71c1b5852880a7) (w 0x15c16e8053035e 0x1654153802505be 0x1a9c04e85d10176 0xe4c4cf4025825e)))) (q (q (q (w 0x174c2e8802500a7 0xccc08e4025813a 0x71c1a182c080af 0x2b440f6890c8147) (w 0x2ec15386a7045e 0x4be012809d0ba2 0x267a09ac1c70c49 0xe3401f41a98d1e)) (q (w 0x20ac16e403f896e 0xd0409742438b4a 0x1a9c01f424b865e 0xdd201fc2a70ad2) (w 0x18b41a686590d86 0x23b2126c5a505ba 0x41c4c043038d1e 0x4640ba806f1112))) (q (q (w 0x204439980e11956 0x36c0f343098d5a 0x19fc19e433381b2 0x4a416080c1038e) (w 0x174405d82a70496 0x334c113433d813a 0x89e4a889e31342 0xcf416081af09ed)) (q (w 0xa9c01f82270496 0x2f742eb89e70baa 0x2742e882df0ba6 0x7c445c8818807f) (w 0x6bc0e481c703ce 0x278c2ea85a70d4e 0x2742e985d70ba2 0x92c488422785be)))))) (q (q (q (q (q (w 0xfc11382c10622 0x278c4d085d5054e 0x174c5ee85d70ba2 0x1dda01fc2df013a) (w 0x26f2125c1bb02ea 0x190c48981871c86 0xc442d28911170e 0x15a435382c105b6)) (q (w 0x278c01280bb054e 0xb7c4a889a10ba2 0x263c2eb88fd00de 0x2742ea85d317ba) (w 0x282a19ec03f01c2 0x6bc0e4854f1c5e 0x169c01f80e1067a 0x25442e889e30502))) (q (q (w 0x175c47e806f05be 0x17542e98bdd131e 0x20ec2be403f813a 0x13c32c80a50c16) (w 0xccc31681990092 0x6bc43a85a5137a 0x21340e88477090e 0x2dac45280f71662)) (q (w 0x2e943fe878b00da 0x46439787310df6 0x278c140856901c2 0x30c4c788fd00de) (w 0x2dac0e8824c809f 0x1cc437d87fd0f16 0xa0415386a70e5e 0xedc0a0424d93c6)))) (q (q (q (w 0x3034042841b0152 0x23c2d288b90c92 0x23a406d833303e2 0x5f4426889b10ea) (w 0x474507816d02ea 0xfc061804f049a 0x263c4a889e700de 0x15a43538bdd11fa)) (q (w 0x17442ea85a7054e 0x9404e85d70ba6 0x61c763403f85be 0x15e0378056809f) (w 0x15c0be804f10e9 0x23f415386a70186 0x17444f1898f0bae 0x174c01f82df12a2))) (q (q (w 0x89a027c09d0baa 0x1aec1608689096e 0x13c051812f0662 0x26bc15385690d4e) (w 0x174c01f89a100fe 0x92c44d404f813a 0x1bc02780e1020e 0x254403f8281135e)) (q (w 0x268447e898f13c6 0x175c2e985d10baa 0x13e01f82df013a 0x15f43118a59045d) (w 0xccc01a82d90266 0x16943218ae70582 0x79c0e487b705b6 0x1a9c3d68109020e))))) (q (q (q (q (w 0x174405d82a70ad2 0x15e01f8025013a 0xc2408c807f0e01 0x1ab4408873301c2) (w 0x31ac1a28c528283 0x26b44c088670502 0x89e061807f019e 0x840be8187136d)) (q (w 0x25644bf899f1326 0x15ac0a082270043 0x1d4c39982a7056a 0x23ba0a0c6ad1022) (w 0x504113c8ed00fe 0x160402b81419d42 0x175c2e885d50b4e 0x13c01f82df013a))) (q (q (w 0x15c080814080af 0x17442ea85a70b02 0xfc16f809d0bae 0x16040104057809e) (w 0x1d4c39982b50d1e 0x89c75086ad1022 0x5c22081348043 0x13d435d853b025e)) (q (w 0x12dc5da868909ca 0x13c02b80210f5a 0x174c2eb802505be 0x2742d385d50ba2) (w 0x15a4153803f0ad6 0x7c412141358d4e 0x843d687b703ce 0x9416f804f00ae)))) (q (q (q (w 0x169c2ea85d10bae 0xa9c01f856b013a 0x50609a86a70ad2 0x1b4a121c1c718b9) (w 0x2dbc16e424d8ac6 0x1a9c153862d0b26 0x15c3568807143e 0xb76027809d0b4e)) (q (w 0x81c184cbf71811 0x1264053433d907a 0x283c4184341812a 0xd0419e88eb11ca) (w 0xbc014830f0266 0x4bc15180c30666 0x72431182c105ae 0x7c457381e7049a))) (q (q (w 0xb742d281d103da 0x1ab440887330ea6 0x14ec27284dd0cfe 0x15c01087ad0176) (w 0x175c01282df009e 0x2742d385d50ba2 0x15a4153803f0ad6 0xbe0a081350d4e)) (q (w 0x145c0e483330581 0x7b40f88ae703ce 0xbc27a8b050b4a 0x1eb405d81410836) (w 0xb7c02780570042 0x17442e985d7004a 0x15ac04e85a70baa 0x1a9c2b482a7007e))))))))) (q (q (q (q (q (q (q (q (w 0x1a5c4d84021826a 0xbe34a89e4804b 0x14d447e8971131d 0x268403f89ae807f) (w 0x112c2228d30809f 0x28f411486be80af 0x22d41c384f0813b 0x24ec0be8a6704da)) (q (w 0x4be076807f181e 0x26ac1f583d11959 0x4d63d085db0712 0x125c09a84f11169) (w 0xba42878b030a12 0x1b9c19c82c3117a 0x250209ac07f01da 0x4be03f8135025e))) (q (q (w 0x3b4209ac19d1b31 0x50630b8d811602 0x7c630b85e50af1 0x6446b81ad034e) (w 0x6b607982d08033 0x1a9c028826303e5 0x9362cd859f08ea 0x2ea168c12b02cd)) (q (w 0x1a3c44342d79db6 0xb7e0c98af085bb 0x4c21a0c69f1b55 0x1744602413186ca) (w 0xe3625a87da8697 0xe221c9c6a91969 0x17fc75643898dd2 0x112e1ed8a0687d7)))) (q (q (q (w 0x2ada196c6a50659 0x17fc30844c98b76 0x13de2b4887a89e3 0x2c52294c41b102d) (w 0x9fc62645358b76 0x158e13f8ab28a9f 0x1222021c3610085 0x119c1354361830a)) (q (w 0x6260c4875c84d7 0x16f2233c5c70ad9 0x16ac01e44898d3e 0x15b60c08d4a807b) (w 0xec2036c1f700d9 0x2a545914575875e 0x165600681e68b27 0x16964cc85b911d9))) (q (q (w 0xcb22dec52f0e9d 0x139c189853d0986 0x125c65346118a0a 0x1fc4cb44a38946) (w 0x38aa353c9a70c4b 0x1b0e08e811b01de 0x14ac69384190b5a 0x1c2c71582248d97)) (q (w 0x896361806700c2 0x1b0e2ea83b30af5 0x2f7a17dc2fb0595 0x1c06374861715da) (w 0x2b6c00983df0695 0x25fa1a5c69f0ad2 0x1fc72943df8d2a 0xd5c66a88e68e1b))))) (q (q (q (q (w 0x178c6e3474f82fa 0x1d7603f89988eab 0x4a40a8823f02cd 0xeb41fd476595ee) (w 0x17bc6e343ad87fa 0x1e4621d85668eef 0x22723d0c7830375 0x209c47347b99496)) (q (w 0xa1453347db9cae 0x1fc448e48138306 0x206647f82ed102f 0x21c61aa806f1161) (w 0x5f46ff851110ed 0x227408d85390a7e 0x1bc6ab88710e52 0x14e640c835701e6))) (q (q (w 0x2eb404781ef15f9 0xeec4278d0717b6 0x46c6a8816d0306 0xdc416187310f96) (w 0x174c2b4869f01e6 0x21c43ba82ca90e3 0x294444e80f306ae 0x1fb403789d51722)) (q (w 0x14e440c81f71346 0x21c62da83a88a73 0x170465483a31091 0x3ac3dc43a38502) (w 0x1e8444e47b981c2 0x1ecc3dc853d1a3e 0x7dc3e483d50d06 0x59a3d0c2c31032)))) (q (q (q (w 0x99c3da81690172 0x13dc2ce83d90126 0x64c2ee869f0b42 0x2f6c67740b98ad2) (w 0xeec1f7834104cf 0x35e405c81d1035a 0xb0c40c81f70ad2 0x64c2ee869f06e2)) (q (w 0x102c22088928173 0x147405c8b908683 0x158c511889d109e 0xbc44d880f3144a) (w 0xd5c43889d50f42 0x268c1b882c303ee 0x2e640c82810c9a 0x17428e8ecb0235))) (q (q (w 0x1cc43e58413098e 0xb3c0d687750776 0x26c41ab81d901e6 0x17bc3bb84a913aa) (w 0x2e44f28dad1b66 0x2e640c854909da 0x14f40b68b9509b9 0x11dc1dd889d17a2)) (q (w 0x7643c080d71676 0x27542d389cb1816 0x1bc6d98dc70eaa 0x26c41ab84e91032) (w 0x268c05c89910a72 0x35e2a48dad13ca 0xbc227bcb911345 0x1e861968ca30392)))))) (q (q (q (q (q (w 0x1e844ea81d91195 0x13741dd83fb0736 0x384075889d0a7a 0xdc416181f711be) (w 0x17341ab84e900de 0x26c459b881901ae 0x13dc05c89910a72 0x2e6c3b682ce8f67)) (q (w 0x1e8444b8bac8edb 0x1db40e881d913aa 0x1ecc125889d0a7a 0x35c14085cd09ee) (w 0xb0c0fb88df166e 0xd5c274806f06e2 0x2e44c885391362 0xccc56a40d79032))) (q (q (w 0x384c17d80050f72 0x1c00d87071092 0xc4429e832d10ee 0x6bc11c889d02fa) (w 0x299c1ba81d703a6 0x17345cd80f70376 0x277c74d89e50502 0x1e2c27488df12f6)) (q (w 0x35c3ba8c490ea2 0x264429c89b106ae 0x1dd468088190172 0x2e640c835701ae) (w 0x2e44a982eb102d 0x24e417180048173 0x164d1869d0172 0x240205cc5b51791)))) (q (q (q (w 0x1be448040d7800a 0x392c4df424b9272 0x240438887eb01ae 0x39e2125c24b01af) (w 0xfbc683841b000e 0x149c02243758ad2 0xebc4bc404581e6 0x14e6172893889ef)) (q (w 0x1be64a9890101ae 0x1c464ea833b1321 0x1e865a28df10aa1 0x1c1c63180e51955) (w 0x1ccc60c878d1922 0x1ece0be86ad1022 0x18c1438e830ad9 0x1c1c631876112aa))) (q (q (w 0x30440218beb0e0a 0x27b450f87d914ce 0xc7c07780e50f1a 0x2044403880f062a) (w 0x61c3568801100a 0x201407787b306ae 0x104a021c2c30002 0x38ac60e43d387a6)) (q (w 0x1ece0378b4c8adb 0x4723dcc6950495 0x30fa3f5c1171a5e 0x31ea28fc5510a3e) (w 0x177422f480587b2 0x20660ec8e8a88bf 0x6bc5d688971945 0x2ba410380f703a2))))) (q (q (q (q (w 0xfba43dc06f15a6 0xa6c68b48878776 0x229628e8cfe912f 0x1fea3ddc35b0f75) (w 0x18b43f388b190f6 0x173414084871a76 0x231611284189173 0xef623c83bd15b1)) (q (w 0x1eba38cc0850e31 0x20ec12740e381c6 0x232e23c85528f5f 0x77e48581df1cd9) (w 0x3a1246bc6e91c59 0x385c40348df81de 0x6de23681b691d3 0x264a236c42d1635))) (q (q (w 0x1a544c949018d1e 0x242e3738a8c9213 0x33220bcc1790c25 0x77a309c50f0a12) (w 0xce40ef490d85d2 0x244e1ab88189223 0x20a248cc69b03bd 0x1ab440787d90c06)) (q (w 0x15a42e88d18923b 0xbfe1ae82fe9267 0x32c3998a131461 0x247443c89e91022) (w 0x1a5c4e5491d82fe 0x1504653496183be 0x61c6d7496b8a86 0x286050847492e3)))) (q (q (q (w 0x4e624c81390155 0x2aa050c04d0141 0x1e74024805504d6 0x9ae72589a680ab) (w 0x265c4bcc07f1a09 0x25ae043896b134e 0x329a4bcc979134d 0x4b4094897d00aa)) (q (w 0x62c0b382d102d2 0x28b44b58081010e 0x2f6202ac8c9010a 0xcac3ce86bd0562) (w 0x24c0478ca7045e 0x23245168055012a 0x1560408087010a 0x1af4158814f17b1))) (q (q (w 0x23c653822f0f3a 0x21446480950126 0x26ca0a7c081010e 0x24b44d381391ae6) (w 0x1e7408181050092 0x4a411780e1194e 0x59c1688169025a 0x2140c588c9029e)) (q (w 0x251c4b58081010e 0x414135410380aa 0x118424c805b1366 0x98412d80a10156) (w 0x24b44a3822f06de 0x25e202dc8c906d6 0x8a457e80a1820a 0x16e464836b00b6))))))) (q (q (q (q (q (q (w 0x329c09680a102c5 0x265c043818b00b6 0x214081805512d6 0x58c07f897880ab) (w 0x62c02a879d0252 0x1564b58081132e 0x12e4182814d0181 0x56c653822f0f3a)) (q (w 0x57404a8093011e 0x21c040810300aa 0x77a02ac8c9010a 0x265c06c805b8d3a) (w 0x2e1c57c89608143 0x24c05081510183 0x4a402a818b1192 0x10ec2318ca681b3))) (q (q (w 0x8fc081c4f90152 0x58c05088c902a2 0x4a402a818b01b2 0x36624c8e648143) (w 0x4e60c38b1712ad 0x251a0a6c3690655 0x3644d9814d12e2 0x1d9449683110152)) (q (w 0x5740af80fd188e 0x23241a680a101c2 0x25c2050c0550316 0x59a06cc3570622) (w 0x26cc73280950a7e 0x38407e892d01b2 0x36605081290316 0x3640b080930181)))) (q (q (q (w 0x284094818b1192 0xa3408181668183 0x3044a3832b0126 0x4a402a818b1192) (w 0x1a744cb40a18142 0x28451081df0183 0x341202ac0550316 0x1fc3dc40a18a26)) (q (w 0x3f63ca83c881b3 0x268a081c0d9133d 0x77a0a6c9b10496 0x1a744cf414f85d6) (w 0x30920adc14f02a3 0x17a435b415d8de2 0x8fe34b814c82bf 0x149c36b8865067e))) (q (q (w 0x2d7441f425b9326 0xd34445872919da 0x3cc36d8a2511f2 0x249c4c9825b0a4e) (w 0xbbc377869d11da 0x35640a7815b05ca 0x96e0ad86ef0bde 0x28b41b4861b1145)) (q (w 0x1a744bf426b86fa 0xdbe386897e8657 0x96e12d832b029d 0x532231c5e31549) (w 0x134490461b8d2a 0x1362548a9719b6 0x1235ec69d1329 0x1bc628786db8d2e))))) (q (q (q (q (w 0x1adc0268bb91125 0x1bbc15a86db1a86 0x12a427682ef0bde 0x11b2378c6f11582) (w 0x5741a08273088e 0x13e43788cb90eaa 0x1bbc27684a91582 0x56c12d86bd0bde)) (q (w 0x9ce1b7815d829e 0x118c1398dc71301 0x5744c1814f02b6 0x282463c415d84b6) (w 0x9ce34e89ea84b7 0x9cc00c83830711 0x111e34a88ec86df 0x8fa231c6951329))) (q (q (w 0x17bc37786b709d6 0x11b4350823e88db 0x5760ae832b06de 0x53a1b7c44711fd) (w 0x56e0ad815d82ba 0x267a236cc5f03cd 0x56c02946f180fe 0x1d9634a899e8e1b)) (q (w 0x5823cac5430b31 0x79a238c16508e2 0x1b7a080c1090202 0x37922edc5db07aa) (w 0x5323cec1df1686 0x1a3c43247b98d16 0x232634b81de9147 0x26624b0c2e90e71)))) (q (q (q (w 0x342c0ef496b8d1e 0x26ae347899492e3 0x26923aec75d1351 0xbb446449b79d6e) (w 0x281e56481de938b 0x396c4934a0985da 0x87c3248dd2941f 0x22c438d4a218c52)) (q (w 0xfd445c89248e37 0x24d450488e3168e 0x247c371892b0dc2 0x22c65078db50dca) (w 0x37e411482b30f59 0x1c6838b69147a 0x2d1c2b48ea70012 0x192410f8e209413))) (q (q (w 0x15a4504841b0c42 0x1a7c17782eb0282 0x174c2b48c8b0a92 0x22e449a4a099162) (w 0xbb44718141123e 0x281e4928a09140e 0x2d1a504c4eb168d 0x2824503892b09d2)) (q (w 0x22c64938e5b1162 0x3882503c0590ce1 0x18a41db85790392 0x7bc1f1841b15ca) (w 0x374c2ce859b043e 0x34cc4af41ef8ad2 0x322c31684870b9a 0x4321f1c5d30ad2)))))) (q (q (q (q (q (w 0x532086cce11c26 0x205a507c99109d6 0x13ac66f48178042 0x232601088c89447) (w 0x205a482c905002d 0x12e464b48179192 0x18a63148e208973 0x174c2b481fb1915)) (q (w 0x12c623284b083f7 0x322c25881fb014d 0x7ee2a485d30ad2 0x2b3c258c4eb1b21) (w 0x3b41d986c30056 0x77c2b488170ba6 0x3b45674a278042 0x288c01081df146f))) (q (q (w 0x238440b8a2703ce 0x1972470c5690ba6 0x2cb40c38a2396ee 0x2ff40fdc1fb052e) (w 0x328c30580310056 0xdc4645862d1a62 0x205c17380211d4e 0x7ea14bc5690ba6)) (q (w 0x15e45d1860b0546 0xa5c058802d0066 0x11bc2728ea7096e 0xfbc0f682db0836) (w 0x322c316869f0b42 0x84173881706e2 0x7ee2e9856909f6 0x129a0b5c4ff02d5)))) (q (q (q (w 0x288c140887d06b6 0x23ac6d28888852f 0x5ac14b84870547 0x21f20b5c4d3030e) (w 0x1ff432e82810bbe 0x154c3e887d7143e 0x14740c382a3090e 0xb540b5885515c2)) (q (w 0x1884753800d0f5a 0x87c1348e210c16 0x7ec1ed8a3d1056 0x15a4645862d0d3e) (w 0x8417388170ba6 0x89c45c898082d7 0x3b447082e702d6 0x16a0b5c021102e))) (q (q (w 0xb6c58241fb8042 0x5ac0fd899e852f 0xb9c3b5416b9162 0x22c4010881702d6) (w 0xb9c1228b3282d7 0x12dc64b42458042 0x15a427d80b1055e 0x7ec4a042a38ba6)) (q (w 0x5ae458816b05ca 0x208c56987fd07c5 0x1e944bf41fb9042 0xabe476899f107e) (w 0x129e2748697137d 0x129c6da86db0ded 0x129e01081df05ca 0x29c27fcbbb1085))))) (q (q (q (q (w 0x260c21c80d50b9a 0x23c44dd8945132a 0x50c59e82690a12 0x1ae425a8a9d045e) (w 0x2ec2b48621001a 0x12c401881df05ca 0x34c412481cb0056 0xeec2e98ca30042)) (q (w 0x153a0a1c4a707b6 0x260c42180d50b9a 0x23c44dd8945132a 0x11cc053829709d2) (w 0x7b45fe83ef181a 0x12c40a185a10b36 0xc412481cb0056 0x1a7c6988ca3035e))) (q (q (w 0xb9401081df0ad2 0x87c31440318ba6 0xf6c00687ad147a 0x1a7c16a82db175a) (w 0x40401085d30ad2 0x1a7c08083b51baa 0x40601885d30ad2 0x50e3d685370ded)) (q (w 0x13fa0f6c3b50019 0x151c06a85cd02ae 0x23c44dd89951306 0x88c35f86e31456) (w 0x110c3448c2d1c42 0x1ec20084fd096e 0x20ec0f681e7076e 0x2ec6da82d30286)))) (q (q (q (w 0x840ef82e509f6 0x16746c281010062 0x1a7c2cd83db0776 0x2e6a0a1c5690ba6) (w 0xa0403785cd1642 0x23c44dd89451306 0x7441dd814309d2 0x1a7c6c2859d0b36)) (q (w 0xe6c17285d30ad2 0x13a435e41438062 0x87c51e8a9e82af 0x15a42bc8e210546) (w 0x29c2111c0210ba6 0x2b8428e888f02ea 0x25141408dd110aa 0x28f2124c8f11376))) (q (q (w 0x1b8c31483ef043e 0x2c1411184430492 0x50c31681571b6a 0x15a434f80310202) (w 0xb9401081df0ba6 0x2502018c8b102d6 0x144df41018d2a 0x22c40b588c90287)) (q (w 0x840ef8031146e 0x28cc12240319162 0x2dfc42e41578042 0x88e4a088831286) (w 0x55c122c6970285 0x22c401081df0062 0xc645882e702d6 0x1b6a0abc6790aa1)))))))) (q (q (q (q (q (q (w 0x1a544cb416b8dc6 0xa5e34a888a8493 0x2f6a151c0311a1d 0x14ec5d784dd0d06) (w 0x1a4c4a342d387b6 0xed634e88ec85ab 0x1006432807f10cd 0x30415182e31231)) (q (w 0xa8c17181df0062 0xa8e34c88ec8063 0x310438a44a791e6 0x1bc3cd80e10bc2) (w 0x13ee171805a8963 0x23fa27ecb8d03bd 0x1a5452044ff8d2a 0x153e73189948a8f))) (q (q (w 0x168618d80cd0c75 0x77a2efc6831491 0x142c00642e385c6 0xbac48c45e18a22) (w 0x219406d8c148c53 0x104c3328c0c8c77 0x2eb421482650096 0x19762b480310586)) (q (w 0x1924683841b1d51 0x366a33cc569147a 0x2d2425846898dc6 0x5f419189148e2b) (w 0x1e6e50f88e68ed7 0x205e35d82b1192d 0x2ac407081d11435 0xbb402d48239a3a)))) (q (q (q (w 0x1a7c2b08a0680b7 0x174c2b480310586 0x28f432e48b19b6a 0xc4161869f1ba6) (w 0x23266da85d30ad2 0x38e2470c6991329 0x34009801702a6 0x1a5437c41538a1e)) (q (w 0x250c37cc94100fe 0x246634a8952922b 0xb0c34f86430cf1 0x328a33cc5d30062) (w 0x2f9c5f94335866a 0x281e1ab8030937f 0x253250dc6991115 0x1386270859f01c2))) (q (q (w 0xb0c27585df0f91 0xccc5ad45df8062 0x223c0b68a7d02b2 0xa043c181bb14ce) (w 0x2e3451589bb1a3e 0x13042988da30dc6 0x177c070868507ea 0xb0c3e4868309b6)) (q (w 0x1a7c1ea82ed0062 0x61c67f4159868a 0x23c44728d83129b 0x368c37182eb02b2) (w 0x1f2434184db0a3a 0xf5417680310586 0x5f452d41598d3e 0x21a41ab8d1f0502))))) (q (q (q (q (w 0x129c5c68a2b1376 0xfd42ef80e102b2 0xbb401882c30982 0x5662988da30dc6) (w 0x109c6258afb0809 0x1b0403f8527161e 0x12e2202c03106ae 0x38e40f386b90556)) (q (w 0x23244638bef0c86 0xbb42b48d3b1af2 0x5644db85dd0a62 0x1012213cda30dc6) (w 0x2e3403f8941030e 0x56411389b7084e 0xbac6d182ed0dc6 0x1016725810082b3))) (q (q (w 0x109e0ef82eb0062 0x15d431f8905045d 0xaac23586f71266 0xb0c34f87cf0852) (w 0x35e446082eb0062 0x1972214c5dd0ad2 0x2e3469d842907b2 0xbb42a4842711de)) (q (w 0x5640a685dd1b46 0x197474a442783be 0x56440544298bba 0x178473283948973) (w 0xa5e22c82968aeb 0x2ec1e883d90ae9 0x116626186de87b3 0x107465985111125)))) (q (q (q (w 0x4b62ee812d08b2 0x4b214bc281052d 0x20ac2cf412d8252 0x11c025852902c2) (w 0x11646758cb30092 0x1a4c02a441d8bba 0x33ac20e839900f2 0x63c096850b08b2)) (q (w 0xf642148489052e 0x1bdc25c814d05da 0x5646d185dd05d6 0x1a54180405583be) (w 0xbac140805519ba 0x12e40798159029a 0x14a202ac03103be 0xd02096c3d10852))) (q (q (w 0x21ca14bc5dd0852 0xa5c1dd8575164a 0x212c2558805025a 0xd5c02a899f0ac6) (w 0xc425c80f305da 0x177417586f70176 0x4040ef81591b46 0x77c0ac82eb029a)) (q (w 0x5640a682ed088e 0x10a4449405583be 0x1bb4231412d8bba 0x5640a68da300aa) (w 0x176a02ac1df084e 0x150437b87ff0926 0x138214bc10501fe 0x4b4413866513da)))))) (q (q (q (w 0x177437b865514aa 0xa5c44783550a3a 0xb0c3e4868309b6 0x25142ef869f07aa) (w 0x347c3e842978062 0x2e3447281870aa2 0x3841fa84c105d6 0x1a0c26d851d0bbe)) (q (w 0xbb401882c30f92 0x2a21aac69f07aa 0xf66535864904d2 0x389455682630151) (w 0x12403c83d90b3e 0x117c209812d088a 0xb4c2ae855f08b2 0xd5414b8e9b0a0a))) (w 0xf542ef868309b6 0xb0c0ac80550f92 0xbac6d182ed0062 0x1260ef869f0bba)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,109959283499049),(2,138555177050236),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,139103590490275),(14,1396172513025007647),(16,127008962437301),(18,138552827101237),(19,515044718053547161499015979150),(23,138554572144725),(24,16711999542),(28,59243416400319521383055493),(30,108209191577182775024025607),(31,1117024662406365289),(33,36573917221513850882809885),(34,4169428084752130695209),(36,1121523315305422900),(38,348489191426502555652731212554983773364384),(39,139104865665144),(41,16644964464),(43,1121523316177870989),(44,74357719601440902302056625),(45,16711491669),(47,3800452665380647993351),(54,500950148459655933253254766961217501470737),(56,178283314408939000453610389508),(62,76472860093842898354847876),(63,16979255381),(65,1121523314164293729),(77,1261037035473600517),(78,9298289548613520146631),(80,1026944420635508821),(81,9335083925129450070164),(88,108312969494662),(92,13577312604388663361577),(93,1966243),(94,436895897662758934),(95,14363025563),(96,15301640245),(107,1134975281657454647),(108,712789),(111,238048428613663),(113,46525130010744942251767831227258896415),(116,12214640694),(118,139103724535895),(122,4169428083101386858537),(123,10920940906132697063460),(124,1004364846223515721),(125,212945636025492529259076435972),(126,14942250052158476574726),(128,12885925952),(129,16107044951),(134,122113314174702018944639008),(137,8782540869556344792471200375939080),(144,16644022392),(151,76473450461724040405639223),(152,9334921798841399500947),(154,77379554463065167384551569),(156,4169401049958750601276),(159,25692182568136027200978956),(160,1139543212379906248),(161,138555176222816),(166,16913186940),(167,16711688244),(168,16107044917),(169,9335065931073784258625),(170,28412044404924499362005014),(171,495449291633442848),(173,136902150586440),(174,1121528811319328840),(175,9445854497301805596873),(181,141303956119605),(184,8043721778971679006760),(185,105563720646689),(188,1697910392141389855),(196,3578997148810605830161),(203,544997683828957249),(208,495449289687171103),(209,51509735027119074660969475826635653124),(210,76473118411324069772697733),(212,16107118704),(214,391851654649405478),(219,126457260597391),(221,175926222913567),(222,10773348927599370608644),(223,2535563670948496279326200072478766),(229,810742502202318980),(230,279803768797938281253037219872),(231,508960088569397265),(239,1474612),(240,10847144907794660253702),(241,1000289707808124493122297569312),(243,131951194325124),(244,1040457422433755271),(246,1031444175261311109),(247,343045504485543991795495103969040050602152),(248,9335137994716479037604),(249,819750800968704134),(250,1035923583082487942),(252,255035295425001063863829135382),(253,7768779442162069092239379926425608),(254,31133566412661804285370376),(264,626470505997975950500354900137),(265,20605184031034826472979033346835554332),(266,262463237744594295481530769412),(270,307041168527758110209454997532),(272,1261043632543268881),(273,963875883978031168),(274,123622995615123215393153056),(275,139102583586856),(277,210013633912911),(278,1540287703517159497),(279,102266259734690),(281,96725429056282854917668884),(283,13577312605488242360365),(287,16913186869),(289,9335083949869669720237),(290,138555175993397),(292,15301845092),(293,138546787311701),(294,4827787959671130988326630935019688),(296,500937021014793877947694687402670017781769),(297,999917878962077875),(298,25635987503),(299,13503521126143398363185),(301,6510010399),(302,4422080338314117699579800034803847),(307,2743317007914340737572435157671175497289302175),(309,5192893615759947253175826592841887),(313,1867829),(317,77379554463065167451381905),(325,1085469776657326242),(327,9335137994714264248482),(330,279807698139001512914401435686),(332,1085494519158989007),(334,6653180060665117642640497196998697),(336,1441205211435089968),(337,11275116584),(338,1824004582758588422),(342,139103724937379),(343,72542928631191143786905668),(345,837769598330101906),(347,1080956279209861169),(354,8855446076609772716231),(355,19647332212727234408218646),(360,67102393593621030745907342),(361,4990047236500307431212312052547752),(362,125357211492416),(363,139103590449315),(366,16643711061),(367,8301967182756440096913),(369,16711606324),(377,62871558931741709610090631),(379,4464580493529634553916),(381,1396149423549374486),(383,1878034033922203674),(384,864776898751397949),(385,11275280424),(387,981889732597473426),(388,1080969473349263401),(389,1108009767241474203),(390,12214837302),(393,77379554463065167451660447),(395,4169428067157327216671),(400,4169428071556514766889),(404,756690505009790997),(405,13422362677),(406,69823657410009289765150852),(409,1080963426908545158),(410,75264192600718290529656996),(413,508963389251969097),(414,732933046185684400274856550438),(416,8560316189677488513222),(420,4169428067158266970160),(421,75264524642111616764641415),(423,14905446628856175190060),(425,1000352269977598010409147957277),(431,210013029621791),(432,436889300391591953),(435,1744497695669990578228173090111492),(437,860288145685758111),(439,16912810024),(442,41875671934268693385341590199292313768),(448,10920981455571303841809),(451,9335137994716411928752),(452,76473450452703651844030626),(454,9076811514592278274183),(456,257509664014224383754369138696),(457,7932955736241568268447),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(463,2150098845719447346883892655210500),(465,3300664114626700120080608254671745966403633160),(467,72845344585069535083765900),(468,4169432591648816554025),(469,262473514794756239832910438404),(470,6653432566578965862610439078215684),(472,1085494519158907076),(474,11274723368),(475,112163609419908),(476,125358017388676),(478,257520848090864494397089906696),(481,423386198627844103),(483,463924093772177473),(484,12027664488512367419398),(485,12101573059248096878609),(486,6653437518339196800118881595760708),(489,70125667467950870095790215),(492,72544367657406966577373324),(495,13422796872),(497,61151141053020091380794047054001545224),(498,1035941177416278150),(499,1035945575865442438),(501,37480722248663321169739820),(502,508963386433019926),(503,74357793388417197140459718),(504,1080990367828746281),(508,11806353092076257116189),(511,549710363957796167558068674705),(512,139102583488540),(514,864759854442143799),(524,15053020595190753755202),(528,1585329197751656521),(529,932334193106534532),(533,463924093772111927),(534,119860593524899),(535,9335174030108284944436),(539,15385070990219155111948),(540,594281345004146902877802709192),(542,3800322046148986871840),(543,4868332964281059952614886513688712),(547,11275313192),(548,7674566192526900969608),(549,70126220951342823417462991),(551,108211847831768195266109472),(552,247718872373968916),(553,7674638256168252850309),(554,12986944721041146249247),(557,18858582120),(561,15033409632),(563,1052283189273656539128162230280),(566,72543851180095351255351428),(568,7637807818416556556438),(578,70125999540869394259697826),(583,2271892346101135253292025345753104),(591,10920981455571303825425),(593,8892357587952733921380),(595,15302197288),(600,40878142403238241188206586428999933984),(601,170427993604127),(605,119861130453138),(610,391847256132943892),(612,12101528030948740333609),(613,9187491977934352736390),(614,3468379737510031573012),(622,999917878962077846),(625,1013428127551529110),(632,37480832969673354212917292),(635,70126147069782688925884552),(637,16711606357),(638,1026874047126208553),(639,138549740085288),(640,138555311251631),(641,14094429491473576501310),(642,1040455223679312073),(643,436893146467713044),(652,16913268892),(653,77380144857966263838302384),(655,1010265461698437987236072407072),(657,1585320401255530527),(662,1396151622304055327),(664,1139547611097522392),(665,1261043631737978900),(666,10920936402533539455012),(667,9076811514592278274198),(668,1135044008248049718),(674,3579091724402780667936),(675,1867901),(679,15302656096),(694,252565763055637102945328340998),(695,31433842382079912250097672),(706,3468379728164182794262),(712,170434436251703),(713,633901471333153050184327495877),(714,8855419053362740609158),(715,1121521655836229685),(716,8191322758108935544991),(719,1071984270166769830),(720,4169419059958408093725),(721,5192923314532387405344066262769809),(722,1035920281392980052),(726,1787969188669833225),(734,4058720589364112654367),(735,119310434181207),(737,1035953272043544681),(752,123708883837061),(765,1860048775423991895),(766,508963389251969056),(769,1585320400316342304),(770,210014103412795),(771,34155954726160522683949092),(772,1002816059063748984961822244868),(775,22065294554938933353095188),(776,633895123882200663186245697695),(777,1139534415145844822),(778,13429788191944442740780),(781,16913186901),(782,193520556703775),(786,139103522553943),(787,633897844408075202315341512864),(788,16711688293),(789,1135037413527748780),(792,111225344837137533896097839),(794,8855513641600037798089),(797,815233455163605020),(802,4503229787095042780060267526144145),(803,131957436235950),(804,131957436039342),(805,131407076245678),(807,4058752127205888016406),(816,544992736026746945),(820,193520556695625),(828,42041886280972734444650167373061849256),(836,9335174025163101184216),(851,139103523487844),(855,72544035579977141976752192),(856,14942159959821339664390),(857,14130701413602044862537),(858,1080990367828877417),(862,15033172021),(863,138555311210682),(865,8523427210626784854149),(866,4612194984563271082013),(867,1751936540138848260),(869,3122248623636678218382860445922415891359989778),(875,3579091736497073070109),(877,138555177050165),(879,8560262142083443769477),(888,139104327958615),(892,12885614656),(893,3481897),(894,1769950938648330244),(895,16912121909),(896,76473450452700903064961188),(897,1135039063399170237),(898,1751958533056086060),(899,1823994134176776196),(900,2213847999418753777672),(901,1842008532686258180),(902,131954348261448),(903,229253879201812),(904,76170813038783647179350103),(905,4169401049956535664648),(906,334873742567327698412333211448494843830313),(907,1002816059322052936641653391366),(908,72845455256526777952116878),(909,41376907172434644285859329652818313257),(911,3481873),(912,3547409),(913,16107995248),(914,77380144848951916751347888),(915,2031844),(918,3449113),(920,3514649),(921,3547417),(923,3350811),(924,1474681),(925,1441187619047702557),(927,31133049917344037193621526),(929,3350821),(930,1000352269719158940294464241696),(931,3350823),(933,11437445230550092947487),(934,2892073),(935,495431697165639709),(937,3547433),(938,1121528813736173783),(939,53330676514847),(940,1783483730447679532),(941,14942340130748496445506),(942,139103657705574),(943,1842030525603495980),(946,16107151472),(949,37783101155916329745883158),(950,279796514062347898620161081366),(952,15089914069593136472110),(955,1121528813467656393),(956,63472868126256626652379754119018430508),(958,725166955476254736),(960,12101532530700077006889),(966,3547457),(967,3318085),(968,9445746397715736666272),(969,1261048029784490001),(970,7933045821429597528223),(973,227056533643319),(974,12080873493),(976,58488181990140950046975194948603789316),(978,4169450589554852831249),(979,92368641007625),(980,60477502054422),(981,8707894651364148945029),(982,9335160511064878801074),(983,71334002942205097625886884),(984,80273342496852),(985,3579091728799551979540),(986,1134987379439861884),(987,76473007717344430653874309),(988,16913186937),(989,6510092319),(990,2793793),(991,125354124558468),(992,53330676473887),(993,2398346971950310670344),(994,633893310161393813069164175510),(995,3449175),(997,3514711),(1004,3514721),(1005,60478978531383),(1007,34155733495842073737429012),(1008,10470203527),(1009,3449191),(1010,3481959),(1011,111225344864159681416273961),(1013,123622995624126564679286804),(1014,463918595274367017),(1016,16912449589),(1017,138548264091780),(1022,3481969),(1024,4464580493529634537527),(1028,3449209),(1033,1441214007528054801),(1034,1117012568181407864),(1035,76473745609631424755228819),(1036,4058752127206357917737),(1037,508965588745044016),(1038,138555109081173),(1041,767592950577869098311467147319),(1044,119696643127111071736283168),(1046,20871757886),(1047,279807698175895012607363776544),(1049,1139537714687090857),(1052,4058720597062372016160),(1053,13423386765),(1054,109960826789897),(1059,60479649857568),(1060,2150098843603716459575852614696964),(1064,711654508736004117),(1065,8560320698774136848533),(1066,9076798003793396162710),(1068,16912425044),(1072,4464580475937247166496),(1080,508963387104223273),(1084,206716306792489),(1085,1042420777233988345679172730921),(1087,9076843046387409870887),(1090,1062977070777917636),(1091,74357793388417197140459591),(1097,70126110225837986101665990),(1098,508963389252026400),(1099,1085469776657268881),(1103,210021687107687),(1105,10469974044),(1106,122602056564768),(1107,10331077493571463594004),(1108,125359358738485),(1109,9076798001593970114583),(1111,131407076245681),(1112,77380440019383342121918689),(1113,623997044287584786718045962432),(1114,1867897),(1115,1071983720276877513),(1116,616563963479319867582684078121),(1117,71335183677961895713243333),(1119,487325227694884052937059739584920042668135),(1121,40878608940755437874414784485063458950),(1122,46525130010744942251767835077227503648),(1123,9335097462319832735945),(1125,12986944728737727979552),(1126,80273342496893),(1127,9335097462319832539309),(1128,136349240836228),(1129,227056735281246),(1130,4169428084750654242847),(1131,626470504780333200254396809376),(1132,65894242622850078675615876),(1134,9445854497301805670601),(1135,1261048031529304071),(1136,15033213024),(1139,210014103412791),(1140,207263780757542),(1148,227055661408311),(1152,14362288214),(1153,127008962273404),(1155,2031741),(1156,14362320982),(1157,76473450493253093336817872),(1158,12953395252),(1159,34154847921514999659601940),(1160,139101174472756),(1161,4058752127206559244329),(1162,14362869824),(1163,1819512527936544812),(1164,138551350698048),(1165,735403486688466248008510922790),(1166,2454434036765830929045614588403741),(1168,72846340934460285912645768),(1169,34156139369260885760835601),(1177,1085494519158710445),(1181,139103321096220),(1182,25637543998),(1190,53332622712894),(1194,544992731664121864),(1195,1585329197751541825),(1197,186922681532445),(1198,7932955736241568268438),(1199,99136086640987943144554504),(1200,12953395321),(1201,382843353869484040),(1203,436895897662758920),(1204,15975497418159247663142),(1205,15436030054),(1206,71637415128356456089854150),(1207,111225344837124888237309997),(1208,633901773896662832674883518516),(1210,9187528014425402023976),(1212,125358687682645),(1214,869296994543485073),(1221,1585329197751713865),(1230,227055661408278),(1237,15033376864),(1243,139103255052384),(1244,63475284052849770200481939),(1247,609136625549358438073316745351),(1250,16711491709),(1255,423386195876282387),(1260,1013423178742210624),(1262,544992735355478071),(1264,9335137994716478873769),(1268,544975689837969428),(1269,15301509173),(1270,3547447),(1271,2892057),(1272,1080990367829262441),(1273,210013029589023),(1274,3468379737510031573000),(1275,3383639),(1276,2810185),(1277,153941627289608),(1278,1581239),(1279,3383607),(1280,2547993),(1281,154485544902678),(1282,279253415614398484),(1283,136904700338239),(1284,9335174016914750357558),(1285,1116979577060073505),(1286,170427993677865),(1287,1135044009858662472),(1288,210014305050686),(1289,1787965339640979460),(1290,154487222747191),(1291,77380587593335930254393517),(1292,119860593524820),(1293,10604027934),(1294,14508622639546173476732936),(1295,3383679),(1296,343045504485541515915416519693293592166568),(1298,5838921759),(1300,1067421288924741716),(1301,1157564209166024768),(1302,869299742987010207),(1303,136352327442496),(1304,1261048030589878294),(1306,3137889),(1307,1139537713680515125),(1308,423374103261970464),(1309,111225640025578959729721392),(1310,131957435981998),(1311,3416405),(1313,1337629569448730662),(1315,1085493418036633764),(1319,15302574166),(1321,8191327264457543114887),(1322,210013029670967),(1323,76473745654672370307825840),(1327,495431697299800096),(1328,37781330218940160975044630),(1329,9445818460808271995045),(1330,13577884560991651110985),(1331,1441187618577842208),(1332,31435650401713008532815880),(1333,131957436039345),(1334,37783101322570960462135344),(1335,34156213174255431560249392),(1337,262470492037476332793191841836),(1338,7933005284632488460420),(1339,36574175475913289959284768),(1340,15302434965),(1341,3416373),(1342,74356907868128918866485383),(1343,6004316231099598000573751083728900),(1344,4058707070319363227680),(1345,1445715960505622566),(1347,1612350795918270505),(1348,124825649627337669183201321),(1349,3383655),(1351,12885426229),(1352,1819512527466643500),(1353,131407076188334),(1357,1860047126223708230),(1360,1157564209165762613),(1361,3210026236890128506912),(1363,11806353092076122857501),(1366,100067437764742),(1367,292764215570382880),(1368,170428664832038),(1370,227053513662502),(1373,589329584920166268654061879304),(1376,9187564039927510933664),(1378,31133418816193965720936477),(1379,139103321120796),(1380,12214255669),(1381,188573828309086),(1382,93695846661227923003334678),(1383,14362001461),(1385,3449161),(1387,34155991763769906499420168),(1388,257520848090832965900962103304),(1390,1400681613432176702),(1391,42540427911505465924779328036943560866),(1392,9076784491345179041942),(1393,1261038134985228295),(1395,1139514621721690274),(1396,3449129),(1397,122602929266720),(1398,1130533264211607716),(1399,12581147876616525348872),(1401,9335097462319832735908),(1402,3579051196404717658141),(1403,8191075032088595030158),(1404,1139514621251829917),(1405,23690199102),(1407,851216067392225312),(1409,139103322095700),(1410,1076479072627450006),(1411,210562987049040),(1412,77380144848956864553672879),(1414,5192923327529779005915306239951004),(1417,53330005245983),(1420,3579091724402914983968),(1421,8043748802220925706402),(1422,1585329197751541792),(1423,127558718431395),(1425,633901471333153050184327495884),(1427,13614165527149926465544),(1428,111225344864159680141066285),(1429,2398346971950310670356),(1431,554664239993322381496915066910),(1433,9335174030110769086652),(1435,3514697),(1437,292764214899236872),(1442,1787965337157812228),(1443,139102583701558),(1444,105563586043937),(1445,5192871332535827907674167399800992),(1447,2629913),(1448,163279624372232),(1449,34154847844943360432537620),(1452,1396149423549374502),(1454,1261061224729329681),(1455,2150158270771006118245676999884844),(1457,9076816018191838306482),(1459,549700692145365843807275499662),(1460,1040454673789214919),(1461,10920940906132697063462),(1464,99136086609449551411879944),(1466,34155733401264833905893396),(1468,436893146467696648),(1469,2287643984012358369288),(1472,1463717712080592900),(1476,1261055727171272711),(1478,1026920227353051177),(1479,436896994758410260),(1481,188022998622263),(1484,1085497268072390820),(1485,10920981438529343397926),(1486,1116978477548445729),(1487,1080949679992774677),(1488,819740899793092629),(1490,3481929),(1491,210014305050718),(1493,71333560125763489279221905),(1494,1121523316177813670),(1495,8523409190731657134287),(1496,180871810416648),(1497,9076811514592278274246),(1499,9150553435095270719608),(1502,10330568534580795875348),(1503,544992735355519031),(1504,10920940888539839766533),(1506,207264452108343),(1510,11363487112520941248532),(1511,1153060609606516845),(1512,77379554463065167451390111),(1513,77380144799408473029337248),(1514,1121524407836770376),(1515,1860096054491144230),(1516,75564874335441879278280861),(1517,609136625549358428175966994583),(1518,2064505),(1519,9445872513900143747260),(1520,210013029621815),(1521,131956831281236),(1522,8855401035659521876039),(1524,9150598493085333971064),(1525,14905446628856040898589),(1526,633901773896662857967342469301),(1528,1008892084880941089),(1530,810742502202318983),(1531,1080943079768596521),(1535,71939277553794800009076881),(1536,1080943081043664937),(1537,1139516821281816738),(1539,963857187447693335),(1543,176477455261751),(1544,210013231210558),(1545,123314603042287727034376258),(1547,76472860093845647872565441),(1548,1261030437799829509),(1549,1035953266741813289),(1550,15053002578593220976646),(1551,11806425149670160670752),(1552,139104865779926),(1553,1657386792460812336),(1555,3023129),(1556,7932901679850289528979),(1557,968373436358566035),(1559,136354743648341),(1560,16644866133),(1561,9150454357554480742416),(1562,307042076661112988414421516332),(1563,8302016732800721494100),(1564,74356907868128919269482655),(1565,9150589481488032718968),(1566,123314344747337198942650434),(1569,163281839251494),(1570,53332421361696),(1572,170428463505427),(1573,1157562001754292308),(1575,193520556793888),(1576,1261061224729313297),(1579,5030646713494869977243921834754168),(1580,13208337187766832390185),(1581,1720435537305067551),(1583,1013428127148531847),(1586,981897982156210240),(1587,911158024905821670478988050469),(1588,16643981413),(1590,62871559003799854209179781),(1592,1585329197751574560),(1593,869283249304879120),(1594,29058588703),(1596,20804198431),(1598,1585320401457127453),(1599,9445602263832203878449),(1600,7969961827575153287318),(1601,136354743689336),(1602,9150553421901131186296),(1603,74960485212607560323203220),(1604,1139542110049312935),(1606,1261054627659644933),(1607,475422778704764485921533329460),(1608,1000352269719158940293994381341),(1609,25636462686),(1610,72846562344937562421198993),(1611,9224493560170953719986),(1613,1720568578212225056),(1614,206716307120201),(1615,1261048030589878292),(1616,76473450488747290592059524),(1617,1121523316177797284),(1618,15301812324),(1620,10920940921525859852293),(1621,544992731664138260),(1623,10367538570177045381128),(1624,31433842382078812738453512),(1625,1013429776953188487),(1627,292768063391170577),(1628,9445746393866841956512),(1629,72845418376549429549342860),(1631,70125667499476617243271303),(1632,77379554463060768935116959),(1633,76471568700152851159310493),(1634,14905446628855839596585),(1635,8892407117650882560162),(1637,1121519465470361654),(1638,70125667463443971732283528),(1639,257511175503540295367743766536),(1640,1265545583842869270),(1643,176473763905544),(1644,1139547058992291960),(1648,1441187618040913952),(1649,14610330271413866733609),(1651,1026929028479910053),(1652,1139547611097391305),(1654,77380144655278989489987729),(1656,999917878961037335),(1657,247718872374042632),(1658,8892375604549394137252),(1659,1139536065150615580),(1660,1121528261563514934),(1661,15302459464),(1662,9445872508951535780027),(1663,53332622688288),(1665,34156213156237183216386080),(1667,609136625549358428175966994566),(1668,9150490359409638965264),(1670,76473745654669070161535025),(1672,125355600551976),(1673,1720437186975457367),(1674,15302393920),(1677,900819986871287831),(1678,170428664832022),(1681,9335137994714801275044),(1682,14942340134597927993410),(1683,14610298741271156064322),(1684,1000352269977598010409483690016),(1685,10920940922624901677063),(1686,1139516265283977244),(1688,1121526065091354820),(1690,9187455948035270967336),(1691,77380587593332631719485585),(1693,1121527164602982497),(1694,11806208965891655467037),(1695,14130714927699797540944),(1696,12101573076290862874641),(1698,77380144848956865694474416),(1699,435580207154399965940830382033066233430045),(1700,1531279404348022804),(1701,3925366735148544090211014647609288722236047389),(1702,77380144799411771564171424),(1703,10330568524685056933917),(1704,188022327394359),(1705,1842008535035191302),(1706,62569327548896197049720968),(1707,227054990114871),(1709,262463238002875734110222065670),(1710,188022998622230),(1711,548917),(1712,8560262142083443753095),(1715,435579043897374346502137561992874783219744),(1716,1261061226339942420),(1717,9335183037310225391812),(1718,170430141308983),(1719,11806208971389683367967),(1720,3210116313280386695197),(1721,436896996973273110),(1722,77380587593332633128894628),(1723,1080943081916342345),(1724,8560320698774204096645),(1725,423386197285666835),(1726,11843318662559813140528),(1727,11806353092075787296797),(1729,819747495520755752),(1733,194069506818053),(1734,1400679964231917606),(1735,75264081699513687138377782),(1737,111225344864159680946511889),(1738,1139547610426122327),(1739,1139548706112372898),(1740,77379554463065167384281233),(1741,1153058409375654104),(1742,876598),(1743,999917878961578119),(1744,887255857983815688),(1747,176477321068573),(1748,68010268423848631332905102),(1751,2398355985748178763798),(1753,1153058409979633880),(1754,1153058409308528856),(1755,1720437186975244343),(1756,9335174030110970544343),(1758,9076798002144061571207),(1759,8191327264457945768071),(1760,75264192600716641195188359),(1761,423386197419884564),(1762,74357129229057803179778183),(1763,1121528813937500375),(1764,9335137996365948010660),(1766,5054687129612434276374),(1767,111225344864155832655675433),(1769,609138438975003871658447847592),(1771,188022998622275),(1772,262470492037476332790507159556),(1773,1130525566757953671),(1776,999917878961954963),(1779,10469416981),(1780,4503229787095005882048728666259588),(1781,109960827142153),(1782,9187527987483609169974),(1786,9150611998933997396054),(1790,9076870068535266394247),(1792,1035947774888738918),(1794,1396172513494884393),(1795,1026940575633997877),(1796,176479200403518),(1797,981897982156013608),(1798,112163609419925),(1799,9076811512392852299977),(1802,6198808639032118452264),(1804,136353803968598),(1806,1116972980930379861),(1807,77380144848943670346965168),(1808,71335183677961894102401192),(1809,53199193144132843315757192),(1811,1080930438069518377),(1815,9150409306713055330424),(1816,279805884528767029303580983304),(1818,1116978477548609557),(1819,1008892084881104917),(1820,1139530566855147724),(1821,1031434279052550309),(1823,71939609662750368669941926),(1825,1117016416471720056),(1827,77380144848943670346776751),(1828,53332152680470),(1829,53332152950839),(1834,40878608940755437874414784485063458949),(1836,138553900974165),(1837,138550679609398),(1838,8486484173537817460935),(1839,136351656353846),(1840,138553498271829),(1842,123708883837075),(1843,2292184663456931848695686485114912),(1847,9335169517707732885525),(1848,1139547060267761749),(1850,16643981365),(1851,210014103363639),(1852,623994323909329235074046558340),(1853,819742003734659205),(1854,5132006767728730303081102806540434),(1855,123160269258908),(1857,1720437186572705854),(1862,619045283798388354345298444434),(1863,70126147164344535259332741),(1864,13577744987886713684072),(1865,193521630584849),(1866,1121527164602982598),(1867,2398355985746635161608),(1869,1121528813870391512),(1871,1139547060267761784),(1872,12885893184),(1874,128452537793668148296753200),(1875,5132024103121443053809331965591684),(1877,1121523316176773159),(1879,262470492295739760873408970758),(1882,1441187618913329169),(1886,8412679167448890220630),(1887,8412679160297299820596),(1888,74357793388417197140197542),(1896,1139543212379906212),(1898,16912769145),(1900,2031779),(1902,108202919607636518232317959),(1909,34155954870281758744961056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695528 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1a02ac0f3180d 0x1d3a096c357056e 0x3446c41598646 0xade70a88fe852f) (w 0x5dc5a481291105 0x5644a14355830e 0xadc472415990ce 0x2941208088856f)) (q (w 0x280c3c940898156 0xfd600985948483 0x129a20ecebd1349 0x10a62608427971a) (w 0x2382222c4630285 0x13040ef82a3171a 0x26cc5c688f28547 0xa8e26082a308b3))) (q (q (w 0x117e0ef82ed0ba6 0x89c244c69501ad 0x1fc244449391da 0x46c233872e894f) (w 0x25044cf8997030e 0x119e079806f094e 0x25fc03f869301ad 0x119e23384a7930a)) (q (w 0x117c20e84930a9e 0x1240ef82ed0062 0x151c06b445f8ba6 0x35e2e9807f0062) (w 0x124e0be85130801 0x75c0e98d5b1275 0x4249856f0f86 0x266c07984c10586)))) (q (q (q (w 0x27fc6b680308973 0x50c25c8bbd0e52 0x12e64cf82810a8e 0xc403780d71282) (w 0x117c2a485d30b4e 0x174c0188049094e 0x1f9c22b856c81af 0x1cb43fe83fd023a)) (q (w 0x1e1c3c481d715a6 0xb0c0008379199e 0x219222bc28100de 0x286430685110d8a) (w 0xfd2253c695132e 0x130e2888e650a16 0x12270c01707e9 0x472253c50f094e))) (q (q (w 0x2b4c39683fb0ada 0x333c23d878703ae 0xb0c000845714ce 0x115e140835700de) (w 0x2860be80a110d5 0x1e1c39684bd0239 0xa040508a6708ae 0x1bc2c08699138e)) (q (w 0x2862050c03119f6 0xb2c0708537094e 0x1a7c533878313fe 0x115e140803106ae) (w 0x115c0be84c310c9 0x35f45334457933e 0x3664369816d0c16 0x29b40a186e315ce))))) (q (q (q (q (w 0x74471f862d0c86 0x19fc26e80e10eda 0x115c5d783db0a76 0xc41ab85490176) (w 0x115e4cf8281132e 0x3ac22e871d0119 0xb2c04f86fd17c2 0x1c7c6248ca90746)) (q (w 0x74c4ff8a1f15d2 0x1e0c3c3878903ae 0x60c2458813199e 0x265c1408457107e) (w 0xd5c050899b133e 0x467d806f149e 0x174c2d380310586 0x77c02480d71a2a))) (q (q (w 0x23b2050c45f0ba6 0x77c17680a112ea 0x35e34980048143 0x15a40f78e551cf1) (w 0x23b424488ee83af 0x22ca1d1c2270062 0x22e44a144578142 0x24fc725898088bb)) (q (w 0x107422e89ac88bf 0x250445c899e88bb 0x117c22e807f08ce 0xe8c0188457136e) (w 0x115e0ef82ed0092 0x1dac0eb851110c9 0x267c4c980f30a8e 0xc4161869f1282)))) (q (q (q (w 0x53417680490746 0x2840ef84570d12 0xe8c344861a8747 0x5341ef80a108ae) (w 0x28402484570d12 0xf7e5ed84dc8747 0x115e0e481ed1945 0x1cbc5d28d7707ed)) (q (w 0x210a22ec1870236 0x117447889bb0f4a 0x2746e9445d8f4e 0xaac25b8c970a02) (w 0x14dc22b81e71bd2 0xc416182d30176 0x15a46e0869f05da 0x1afc1148dd288bf))) (q (q (w 0xaac20f8c97013a 0xdd42b481e71cf2 0x119e34f80310586 0x115c2bc841f1441) (w 0x117c26c84670392 0x1bdc1ba82d31b82 0xc4161869f0ad2 0x50a169cd9b05da)) (q (w 0xb4c214c4290a8e 0xbb402480a10746 0x18cc41c42d383be 0xbb415181de88bf) (w 0x77c6cd86e30746 0x3762151c0a105a6 0x119e6468ae318e2 0x1cb43ec852b1892)))))) (q (q (q (q (q (w 0x1e1c3c58a8113fe 0x3114150862d0f06 0xd5c0c382811a76 0x23ac4c6897f1306) (w 0xb0c000893f1312 0x11e441c447b8062 0x411286cb0832 0x359a244cc450586)) (q (w 0x39dc36e82a104ee 0x1ca43988a1f0f16 0x61c1ab82c30002 0x28c40728488894f) (w 0x12260c38357094e 0xddc6708e770425 0x2bd43c68a1f0542 0x180c1ce87dd0fa2))) (q (q (w 0x18b44eb899f0912 0x1b0469d81871172 0x366c37182a308f6 0xd5c0ef82ed0092) (w 0x84e05082d30062 0x37f41ed87b703cd 0x24f42b4869f1d2a 0x5f44348c2b0a1a)) (q (w 0x20840dd8379111e 0x1734140887b0f0e 0x11ec1d182131376 0x1246cd86e30546) (w 0xc41ab81df05da 0x1172109c0a105a6 0xb442a80a701c2 0x9a4305839b1076)))) (q (q (q (w 0x328c16287b714d6 0xeec1ed8a3d0af2 0xcb41ef81c9034a 0x20e42de851d10fa) (w 0x121c69d81870c5a 0xd5c10988fb11e2 0xc416180bb0d3e 0xa8c23d85690746)) (q (w 0x2846cd82d30dc6 0x6960ef82ed0092 0x84e25a850d0e29 0x10e41fa805707b1) (w 0x2f6c58240578ad2 0xd5461442a187b6 0x79c15f82bb15b2 0xeec1f08af30a3a))) (q (q (w 0x1edc1f78c65065a 0x316c44182130542 0x17340fd84870c5a 0x23944a78d3b00de) (w 0x15a423d81a5128a 0xe8c16986e30546 0xb0c34f80a11b36 0x1240ef82ed0062)) (q (w 0x2860ef82eb0176 0x53420e84050a9d 0x14c474d842903be 0x77c05082ed05d6) (w 0x3a6c22241a58062 0x38ec5cc42138a62 0x84c69d86631a62 0x12405081a51b66))))) (q (q (q (q (w 0x3aac6a8404983be 0x20844f687c7059e 0x3cc1ab88e7104e 0x24244ec80a18062) (w 0x5640508100834b 0xc4316863d034a 0x22c20acc04909de 0x5040a181590dda)) (q (w 0xcd20acc04909de 0xdd20d2c5d30ad2 0x69415d8c97013a 0x3c0eb841f0976) (w 0x174c2b482ed1186 0x27634f80310586 0xaec28486c91d19 0x143c1db8ca31a62))) (q (q (w 0x230c0078007013a 0x1a7c2b480310586 0x4b204ec2ed0ba6 0x59c02a822302e6) (w 0x1b240448c97017e 0x15601885130aca 0x2264a0807f1285 0xedc15580551a61)) (q (w 0x98428781e700f6 0x374c2ce826303a2 0x37f4265846908c2 0x2740f78e950ad2) (w 0x174c176804909de 0x1a7c0ef80310586 0x26043d2884080ab 0x29c157807f135a)))) (q (q (q (w 0x182c1cd883b005a 0x1540e485791946 0x89c265826308c2 0x37f46e9859d00b2) (w 0xbb404e81ef1d2a 0x77c01882c30d3e 0x12427785d30ad2 0x7440d6405582b2)) (q (w 0x18b474a859d0776 0x25144d283570142 0xc434f805509da 0x1562e985690092) (w 0x50c02484e908c5 0x2cdc44383fa80b3 0x8241db87510836 0x15e41cd81af0392))) (q (q (w 0x15a40ef869f1a62 0x2cba04ec06f0ba6 0x6ec130826302da 0x374c26a84d314ce) (w 0x19643168e950b3a 0x1e1c3fd809d0c16 0x26ec2e6828110f6 0x251447880590282)) (q (w 0x13a427582ed1306 0x1a7c2b485d300aa 0x1240ef80310586 0x124274854e80ab) (w 0x22ac5bd405980aa 0x15434c8978813b 0x18f458140a180b2 0x2fc2498aba817f))))))) (q (q (q (q (q (q (w 0x176450385470286 0x25fc03780311326 0x12e4024899509da 0x265c4c985c700de) (w 0x2654276897f0062 0xbb4476412d8092 0x1640508941025a 0x250a02ac1df00aa)) (q (w 0x77a02cc94509d2 0xbac02a40a185da 0x1a6422c405583be 0x1241f485be825b) (w 0x11041a5415980aa 0xaa45b182990026 0x18fc0ef8933045e 0x152402484ef1a76))) (q (q (w 0x15a434f83e900aa 0xe5418589b882e7 0x5cc68384cf09aa 0x8bc1548b6308ae) (w 0x176401882c30d3e 0xa640ef89330ad2 0xfa42a4804909de 0x5ce02a8d3b0c7e)) (q (w 0x69c58f83b71945 0xfa42ec81730016 0x56402a81df084e 0x194473b821c82e7) (w 0x299c1e6827504fa 0x1f541ce878d15a6 0x4e43cf84190fba 0xb0c0008225163a)))) (q (q (q (w 0x3a0c2438187188a 0x3bc0f041a586ae 0x29cc3a382fb16b2 0x180c13a827d0832) (w 0x1e2c3ee8a6706ee 0x3a0c0d287310e66 0xb0c00089ff143e 0x6960c38357188a)) (q (w 0x8943018c3d0aa5 0x121c0d287290fa2 0x23dc47688fb188a 0xd5c0c382c30002) (w 0x2b8c60e83f6834b 0x1f543998ad3044a 0x180c23f839d0fba 0x275c4cf8489082e))) (q (q (w 0x1bc69d88b90c5a 0x16040c381a5171a 0xc416181df0002 0x173438d41a580aa) (w 0x6b602a8d3b0c5a 0x20dc02b8b6904cd 0x14340d682830efa 0x18b462d88831856)) (q (w 0x15a42e98d3b03f6 0x23944a78b8d00de 0x1a7c36084ef034a 0xfa42a4804903be) (w 0x53c01882c30276 0x4044a9405780aa 0x28d447341a5829e 0x275c4cf84890c06))))) (q (q (q (q (w 0x2e3469d88b90c5a 0x6940c3803103be 0x5cc02b836f00aa 0x12202bc0a102b2) (w 0xfa402a854909de 0x11fc437848882b3 0xddc2aa83230602 0x209c412878d0fb2)) (q (w 0x5ce1ab8b4911ce 0x6964b3839d0911 0x5cc43b89df1346 0x53c02b803100de) (w 0x5ce02a8d3b0c5a 0x267c4eb81a510e5 0x15c1f481730282 0x22e469d862d00de))) (q (q (w 0x77c0ac84c1171a 0x2d8a0b9c0550062 0xec4632822f0552 0xf8c4a7863d0c7e) (w 0x328c5d287fd038e 0x259c08e839b0e5e 0x22b442e8941019e 0x2e342b48d3b02e6)) (q (w 0x2d240ef869f00de 0x130402a814f00ae 0xadc3a7417382b2 0xc469d81410c5a) (w 0x77c096885711ca 0x13040a783e90a92 0x5cc476805500ae 0xe6c128412d82b2)))) (q (q (q (w 0x4746a484bf08b2 0x1f5c3998a3f0ffa 0x121c58e87dd0fa6 0x15240ef812d11f6) (w 0x154260814f1692 0x23b402b8857019e 0x15e050815902e6 0x264c0188e4b00a9)) (q (w 0x12402b897f09d6 0x4b602b815b1282 0x77c75e8b8d1a69 0x56602b80550092) (w 0x5ce4c684eb1359 0x24cc5f6863f1b2d 0x5642b48d3b1206 0x5cc2ec86e105da))) (q (q (w 0x1240ef86c100fe 0x5ce096805700aa 0x15c0b98695141d 0x1012096c12d0092) (w 0x5ce0188055029e 0x69647584eb11dd 0x6b64bf84eb1325 0x15c02481730d2a)) (q (w 0x9d4329877882e7 0x15545338e8304fa 0x61c1ab8c4f18e2 0x1f4c3c282c30002) (w 0x53c23d41bb903e 0x193402a854902b2 0x5cc507807f025a 0xbb402484eb00ae)))))) (q (q (q (q (q (w 0x1e6c3c141d783be 0x34ec140862d14ce 0x250c0c38159034a 0x1fc0ef81d705d6) (w 0x4b402b8173141e 0xbb4018804900aa 0x36544a0412d83be 0x4b40d689a31c96)) (q (w 0x15c02a80490062 0x1a740d6404982e6 0x15602482b501da 0x12202bc0090565) (w 0x1a6c024412d8d3a 0x12415a8a3682b3 0x15a445d8d3082e7 0x2fd40f941d78ba6))) (q (q (w 0x11ac3218bad0416 0x12415a80310586 0x143428a84e083c3 0x219418d813883df) (w 0x2a3c1ab869d133e 0x7bc02a803105de 0x15c64b41398092 0x388431086c91d4e)) (q (w 0x19241f7821f099e 0xad401882c30d3e 0x5cc02a83e90092 0x34ec09c85d30ad2) (w 0x1541f4814080af 0x4e402b86bc8273 0x15e024817309d2 0x1243248d3b0d79)))) (q (q (q (w 0x4e402b822909d2 0xa1441f405782e6 0x61c34e8aaf133e 0x1af455680a7151e) (w 0x714651883b005a 0xc416184b703ce 0x11cc2328bad03a2 0x166c33c81e905de)) (q (w 0x15a434f84e916d2 0x4e402a83e90ba6 0x5cc02b8049056a 0x1e740c58dea838b) (w 0x1cc408b811b01aa 0xb340b3877502da 0x139418280e10216 0x7141858817192e))) (q (q (w 0x11cc11781e90d76 0x744132867908de 0x75c5d6859b0c46 0x4e402b841b16d2) (w 0x1a7c2b485d3055a 0xc402482b50586 0x5cc274805507d2 0x1540ac899680ab)) (q (w 0x1dd4398811880ab 0x12434e805480af 0xd8c57d861c80ab 0x4d458141398a5e) (w 0x71663a882682e7 0x16f428e832d1115 0x3a3c4bf84871072 0xfbc53586350106))))) (q (q (q (q (w 0x3b44c980bb0d3e 0xbc42b48531133e 0x61c02482b50586 0x36d4372894106ae) (w 0x265469d862d0062 0x265c02a85d30d12 0x37ac08d408382b2 0xcc2098731014e)) (q (w 0x83c106877503ce 0x208c25b80e11946 0x119423981e1175a 0xf6c2258b0508de) (w 0x61c41981e90106 0x26544a082f11a76 0x174c6da86890dca 0x5644c989970ad2))) (q (q (w 0xad407680310586 0x4b402a85310092 0xce34b80488063 0x24fa02ac49d09c1) (w 0xcc3f8408382b6 0x3a4a018c0490062 0x12019cc5113de 0x14f44c04049938a)) (q (w 0x27b463c8d6d1112 0x24fc1ab86dd104e 0x18bc17382ef124a 0x14740188987131a) (w 0x223429f8612814f 0x1b7441389ed18f2 0x26a449483570c5e 0x4b628e8943135a)))) (q (q (q (w 0x26641ab8add1ad9 0x1fc4cf8941124e 0xb9c35b86a1025a 0x29c2fa82ef09da) (w 0x147401880490dc6 0x8442ad804c814f 0xc46dc86b70cee 0x12437684ed0be2)) (q (w 0x18ac6a24049814e 0x2c8c549825f043e 0x25fa026c4a91126 0x12602480a780b6) (w 0x2662096c16b0d6d 0x3fc26f41598d2a 0x1f6c49340ff896e 0xbbc4a08be305ce))) (q (q (w 0xd5c530416b8062 0x24ec18d8aa283af 0xd5c07981d70286 0x2b04173816d124e) (w 0x152417681df02d6 0x1ada0b5c2ef1282 0x13b409641d78dc6 0x1a8417681df0bea)) (q (w 0x12402d816b1326 0x32cc1e94049814e 0x363455840a789c2 0x2c6c2a1864482d7) (w 0x7a63508bb283c3 0x191a07cc0f911f5 0x55a0f9c45304be 0x61c317835b0a5e)))))))) (q (q (q (q (q (q (q (w 0x41c3d488e283f7 0x239407081fb10fa 0x18bc37188f10dca 0xc447a86e111f6) (w 0x225c22941fb91fe 0x83619b81de8417 0x83e17583b503bd 0x2f62108cb07174d)) (q (w 0x84e19b82a906ca 0x25425b81f3072d 0x2c6c2a18c3917fe 0x5c60b888a11c16) (w 0x16f20e2c1c518b5 0x1a3c47e41f38c5e 0x1ea112c20f0447 0x5e2114c0ab08a6))) (q (q (w 0xc0c47e41798a5e 0x9863cd880684a3 0x3202133c0d911dd 0x22845708e0b1636) (w 0x83c0c388e48543 0xaae15581de8547 0x159c1c58e91133d 0x26dc0b686eb025e)) (q (w 0x46c28e834d0daa 0x3cc26382cb1aba 0xfa435584f300de 0x1ccc4f6868f0982) (w 0x1ff440389f71022 0x1ce419c86ad101a 0xabe17480ec855b 0xab4159c9610605)))) (q (q (q (w 0x2d1c01088b4855b 0x1ce215bc4c1055a 0xe2445a42bb8672 0xadc07642bf92fe) (w 0xaec34788bd057e 0x1b645668bbe856f 0x33b44f68a1f069a 0x1ab441f8811100e)) (q (w 0x5bc44580f302f6 0x1d72169c07f0dd2 0xaec26082d3025e 0xf042db8bbe8577) (w 0x23b40ec88e885a7 0xaec6a781df05d2 0x26dc4088733158e 0x1304356880711f2))) (q (q (w 0xfb415942bb80fe 0x266407982bb133e 0x161c47442b380fe 0x287c159808911ce) (w 0x13043568bbf100e 0x1ce2159c07f1332 0xe1c1458cfd0662 0x130421589b70dce)) (q (w 0xa2c4b080888517 0x16942d5899f194a 0x13044cc82b30b62 0x23b2145c07f117a) (w 0x22d417483891c4e 0x3b403f88bd0672 0x5f449d42b38516 0x267c0e88651058e))))) (q (q (q (q (w 0xeec316812f0b3e 0x2e4c6a888e7136e 0x1dd44f687cb104e 0xacc04483570596) (w 0x1fc07984c10b4e 0x1aec5e742b38516 0x2d2c316822f0cb2 0x124429f83d1049a)) (q (w 0x14241c58a1904da 0xd344db86eb032a 0x355c47c88c7119e 0x22f445a85d50ad2) (w 0x1ff44038a251116 0x3a8419c86ad101a 0x1304159807f13ba 0x267a076c28b01da))) (q (q (w 0x3a8415780ed056e 0x1fc14582b313ba 0x9362528c3681db 0x77a145c13b1275) (w 0x36c0ef42b38582 0xade17081de81b7 0x77a153c2a703bd 0xcbc0ef42a98552)) (q (w 0xb0619881de8577 0x77a0e1c1c303bd 0x7240ef41c7838e 0xb8615a82f08393) (w 0x77a0e5c2b50395 0xd140ef42b5857a 0xba61a181de857b 0x77a175cae703bd)))) (q (q (q (w 0x168c0ef42ed9856 0xbee64381de85e3 0x77a180cc8903bd 0x27840ef43059af2) (w 0xcbe3d581de865b 0x77a051c0a303bd 0x90c0ef43318666 0x8601081de8487)) (q (w 0x77a199c63b03bd 0xc44cc41df8426 0xaac15942139342 0x28b418380a9048e) (w 0xb7c04a8da906fa 0xc1e2b486c2848f 0x1c4a19ac5870759 0x2b3c0a7433780de))) (q (q (w 0xd0e5d8895e8673 0x8561668a0d0429 0x16d43178a430409 0x178c6b58bde868b) (w 0x15e02b82cc8697 0x6c4164835d0429 0x9d45574215836a 0xe841a141dd83ba)) (q (w 0x68c53980d100ce 0x27fc50f8c491cee 0x20e4290852b0b66 0x255a0d1c62f090e) (w 0x399c13e81a30fa2 0x18bc2d9818703ba 0x1fc44641a386ae 0x1fc4d441dd9116)))))) (q (q (q (q (q (w 0x124402a42758426 0xca46e188e280ab 0xaca13ec8ef11da 0x11b215dc2a90576) (w 0x327c4c7434385da 0xd7606289ce86ab 0x12fa1bac70d129d 0x2c6a1cac88b10a2)) (q (w 0xc4a1cbc5090a1e 0xe8627384a90de6 0x35cc47689611281 0x21621d1c99301e6) (w 0x264a1d8c97f01da 0x3b44bf43cd978a 0x1a2c43c814d07a3 0xe8e4c983a3079a))) (q (q (w 0x1fb44cc812f10b1 0xec41d189951326 0x4bc10943a39326 0xabc476412f9332) (w 0x84c097899f0b96 0xab41e8412f9332 0x4be1098999025e 0x12dc73e42ad9326)) (q (w 0xabe2738baf09c6 0x127436f85d51169 0x10321e6c3d509ce 0x1a44220890d00f2) (w 0x12741e6807d001e 0x14140b982af1432 0x22f4273861107aa 0xab44cc86eb0586)))) (q (q (q (w 0x2f7c45a42af8426 0xcb443c88ec879b 0xf3433e868d132e 0x1ba448888bd057e) (w 0xabc00e888a857f 0xe8c27e89950742 0x244445e838901da 0x243440888ed13da)) (q (w 0x2804518401d857e 0x26540758177059a 0x76431489970eaa 0x19340ae82ef11da) (w 0xaca0aec0311332 0x1c0422086811c1a 0x24443748bdf0712 0xafe2db86ac855f))) (q (q (w 0x22da125c07f0495 0xc4517432d8c6a 0x1a5c12543a19282 0xf365e98e9e8747) (w 0xebc30c85e50aed 0xf6618d8dae87a7 0x26ba1efc3391285 0x34f45af43e18672)) (q (w 0xf8e0c083f919c2 0x18c21f6c5cf1239 0x367c20843ef84e2 0x1a2c42743f587ae) (w 0x1b3c58482ea87ef 0xfee2fd87d087f3 0x147c3f58b891aa5 0x2540148448880b))))) (q (q (q (q (w 0xd7e297835e8053 0x2392208c4fb11d9 0xa8c7754225844a 0x238c128820f11ca) (w 0xf92151c41111ea 0x1a8427481e9071a 0x105e35488be871b 0x137a20ec4831a49)) (q (w 0x23c20fdc6a103f6 0xebc43e80a70a5e 0x14741fa8a531b3e 0xfd606c88ec814f) (w 0x20c44538c271b25 0x382c26e8d9901c2 0x23ac10788e51cba 0xc447a862f13e2))) (q (q (w 0x13a43c8856711f6 0xc4212838c883f 0x107c37184fe871b 0x23b413388ed071a) (w 0x35c417188e2883f 0x23bc12583c10d2e 0xca40be841f0eaa 0x23d442b88eb11da)) (q (w 0x107e10788e50062 0x1adc351817d04f9 0x239442b87550bc6 0x15642ab851d041e) (w 0x23d407c88ee84fb 0x54c27f40f98062 0x9f447d80f90a76 0x83c47288ed09f2)))) (q (q (q (w 0x364c613811c81f3 0x64c418832900d6 0x238a035c16d11da 0x2844171882701be) (w 0x1ac43e835b0d3a 0xc447a88ed0c5e 0x23ec475820f11ca 0x99a035c03113e2)) (q (w 0x3e420f806b0eaa 0x23b411188eb11da 0x37e0e482b280d7 0x23b4035851309fd) (w 0x23f401882a280d7 0x23ac3ea8809193a 0x61c47588fb163a 0x23c4128820f11ca))) (q (q (w 0x369c55340f980d6 0x99c15e885684cf 0xad4471857f0736 0x178c59982e30622) (w 0x83c47280f90c2e 0x111c47f83b504a2 0x1ae476806b11e2 0x256c0fd839b1109)) (q (w 0x6ec0ab8a3f0a3a 0x1adc47d86cd0c5e 0x17a40d28ce911ea 0x1a3c47e80310d42) (w 0xfa447b88e31b06 0x1b0442b818700d6 0x146411388ed00fe 0x23b411184110a92))))))) (q (q (q (q (q (q (w 0x21f40c5817081f3 0x55c418852f014e 0x14342f48187039e 0x1fc0d280f90a2a) (w 0x18bc35083e911da 0xdbc1138ce911f6 0x23f401888f500d6 0x41c15040a78606)) (q (w 0x29c1ad8d8310fa 0x89c28a81a50d42 0xc0c47e836f00fe 0x1ac1f488ed01f2) (w 0x75a053c8ed044a 0x3e627385e90d42 0x23b422388ff0446 0x29c47883f511de))) (q (q (w 0x1aec0ef406b80d6 0x54e2848152814f 0x1ae476806b1a21 0x188c0e38aed0da5) (w 0x55e48882d7145a 0x5c6488828f0716 0x136a0d2c07f1201 0x1b4c33a867f0ab6)) (q (w 0x103410b80788377 0x4d403e83b9001e 0x12441e7896d0dd6 0x39ea0efc4e7182e) (w 0x31e41ca40098012 0x1cac3948a3f13fe 0x104c1cd805d022a 0x24342f68de70816)))) (q (q (q (w 0x10342b9841283f7 0x77c00781fb00f2 0x5b40cd800900fa 0x32e409a831301c2) (w 0x305c1e7849109c6 0x139c37582c30a1e 0x32e41c181ba801f 0x3c27386eb079e)) (q (w 0x3c2878c16801f 0x3c0768900801f 0x14246608a1880f3 0x19dc44588c7032a) (w 0x206446e85e906c6 0x4bc5f189eb0b6a 0x83c01886eb00fe 0x56c32684ed0092))) (q (q (w 0xfa40078079009e 0x3c03c804f0672 0x3c03c804f029e 0x1263f6897e801f) (w 0xce4177807f00d6 0x1f1203cc00f009e 0x222c1a680e1032a 0x27fc63c8e05059a)) (q (w 0x267c6008b9b0e92 0x13a409a869d03b2 0x1d54177806b0656 0x1e473a800f0dd6) (w 0x1a7410940798182 0x1a4434d807900fb 0x20540188e0080f3 0x3b66e389c88183))))) (q (q (q (q (w 0x302097c69b0d4d 0x1ac2dd850f0a12 0x1e403f8b028337 0x1e474f41bb87c2) (w 0x143c03c8e0683bf 0x6ec0ef85090eaa 0x143c27041bb8d22 0x1e60dd80790a12)) (q (w 0x1ac16982ef009d 0x264c4bf82ad0fda 0x77e486806a8377 0x77a0ddc00f0375) (w 0x24ea0fdc97f0b9e 0x1bc08d888b02de 0x189a107c97f00d6 0xc2c32386d30ad2))) (q (q (w 0x25f414681670d76 0x8a423a837d053e 0x41426a84d109ae 0x5cc1268095048e) (w 0x144c49d8793107e 0x14f4284850f1432 0x4640b680c3041e 0x1bac035806f0236)) (q (w 0x2434488897f117a 0x53c4d081fb08b6 0x5ce00780790376 0xabc0b881c9076d) (w 0x83e0fd86ac82e3 0xe2c05f8a171459 0x3dc29a826d1332 0x243403581fb117a)))) (q (q (q (w 0x25fc10788110ea6 0x143c50c8497001e 0x222c2848911032a 0x2684375817301d6) (w 0x17e210bc079029e 0x187c339866f017e 0x24343758a2d06fa 0xbe44248206817f)) (q (w 0x2fc1c588d704da 0x265c10b81b90366 0xb0c000849702e2 0x3940fd88bd1336) (w 0x1ac03785091432 0x83c4088753121a 0x222c0ca89110a1e 0x26844bf817301d6))) (q (q (w 0x1bac0078079029e 0x127c6338996817f 0x300403683cb0916 0x4da036c99f107e) (w 0x91c57b816306ca 0xa2c126809505be 0x2cdc3fe80bf00da 0x2044407880d0ea6)) (q (w 0x143c0358a19041e 0x65429e8509121a 0x5cc07080eb1116 0x6ec0a789a103f6) (w 0x2444007897f117a 0x1e4486406d80f2 0x53c29d8e70817f 0x37a209bc06d00f2)))))) (q (q (q (q (q (w 0x3400b842d0216 0x69c159410b8026 0x5c621180dd0356 0x5ce5ef8ca10da5) (w 0x19d43648e1f09b5 0xacc486838502e6 0x69e15584b71222 0x137c33a8bdf1861)) (q (w 0x244425b81a7016a 0x125c0368079029e 0x143c09b810b17a6 0x1bac161800f0a12) (w 0xacc4868172816b 0x5c46ed83dd04a6 0x1e448880b501ba 0x143c09b810b0a26))) (q (q (w 0xb0c00786eb0a12 0x185c48685f8816b 0xf6c1c286710cde 0x2d400484dd160a) (w 0x4dc085849717a6 0x1e40a7800f0586 0x2628786eb0a12 0x240ca8bd31ce1)) (q (w 0x1bac0368079029e 0x76471f89d28013 0x5ec141856f03a2 0x1a3c43a89e3109a) (w 0xfc26e883d01c2 0x2434232846100d6 0x1b403c814f0626 0x4d429d8513001e)))) (q (q (q (w 0x143c284800909c2 0xd8c12040b58dd6 0x21d444d898f109a 0x1a3c44d80eb0217) (w 0x1e40a7806d001e 0x2427081350a26 0x2d4375850f0a12 0x2d60a78c2e8013)) (q (w 0x3840e48c850215 0x19fc36484e50afa 0x18b423a410b8cfa 0xa0c04f865b0116) (w 0x1b4c4f1860b0916 0x19d4085408b97be 0x5ec4c7806f0116 0x1c02045c84d10ea))) (q (q (w 0x122c29a89e3035e 0xeec1ed83fd13a6 0x3a7c25f839b0116 0x2e943fe85570ac2) (w 0x1cbc51f871f0df6 0x21d40bd811d0e56 0x2448886eb0a26 0x2d4035898f00de)) (q (w 0x1b405f814f109a 0x53c737800f00f2 0x66a004c07900da 0x171c07689d30532) (w 0x1ac2d3803f0b76 0x25c117403f931e 0x90a013c41b004e 0x25f401381c70f5e))))) (q (q (q (q (w 0x2444369867d0d76 0x3ac5018118804f 0x236c1a68a2d1136 0x37401481328117) (w 0x91a014c425016e 0x32c40b7889b190a 0xa415981af0392 0x9b44be82a9061e)) (q (w 0x1b24311808b0716 0x144c43a8e35004e 0x1bac212853b0932 0x1bc46d806d1222) (w 0x240ce806b131e 0x1e40a780bf007e 0x1e40a78e9f001e 0x1b403c814f185e))) (q (q (w 0x13a004c06d0d1e 0x1b403c81a5029e 0x28461040098012 0x303c1ab873a801f) (w 0xa607984cc804f 0x9d2007c12f001d 0x13c52780310fda 0x22d4007c00f00d6)) (q (w 0x1fc4ee8940807f 0x504378406d8012 0xfa42db85c90eba 0x432036c03f00da) (w 0x257203cc09b0e0e 0x22e08481eb06da 0x1b1a04bc2b700d5 0x249a04dc0e501de)))) (q (q (q (w 0x7b467a40b58d1e 0xc413a40bf801a 0x7dc2d785c51bea 0x61c57f40ed8d4e) (w 0x42e1ab86068213 0x1474320809908e9 0x38e40ee84030812 0xebc3dd815f19fe)) (q (w 0xd2c33a86b9045e 0x2ccc3708bdf19fa 0x6bc0e3810b135a 0x61c01882751182) (w 0x1b4a04cc3570d56 0x178c37085790cfa 0x3afc084810b8c2e 0xdc416182e0821b))) (q (q (w 0x125c1fc411983ee 0x185c08585e30c26 0xfe430941339182 0x105209ac8c10da2) (w 0x29e43f4826d12d2 0x11ac159858d14ae 0x184c1a081350776 0x13b425486b70cf6)) (q (w 0x3c07689810bde 0xc44d481190266 0x26b2076c6e30d56 0x4ce01889a910e2) (w 0x12a469b8ce71241 0x21042f784ed070e 0x9b413f805d1302 0x26a410182050a6a))))))))) (q (q (q (q (q (q (q (q (w 0x6bc37081f70062 0x17bc0078980826b 0x1d2209bc6ab0bc6 0x3b409a834117ae) (w 0x7640048943026e 0xc44d489a70b5e 0x3c4c084a909da 0x33f4663400f8d56)) (q (w 0x125c1fc8a631216 0x185c309811901da 0x4dc37088c1001e 0x26a40ec80091286) (w 0x16c4c9400f8062 0x3e007805b80d6 0x24a4076cacf05c5 0x194384400f801e))) (q (q (w 0x4344d2411981a2 0x24a40ec81f7001e 0xc44d48acf05c6 0x1bc5a88534821b) (w 0x13f40848098826b 0x24a40ec800f134a 0xc44d48acf05c6 0xad4599400f821a)) (q (w 0x19c50988288133 0x1f6408e81170c06 0x28403541098e62 0x4de1cd8266821b) (w 0x145a007c00f00b5 0xf7a02dc41b084a 0x309c32f400f801e 0x24a20b8c48d18a2)))) (q (q (q (w 0x1cba0b9c00913fa 0x2d4c08e85871d4a 0xa042da806f16ea 0x4cc494417b830e) (w 0x1ac19c894301da 0x34fc36c400f801e 0x3e050800e81db 0x3a050c82d0595)) (q (w 0x24044d7400f959e 0x26f20cac00f0267 0x70c035419b8d1e 0x69606d82b2833b) (w 0xdec1a882770ebd 0x69e670877106ee 0x26a20d5c43307d5 0x17244e941b38062))) (q (q (w 0x61c5f841bb8b66 0x776347888a8387 0x7ae426868f107d 0xb8c5ce817d1145) (w 0x137a0fdc51303db 0x139c2888ae1052e 0x83e29e8c5f09c6 0x32ec04785e100f5)) (q (w 0x12bc14d8719015a 0x83c29e83ff010a 0x7ac354810705da 0xadc171816d1db2) (w 0x390a03dc18303da 0xdac042829b1976 0x38bc168820a841f 0x390c5f482df012a))))) (q (q (q (q (w 0x213410784af0a22 0x59c16c81628417 0x82c0fd87b882c7 0x5b417181ed0306) (w 0x3b5446d407b80f6 0x1ee0fd82e300f6 0x2a41ff823d05f5 0x52c0a4814509e6)) (q (w 0x25424c81630ace 0xadc0b684c30a7e 0x1ec37a80bb03da 0x516171837103f6) (w 0x29417980750845 0x2540b181290292 0x51426184ab0a7e 0x1ec05d81ed02da))) (q (q (w 0x1ec1fb884c80f7 0x1ee0c182e303f6 0x1ec17189ab1379 0x5d40ee407b830e) (w 0x1ee171807b1416 0x29625485e51215 0x1fca05dc68f12fd 0xe6405887bf1b92)) (q (w 0x1efc0f385e303ce 0xb5c3df40b191a2 0x1aa094c7b50162 0xbbc03541458be6) (w 0x15625480548293 0x4c2094c0150251 0x13a40f441318562 0x58e2a18dbe8297)))) (q (q (q (w 0xd2a00cc0190711 0x16d41f741678dc2 0x7760ba8d6e8307 0x244a0f4c5250779) (w 0x1b441fc41ed8b72 0x82e149806a83f7 0x1aa107c5eb00d5 0x179c03542178bea)) (q (w 0x8962eb806a8447 0x1aa113c5ed00d5 0xa24035422985ce 0x1de03b806a847b) (w 0x1aa0f2c1e500d5 0x86403541c18382 0x7d60fb81f480d7 0xbd20e5c1f70395))) (q (q (w 0x7dc2fb421983ee 0x7de0fb82e08483 0x185c2bb85e31c39 0x79c05883990f7e) (w 0x15ea058c7b50f62 0x23340584243833a 0x130403689b68163 0x139420184de848f)) (q (w 0xebc33b8c3b049b 0xecc642857f0af2 0xc44e642518afe 0x33a449f427593b6) (w 0xdd40ad89531286 0x4c00680b084fb 0x35341c6800d802e 0x13a4376879117a6)))))) (q (q (q (q (q (w 0x264c29e888a8027 0xa2604781f4802f 0x11e05680470151 0x11944df86df0161) (w 0x22dc2ea85690c6a 0x1aa056c3d50d4a 0x3ac050428b84da 0x11bc28d40a186c6)) (q (w 0xa4e438810c851b 0x381214bc35707b1 0xd3c164429993fe 0x18e436c429b84ee) (w 0x6d41c8429f86b2 0x245c1a442a180ca 0x44403c42a38502 0x1bec39887850412))) (q (q (w 0x2f343b3876914f6 0xa8438382a30362 0x387a088c2810b6a 0x1c9427241b188c2) (w 0x2c00881288413 0x2b7c00c81408253 0x50614785d10c2e 0x32104c1b10411)) (q (w 0x249a150c50f0a12 0xa8e4a0800913fa 0x88c0ce81fb1ae9 0x15fa094c6c10252) (w 0x24e2156c223033a 0xa22158c9d50fda 0x82c12742898126 0x15e2042c1c1010a)))) (q (q (q (w 0x26220e0c6230382 0x8d44b7420b94ca 0x21c04884e0849f 0x2c2023c0470156) (w 0x2e00a800b0022 0x212008c47d08a9 0xecc01c40158c46 0x2160e8828a8073)) (q (w 0x7d2043c17f18e1 0x148c071409184c6 0x3712008cc710022 0x36f2055c1e714ea) (w 0x2c0f380ab09ea 0x38e1548b628157 0xaf40e386231755 0x72403a803883cf))) (q (q (w 0x25fc27a829c8073 0x1cf453f4263932a 0x26e5e0809b021e 0x1d12028c0510121) (w 0x239c6ce40918536 0xe9c006428b8c02 0xffc0b08543028e 0x2be41a3836d0126)) (q (w 0x2c286818b020e 0x1c642a18b66828f 0x62c083849b012a 0x69c20c41618016) (w 0x69e290847f0a96 0x235c006812b08e1 0x63419f850d0a2a 0x14ac22f412b8016))))) (q (q (q (q (w 0x11e431b8838853b 0x1fa422742b78a56 0x33446b442cd8fba 0x1f4450f822a85a3) (w 0xb4e23c852b0aa6 0x138216bc229124d 0xb660058b1b199a 0x60455381090f15)) (q (w 0xb8634b87f085bf 0x1e2173c5410019 0x3203cc78d0e66 0x2c286851503c2) (w 0x26d2177c4eb03c3 0x13ac0af42f38a26 0x561a3801485eb 0xbee24c84a50019))) (q (q (w 0x84a181c4171115 0x2d3c1aa430b90e2 0x5dc3ef430f86f2 0xc240b843138a5e) (w 0x388a0b8c94f106e 0x18bc076423d847a 0xbd635082f481db 0x85434e853512fd)) (q (w 0x42105c1d90416 0x209c41287330fb2 0x6341b4838a8023 0xca609c889a842b) (w 0xce600489fd126d 0xac2bf860b14dd 0xecc36f84150776 0x1fdc1dd8a9a8057)))) (q (q (q (w 0x11dc02a865f0296 0x52e27485e90056 0x27f40eb86291bd9 0x193427486a10012) (w 0x4c609880b0868f 0xd261d2806712cd 0x1e2c69387d90c05 0x36bc1bb8b191426)) (q (w 0x33621a5c357030e 0x11e40d3436582c2 0x1ccc3c587dd0aaa 0x69e3d9811d0e62) (w 0x1aa40b08ae10019 0x6c414684da82c3 0x2f7c66c86750cfe 0x2c19f8617051e))) (q (q (w 0x1a1c028895c8363 0x32028c1b70b32 0x6de27384e30a6e 0x28b2117c00b045d) (w 0x2c601428d8016 0xbae00582ea86d3 0x25f2178c00b05e1 0x2c211436d8016)) (q (w 0xdf6005897086df 0xdaa1c2c00b1635 0x2c242436b8016 0xa3e005828e8713) (w 0x9aa1c5c00b112d 0x2c157426b8016 0xe360058396855f 0x29d20fdc00b03f5))))))) (q (q (q (q (q (q (w 0x2c0a043918016 0x5061c683408017 0x18bc0ec8b271b9d 0x1440b443418b9a) (w 0xe3634d83ea80a3 0xb5a1cac149151d 0x266c4cf897f0346 0x39d4018899912b2)) (q (w 0x39d427486bd0d3a 0x1c4a16bce75072a 0x379c432839782fe 0xd0463f88188733) (w 0x1b9419f82e5124e 0xcc4a08c73074b 0xc44cc817b0626 0xd7c07d417b80de))) (q (q (w 0x2d14518820b19c6 0x1ccc3a98a1f0ffa 0x1f443eb83c513da 0x2c746818ad70fba) (w 0x344063848700de 0x61c1d28940818f 0xfc40bd80c702da 0x2f8c4cd89591332)) (q (w 0x267c4bf806f0062 0x9c40ea8b26818f 0x31c37f417b8306 0x267c4bf806f0732) (w 0xe742908c34818f 0x19a42a682370cae 0x1e8c3e987f90f02 0x1a740634183890e)))) (q (q (q (w 0x1460838050818f 0x81e0ea8255040d 0x12fa063c4c1018d 0x31c35e420b95de) (w 0x8de73a82d709d2 0x2662138c1491ce9 0x249a16bc0310d3a 0x68e00089410346)) (q (w 0x36744a5835701d9 0x8a40d140ed8bfe 0xb5c24385b301da 0x54434e82711cea) (w 0x68e0b1836e81db 0xcac73a80c701d9 0x83c0eb86bc818f 0x8dc06382730d42))) (q (q (w 0x91473a40ed9cea 0xa8a076c0ed018e 0xc0a107c3710d3a 0xd341ad853b1516) (w 0xdec52f81530f06 0x1a7449d831b02fa 0x7dc54782810c5e 0x54473a82d7041e)) (q (w 0x3b435e803107e2 0x91473a8237018e 0x782063ce75018e 0x347443280ed81c2) (w 0x1e344f6883f1afe 0x284452f8827050a 0x13ac0c383570c5e 0xb620f0ce75018e))))) (q (q (q (q (w 0x1a740f0420f8a2a 0x1a740e2888a83c3 0xe5403e81e10c5e 0x1f617086bd1cea) (w 0x1f40e2c2291591 0x13ac350812d1cea 0x5440638e75042e 0x1adc37281f680fb)) (q (w 0x4b42f48272825b 0x1fc416184eb0d42 0x1a5c03e80c71cea 0x78629c8952825b) (w 0x1a842758aa102bd 0x4b434b859703c2 0x7da096c0c71cea 0x227c20b41e186e2))) (q (q (w 0x85e3178a8b143e 0x1f9c32c848307d5 0x1e0c3b187f70466 0xd341a88359042e) (w 0x18bc2da828114be 0x8ce14088d51116 0x379c0f783cf1901 0x1a744458233020e)) (q (w 0x235436084eb030e 0x57c37b82d70502 0x152427586a10ad6 0x544139837103c2) (w 0x4b473a80c700fa 0x57c37186bc80fb 0x9cc12286a109d6 0x1f673a80c700fa)))) (q (q (q (w 0x80c20a84a10611 0x1fa41a2875300ba 0x18842bf858b035e 0x31e1d7862f0b6a) (w 0x39d2096c8d51101 0x5744454151872a 0x39d42f1827282bb 0x39fc0b4415f80fa)) (q (w 0xda41c182690876 0x2ccc09586730cd6 0x28a44d1826b051e 0x15ac326803102ba) (w 0x3842a4869d0dde 0x19340ad806f00ae 0x15e34b82d703b2 0x379c37f833f1665))) (q (q (w 0x15e139805701aa 0x57c02b82e51591 0x15e73a807d02a2 0x4ae45483470db5) (w 0x4ac0aec7550d79 0x15e03e8e7500ae 0x2a3a095c1471665 0x19c74b405780ae)) (q (w 0x61c4cd83570696 0x19e34e82c30002 0x354068899b0695 0x19e161800100ce) (w 0xc44599831d0fe1 0xcac0e2806780ce 0x69a068c7550d7a 0x20fa0a3c06f030e)))))) (q (q (q (q (q (w 0x3546f3888b0256 0x4ac6af81468257 0x2ccc18887570312 0x3674068837103ee) (w 0x3540a3412b80ce 0x4ac34b897b1346 0xcac06880671b3a 0x39d403e827302ba)) (q (w 0x39644cc405780ae 0x1a5c67487f080cf 0x15e73a807d00ae 0x5a203ec0d91341) (w 0x1612068c2db0512 0x1f44d740d5830e 0x10646a987b280fb 0x1e43e6412b88fe))) (q (q (w 0x2b64073812b045a 0xf0429383c313ea 0x61c03785bb03d2 0x4ae1a8839e80f3) (w 0x28e20a3c0630e0d 0xce44a8415d86ae 0xcec431415f93ce 0x26720c4c87310da)) (q (w 0x8a20d3c33b1a36 0xc6c01889d1039a 0x26320e2c527078e 0xc40e289870bfa) (w 0x8a20e6c0310d5e 0x7a64a2831b121e 0xc434b871113c9 0x7de02b80251cea)))) (q (q (q (w 0x24bc0e282e51291 0x154c3ee87331a9e 0x149c018833b090e 0x71673a8057001e) (w 0xf1c4a7802919f1 0x7144e88be5019a 0x15c00785270062 0x3c0c4817f1cea)) (q (w 0xa673a803100ae 0x69c49287291a9d 0x263417281a782fe 0x69c0e68031130e) (w 0xa44c3898d02fe 0xc402b800f0312 0x28546a740299cea 0x7a41728e748313))) (q (q (w 0xf0406681891256 0xc44da89831376 0x62673a8057001e 0x25140a487ed1995) (w 0x26d4434818902fa 0x15c00780291306 0x7dc014ce750062 0xa673a8029048a)) (q (w 0x39d402b800f0049 0x4660da8118804b 0xc449783fb0aa1 0x9429386d71cea) (w 0x24d418d815c8313 0xfa4293818906ea 0x5760bf80250052 0xdd417285fd1291))))) (q (q (q (q (w 0x62673a83e90062 0x1e820d3c2291ce9 0x375c63880f101ce 0xae408e81ff1846) (w 0x29ec39687fd0fb2 0x1e1c3c4878b13ee 0x307c59587830f0a 0xc6c08c80cd0502)) (q (w 0x1514078812a838b 0x149c06a835d1632 0x4640e2897313ae 0x5fc0c4831b034e) (w 0xa6012802902ba 0x3564e8843d1269 0x524018804510d9 0x574172885a82bb))) (q (q (w 0x216a0c4c85d02bb 0x624018886d0856 0x1940da8e30834f 0x3c408881e30e0e) (w 0x149c2da8b8f139e 0x6d612588648223 0x1e2c39687d90809 0xc741148c1f0f0e)) (q (w 0x21cc0c481a7036a 0x219c73a886f10be 0x2d220c4c02900ae 0x219c439818902ba) (w 0xa673a80570052 0x269434b824b1329 0xa8a014c0570052 0x15240a180250496)))) (q (q (q (w 0x1a5c0aece750052 0x15c00782448313 0xa5a0d3c5491cea 0x5f449781b581e6) (w 0x2d1a0e2ce750062 0x73602b873f01e6 0x7140e681b51249 0x69c0be85490286)) (q (w 0x1a5c73a80290312 0x8a4487897e836b 0x39d4066831b0496 0x267a0d3c697034e) (w 0x71602b89ad0496 0xa40da8697034e 0x9c5a341898312 0xc6c73a8057001e))) (q (q (w 0x69e438875c804f 0xa42a480270285 0x1a9a013c15d1cea 0x1a8c46e82290b42) (w 0x50c3718057004e 0x5740148e750a92 0x3c03f899f0312 0x39d42a480570286)) (q (w 0x24ea013c6970052 0x15240a188670496 0x9c0148e7500ae 0x3c4d840278d2e) (w 0x92c0a489408053 0x57602b8e750052 0x1d7402282e5168d 0x268c4ca89410062)))))))) (q (q (q (q (q (q (w 0x39d4014824b02ba 0x1fb467c404580ae 0x27441ba894f0292 0x39d40148031008a) (w 0x1254006404580ae 0x2e418c838c8293 0x120c1ac8351183e 0x20bc54087830fee)) (q (w 0xa043178527133a 0x344a0aec5b5030e 0x354c0898c13104e 0x20bc0788111021e) (w 0x16d429381870c5e 0x2b2c6eb41118502 0xa04293881b0222 0x392401441118b6a))) (q (q (w 0x44e0c380571cea 0x44c0798229168d 0x92c4ca89a3008a 0x44e02b8e750052) (w 0xc43ae899502ba 0xa412580451346 0x44c08880571cea 0x268c018875d008a)) (q (w 0x39d4014824b132a 0x9a022c1c500ae 0x11473a80050a26 0x21c44e040278d2e) (w 0x1f2c5c98994808b 0x940a88d6d0eea 0x1cfc49d4111924e 0x39d401880570eba)))) (q (q (q (w 0x91401280f302a2 0x44e08885491cea 0x144c0b68de70989 0x1f2c263851d1582) (w 0x25fc6b683570eea 0x39d40a88027000a 0x44c01280f30222 0x39d411489270d2e)) (q (w 0x4441d180248223 0x1d743f68b468223 0x44c34b82b08227 0x44473a803100ae) (w 0x56c37c4113804a 0x9c3268e750226 0x44e08881e1004a 0xe3c6eb89f90991))) (q (q (w 0x18043598c9282a3 0x16ec293815100f2 0x4640958e9680f3 0x1bc066831b0c1e) (w 0x8fc1728088819b 0x22602b81131cea 0x22403c875d00cd 0x9473a803100ae)) (q (w 0x56c54740678222 0x39d4013864d00ce 0x266c662854480f3 0x44429381870d3a) (w 0x28e403c8351004a 0x35ec4ac81190e0e 0xc434e899900be 0x149c03c81871cea))))) (q (q (q (q (w 0x72a02fc0250222 0x59c08583b314c6 0x2f544bf805f0622 0x19c34b89a31896) (w 0x9c326869d0062 0x268c0978e750222 0x17e02b869d0d2e 0x39c078817d0199)) (q (w 0x224088893b0e7e 0x266c0188999004a 0x17c4ca8e7512b2 0x19e34e8057047e) (w 0x265427681d7047d 0x193402b897f17aa 0x39d408986a3004e 0x9406c806700be))) (q (q (w 0x102c6b083e6804b 0x963488024804f 0x2ca202bca130e69 0x5cc4a1405f846a) (w 0x1e615189a280cf 0xeb2033c0671361 0x35d2044c10f1702 0xf41d640cd8446)) (q (w 0x1e3c38385ad078a 0x1ccc2db8a910eb2 0x2cdc4038a8b1022 0x14201ec2bf101e) (w 0x232c3ad40518a7a 0x6043018c4f1a4a 0x2754179886c81b3 0x45c01d895481e3)))) (q (q (q (w 0xee35688110e66 0xe4a085c0791329 0x12840a4410f86d6 0x11cc2a181688223) (w 0x1e52089c8b7065a 0x291c341800d070a 0x92c4bf400d9b92 0x39c0a341199302)) (q (w 0x39e08b811d0076 0x31b40588073008d 0x4ae088836d008f 0x6da023c111008d) (w 0x22ba097c1070d52 0x12dc70741478712 0x139c352832d015a 0x3645f583e2815b))) (q (q (w 0x8bc01280e28293 0x18bc13086ac81c7 0x46c011808882a3 0x1bc26489e90782) (w 0x203c59b88110e66 0x940ef40238d5a 0x46e24086148113 0x1f8c1658cf10b11)) (q (w 0x576413882113da 0x86204bc025012d 0x245c17b416786e2 0xc06c8d3d17d6) (w 0x338440787d907d2 0x1ab4408878d030e 0x9408640038b9e 0x313c301814882e7)))))) (q (q (q (q (w 0x1e2c3ee82cd040e 0x1cc43998a1f0df6 0x5262dd87290e5e 0x62601282c119f9) (w 0x2b120dac2bb045d 0x180c0df41b78646 0x1f7414f8c1106ee 0x1cc43998a1f0f16)) (q (w 0x26a0dfc2d30e52 0x6fc5bd811d1886 0xb0c00081d90b76 0x941ab818700de) (w 0x6fc3008912837f 0x53c48f41bf8b76 0x72e0a78948838b 0x32420e6c02505c5))) (q (q (w 0x1c3a06cc18101b2 0x3643ad87d3073a 0xd5c0c08c451922 0xe7423f843683c3) (w 0x1d6c27887d3027a 0x36467081e1062a 0x31145538c911a7a 0x6206cc3570302)) (q (w 0x160c3a7413d9222 0x21943c189ff0592 0xc4415e880106ee 0x1a2c4d18357030e) (w 0x9347064181804a 0x1474502844101c2 0x60415980c319fe 0x266433b86850d06)))) (q (w 0x28a47688dc9055a 0x264c34583571346 0x67432681870ad6 0x2d434780250446) (w 0x303 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491011),(1,36573917189975459351568413),(2,138555177050236),(4,139103321989175),(5,9445872508951670333633),(6,42041724001885841808493255212821414047),(7,139104932773974),(8,7768442684687581539294152189280287),(9,9187564039927511048352),(10,9335083920729994043432),(11,1013432517476909086),(12,9335137994714801250492),(14,626470505075494579392146235444),(16,127008962437172),(17,20106683061891506799784685990226239520),(18,53),(19,574473699433001613256558190788),(20,136903559970902),(21,315820090035525755509406815466706520825904),(23,138554572144725),(24,2040039),(25,508960086958440465),(28,69218419471201666581176372),(29,544992731664121863),(30,1349339381350191526868113181999568252276195332),(31,1139536064412196919),(33,36573917221513850882809885),(34,69521646852100526937923625),(35,594277112730535368378725580945),(36,7379161548079833210921),(38,42540407629094653273488819960795463881),(39,139104865665144),(40,4665511346844704976331919615844393),(41,16644964464),(42,123709689569481),(43,1274554982120742916),(44,9187455935386055524416),(45,15034081436),(47,13577312605488242204717),(51,1013427572224737344),(53,8560081975006121230376),(54,76472860089295311148228663),(56,178283314408939000453610389508),(59,110510650499112),(60,123703380312128),(61,100609676443681),(62,16644751480),(63,16979255381),(65,1121506265894813760),(66,8560027915310200061991),(67,1585329197751574557),(68,1581096),(69,7932924208295196221575),(72,67132504925766283405657929528910331936),(75,1499176),(76,76473745654667420357664820),(77,49183545462248624233640705936926629909),(78,40878264097695866566059376236701155336),(80,7382425631),(81,9335083923479846879284),(82,9335137999664482885833),(83,9334921798840124416052),(85,41211057936373817265146019184188211332),(86,8855477612803689996489),(88,9798992004),(90,12214804534),(92,13577312604388663361577),(93,13422764104),(94,436895897662758934),(95,72846340952475784269037701),(96,981897982155620454),(99,2821370977238625012743051583846040287303770150),(102,77380587593330981109792808),(104,4665503911648055598564895873966121),(106,594280738806729654855822286880),(107,138555177050213),(108,239463756146970476074714726900584104083440848832110621),(109,86321663090740),(111,8449455560355388366900),(113,9076816018191838199980),(115,8215069172474769692611898014597137),(116,12214640694),(118,626462949805666871716311343127),(120,1035896090862026780),(122,4169428083101386858537),(123,10920940906132697063460),(124,9335174023513431007433),(125,212945636025492529259076435972),(126,14942250052158476574726),(127,9076798002144061153427),(128,12885925952),(129,16107044951),(132,1062184593820073212896604323860),(133,68176164061248),(134,16710533160),(135,7932924208294994952351),(136,119860794826897),(137,4868350302393486925651548507988118),(140,117661166960712),(141,901257829469620001629738180652),(144,16644022392),(148,633901773564567408249424740392),(149,4868318107489173044152266401136785),(150,450657931039181282666336403504),(151,8302003219252859297951),(152,9334921798840124227716),(153,16644751446),(154,31132533327431984753147924),(155,59543175667212492988669981),(156,53331683106847),(158,9335137994714801250356),(159,25692182568136027200978956),(160,626467785988668793880489623753),(161,138555176222816),(162,132506789158952),(163,591805464962465121927456809137),(164,382494994779407354677223922577983511175176),(165,338959291168708588618331317911440608518192),(166,16913186940),(167,16711688244),(168,4464621029777121746999),(169,1139534414608212033),(170,28412044404924499362005014),(171,633901773121696923445282201652),(172,15436062822),(173,136902150586440),(174,7768712588865959335808663523147831),(175,1117016410968490048),(176,4888595569564313756564589139640465),(177,972895730904850567),(179,136351656189993),(181,4058752127206559244326),(184,4868253717376874746023459818905620),(185,2039848),(188,207264451928095),(189,34155991790795351010910216),(192,596756316653886061738904264744),(193,566250463882560932856127993033412303142953),(196,1153060609002873019),(202,16980295766),(203,544997683828957249),(205,136354475016277),(206,125905154768936),(208,495449289687171103),(209,7969961827572535935108),(210,6936777502618954014772),(211,76473044556731648720691241),(212,16107118704),(213,37480722248666069948809260),(214,1121515609998917704),(216,42540427928838137521301163830228000888),(217,136903559790678),(218,6420241646957322469428),(219,37782732329121247551365149),(221,1117019159009239113),(222,10773348927599370608644),(223,309516143350985849468331941929),(224,9335097462319832473640),(225,123155771826209),(226,1121496367068790836),(227,125905692565556),(228,125905155432500),(229,1121522757898076212),(230,2039991),(231,508960088569397265),(235,9335174032859749687512),(238,1441187618577842207),(239,12952436776),(242,127005338427432),(243,76473007492139706985095220),(245,16644177936),(246,4464607518425933602857),(247,139104328728733),(248,9335137994716479037604),(249,34155954870285606364381215),(250,1035923583015108649),(252,255035295425001063863829135382),(253,76473450466218299956371508),(254,31133566412661804285370376),(260,42540285934638239735802494555430191254),(261,31435207616800996093755400),(262,106115556941876),(263,42041703719472913537031914738756493448),(264,508963389252026448),(265,8053899348),(266,77378373745322217782370461),(267,8377170021391884560649449540223079),(268,136352328237097),(270,307041168527758110209454997532),(272,1261043632543268881),(273,132506789388328),(274,128108608659496),(275,128108474212392),(277,210013633912911),(279,12483674284),(286,52896408282395678191190056),(288,8855486620552901754921),(289,8560320698773867495464),(291,9334597489634342150199),(292,15301845092),(293,8322211925),(295,13577312602188096708653),(296,41210855092472251018873273622220497016),(297,999917878962077875),(298,25635987503),(299,13503521126143398363185),(301,6510010399),(302,4422080338314117699579800034803847),(304,207265324343351),(305,54503378419427497319160957555354271785),(307,29319587378427800926478365),(314,8053940326),(317,77379554463065167451381905),(318,9187037056639573753920),(325,25636462657),(326,106115691282591),(327,1139543212245393585),(329,9186987512094460928052),(330,279807698139001512914401435686),(332,1860043275114045481),(333,1000349247404609903721594560550),(334,4169401053807980822560),(336,16980385998),(338,1824004582758588422),(339,12282388532),(340,12550823988),(341,12013690932),(342,8892393618947298459688),(343,9335137994714264141876),(345,846774597487591476),(346,12684927028),(347,3800466171783631323168),(350,139100905775156),(354,8855446076609772716231),(355,19647332212727234408218646),(360,29318849481637755745386516),(362,125357211492416),(364,4868352774949056449018109610827912),(366,16643711061),(367,2150175600420029899663415984758804),(371,1004420928229703839),(372,139100905906228),(373,139100905914420),(374,968361341596360756),(375,626472923443678692407002710161),(376,633901771793504309846450774068),(378,1153058409174196425),(381,123709689569425),(383,1878034033922203674),(384,1139542110049198132),(386,8560320698774203703348),(387,1040457421494190213),(388,1080969473349263401),(389,4427727530632036147241),(390,12214837302),(391,5030532793991501361666903379279892),(395,4169428067157327216671),(400,4169428071556514766889),(404,9150296695278270021687),(406,8855477612803018834121),(407,8707894651364148551732),(408,1080950232232017972),(409,671110017394835484),(410,446504301385705541823836447525691807825924),(411,4169401049957139742740),(412,1139547060267655288),(414,732933046185684400274856550438),(416,279805582297348162140693143560),(417,594279228867341117484577095732),(420,436895897998303237),(423,14905446628856175190060),(425,1000352269977598010409147957277),(426,84633957858870501090525204),(432,436889300391591953),(434,5132063720829071721854260944707704),(435,1744497695669990578228173090111492),(437,105015642783903),(438,106115355779217),(442,131948912115776),(446,77380587633869974691758132),(448,10920981455571303841809),(450,981902929958609095),(451,9335137994716411928752),(453,132503634845841),(456,968384434159108228),(457,7932955736241568268447),(459,4169401049956334338056),(464,15503720512),(468,4169432591648816554025),(469,262473514794756239832910438404),(472,544983389305372727),(475,112163609419908),(484,12027664488512367419398),(486,5192923331156999191128809965617272),(488,9334597484686338490423),(489,1085493419445952713),(495,136903559659584),(498,1035941177416278150),(502,299613529620278963558743875613),(504,1080990367828746281),(512,139102583488540),(526,122407908677576755488890946),(528,1585329197751656521),(533,463924093772111927),(535,9335174030108284944436),(542,3800322046148986871840),(543,4868332964281059952614886513688712),(548,7674566192526900969608),(552,247718872373968916),(561,15033409632),(563,32156158279432902574545803394912750932297896951826),(583,2271892346101135253292025345753104),(593,8892357587952733921380),(600,40878142403238241188206586428999933984),(601,170427993604127),(609,131956496515229),(622,999917878962077846),(625,1013428127551529110),(635,70126147069782688925884552),(638,1026874047126208553),(641,14094429491473576501310),(643,436893146467713044),(662,1396151622304055327),(665,1261043631737978900),(666,10920936402533539455012),(675,1867901),(679,15302656096),(712,170434436251703),(713,633901471333153050184327495877),(737,1035953272043544681),(769,1585320400316342304),(770,210014103412795),(772,1002816059063748984961822244868),(781,16913186901),(786,139103522553943),(805,131407076245678),(807,4058752127205888016406),(816,544992736026746945),(820,193520556695625),(851,139103523487844),(856,14942159959821339664390),(858,1080990367828877417),(893,3481897),(894,1769950938648330244),(897,1135039063399170237),(898,1751958533056086060),(899,1823994134176776196),(901,1842008532686258180),(907,1002816059322052936641653391366),(912,3547409),(913,16107995248),(915,2031844),(918,3449113),(920,3514649),(921,3547417),(923,3350811),(929,3350821),(933,11437445230550092947487),(934,2892073),(937,3547433),(938,1121528813736173783),(940,1783483730447679532),(942,139103657705574),(943,1842030525603495980),(946,16107151472),(955,1121528813467656393),(966,3547457),(982,9335160511064878801074),(989,6510092319),(990,2793793),(992,53330676473887),(1004,3514721),(1008,10470203527),(1009,3449191),(1010,3481959),(1011,111225344864159681416273961),(1014,463918595274367017),(1022,3481969),(1033,1441214007528054801),(1038,138555109081173),(1047,279807698175895012607363776544),(1053,13423386765),(1059,60479649857568),(1065,8560320698774136848533),(1068,16912425044),(1072,4464580475937247166496),(1080,508963387104223273),(1084,206716306792489),(1087,9076843046387409870887),(1098,508963389252026400),(1106,122602056564768),(1111,131407076245681),(1114,1867897),(1122,46525130010744942251767835077227503648),(1129,227056735281246),(1130,4169428084750654242847),(1135,1261048031529304071),(1152,14362288214),(1155,2031741),(1159,34154847921514999659601940),(1160,139101174472756),(1162,14362869824),(1164,138551350698048),(1165,735403486688466248008510922790),(1169,34156139369260885760835601),(1190,53332622712894),(1194,544992731664121864),(1195,1585329197751541825),(1197,186922681532445),(1201,382843353869484040),(1203,436895897662758920),(1205,15436030054),(1221,1585329197751713865),(1237,15033376864),(1268,544975689837969428),(1270,3547447),(1273,210013029589023),(1277,153941627289608),(1278,1581239),(1279,3383607),(1284,9335174016914750357558),(1289,1787965339640979460),(1293,10604027934),(1294,14508622639546173476732936),(1295,3383679),(1300,1067421288924741716),(1301,1157564209166024768),(1309,111225640025578959729721392),(1311,3416405),(1321,8191327264457543114887),(1322,210013029670967),(1327,495431697299800096),(1331,1441187618577842208),(1332,31435650401713008532815880),(1339,36574175475913289959284768),(1342,74356907868128918866485383),(1343,6004316231099598000573751083728900),(1344,4058707070319363227680),(1345,1445715960505622566),(1347,1612350795918270505),(1348,124825649627337669183201321),(1349,3383655),(1352,1819512527466643500),(1353,131407076188334),(1367,292764215570382880),(1370,227053513662502),(1376,9187564039927510933664),(1392,9076784491345179041942),(1393,1261038134985228295),(1397,122602929266720),(1398,1130533264211607716),(1409,139103322095700),(1414,5192923327529779005915306239951004),(1417,53330005245983),(1433,9335174030110769086652),(1435,3514697),(1437,292764214899236872),(1442,1787965337157812228),(1443,139102583701558),(1444,105563586043937),(1449,34154847844943360432537620),(1452,1396149423549374502),(1454,1261061224729329681),(1461,10920940906132697063462),(1464,99136086609449551411879944),(1468,436893146467696648),(1469,2287643984012358369288),(1476,1261055727171272711),(1486,1116978477548445729),(1487,1080949679992774677),(1488,819740899793092629),(1499,9150553435095270719608),(1512,77379554463065167451390111),(1518,2064505),(1519,9445872513900143747260),(1520,210013029621815),(1521,131956831281236),(1525,14905446628856040898589),(1531,1080943079768596521),(1535,71939277553794800009076881),(1545,123314603042287727034376258),(1548,1261030437799829509),(1549,1035953266741813289),(1551,11806425149670160670752),(1561,9150454357554480742416),(1564,74356907868128919269482655),(1565,9150589481488032718968),(1570,53332421361696),(1572,170428463505427),(1573,1157562001754292308),(1575,193520556793888),(1576,1261061224729313297),(1579,5030646713494869977243921834754168),(1580,13208337187766832390185),(1583,1013428127148531847),(1588,16643981413),(1590,62871559003799854209179781),(1592,1585329197751574560),(1598,1585320401457127453),(1601,136354743689336),(1602,9150553421901131186296),(1606,1261054627659644933),(1607,475422778704764485921533329460),(1608,1000352269719158940293994381341),(1610,72846562344937562421198993),(1613,1720568578212225056),(1614,206716307120201),(1618,15301812324),(1621,544992731664138260),(1623,10367538570177045381128),(1624,31433842382078812738453512),(1627,292768063391170577),(1631,70125667499476617243271303),(1633,76471568700152851159310493),(1634,14905446628855839596585),(1639,257511175503540295367743766536),(1643,176473763905544),(1644,1139547058992291960),(1648,1441187618040913952),(1652,1139547611097391305),(1657,247718872374042632),(1659,1139536065150615580),(1663,53332622688288),(1665,34156213156237183216386080),(1668,9150490359409638965264),(1670,76473745654669070161535025),(1678,170428664832022),(1681,9335137994714801275044),(1682,14942340134597927993410),(1683,14610298741271156064322),(1684,1000352269977598010409483690016),(1685,10920940922624901677063),(1686,1139516265283977244),(1694,11806208965891655467037),(1696,12101573076290862874641),(1698,77380144848956865694474416),(1699,435580207154399965940830382033066233430045),(1701,3925366735148544090211014647609288722236047389),(1706,62569327548896197049720968),(1709,262463238002875734110222065670),(1733,194069506818053),(1735,75264081699513687138377782),(1742,876598),(1744,887255857983815688),(1755,1720437186975244343),(1763,1121528813937500375),(1764,9335137996365948010660),(1766,5054687129612434276374),(1767,111225344864155832655675433),(1776,999917878961954963),(1796,176479200403518),(1798,112163609419925),(1799,9076811512392852299977),(1804,136353803968598),(1818,1116978477548609557),(1819,1008892084881104917),(1827,77380144848943670346776751),(1829,53332152950839),(1837,138550679609398),(1839,136351656353846),(1840,138553498271829),(1851,210014103363639),(1855,123160269258908),(1857,1720437186572705854),(1865,193521630584849),(1867,2398355985746635161608),(1879,262470492295739760873408970758),(1882,1441187618913329169),(1888,74357793388417197140197542),(1902,108202919607636518232317959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695528 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x6020f0ce4b0169 0x6061b881e10432 0x39dc0ec8c9b04ad 0xa2c5338cc50536) (w 0x6d20f1c7f5030e 0x2546aa844904be 0x62c1c2811117fe 0x14340f78515002a)) (q (w 0x1de0128077033a 0x10c19685b11331 0x147403b886500b6 0x73c67f897f107e) (w 0x266c0c38549032e 0x1a2c4d18357133e 0x29da021c25b1116 0x264c4cf80430b96))) (q (q (w 0xa040f14043830e 0x10a04ac18714ce 0x7840c080b50d1e 0x67415788588087) (w 0xfb44324111804a 0x71c117897f042a 0xa3c3748189003a 0x222c4cd8911055e)) (q (w 0x2164012811104b6 0x4021868f1282 0x94053401d816a 0x37e06f80b0814f) (w 0x94c070810513f6 0x2dc428e83bb04c6 0x13d44bf806f1316 0x152428682ed008e)))) (q (q (q (w 0xf42023c025133e 0xdb402341058842 0x940c88911014e 0x2d140628caa808f) (w 0x2b8c2a88d271426 0x21940bf8c711832 0x20fc0828993008e 0x2cdc3ec8bdd1d26)) (q (w 0x1ab4408880f0e66 0x96c44580890b96 0x44cd899f1282 0x76347801d0086) (w 0xd9a021cc4f1189 0x31445ae8c8d0082 0x4aa020c1850702 0x634176850d014e))) (q (q (w 0x7405a4047804a 0x226c1288e0c803b 0x1a0c22087c10566 0xaf46e482ad0d0a) (w 0x92c4f389af0c2e 0x88c04489510242 0x944f189a1033a 0x287c3c58094820b)) (q (w 0x3494394873113fe 0x154433486030086 0x59c0824095830e 0x2682082c01d126e) (w 0x4ae00e8111903a 0x1ba400c84f50361 0x4ac012820d009e 0x278c2a4810512a2))))) (q (q (q (q (w 0x1a0c1284019803a 0x279c082c61703e2 0x26bc4d0819d0d2a 0x944f185e51c96) (w 0x49c03280568257 0x2f413382fd0166 0x10d4218813f12ce 0x15442aa852b091e)) (q (w 0x32dc0bf8c450f82 0x3124304405786ae 0x1e344f687331922 0x4ac02b87dd1b16) (w 0xd5c0bf89db07d2 0x2ce4d087c11136 0x9543ac8a131a39 0x209418f831514ce))) (q (q (w 0x42416f878b0eea 0x276c059898f0692 0x4f2059c17f1342 0x25444f18111004a) (w 0x21d400089370166 0x744d080191c6a 0x67409a89d2817b 0xabc374800b035e)) (q (w 0x2f44c7881d004a 0x2cc4a8817f13c6 0x6443a89a11c6a 0x2e00e8001126e) (w 0x6628a8c3b00ed 0x1a1434181a50155 0x1de01282ed0cee 0x226c42680191039)))) (q (q (q (w 0x26bc32687c1039e 0x25444d083571c96 0x256c3de8d468033 0x1c46c5801f18e2) (w 0x14cc08e80e501de 0x1f746a5401f830e 0x7c39887330f16 0x11f414e401f830e)) (q (w 0x21d471a81cf003e 0x61c1ab8c450032 0xfa44ed89a112a2 0x7449b80010112) (w 0x444f940198016 0x213200fc1770a5e 0x7c44d80470066 0x1c632689db1342))) (q (q (w 0x2f8439b812502a9 0x14bc0088c451826 0x3ac0bb83630272 0x74c0de82008023) (w 0x3364226808d0436 0xa9437e87410e3a 0x1d4c3908ae3013e 0x123474987dd0e66)) (q (w 0x21340c280690506 0x324008889b008e 0x59c4a8807101a6 0x15ac12589e7135e) (w 0x24dc4ed89a10002 0x7400c800b0c9a 0x7409080250276 0xebc61d80aa808f)))))) (q (q (q (q (q (w 0x1c6012857b060a 0x2364ed801f1341 0x256c6468c710755 0x28fc39687d91d06) (w 0x1e143c3878b143e 0xd5c5338c450f06 0x15ac4a8828102fe 0x11c43a83e913b6)) (q (w 0x268449b800b0032 0x101c272409f803a 0x11440708aeb09be 0x17544e9862f03b2) (w 0x1a1434382ab00e2 0x9432685490cf6 0xf2454487d080e3 0x1bf46938799010e))) (q (q (w 0x14ac07280ef1426 0x7642da884708a2 0x6c18389d30c5e 0x6e0bf83e913b6) (w 0xdfc3118b0d02ad 0x21e0128911051a 0x5944e9851d1129 0x2c405b80870226)) (q (w 0xacc3f0801b190a 0x5fc326854900e2 0xcc42681911222 0x21d4046889b135e) (w 0x6e01289a11c6a 0x24c0478131045d 0x18bc423851d02d2 0xa34642811313a6)))) (q (q (q (w 0x64400d81c70392 0x92c4f389af013e 0xcc426817f0c9a 0x38d443a808d1136) (w 0x2c00c89a1008e 0x9400e8001126e 0x6600e89a10d2a 0x263c2438329126d)) (q (w 0x6e00e800b0032 0x8f421f80810345 0xbe4136822f0126 0x93c1a7832506f2) (w 0x540c5877b1a52 0xfcc0728a130e0e 0x237c25f884d00ba 0x276c1b08b79022e))) (q (q (w 0x121c2a484f50c9a 0x26bc176813b13ce 0x61c4d08d8b0496 0x28fc3ee87330f1a) (w 0x255c3eb87fd0fa6 0x315a00ac025131e 0x26bc1ab85150b22 0x279c4a889a10496)) (q (w 0x30c159867b0d0e 0x255c3ee89ed002a 0x24dc00082bd0036 0x2c00c84f5131e) (w 0x25440ce89e70a92 0xd4a00ac025003a 0x3943ee87070f1a 0x2de4283895700c2))))) (q (q (q (q (w 0x5443a8e350692 0x26840008951030e 0x263c243893713b6 0x77c005801d0032) (w 0x5dc0f94015804a 0x25440b380148037 0x1b342be4047803a 0x145461d406180ee)) (q (w 0x58c66c406180c2 0x184038c1c90162 0xe6c0f3828d05e2 0xcc105884d1866) (w 0x29c2e6806f1342 0x244409c889b05da 0x94243864d0a92 0x1454162825280ef))) (q (q (w 0x20ec53480a90a3a 0xbc404980610736 0x30cc0f3828d045e 0x1a1c2588185109a) (w 0x152427a82b30cf6 0x29c488898f00de 0x30c0388025031a 0x173427a82ed00ee)) (q (w 0x15244f381391136 0x19344d0824b135e 0x186012898f090e 0x18443a8e35072d) (w 0x268400a806f008e 0x2c00c898f126e 0x2e00e8121003a 0x2c4529816305cd)))) (q (q (q (w 0x5601283d3060a 0x312c17a842b0051 0x56c35582131282 0x1f0444e401987d2) (w 0x3846e68414803b 0x2fc2bf8ae10cce 0x30e405881c90766 0x9400a868314fa)) (q (w 0x11c45280fe808f 0x27540ec8357003a 0xbd42758187021a 0xa413e86a119d2) (w 0x178c01880190496 0x2d1a00cc02507d2 0x2c00c893919d2 0xf941ab809c8033))) (q (q (w 0x39fc4c983b7000e 0x19dc341805b0882 0x2d240ec87ed00de 0x4346e4857f1282) (w 0x2ccc04c8911057a 0x84c514897f1346 0x1aac01885490ad6 0x218a003c0250bc6)) (q (w 0xc4415e857f026e 0x264459986170132 0x26a00ec0250bc6 0x2544b187dd0ea6) (w 0x2dec07280ef1d5e 0x277c0ec85bb056e 0x61c622806f13aa 0x252023c02506ae))))))) (q (q (q (q (q (q (w 0x33c3c5886f0fb2 0xaf41888e9706ee 0x15ac1ab80471666 0x7403781870062) (w 0x1e0b98007004a 0x53c003842f12a5 0x1bc6d04007804a 0x4342bf8ba11692)) (q (w 0x185c04c82bd1222 0x249c49289391666 0x178c0008019000e 0x37a003c0250016) (w 0x1a143418a7d0666 0xbb421e80150622 0x6b4432888b0d42 0x392c0db8b131326))) (q (q (w 0x7640c383e90bc6 0x94355821302e6 0xfa40ad86951282 0x560058007061a) (w 0x84c4bf81bf02e5 0x6634a86ab0ad6 0x40400ec025029d 0x5400380190016)) (q (w 0x1e003830d0016 0x32dc16880ed1095 0x24200ac3e906ea 0x1e344f687071a7a) (w 0x21cc02b87dd1b16 0x114400a80e501de 0x22641ab818713ae 0xfa41ba899f0f82)))) (q (q (q (w 0xbbc1848aae802b 0xd5c0868b7b01c2 0x83c4254019804a 0x143400c805d00d2) (w 0x1f0444c8015173e 0xa4275810d03b2 0x27444cf89e50496 0x61c0ad85e90062)) (q (w 0x1a5401283e906ea 0x180c0214015933e 0x1e1c3c5872d0fb2 0x27b45ac4019830e) (w 0x3641bb87dd043a 0x9bc13b8019012a 0x61c1ab8ccf056e 0xfc401281d900de))) (q (q (w 0x27444eb856b02e6 0x267c00a898d0062 0x540a7894e802b 0x1c49a8765004a) (w 0xc2a003c0010016 0x56012810d0d56 0x66749874d0701 0xa4a01cc0250071)) (q (w 0x3a0c2334043804a 0x287c39687d91892 0x1e0c3c3878b13fe 0x61c1ab8a67188a) (w 0x5402182750502 0x1c01286ab021a 0xa200ac00b0002 0x92c01440438d2a))))) (q (q (q (q (w 0x1cc03a80b0808f 0x16e0b9800a80af 0x20d2030c695008d 0x10419880b10072) (w 0x1474399875314a6 0x43f3882f1006 0x92c2da81870c9a 0x11c17688d51b1e)) (q (w 0x24e4504812d124e 0xa040058031125e 0x9400a800700b6 0x20d465f80b08083) (w 0x10423b848d0056 0x249c02385b505da 0x363c02d8281025a 0x17a449c8a09000e))) (q (q (w 0x2c0188015125e 0x3fc0584041804a 0x14740158cbf00e3 0xcc4238477106a) (w 0x363c0208ba11a06 0x11c50486a1025a 0x17a449381871272 0x1c02d85b50502)) (q (w 0x2c0188015125e 0xac00a830c8057 0x61c6c78d028057 0x16c14085b3090e) (w 0x1c0058031125e 0x5600a802b124a 0xae012814f1281 0x2bc17680111105)))) (q (q (q (w 0x46012894b0276 0x4402b850d05b1 0x1bdc0638019106e 0x11c17a84eb029e) (w 0x17a4015864d0a92 0x1a5401285b503b2 0x9401881cb0056 0x2b8402b82d88023)) (q (w 0x220c28e80e101fe 0x5c400f884708a2 0x16d431780cf018e 0x2d2442e86f703b2) (w 0x13ac0a7894b1292 0xc42a486a105ea 0x442f4802b0c9a 0x460158061004a))) (q (q (w 0x82c75780e50c9d 0xc9c09182fe8033 0x2d143bf8a910e6a 0x6406980c9054a) (w 0x9e40c182110a42 0x5ec1a083bf078a 0x121c03782950036 0x18bc0ec894b127e)) (q (w 0x4ec2b5814f004a 0x1934008803107e2 0xac34a80250056 0x6e00e89488033) (w 0xcda00cc0310032 0x2d2442e893f019e 0xac0088019029e 0x2c000805b004a)))))) (q (q (q (q (q (w 0x540e28015000e 0xaca003c0250016 0x94153400b804a 0x5601282a88023) (w 0x72200cc025038d 0x9415a401f804a 0x10601282bc8067 0xbaa02bc02505d1)) (q (w 0x94176405b804a 0x1ce012837c80c3 0xc0203bc0250439 0x9427e4081804a) (w 0x236012842e810f 0x323a047c02514fd 0x941824091804a 0x256012832e8127))) (q (q (w 0x8204dc0250145 0x941984021804a 0x27e01280da813b 0xd0a051c02503f5) (w 0x9412140a7804a 0x26601280988153 0x1ea055c0250339 0x94094407b804a)) (q (w 0x26d4018819a804b 0x2de00389aa8167 0x15fc71b81c31b41 0x2ccc04c806f0082) (w 0x185c67481731306 0x178c00e8945132a 0x26f400389951cc2 0x26600389bb016e)))) (q (q (q (w 0x264023800708c5 0x1c4ca80b7137a 0x2c0c24b80248133 0x28a012c9a30dce) (w 0x1b9c06682a1092e 0x279a051c2230156 0x2643aa80a317ba 0x2643aa89068147)) (q (w 0xa6439440a38146 0xdc43aa8218817b 0xf42051c0990146 0x2f740ca806d0d1e) (w 0x2fe051809900db 0xe1c1ab826d03f1 0x9410987ed12fe 0x1004079807f02fa))) (q (q (w 0x960a68513032a 0x2fc01281730241 0xb1a03fc0990146 0x2b04338816d04da) (w 0x295436c851d0c5a 0x3cc16789ed104e 0x84c4c986ed03b2 0x1a5425483571342)) (q (w 0x28c05f80250bca 0x264a063c07f0132 0x84a024c6950092 0x31c02480c98d2a) (w 0x28c05f802500fe 0x2444140258132 0x1a3c0854049913a 0x1a2c051c00700ff))))) (q (q (q (q (w 0x2440e40bf804a 0x2fc4d0802512a2 0x1f205fc0990eaa 0x56c03e40c782e6) (w 0x263a066c06d07d2 0x33400e89af0fda 0x2fc0368915018e 0x2522063c099004a)) (q (w 0x2430d40cd8742 0x1b40638213019a 0x9604c8025017e 0x383c261406d8352) (w 0x31b465f80b1096e 0x9b45fb81990956 0xd5c075817503f2 0x1c0c00540bf89ce))) (q (q (w 0xecc049857f0d0a 0x29c288809d003e 0x24e05f889918be 0x21cc191817d01a9) (w 0x17a40b989e50126 0x1b44f186a101f2 0x24e2c080250132 0x94036817313c5)) (q (w 0x5f405e811c80db 0xba04ec873173e 0x1b4037809d0a26 0x267c04c8093131a) (w 0x14a017c357004a 0x9401789d10062 0x245ee89e2805f 0x264017894f003a)))) (q (q (q (w 0x40c4d6402f804a 0x23a012c025005e 0xbe3a1870b03b6 0x24d449387551cbd) (w 0x14e00380251256 0x14c036cb471cb5 0x2ca012c025124e 0x5cc4de405390e2)) (q (w 0x92047c007016e 0x1c047899500a6 0x2dc00e89bc80a7 0x14e0038053128a) (w 0x1a3c6db801702b9 0x130431785b10142 0x1fc273896b06ae 0x1a2c003802500a6))) (q (q (w 0x64c6aa8152811f 0x299c684884d04da 0x25442898b9d1026 0x36dc4a840938012) (w 0x21204cc9e70012 0x204c0ee852d1a12 0x264413878d13da 0x2164f3800912a2)) (q (w 0x21444d8e090125 0x279c004895106ae 0x23c4d089d30d2a 0x5cc0558025044e) (w 0x544012408580a6 0x9432686b50146 0x23e4b5868b010a 0x25441ab85030049)))))))) (q (q (q (q (q (q (q (w 0x14c0b989e70012 0x1c5c1a94093811e 0x3b742898875173a 0x27b439987e31892) (w 0x24c41388210f1a 0x279c004895106ae 0x274c31789db0002 0x214047898f0376)) (q (w 0x1a540298173004a 0x2160b9808f1342 0x23e11780150015 0x24e050887f0965) (w 0x18b42ce81d11569 0x26640382610d4a 0x8f411780150121 0x254c41b81930382))) (q (q (w 0x350404980990092 0x204440789ed166e 0x1a9405d85c9193a 0x20ec1cd808910a6) (w 0x15e422183b7005a 0x193402980ad0156 0x15a411280a9004a 0x38c0604015810a)) (q (w 0x166c2ce83db03ca 0x23a044c6a50b02 0x1aa040c08103ca 0x2240408ec104be) (w 0x5cc00a89e70382 0xedc01688530d4a 0x2b405585790886 0x2a4012864d00a6)))) (q (q (q (w 0x241c0428569044a 0x2f8c0f6401582e6 0x94326868f1332 0xb6003807f002a) (w 0x5f40378cd714cd 0x3c407c8987019e 0x21c44e9899913aa 0x5401280070502)) (q (w 0x279a035c02d00a6 0xbec5e840818286 0x1d4c08e833d02da 0x33c2c587e90e66) (w 0x1424274851310ba 0x24fc03781d90dc6 0x5bc69640858012 0x1bc042888319e6))) (q (q (w 0x76431785b5127e 0x244a8894901f2 0xb4035810b0102 0x54012864d000e) (w 0x47c17f402d80a6 0xc40b3801480d7 0x1c03f8085805a 0x204004895080ff)) (q (w 0xb4018808500fe 0x1a2c016c053000e 0x5443880c900ff 0x268200ac025005a) (w 0x2264a08085803a 0x23e4a4801d13a5 0x1fc04486950059 0xec44c94015802a))))) (q (q (q (q (w 0x2682016c0150d1e 0x11c027407f82e6 0x54027c695029a 0x1e203fc02d00fe) (w 0x21c4015408982d6 0x26ba015c9a10426 0x13c01540918366 0x9400a807f005a)) (q (w 0xb600a89008057 0x1c016824717b9 0xb600a807d0056 0xc841ef404f82e6) (w 0x1e203ec6ab0122 0xc40a6824b034e 0xac027802d00fa 0x14e0128053002a))) (q (q (w 0x1f402987ed02b1 0x94027802d0062 0x397a00ac02b002a 0xae00a892702e6) (w 0xc5a016c0150169 0xac012804f8502 0x52c038405382ea 0x317c34789370d42)) (q (w 0xa0402988810a7a 0xac2da84e7124e 0x24ac056892f0c5e 0x9400a864d000e) (w 0x247c00e8e5e80a7 0x14e00a892700a6 0x1fbc3f3811b0171 0xc54397875f0ffa)))) (q (q (q (w 0x32c408e81d50472 0x2e840be8b53121e 0x24c449c851310b6 0xa04317806f0b9a) (w 0x24dc00e891f0d2a 0xac012856b005a 0x24ac4938053124a 0x397a003c007002a)) (q (w 0x249c003892f0062 0x1b44934007802a 0x25c003c015000e 0x965ee89a0802b) (w 0xd428680af01b9 0x1794691800d01f6 0x32ac01d897f00ca 0x2c06189e912aa))) (q (q (w 0x256426080110586 0x844cc80150b72 0x3312006c88b000e 0x18142c7822b01fa) (w 0x12b42f2866d0c5a 0x9fc037883f12fe 0x744101820504da 0x6bc00c8d2b021e)) (q (w 0xb0c2608d9d0022 0x844cc80150b72 0x179464a402b800e 0x99441f800312fe) (w 0x3ad4432810f04b2 0xc44020805700b6 0x287c445802b001a 0x5e43c687531516)))))) (q (q (q (q (q (w 0x26543568811100e 0xb0c6ce807b0022 0x844cc80150b72 0xcd43024003800e) (w 0x6bc01e8797040a 0x2c6708d3d005e 0x1e343a98a1f166e 0x203c06180cb018a)) (q (w 0x21e44f48811100e 0x19fc707897f00de 0x442b586d30542 0xb0c6ce86a900f6) (w 0x266400a85b912b2 0x219437380070042 0x342006c0030a26 0x3ad4087883f0326))) (q (q (w 0xd6c3c6888b002e 0x1ab44308811069a 0xc006831100ae 0x1ec00a80110b72) (w 0x1c01089990982 0x268c4cf856b1452 0xc0e689a08007 0x17c0d54003800e)) (q (w 0x33843028a3b0172 0x1e3450f87fd183e 0x15ac4088807101a 0x1c2da828100f6) (w 0x1ab4006c62f002a 0x266400185b51342 0x73400a80070042 0x1b040124003800e)))) (q (q (q (w 0x1c0e68003002f 0x972012c68f0007 0x12c27b84250136 0x7d4549864b0fc2) (w 0x12b41b2866d04ca 0x44136827f109a 0x185c00a80070042 0x32bc110402b8bca)) (q (w 0x1794082402d80d2 0x22c661822e805f 0xf600880610162 0x13dc2b887ad0a2d) (w 0xcc01e85e5081e 0x7c1b586a90022 0x12b4003802f0032 0xa44132866c8097))) (q (q (w 0x12b402583d703ea 0x8402e8069109a 0x43c2f28617002a 0x1c008802f0032) (w 0xcc01e8e35143a 0x43c1b581d10056 0xbc0d78019003e 0x5400887bb1136)) (q (w 0xc4de800700f6 0x41c28a81608033 0x5241aa402b800e 0x1bc4bb8e3510ea) (w 0xac426402f931e 0x43a015c01504fe 0xc3c0e880c30136 0x1bc03d8011199e))))) (q (q (q (q (w 0x844e9898f0b76 0xf2019c015000e 0x30c04d800b003e 0x2dac3a8873106aa) (w 0xcc1a6839303a2 0x226c01780410056 0x263c27a85bb0f76 0x1ec00a80110032)) (q (w 0x844e982c31b3a 0xc4f389bd000e 0x14200cc02513c6 0x17940a3401f86d6) (w 0x1c01080a5070e 0x19fc24b82088057 0x1c3548bdf0542 0xe42017c6170dce))) (q (q (w 0x37843108683012a 0x139c09784df09ba 0x14f400381070d52 0x18b41ad86d88083) (w 0x9fc42684af0cde 0x287c30b86e704da 0x144c71a83550e52 0x1c03d802b0006)) (q (w 0x3834576404b802a 0x143c5ef800b00a7 0xdcc07b8311035e 0x1b9c008835b0096) (w 0x274c4c785bb0c2e 0x1e2c39786fb0042 0x144c71a83550e62 0x1c03d802b0006)))) (q (q (q (w 0x64c00f404b802a 0x9fc017884d00ae 0x41c00a802104da 0x143c029401f800e) (w 0x43c10f809b00e6 0x2dac07b81d1035e 0x1bec025889b003e 0x263c1aa85bb0e5e)) (q (w 0x185c0158e350312 0x274c4f385130dce 0x84008802513c6 0x64001800700f6) (w 0x1ec52f4019802a 0x844e9862f0502 0x213200fc015000e 0xf4491809f0072))) (q (q (w 0x1dc118823b0472 0x16d44f382c31b3a 0x54003802113a6 0x1074423402b8276) (w 0xac43a8beb1a06 0x25dc1618d9d00f6 0x26f40d0889b0b6a 0x274c31780150502)) (q (w 0xd641a680070042 0x64012801f06a2 0x542da8a828057 0xc44015402f8c5e) (w 0xe4c0e8802f183e 0x1ec008801f069a 0xa044de81a11136 0x844e9862f002a))))))) (q (q (q (q (q (q (w 0x7e00c8025000e 0x373c1a682170fed 0x7c4c784f50066 0xa044de81a11136) (w 0x18bc00a85b513ce 0x1c010802513a6 0x38d45a9401f8032 0xe4c02881d1031e)) (q (w 0x1044c78033069a 0x279c00f804f1136 0x84008802513a6 0xa04001800700f6) (w 0xa00cc0150032 0x1c0e680190d2a 0x10c00cc1330007 0x198200fc0031326))) (q (q (w 0x1c01089990b72 0x356c0734025802a 0x18141bd81eb1522 0x18b4136838b1a7a) (w 0x2941c388650312 0x944ca85130dce 0x25fc4cf899b029a 0x287c2b589590046)) (q (w 0x2e243c68ce1100e 0x16e435688110e66 0xc4d080211332 0x54003807b003e) (w 0x73400f82dd002e 0x1a2c0064003800e 0x26842da86ad0006 0x5400380211332)))) (q (q (q (w 0x73400c82dd0006 0x27f44a04003800e 0x2542006c003000e 0xc003868f13fa) (w 0x23448c4003801a 0xa006c941129e 0x2682001c007039a 0x18c08e40078d1a)) (q (w 0x284c3b08d5b050e 0xb2c3ac870501de 0x9541458235062a 0x1ccc50f8a6706ee) (w 0x2044403878d13da 0xc393401586ae 0x151a00cc173002f 0xc391401f8006))) (q (q (w 0x6400180868043 0x2502011c0030a9e 0x2532012c24b1c96 0xae293895106ae) (w 0x8c015868b0049 0xae00188b4804b 0x940158097126d 0x1c353402582e6)) (q (w 0x8c260824b029a 0x249a003c9070006 0x11c10981cd0856 0x1c00f86ab0982) (w 0x36003800d0046 0x36006801d000d 0x1da017cca51391 0xd4460f8c7d00be))))) (q (q (q (q (w 0x1e0c3e887f706b2 0x249c03d88d31502 0x16a401280f50502 0x265c4cd821317c6) (w 0x149c26080471282 0xc4006864d0046 0x7c00180070d56 0x92c0158084800f)) (q (w 0xc2a380070046 0x502003c0030a9e 0xc27384a9028a 0x7e0018cf6801b) (w 0x255400a86b11921 0x7c067817d0076 0x1e344f68c49132e 0x270c4b286ad1022))) (q (q (w 0x1c004894706ae 0x342e140158006 0x271c00380151836 0x560018581134e) (w 0x33c422827f0059 0x224400f8bd10326 0x169c03789971676 0x371c0ec89850946)) (q (w 0x5cc3bb850909d2 0x271c37380151392 0x1c0048947134e 0xc401740158006) (w 0x5600180151382 0x24b401581cd1391 0x189400189cb002a 0xc12480031396)))) (q (q (q (w 0x7e00e8946802b 0x391a011c68d0029 0x1b9c15086d1092e 0x9602d829100b6) (w 0x4ba016c91b03f9 0x5cc634402f8a1e 0xb0c3bb82188067 0xe62a480810012)) (q (w 0x1ac662403b800e 0xf1406287071ab6 0x316408a81b904de 0x1f94398853516d6) (w 0x1dbc3b987750df6 0x21943a581d900de 0x4109899b12fe 0x3ac0ba83570586))) (q (q (w 0xcc289803b0d32 0x600385490102 0x20fc13f802d16d5 0x4c0ec806f0326) (w 0x2684109897f09d2 0xe450d86990a7a 0x541ab80330002 0x2542000c0070046)) (q (w 0x240008013811a 0x1c2a480230102 0xb627182a08003 0x103401b80350015) (w 0x1424254850f070a 0x2edc03a802509ce 0xf34289819f005a 0x204373877709ce)))))) (q (q (q (q (q (w 0x24dc01780110a92 0x2e2a480810eee 0x3a2008cc690029 0x9600a8011039a) (w 0x2043bb83390015 0x4012400b8a92 0x3c4d740018046 0x20401c800c801f)) (q (w 0x171c019400d8a92 0x169c6e3800d131e 0x171c04b400d800e 0x340058937131e) (w 0x3c00085a71b8e 0x5400385490102 0x8400a86930046 0x2e01180108003))) (q (q (w 0xfc5a3400d82e6 0x3434163400f8006 0x224079835702fa 0x144c20085af03b2) (w 0x14023875d168e 0xc400084c1002a 0x1c2f784a9001a 0x22bc6a240118016)) (q (w 0x106c01384430b26 0x17bc00886c1009a 0x426084ed0952 0x1c00586ed0062) (w 0x3c08c40118006 0x1c0088693000a 0x2c00084c1002a 0x56c00980d6801f)))) (q (q (q (w 0x3c355801507d2 0x6a008c0070016 0x247a009c0310fda 0x440418013003a) (w 0x3c006800b0002 0x40e6800a8003 0x2e1d480018042 0x36001892d1382)) (q (w 0x1a64493800b0425 0x7342d3800d0017 0xc4002817303ae 0x1c27486a10d56) (w 0x4022892c800b 0x643498003001b 0x73400b80050062 0xa470c4005802e))) (q (q (w 0x1a4c0018005134e 0x160018005134e 0x251c4fe80091259 0x57a004c0031396) (w 0x1400380090d1a 0x1a34004400f82e6 0x20da008c007000a 0x12cc1c0804904f6)) (q (w 0x1543f489ed0ea6 0x23c1208a8703b2 0x1a8428486b7123e 0x28ac00e803100b2) (w 0x1524008808102be 0x3c2e080670c9a 0x1c00280090002 0x7340af40098006))))) (q (q (w 0x1400380090022 0x2722007c68b0013 0x143498003003e 0x32002c009001e) (w 0xc01589c90062 0x242e0800a8013 0x601580010032 0x1c2a4824b0215)) (q (w 0x320c002c001000a 0xb52003c0030056 0x7400180050002 0x73400b4001800e) (w 0x2 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h44 h58 h59 h63 h64 h92 h106 h110
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695528 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3831,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1010 u28 28),Z1845,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z284,Z3965,Z284,Z284⟩,Z1200,Z2023,(R u121 Z2941 121)⟩,⟨⟨Z554,Z4034,Z554,Z554⟩,(R u85 Z1475 85),(R u101 Z2316 101),Z3321⟩,⟨⟨Z793,Z4104,Z793,Z793⟩,(R u92 Z1643 92),Z2594,Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1061 85),(R u101 Z1892 101),Z2796⟩,⟨⟨Z392,Z3982,Z392,Z392⟩,Z1229,Z2050,(R u121 Z3028 121)⟩,⟨⟨Z622,Z4051,Z622,Z622⟩,Z1515,(R u63 Z2385 63),Z3399⟩,⟨⟨Z830,(R Z4121 u106 106),Z830,Z830⟩,Z1725,Z2644,Z3652⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3908,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1105 85),(R u110 (R u101 Z1936 101) 110),Z2842⟩,⟨⟨Z455,Z3998,Z455,Z455⟩,(R Z1339 u122 122),Z2170,Z3158⟩,⟨⟨(R Z694 u46 46),(R Z4068 u106 106),(R Z694 u46 46),(R Z694 u46 46)⟩,Z1543,Z2421,Z3495⟩,⟨⟨Z922,Z4141,Z922,Z922⟩,Z1773,Z2660,Z3715⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3948,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u85 Z1166 85),(R u101 Z1985 101),(R Z2885 u64 64)⟩,⟨⟨Z512,Z4017,Z512,Z512⟩,(R u92 Z1422 92),Z2220,Z3301⟩,⟨⟨Z771,Z4085,Z771,Z771⟩,(R u63 Z1571 63),(R u110 Z2472 110),Z3545⟩,⟨⟨Z959,Z4159,Z959,Z959⟩,Z1811,Z2683,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1015 u28 28),Z1855,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z298 u69 69),Z3969,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1214,Z2029,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z558,Z4038,Z558,Z558⟩,(R u85 Z1488 85),(R u110 Z2358 110),Z3326⟩,⟨⟨Z797,Z4108,Z797,Z797⟩,(R u92 Z1651 92),(R (R Z2615 u49 49) u59 59),Z3617⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3896,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1066 85),(R u101 Z1898 101),Z2803⟩,⟨⟨Z403,Z3986,Z403,Z403⟩,(R u121 Z1268 121),Z2054,(R u121 Z3041 121)⟩,⟨⟨Z645,Z4055,Z645,Z645⟩,Z1527,Z2389,Z3432⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4126,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1732,Z2648,Z3658⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3913,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1109 85),(R u110 (R u101 Z1940 101) 110),(R Z2856 u127 127)⟩,⟨⟨(R u12 Z463 12),Z4002,(R u12 Z463 12),(R u12 Z463 12)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u110 Z3192 110)⟩,⟨⟨(R u110 Z706 110),Z4072,(R u110 Z706 110),(R u110 Z706 110)⟩,Z1547,Z2435,Z3508⟩,⟨⟨Z929,Z4145,Z929,Z929⟩,Z1787,Z2664,Z3721⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3952,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1171 85),(R u101 Z1995 101),Z2906⟩,⟨⟨(R u12 Z517 12),Z4021,(R u12 Z517 12),(R u12 Z517 12)⟩,(R u92 Z1431 92),Z2255,Z3305⟩,⟨⟨Z775,Z4089,Z775,Z775⟩,Z1587,(R u121 Z2516 121),Z3569⟩,⟨Z972,Z1818,Z2687,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 Z1029 92),Z1868,Z2775⟩,⟨⟨Z333,Z3973,Z333,Z333⟩,Z1218,Z2042,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u12 Z570 12),Z4042,(R u12 Z570 12),(R u12 Z570 12)⟩,Z1500,(R u110 Z2370 110),Z3333⟩,⟨⟨Z811,Z4112,Z811,Z811⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2620 u49 49) u59 59),Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3900,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,(R u37 Z1906 37),Z2813⟩,⟨⟨(R u1 Z408 1),Z3990,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1280 121),Z2058,(R u92 Z3096 92)⟩,⟨⟨Z656,Z4059,Z656,Z656⟩,Z1533,(R u63 Z2394 63),Z3437⟩,⟨⟨Z894,Z4131,Z894,Z894⟩,Z1751,Z2652,Z3668⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3940,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1129,(R u37 Z1960 37),Z2866⟩,⟨⟨(R u12 Z473 12),Z4007,(R u12 Z473 12),(R u12 Z473 12)⟩,(R (R Z1367 u25 25) u59 59),Z2200,(R u110 Z3204 110)⟩,⟨⟨Z718,Z4076,Z718,Z718⟩,(R u63 Z1557 63),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3514⟩,⟨⟨Z936,Z4150,Z936,Z936⟩,Z1797,Z2674,Z3758⟩⟩,⟨⟨⟨Z164,Z3956,Z164,Z164⟩,Z1189,(R u101 Z1999 101),Z2910⟩,⟨⟨(R u12 Z521 12),Z4025,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u92 (R Z1441 u76 76) 92),(R (R Z2272 u76 76) u106 106),Z3309⟩,⟨⟨Z779,Z4093,Z779,Z779⟩,Z1606,Z2577,Z3575⟩,⟨Z982,Z1831,Z2691,Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3875,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1038,(R u37 (R Z1888 u5 5) 37),Z2791⟩,⟨⟨Z346,Z3977,Z346,Z346⟩,Z1223,Z2046,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4046,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,Z1511,(R u110 (R Z2378 u106 106) 110),Z3341⟩,⟨⟨Z818,(R Z4117 u106 106),Z818,Z818⟩,(R u101 (R u65 Z1704 65) 101),Z2639,Z3644⟩⟩,⟨⟨⟨Z87,Z3904,Z87,Z87⟩,(R u21 Z1081 21),(R u101 Z1932 101),(R u63 Z2824 63)⟩,⟨⟨(R u65 Z443 65),Z3994,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1309 u25 25) u28 28),(R u121 Z2109 121),(R u121 Z3137 121)⟩,⟨⟨(R Z670 u69 69),Z4063,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1539,Z2412,Z3454⟩,⟨⟨Z899,Z4136,Z899,Z899⟩,(R Z1763 u106 106),Z2656,Z3689⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3944,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1156 85),(R u37 Z1971 37),(R Z2881 u64 64)⟩,⟨⟨Z491,Z4011,Z491,Z491⟩,(R u92 Z1373 92),Z2211,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z763,(R Z4081 u106 106),Z763,Z763⟩,(R u63 Z1562 63),(R u110 Z2464 110),Z3521⟩,⟨⟨Z945,Z4155,Z945,Z945⟩,Z1801,Z2678,Z3762⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3961,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1195,Z2016,(R u121 Z2937 121)⟩,⟨⟨Z532,Z4029,Z532,Z532⟩,Z1447,(R u110 (R u101 Z2304 101) 110),Z3317⟩,⟨⟨Z787,Z4098,Z787,Z787⟩,(R (R Z1631 u28 28) u64 64),(R Z2589 u122 122),Z3591⟩,⟨Z995,Z1841,Z2697,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3832,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1011 u28 28),Z1846,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z286,Z3966,Z286,Z286⟩,Z1201,Z2025,(R u121 Z2942 121)⟩,⟨⟨Z555,Z4035,Z555,Z555⟩,(R u85 Z1482 85),(R u101 Z2317 101),Z3322⟩,⟨⟨(R u12 Z794 12),Z4105,(R u12 Z794 12),(R u12 Z794 12)⟩,(R u92 Z1644 92),Z2601,Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1062 85),(R u101 Z1894 101),Z2797⟩,⟨⟨Z400,Z3983,Z400,Z400⟩,Z1230,Z2051,(R u121 Z3029 121)⟩,⟨⟨(R Z640 u5 5),Z4052,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1516,Z2386,Z3417⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4122 u106 106),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1726,Z2645,Z3653⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3909,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1106 85),(R u101 Z1937 101),Z2851⟩,⟨⟨Z459,Z3999,Z459,Z459⟩,Z1341,Z2188,(R u58 Z3176 58)⟩,⟨⟨(R Z697 u46 46),Z4069,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1544,Z2426,Z3496⟩,⟨⟨Z924,Z4142,Z924,Z924⟩,Z1774,Z2661,Z3716⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3949,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1167 85),(R u101 Z1986 101),Z2887⟩,⟨⟨(R u12 Z513 12),Z4018,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u92 Z1424 92),Z2221,Z3302⟩,⟨⟨Z772,Z4086,Z772,Z772⟩,(R u63 Z1572 63),(R u110 Z2473 110),Z3563⟩,⟨⟨Z962,Z4162,Z962,Z962⟩,Z1813,Z2684,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u92 Z1017 92),Z1865,Z2753⟩,⟨⟨Z300,(R Z3970 u106 106),Z300,Z300⟩,Z1215,Z2030,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R Z559 u76 76),(R Z4039 u106 106),(R Z559 u76 76),(R Z559 u76 76)⟩,(R u85 Z1490 85),(R u110 Z2359 110),Z3327⟩,⟨⟨Z805,Z4109,Z805,Z805⟩,Z1656,(R (R Z2616 u49 49) u59 59),Z3618⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3897,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1068 85),(R u101 Z1901 101),Z2804⟩,⟨⟨Z404,Z3987,Z404,Z404⟩,(R u121 Z1271 121),Z2055,Z3052⟩,⟨⟨Z647,Z4056,Z647,Z647⟩,Z1529,(R u63 Z2390 63),Z3433⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4128,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1735,Z2649,Z3660⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3914,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1111 85),(R u101 Z1941 101),(R Z2858 u127 127)⟩,⟨⟨(R u12 Z470 12),Z4003,(R u12 Z470 12),(R u12 Z470 12)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z2195 u44 44) u59 59),Z3193⟩,⟨⟨(R u110 Z707 110),Z4073,(R u110 Z707 110),(R u110 Z707 110)⟩,Z1550,Z2444,Z3509⟩,⟨⟨Z930,Z4146,Z930,Z930⟩,Z1788,Z2665,Z3722⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3953,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1180,(R u101 Z1996 101),Z2907⟩,⟨⟨(R u12 Z518 12),Z4022,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u92 Z1433 92),Z2257,Z3306⟩,⟨⟨Z776,Z4090,Z776,Z776⟩,Z1591,Z2541,Z3570⟩,⟨Z979,Z1819,Z2688,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u92 Z1032 92),Z1869,Z2777⟩,⟨⟨Z334,Z3974,Z334,Z334⟩,Z1220,Z2043,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u12 Z576 12),Z4043,(R u12 Z576 12),(R u12 Z576 12)⟩,Z1501,(R u110 Z2371 110),Z3335⟩,⟨⟨Z812,(R Z4114 u106 106),Z812,Z812⟩,(R u101 (R u65 Z1692 65) 101),Z2627,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3901,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1077 21),(R u37 Z1908 37),(R u63 Z2814 63)⟩,⟨⟨(R u1 Z417 1),Z3991,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1282,Z2059,(R u92 Z3097 92)⟩,⟨⟨(R Z666 u69 69),Z4060,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1536,(R u63 Z2399 63),Z3439⟩,⟨⟨Z896,Z4133,Z896,Z896⟩,Z1754,Z2653,Z3670⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3941,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1130 21),(R u37 Z1961 37),Z2869⟩,⟨⟨(R u12 Z474 12),Z4008,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u92 Z1369 92),Z2201,(R Z3206 u122 122)⟩,⟨⟨Z724,Z4077,Z724,Z724⟩,Z1558,(R (R Z2460 u44 44) u64 64),Z3515⟩,⟨⟨Z941,Z4151,Z941,Z941⟩,Z1798,Z2675,Z3759⟩⟩,⟨⟨⟨Z174,Z3957,Z174,Z174⟩,Z1190,(R u101 Z2000 101),Z2911⟩,⟨⟨(R u12 Z522 12),Z4026,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u92 (R Z1444 u76 76) 92),(R (R Z2273 u76 76) u106 106),Z3310⟩,⟨⟨(R u12 Z782 12),Z4095,(R u12 Z782 12),(R u12 Z782 12)⟩,(R Z1627 u28 28),Z2579,Z3577⟩,⟨Z983,Z1834,Z2692,Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3880,Z35,Z35⟩,(R u21 Z1044 21),(R u101 Z1889 101),Z2792⟩,⟨⟨(R Z352 u69 69),Z3978,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1224,Z2047,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z4047,(R (R (R u12 Z590 12) u28 28) u44 44),(R (R (R u12 Z590 12) u28 28) u44 44)⟩,Z1512,(R u110 (R Z2381 u106 106) 110),Z3351⟩,⟨⟨Z819,(R Z4118 u106 106),Z819,Z819⟩,Z1712,Z2641,Z3645⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3905,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1085 21),(R u110 (R u101 Z1933 101) 110),Z2829⟩,⟨⟨(R u65 Z447 65),(R Z3995 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u92 Z1316 92),(R Z2112 u106 106),(R u121 Z3138 121)⟩,⟨⟨Z671,Z4065,Z671,Z671⟩,Z1540,Z2413,Z3465⟩,⟨⟨Z906,Z4137,Z906,Z906⟩,Z1765,Z2657,Z3707⟩⟩,⟨⟨⟨Z139,Z3945,Z139,Z139⟩,(R u85 Z1157 85),(R u37 Z1972 37),Z2882⟩,⟨⟨Z502,Z4012,Z502,Z502⟩,(R u92 Z1375 92),Z2217,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z764,(R Z4082 u106 106),Z764,Z764⟩,(R u63 Z1563 63),(R u110 Z2465 110),Z3522⟩,⟨⟨Z946,Z4156,Z946,Z946⟩,Z1808,Z2679,Z3763⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3962,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1196,Z2017,(R u121 Z2938 121)⟩,⟨⟨Z538,Z4030,Z538,Z538⟩,(R u21 Z1449 21),(R u110 (R u101 Z2307 101) 110),Z3318⟩,⟨⟨(R u12 Z788 12),Z4099,(R u12 Z788 12),(R u12 Z788 12)⟩,(R (R Z1632 u28 28) u64 64),(R Z2591 u122 122),Z3601⟩,⟨Z996,(R Z1842 u44 44),Z2698,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3854,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1013 u28 28),Z1849,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z287,Z3967,Z287,Z287⟩,Z1202,Z2026,(R u121 Z2943 121)⟩,⟨⟨Z556,Z4036,Z556,Z556⟩,(R u85 Z1484 85),(R u101 Z2320 101),Z3323⟩,⟨⟨(R u12 Z795 12),Z4106,(R u12 Z795 12),(R u12 Z795 12)⟩,(R u92 Z1649 92),Z2604,Z3615⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1064 85),(R u101 Z1895 101),Z2798⟩,⟨⟨Z401,Z3984,Z401,Z401⟩,Z1231,Z2052,(R u121 Z3039 121)⟩,⟨⟨(R Z643 u5 5),Z4053,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1525,Z2387,Z3418⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4124,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1727,Z2646,Z3654⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3910,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1107 85),(R u101 Z1938 101),(R Z2853 u127 127)⟩,⟨⟨(R u12 Z460 12),Z4000,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1358,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u110 Z704 110),Z4070,(R u110 Z704 110),(R u110 Z704 110)⟩,Z1545,(R Z2429 u127 127),Z3505⟩,⟨⟨Z925,Z4143,Z925,Z925⟩,Z1775,Z2662,Z3718⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z3950 u106 106),(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1168 85),(R u101 Z1987 101),Z2893⟩,⟨⟨(R u12 Z515 12),Z4019,(R u12 Z515 12),(R u12 Z515 12)⟩,(R u92 Z1427 92),Z2222,Z3303⟩,⟨⟨Z773,Z4087,Z773,Z773⟩,Z1582,(R u110 Z2474 110),Z3564⟩,⟨⟨Z969,Z4163,Z969,Z969⟩,Z1814,Z2685,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 Z1020 92),Z1866,Z2764⟩,⟨⟨(R Z326 u5 5),Z3971,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1216,Z2031,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u12 Z566 12),Z4040,(R u12 Z566 12),(R u12 Z566 12)⟩,(R u85 Z1493 85),(R u110 Z2365 110),Z3328⟩,⟨⟨Z806,Z4110,Z806,Z806⟩,Z1659,(R (R Z2618 u49 49) u59 59),Z3619⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3898,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1073 85),(R u101 (R Z1904 u69 69) 101),Z2806⟩,⟨⟨Z405,Z3988,Z405,Z405⟩,(R u121 Z1274 121),Z2056,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z648,Z4057,Z648,Z648⟩,Z1530,Z2391,Z3434⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4129,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1737,Z2650,Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3915,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1112 85),Z1958,Z2859⟩,⟨⟨(R u12 Z471 12),Z4004,(R u12 Z471 12),(R u12 Z471 12)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z2196 u41 41) u59 59),(R u110 Z3198 110)⟩,⟨⟨(R u110 Z715 110),Z4074,(R u110 Z715 110),(R u110 Z715 110)⟩,Z1553,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3510⟩,⟨⟨Z931,Z4148,Z931,Z931⟩,Z1791,Z2666,Z3724⟩⟩,⟨⟨⟨Z160,Z3954,Z160,Z160⟩,Z1182,(R u101 Z1997 101),Z2908⟩,⟨⟨(R u12 Z519 12),(R Z4023 u106 106),(R u12 Z519 12),(R u12 Z519 12)⟩,(R u92 Z1435 92),Z2266,Z3307⟩,⟨⟨Z777,Z4091,Z777,Z777⟩,Z1596,Z2560,Z3572⟩,⟨Z980,Z1825,Z2689,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 Z1033 92),Z1870,Z2778⟩,⟨⟨Z335,Z3975,Z335,Z335⟩,Z1221,Z2044,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4044,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,Z1503,(R u110 Z2375 110),Z3337⟩,⟨⟨Z813,(R Z4115 u106 106),Z813,Z813⟩,(R u101 (R u65 Z1698 65) 101),Z2630,Z3639⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3902,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1078 21),(R u37 Z1909 37),(R u63 Z2815 63)⟩,⟨⟨(R u65 Z434 65),Z3992,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1288,(R u121 Z2102 121),(R u92 Z3098 92)⟩,⟨⟨(R Z668 u69 69),Z4061,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1537,(R u63 Z2401 63),Z3445⟩,⟨⟨Z897,Z4134,Z897,Z897⟩,Z1757,Z2654,Z3672⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3942,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1131 21),(R u37 Z1969 37),Z2878⟩,⟨⟨(R u12 Z475 12),Z4009,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u92 Z1370 92),Z2205,(R u63 Z3231 63)⟩,⟨⟨Z747,Z4079,Z747,Z747⟩,Z1559,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3517⟩,⟨⟨Z943,Z4152,Z943,Z943⟩,Z1799,Z2676,Z3760⟩⟩,⟨⟨⟨Z180,Z3958,Z180,Z180⟩,Z1191,Z2009,(R u121 Z2935 121)⟩,⟨⟨Z528,Z4027,Z528,Z528⟩,(R u92 (R Z1445 u76 76) 92),(R (R Z2275 u76 76) u106 106),(R Z3312 u127 127)⟩,⟨⟨(R u12 Z783 12),Z4096,(R u12 Z783 12),(R u12 Z783 12)⟩,(R (R Z1628 u28 28) u64 64),Z2580,Z3578⟩,⟨Z985,(R Z1839 u44 44),Z2693,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1890 101),Z2793⟩,⟨⟨Z353,Z3979,Z353,Z353⟩,Z1227,Z2048,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z4048,(R (R (R u12 Z591 12) u28 28) u44 44),(R (R (R u12 Z591 12) u28 28) u44 44)⟩,Z1513,Z2382,Z3384⟩,⟨⟨Z823,(R Z4119 u106 106),Z823,Z823⟩,Z1723,Z2642,Z3649⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3906,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1103 85),(R u101 Z1934 101),Z2838⟩,⟨⟨(R u65 Z449 65),(R Z3996 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 Z1325 92),(R u58 Z2137 58),(R u121 Z3150 121)⟩,⟨⟨Z688,Z4066,Z688,Z688⟩,Z1541,Z2415,Z3488⟩,⟨⟨Z908,Z4138,Z908,Z908⟩,Z1770,Z2658,Z3708⟩⟩,⟨⟨⟨Z141,Z3946,Z141,Z141⟩,(R u85 Z1158 85),(R u37 Z1973 37),(R Z2883 u64 64)⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4013,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,Z1393,Z2218,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z767,Z4083,Z767,Z767⟩,(R u63 Z1566 63),Z2469,Z3524⟩,⟨⟨Z954,Z4157,Z954,Z954⟩,Z1809,Z2681,Z3764⟩⟩,⟨⟨⟨Z261,Z3963,Z261,Z261⟩,Z1197,Z2019,(R u121 Z2939 121)⟩,⟨⟨Z550,Z4031,Z550,Z550⟩,(R u21 Z1455 21),(R u110 (R u101 Z2310 101) 110),Z3319⟩,⟨⟨(R u12 Z789 12),Z4100,(R u12 Z789 12),(R u12 Z789 12)⟩,(R u92 Z1637 92),(R Z2592 u122 122),Z3602⟩,⟨Z1001,(R Z1843 u44 44),Z2700,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1014 u28 28),Z1852,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z288,Z3968,Z288,Z288⟩,Z1205,Z2028,(R u121 Z2944 121)⟩,⟨⟨Z557,Z4037,Z557,Z557⟩,(R u85 Z1487 85),(R u101 Z2322 101),Z3325⟩,⟨⟨(R u12 Z796 12),Z4107,(R u12 Z796 12),(R u12 Z796 12)⟩,(R u92 Z1650 92),Z2613,Z3616⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1065 85),(R u101 Z1896 101),Z2802⟩,⟨⟨Z402,Z3985,Z402,Z402⟩,(R u121 Z1265 121),Z2053,(R u121 Z3040 121)⟩,⟨⟨(R Z644 u5 5),(R Z4054 u106 106),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1526,(R u63 Z2388 63),Z3427⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4125,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1728,Z2647,Z3656⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3912,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1108 85),(R u110 (R u101 Z1939 101) 110),(R Z2854 u127 127)⟩,⟨⟨(R u12 Z462 12),Z4001,(R u12 Z462 12),(R u12 Z462 12)⟩,(R (R Z1362 u25 25) u28 28),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3186⟩,⟨⟨Z705,Z4071,Z705,Z705⟩,Z1546,(R Z2432 u127 127),Z3506⟩,⟨⟨Z927,Z4144,Z927,Z927⟩,Z1785,Z2663,Z3719⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3951,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u85 Z1170 85),(R u101 Z1988 101),Z2899⟩,⟨⟨(R u12 Z516 12),Z4020,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u92 Z1429 92),Z2254,Z3304⟩,⟨⟨Z774,Z4088,Z774,Z774⟩,Z1585,Z2486,Z3568⟩,⟨⟨Z971,Z4165,Z971,Z971⟩,Z1817,Z2686,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 Z1023 92),Z1867,Z2765⟩,⟨⟨Z331,Z3972,Z331,Z331⟩,Z1217,Z2034,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u12 Z567 12),Z4041,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1496,(R u110 Z2369 110),Z3331⟩,⟨⟨Z807,Z4111,Z807,Z807⟩,(R u37 (R u1 Z1666 1) 37),(R Z2619 u59 59),Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3899,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 (R Z1075 u69 69) 85),Z1905,(R u63 Z2811 63)⟩,⟨⟨Z406,Z3989,Z406,Z406⟩,(R u121 Z1277 121),Z2057,(R u92 Z3085 92)⟩,⟨⟨Z650,Z4058,Z650,Z650⟩,Z1532,(R u63 Z2392 63),Z3436⟩,⟨⟨Z883,Z4130,Z883,Z883⟩,Z1750,Z2651,Z3665⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3916,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1128,(R u37 Z1959 37),Z2865⟩,⟨⟨(R u12 Z472 12),Z4006,(R u12 Z472 12),(R u12 Z472 12)⟩,(R (R Z1366 u28 28) u59 59),Z2198,(R u110 Z3200 110)⟩,⟨⟨(R u110 Z717 110),Z4075,(R u110 Z717 110),(R u110 Z717 110)⟩,Z1554,(R (R Z2457 u44 44) u46 46),Z3512⟩,⟨⟨Z932,Z4149,Z932,Z932⟩,Z1796,Z2667,Z3756⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3955,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1187,(R u101 Z1998 101),Z2909⟩,⟨⟨(R u12 Z520 12),Z4024,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u92 Z1438 92),(R (R Z2271 u76 76) u106 106),Z3308⟩,⟨⟨(R u12 Z778 12),Z4092,(R u12 Z778 12),(R u12 Z778 12)⟩,(R Z1601 u127 127),(R Z2564 u49 49),Z3574⟩,⟨Z981,Z1830,Z2690,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 Z1035 92),(R u37 Z1873 37),Z2790⟩,⟨⟨Z336,Z3976,Z336,Z336⟩,Z1222,Z2045,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R (R (R u12 Z588 12) u28 28) u44 44),Z4045,(R (R (R u12 Z588 12) u28 28) u44 44),(R (R (R u12 Z588 12) u28 28) u44 44)⟩,Z1504,(R u110 (R Z2377 u106 106) 110),Z3339⟩,⟨⟨Z817,(R Z4116 u106 106),Z817,Z817⟩,(R u101 (R u65 Z1703 65) 101),Z2636,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3903,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1080 21),(R Z1931 u46 46),(R u63 Z2823 63)⟩,⟨⟨(R u65 Z437 65),Z3993,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1305,(R u121 Z2106 121),(R Z3099 u122 122)⟩,⟨⟨(R Z669 u69 69),Z4062,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1538,Z2409,Z3449⟩,⟨⟨Z898,Z4135,Z898,Z898⟩,(R Z1760 u106 106),Z2655,Z3680⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3943,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1133 21),(R u37 Z1970 37),(R Z2880 u64 64)⟩,⟨⟨Z484,Z4010,Z484,Z484⟩,(R u92 Z1372 92),Z2206,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z759,Z4080,Z759,Z759⟩,(R u63 Z1560 63),(R u110 Z2462 110),Z3519⟩,⟨⟨Z944,Z4154,Z944,Z944⟩,Z1800,Z2677,Z3761⟩⟩,⟨⟨⟨Z186,Z3959,Z186,Z186⟩,Z1193,Z2011,(R u121 Z2936 121)⟩,⟨⟨Z531,Z4028,Z531,Z531⟩,(R u92 (R Z1446 u76 76) 92),Z2276,(R Z3314 u127 127)⟩,⟨⟨(R u12 Z784 12),Z4097,(R u12 Z784 12),(R u12 Z784 12)⟩,(R (R Z1629 u28 28) u64 64),(R Z2588 u122 122),Z3579⟩,⟨Z989,(R Z1840 u44 44),Z2696,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1060 85),(R u101 Z1891 101),Z2794⟩,⟨⟨Z378,Z3981,Z378,Z378⟩,Z1228,Z2049,(R u121 Z3027 121)⟩,⟨⟨Z621,Z4050,Z621,Z621⟩,Z1514,Z2383,Z3395⟩,⟨⟨(R Z824 u76 76),(R Z4120 u106 106),(R Z824 u76 76),(R Z824 u76 76)⟩,Z1724,Z2643,Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3907 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1104 85),(R u101 Z1935 101),Z2839⟩,⟨⟨(R u65 Z450 65),Z3997,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 Z1328 92),(R (R (R Z2139 u41 41) u44 44) u46 46),(R Z3155 u127 127)⟩,⟨⟨(R Z693 u46 46),Z4067,(R Z693 u46 46),(R Z693 u46 46)⟩,Z1542,Z2417,Z3491⟩,⟨⟨Z920,Z4139,Z920,Z920⟩,Z1771,Z2659,Z3710⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3947,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1159 85),Z1983,(R Z2884 u64 64)⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4014,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,(R u92 Z1421 92),Z2219,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨Z769,Z4084,Z769,Z769⟩,(R u63 Z1569 63),Z2471,Z3525⟩,⟨⟨Z956,Z4158,Z956,Z956⟩,Z1810,Z2682,Z3783⟩⟩,⟨⟨⟨Z262,Z3964,Z262,Z262⟩,Z1199,Z2022,(R u121 Z2940 121)⟩,⟨⟨Z551,Z4032,Z551,Z551⟩,(R (R Z1470 u25 25) u61 61),(R u110 (R u101 Z2311 101) 110),Z3320⟩,⟨⟨(R u12 Z790 12),(R Z4103 u106 106),(R u12 Z790 12),(R u12 Z790 12)⟩,(R u92 Z1639 92),(R Z2593 u122 122),Z3603⟩,⟨Z1005,(R Z1844 u44 44),(R u37 (R u21 Z2710 21) 37),Z3830⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
