import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2526963 : Store4 := (node (node (node (node (node (lf 155653) (lf 385069) (lf 14832853149) (lf 3457393)) (node (lf 42333143965709) (lf 8855301943827497320592) (lf 66528037642313) (lf 10469531676)) (node (lf 118209782161559) (lf 106115691372719) (lf 8255135803) (lf 131952670539816)) (node (lf 35736342700049) (lf 7315497029) (lf 3473717) (lf 126458199326806))) (node (node (lf 4630585349) (lf 12685025453) (lf 14966972575) (lf 3391869)) (node (lf 82209907429036952849072136) (lf 105015642742935) (lf 68727060930661) (lf 10603749406)) (node (lf 87971199107220) (lf 106115557105825) (lf 3195139) (lf 105565330604086)) (node (lf 12953329809) (lf 14966972615) (lf 3547567) (lf 15436054630))) (node (node (lf 2617434119) (lf 11745419407) (lf 59930162274341) (lf 9664266256)) (node (lf 29139004497941) (lf 68723570860085) (lf 110620845065368920025317422) (lf 12215148598)) (node (lf 1286173) (lf 11953832472922519257092) (lf 3277079) (lf 12885721152)) (node (lf 1368103) (lf 1080978823360118928) (lf 3211609) (lf 1368103))) (node (node (lf 40133852209159) (lf 91880723694654925561987088) (lf 62129454243941) (lf 10201137176)) (node (lf 47832447000599) (lf 1564735) (lf 8892402629997261095088) (lf 16107462768)) (node (lf 86441664369572614550798358) (lf 4899528713) (lf 3375401) (lf 1925315)) (node (lf 6715398561535624495238) (lf 189121771929624) (lf 3408231) (lf 6715398561535624495238)))) (node (node (node (lf 1106053) (lf 1532077) (lf 14832738461) (lf 3391859)) (node (lf 112711552868493) (lf 3959873587) (lf 108807456308923179341512744) (lf 10469802012)) (node (lf 100615985488007) (lf 864796144299262110) (lf 1711436586065690684) (lf 12885426228)) (node (lf 106113677910169) (lf 14832771277) (lf 3424567) (lf 14362280022))) (node (node (lf 9463472261) (lf 8707709976289488437388) (lf 14966988961) (lf 3359103)) (node (lf 7674638256168252833928) (lf 12282282134) (lf 68726792429613) (lf 10604019742)) (node (lf 1269787) (lf 1153027620231151776) (lf 3293443) (lf 117659958689846)) (node (lf 417827) (lf 14966972559) (lf 3162443) (lf 1015915))) (node (node (lf 9597689991) (lf 1450033) (lf 13134568226422339960868) (lf 9664659472)) (node (lf 10268876947) (lf 68723839311925) (lf 62129856946281) (lf 1335363)) (node (lf 51129505521685) (lf 56630687899719) (lf 3293467) (lf 131954281152576)) (node (lf 56628540153895) (lf 1761367) (lf 3211615) (lf 56628540153895))) (node (node (lf 22541666230281) (lf 132503030849681) (lf 66528037642343) (lf 10201423896)) (node (lf 47830836371463) (lf 35738356211743) (lf 1007715) (lf 1335420)) (node (lf 122606218043535) (lf 1695949) (lf 3522857) (lf 1597560)) (node (lf 1384489) (lf 6376087635) (lf 3211625) (lf 1384489)))) (node (node (node (lf 1204359) (lf 1925307) (lf 6376054863) (lf 3408249)) (node (lf 43432789811215) (lf 1387141674136125460) (lf 1925227) (lf 10469965852)) (node (lf 6715326495144419672198) (lf 1441187619047702576) (lf 210014909087838) (lf 14362001460)) (node (lf 88521223381137) (lf 6376005711) (lf 3391803) (lf 1925220))) (node (node (lf 11074117765) (lf 4228243495) (lf 140752388325536) (lf 3473791)) (node (lf 82814444134824463330082835) (lf 94905178124558541550665754) (lf 131957302051020) (lf 131951999451166)) (node (lf 10404369013426366930962) (lf 581699) (lf 3457285) (lf 15772074038)) (node (lf 29140078370853) (lf 62127843418185) (lf 3293515) (lf 1015928))) (node (node (lf 11208351879) (lf 35737416605737) (lf 13208364209916567371814) (lf 10200834072)) (node (lf 10268876933) (lf 33538661785629) (lf 13577312605488510992432) (lf 14362632278)) (node (lf 8117288054694580748428) (lf 118211393151111) (lf 3522847) (lf 1597512)) (node (lf 88858040197222780681601030) (lf 14899929286) (lf 3195235) (lf 88858040197222780681601030))) (node (node (lf 84122371432583) (lf 132503030833297) (lf 66527500754985) (lf 10201563160)) (node (lf 87421443301523) (lf 4362592287) (lf 679987) (lf 11274838056)) (node (lf 1318945) (lf 1695939) (lf 3260715) (lf 819272)) (node (lf 10920940892388331929608) (lf 122060556427418) (lf 3260781) (lf 10920940892388331929608)))) (node (node (node (lf 1597587) (lf 4094042157) (lf 14967070935) (lf 3539321)) (node (lf 113810124955783) (lf 1499191) (lf 1007723) (lf 92369580261406)) (node (lf 10330320810210796666888) (lf 1441187618913386528) (lf 17248952513) (lf 1925172)) (node (lf 12953329821) (lf 7449731087) (lf 3375425) (lf 15435915366))) (node (node (lf 1105927) (lf 7449600047) (lf 106993846205060452603936802) (lf 92368640737296)) (node (lf 1220629) (lf 1548349) (lf 7584211023) (lf 11275624488)) (node (lf 102815008776339) (lf 1630403) (lf 3522823) (lf 12885450816)) (node (lf 55528894275589) (lf 14027448465) (lf 3227987) (lf 55528894275589))) (node (node (lf 13356032135) (lf 35737416572945) (lf 130857454854310) (lf 100065759117336)) (node (lf 30238247673875) (lf 106115557187741) (lf 141303419314353) (lf 1925155)) (node (lf 52229017165851) (lf 1035941177349128326) (lf 3162407) (lf 1597540)) (node (lf 127005875314855) (lf 8120885321) (lf 3424613) (lf 127005875314855))) (node (node (lf 92919001391241) (lf 132504104607889) (lf 62129454227497) (lf 92369446043676)) (node (lf 100615985504407) (lf 4228309023) (lf 8389615707) (lf 11275108392)) (node (lf 35736342749209) (lf 1925339) (lf 3178801) (lf 16107044936)) (node (lf 128104984289417) (lf 1567303803656044572) (lf 3309935) (lf 128104984289417))))) (node (node (node (node (lf 155655) (lf 368675) (lf 1810637) (lf 3482023)) (node (lf 86321394720901) (lf 3691421747) (lf 66528037642281) (lf 13087506460)) (node (lf 100615985488019) (lf 106115691372703) (lf 68727732019293) (lf 11275272232)) (node (lf 88521357631641) (lf 7315628109) (lf 3522869) (lf 14362173526))) (node (node (lf 2483200005) (lf 12684992677) (lf 122610245099679) (lf 3416479)) (node (lf 7674566190327676371080) (lf 104465886920854) (lf 68727060930637) (lf 13087522846)) (node (lf 84122707067016) (lf 141300197728433) (lf 3227907) (lf 12214362166)) (node (lf 1335331) (lf 16040714439) (lf 3227973) (lf 16108052592))) (node (node (lf 4764917767) (lf 16040452263) (lf 13134568226422340206660) (lf 117657408552976)) (node (lf 29139004465157) (lf 68723570860061) (lf 1080995317913600174) (lf 12885426211)) (node (lf 51129237069845) (lf 13758931077) (lf 3408153) (lf 126456722931776)) (node (lf 30239724216359) (lf 6107586579) (lf 3178845) (lf 30239724216359))) (node (node (lf 40134925950983) (lf 106114751783081) (lf 66527500755045) (lf 117657945423896)) (node (lf 30238650327059) (lf 35738356244535) (lf 9445818464107209818288) (lf 983075)) (node (lf 86441664369572614550798350) (lf 4899512329) (lf 3408169) (lf 16107044931)) (node (lf 8486322024707362447522) (lf 1794139) (lf 3424615) (lf 8486322024707362447522)))) (node (node (node (lf 1204357) (lf 1925293) (lf 1826911) (lf 3539315)) (node (lf 112710479093893) (lf 3691405331) (lf 132506789404841) (lf 126454307012636)) (node (lf 118208171532423) (lf 860289795624386718) (lf 1711436586065559612) (lf 548916)) (node (lf 10805829785) (lf 15906480325) (lf 3473719) (lf 14362312790))) (node (node (lf 10000343173) (lf 3288719399) (lf 17248805025) (lf 3383707)) (node (lf 1204243) (lf 104465886920854) (lf 68726792233005) (lf 126454441230366)) (node (lf 17044376608787) (lf 1153027620231053472) (lf 3326211) (lf 12214632502)) (node (lf 811043) (lf 16040714383) (lf 3195211) (lf 1925244))) (node (node (lf 10134560903) (lf 35737416622121) (lf 1892455) (lf 9664692240)) (node (lf 10537312403) (lf 35738221912093) (lf 62129856946225) (lf 589859)) (node (lf 51131384602653) (lf 56629748359175) (lf 3522845) (lf 12885884992)) (node (lf 56627600613383) (lf 52232641470487) (lf 3318163) (lf 56627600613383))) (node (node (lf 40133852274697) (lf 106114751766697) (lf 62129454243913) (lf 15771828248)) (node (lf 47832447049751) (lf 4362592311) (lf 1007699) (lf 11274715176)) (node (lf 8191075032088930599054) (lf 1679555) (lf 3162411) (lf 1015875)) (node (lf 26940786663461) (lf 6376087579) (lf 3260777) (lf 26940786663461)))) (node (node (node (lf 1335431) (lf 1053944579064430754) (lf 6376054815) (lf 3424633)) (node (lf 87420906365063) (lf 1387137825643986964) (lf 893035) (lf 10469998620)) (node (lf 7896026205551422750854) (lf 1441187619047702560) (lf 210014909087806) (lf 819252)) (node (lf 106113677893785) (lf 6375989319) (lf 3440955) (lf 16107044964))) (node (node (lf 13221601413) (lf 3154436111) (lf 140752388227232) (lf 3539327)) (node (lf 10134659219) (lf 12819341499) (lf 130307833036972) (lf 10604183582)) (node (lf 87421711769747) (lf 680003) (lf 3482023) (lf 131953610063926)) (node (lf 29139809902597) (lf 44535388905489) (lf 3342667) (lf 29139809902597))) (node (node (lf 13355835527) (lf 26941055115281) (lf 13208337187768711561254) (lf 10939990040)) (node (lf 10537312389) (lf 68723570810925) (lf 13577312605488242360368) (lf 1335396)) (node (lf 8117414155484147122316) (lf 127008023044231) (lf 3178789) (lf 14362001475)) (node (lf 88859811084653856798556166) (lf 122060220711062) (lf 3309923) (lf 88859811084653856798556166))) (node (node (lf 92919001325703) (lf 106114751733905) (lf 57731273269289) (lf 86871887822876)) (node (lf 100615582834835) (lf 4228341815) (lf 1666398938913718322) (lf 13087604776)) (node (lf 18144022470681) (lf 1794255) (lf 3309867) (lf 15435874376)) (node (lf 10920940892388331913224) (lf 1810525) (lf 3309933) (lf 10920940892388331913224)))) (node (node (node (lf 873787397950718084) (lf 7315267629) (lf 14967070879) (lf 3187075)) (node (lf 927837191354310790) (lf 1396149973036711974) (lf 1941739) (lf 10603626526)) (node (lf 84122774184073) (lf 141300197744829) (lf 17248944320) (lf 16107044916)) (node (lf 106113677861009) (lf 100949364644900102929432590) (lf 3408193) (lf 15772467302))) (node (node (lf 2617319431) (lf 91277957943850287122137102) (lf 59930430972003) (lf 9664102416)) (node (lf 15944596496403) (lf 35738222026805) (lf 7584210991) (lf 426019)) (node (lf 837756402579759250) (lf 1613893) (lf 3522833) (lf 13087801408)) (node (lf 88255274378863047984037892) (lf 16174948557) (lf 3277139) (lf 88255274378863047984037892))) (node (node (lf 7305658333200028598407) (lf 62126769446953) (lf 127558852591782) (lf 105563317338136)) (node (lf 17044108140551) (lf 106115557073053) (lf 132506789224625) (lf 1335403)) (node (lf 34636696870935) (lf 1035945575395639430) (lf 3211559) (lf 15436636262)) (node (lf 127004935774343) (lf 5839069209) (lf 3457381) (lf 127004935774343))) (node (node (lf 684626317392527492) (lf 7084346957107568115856) (lf 66527500738633) (lf 10469408796)) (node (lf 118208171548823) (lf 4228243487) (lf 8389615675) (lf 126455112319016)) (node (lf 35736342749201) (lf 1053962173398220994) (lf 3375413) (lf 983112)) (node (lf 792726454291169416) (lf 12839492372788972978204) (lf 3342703) (lf 792726454291169416))))) (node (node (node (node (lf 286739) (lf 10994736881380318609442) (lf 1810589) (lf 3539313)) (node (lf 95118293082253) (lf 3959857203) (lf 62129453998121) (lf 10469572636)) (node (lf 118208171532435) (lf 105015911309471) (lf 68726792364093) (lf 11275305000)) (node (lf 88521357631633) (lf 100344827939109294114897932) (lf 3359031) (lf 15772336214))) (node (node (lf 4630683653) (lf 12684992653) (lf 1004422578034032798) (lf 3441021)) (node (lf 7674638256168252850316) (lf 12752183462) (lf 68727060930605) (lf 10603790366)) (node (lf 87971199107208) (lf 869299194305052832) (lf 3252619) (lf 13087719478)) (node (lf 303139) (lf 13893165199) (lf 3293509) (lf 983147))) (node (node (lf 4765048839) (lf 16040583343) (lf 13134568226422340206628) (lf 9664495632)) (node (lf 10182728842672787832836) (lf 35738221977645) (lf 1076488969238724782) (lf 12886237248)) (node (lf 51129237069837) (lf 112163408068740) (lf 3424537) (lf 12885778496)) (node (lf 56628003282983) (lf 12470404365078690807826) (lf 3277149) (lf 56628003282983))) (node (node (lf 40133852209157) (lf 106114751783057) (lf 57731273498697) (lf 10201366552)) (node (lf 47832446984211) (lf 4362592315) (lf 9445818464106941382832) (lf 1335416)) (node (lf 86441664369572614550765582) (lf 745551) (lf 3424553) (lf 16107724912)) (node (lf 8486285992611741450374) (lf 6376104027) (lf 3457383) (lf 8486285992611741450374)))) (node (node (node (lf 1335429) (lf 1532079) (lf 6376087639) (lf 3252619)) (node (lf 17043571204103) (lf 33538661720085) (lf 15638249640) (lf 10469859356)) (node (lf 118209782210711) (lf 1581121) (lf 14020088513050138345532) (lf 1597492)) (node (lf 10805829777) (lf 13758931085) (lf 3506487) (lf 15435874404))) (node (node (lf 11074084997) (lf 4228259887) (lf 140752388325584) (lf 3408255)) (node (lf 1543675923) (lf 1531963) (lf 110016382146554406048989228) (lf 10604077086)) (node (lf 32437673631771) (lf 1153027620096835744) (lf 3350935) (lf 126456051843126)) (node (lf 1351843) (lf 8781650092566125265038) (lf 3244363) (lf 16107110512))) (node (node (lf 11208302727) (lf 26941189333009) (lf 61029808365607) (lf 85772107743256)) (node (lf 86321931657349) (lf 68723839311917) (lf 62129856913457) (lf 1335368)) (node (lf 85837127663781805736280084) (lf 56630151012359) (lf 3359007) (lf 12885917760)) (node (lf 56628540203047) (lf 12617996332616565440534) (lf 3342687) (lf 56628540203047))) (node (node (lf 40134926016521) (lf 106114751766673) (lf 62129454243881) (lf 131951596797976)) (node (lf 47832446984199) (lf 35738356146207) (lf 1007667) (lf 100066832859176)) (node (lf 8191210140627843104918) (lf 1794253) (lf 3195179) (lf 1597564)) (node (lf 10920940892388331929636) (lf 14967087323) (lf 3178861) (lf 10920940892388331929636)))) (node (node (node (lf 1597575) (lf 1417261) (lf 6375989279) (lf 3449251)) (node (lf 96217938927759) (lf 11363464594523139899412) (lf 909419) (lf 10603487262)) (node (lf 1253401) (lf 11806208975238779502624) (lf 210014908956734) (lf 15435874356)) (node (lf 10805813401) (lf 7449731143) (lf 3522875) (lf 983140))) (node (node (lf 11074183301) (lf 7449468967) (lf 140752254009504) (lf 83572547584016)) (node (lf 10403111059) (lf 12685107355) (lf 1957999) (lf 10604216350)) (node (lf 102815008792731) (lf 811075) (lf 3547567) (lf 12214796342)) (node (lf 55528894308389) (lf 62127843385361) (lf 3391821) (lf 55528894308389))) (node (node (lf 11208417415) (lf 62125695672361) (lf 13208364209916567142438) (lf 92369177608216)) (node (lf 1237015) (lf 68723570810909) (lf 13577312604388730732592) (lf 15435874339)) (node (lf 8117414157133615890572) (lf 1035945575865442498) (lf 3227941) (lf 14362894422)) (node (lf 88859811120685952352403462) (lf 14899929238) (lf 3342691) (lf 88859811120685952352403462))) (node (node (lf 84122371432581) (lf 132504104607913) (lf 66528037642341) (lf 10469269532)) (node (lf 118207768879251) (lf 4228341791) (lf 25233924200) (lf 11274879016)) (node (lf 18144022470673) (lf 1925327) (lf 3326251) (lf 876616)) (node (lf 97318121824393) (lf 68725718605853) (lf 3211631) (lf 97318121824393)))) (node (node (node (lf 1089541) (lf 7315234853) (lf 14967038159) (lf 3219847)) (node (lf 1187857) (lf 1396149973036711958) (lf 1958123) (lf 100066161770526)) (node (lf 88520954929289) (lf 106115691323553) (lf 3162371) (lf 983092)) (node (lf 10805780625) (lf 14027448519) (lf 3440961) (lf 131956831289446))) (node (node (lf 4764803079) (lf 11879702695) (lf 59930162520101) (lf 100065222246416)) (node (lf 29138736029715) (lf 68723839311931) (lf 7449927759) (lf 1335348)) (node (lf 981886983818403986) (lf 55530505183301) (lf 3522835) (lf 12885491776)) (node (lf 95119098552453) (lf 14027432081) (lf 3359063) (lf 95119098552453))) (node (node (lf 1122313) (lf 62125695639569) (lf 130857387475110) (lf 10201096216)) (node (lf 30238650343447) (lf 105565801365676) (lf 9445818464107210014928) (lf 1925283)) (node (lf 52228882915351) (lf 4899528773) (lf 3227943) (lf 1925187)) (node (lf 127005875364007) (lf 8120885273) (lf 3539301) (lf 127005875364007))) (node (node (lf 756683911430455428) (lf 8855301943827497320616) (lf 66527500738601) (lf 100066027552796)) (node (lf 100615582834823) (lf 96111964126363120197550110) (lf 1007707) (lf 11275165736)) (node (lf 35736342732825) (lf 1679437) (lf 3391797) (lf 1015880)) (node (lf 1044931881915957412) (lf 1810651) (lf 3375473) (lf 1044931881915957412))))) (node (node (node (node (lf 9518817198302440767492) (lf 1433773) (lf 14832738461) (lf 3359091)) (node (lf 112710479126669) (lf 3557187603) (lf 66527500509225) (lf 117658213859356)) (node (lf 118209782145171) (lf 105015642808479) (lf 1711436586065690716) (lf 12214255668)) (node (lf 10805829789) (lf 14027432133) (lf 3408183) (lf 131955757547606))) (node (node (lf 78582687194285503361908741) (lf 15906349229) (lf 14967087313) (lf 3539325)) (node (lf 7674638256168252850312) (lf 12752183446) (lf 68726792429645) (lf 117658348077086)) (node (lf 87971199090824) (lf 1153027620231151792) (lf 3260675) (lf 12214403126)) (node (lf 319523) (lf 16040845519) (lf 3342661) (lf 1925240))) (node (node (lf 79187223900077411688054791) (lf 16040452239) (lf 13134550210374361710628) (lf 15771762704)) (node (lf 86321931657363) (lf 35738221977629) (lf 1974385) (lf 1597475)) (node (lf 51131384569883) (lf 1630279) (lf 3522841) (lf 15772155968)) (node (lf 30239321546759) (lf 14765555860) (lf 3342685) (lf 30239321546759))) (node (node (lf 40134925950981) (lf 132504104607919) (lf 57731273498665) (lf 126454038577176)) (node (lf 30238650327047) (lf 35738356211759) (lf 9445818463007429755056) (lf 1015843)) (node (lf 88521357615255) (lf 12175328519692063703106) (lf 3457321) (lf 983107)) (node (lf 8486322024707295297670) (lf 6241869907) (lf 3178857) (lf 8486322024707295297670)))) (node (node (node (lf 1597573) (lf 1925295) (lf 6376087583) (lf 3375481)) (node (lf 25840603766799) (lf 1387141674136125476) (lf 16108036264) (lf 15771861020)) (node (lf 118209782145159) (lf 11806208975238779502624) (lf 8255299679) (lf 589876)) (node (lf 12953329823) (lf 1695823) (lf 3522871) (lf 876644))) (node (node (lf 13221568645) (lf 7449485359) (lf 122060556337312) (lf 3441023)) (node (lf 5570207763) (lf 4228358203) (lf 132507057627309) (lf 15771877406)) (node (lf 50029859676187) (lf 565315) (lf 3416479) (lf 12214689846)) (node (lf 1368227) (lf 1712209) (lf 3260747) (lf 16107143280))) (node (node (lf 13355786375) (lf 35737416622097) (lf 13208364209916567371846) (lf 86871619387416)) (node (lf 10537345173) (lf 68723839311901) (lf 13577312605488510992464) (lf 14362001443)) (node (lf 103914654638235) (lf 127008023109831) (lf 3490079) (lf 589891)) (node (lf 56628540137479) (lf 122609976533143) (lf 3514795) (lf 56628540137479))) (node (node (lf 40134926082057) (lf 132504104607917) (lf 66527500755017) (lf 10201530392)) (node (lf 84023517438318590189256710) (lf 4362592303) (lf 811059) (lf 105564391079976)) (node (lf 8191210140627843072142) (lf 1925325) (lf 3244331) (lf 14362001480)) (node (lf 10920940888539839889416) (lf 14967070875) (lf 3244397) (lf 10920940888539839889416)))) (node (node (node (lf 1335443) (lf 3288703013) (lf 12913148743045081579550) (lf 3473785)) (node (lf 113810124972175) (lf 1387141674136010772) (lf 876643) (lf 10940039198)) (node (lf 18143619768341) (lf 1441187619047604256) (lf 210014103650366) (lf 876596)) (node (lf 10805813393) (lf 7449862223) (lf 3211583) (lf 1015908))) (node (node (lf 13221666949) (lf 4228243471) (lf 6913040483) (lf 10939924496)) (node (lf 84672462880915) (lf 12819325083) (lf 7584211047) (lf 11274616867)) (node (lf 120407194837147) (lf 1614019) (lf 3383707) (lf 12214829110)) (node (lf 55528894341157) (lf 16174948559) (lf 3457359) (lf 55528894341157))) (node (node (lf 13355901063) (lf 35737416605713) (lf 130857454854342) (lf 10200973336)) (node (lf 17044108140563) (lf 68723570745373) (lf 132507191877809) (lf 15436374118)) (node (lf 1302559) (lf 963883583311200390) (lf 3309861) (lf 819267)) (node (lf 100616656707719) (lf 14430027926) (lf 3391845) (lf 100616656707719))) (node (node (lf 92919001325701) (lf 132503030800529) (lf 62129454227529) (lf 10940022812)) (node (lf 87421443301511) (lf 4228309039) (lf 1024123) (lf 117659019165736)) (node (lf 35736342749213) (lf 1794243) (lf 3457327) (lf 1925192)) (node (lf 128104984289447) (lf 68725718491165) (lf 3285391) (lf 128104984289447)))) (node (node (node (lf 1409359877) (lf 7315365933) (lf 14967038111) (lf 3375485)) (node (lf 82208726765350394861289480) (lf 1396146124410372118) (lf 1941613) (lf 105563719991326)) (node (lf 720660063086346376) (lf 141300197744817) (lf 3187075) (lf 1015860)) (node (lf 12953329817) (lf 14966989007) (lf 3522881) (lf 15436021862))) (node (node (lf 1543626759) (lf 12819226791) (lf 59930430971941) (lf 13087408144)) (node (lf 29139004465171) (lf 33539064504349) (lf 7449927727) (lf 12214255651)) (node (lf 981886983952621714) (lf 55530236715013) (lf 3178773) (lf 117660629778496)) (node (lf 94569074278532) (lf 16174948497) (lf 3178841) (lf 94569074278532))) (node (node (lf 40133315338247) (lf 62126769446929) (lf 1908841) (lf 13087473688)) (node (lf 30238247673863) (lf 103916332482716) (lf 9445818464107210014896) (lf 16107044899)) (node (lf 86440483642843358226989070) (lf 40136939708425) (lf 3309863) (lf 1597547)) (node (lf 127005875298439) (lf 8120770585) (lf 3359079) (lf 127005875298439))) (node (node (lf 15944059559941) (lf 8855234388183685070992) (lf 57731139051561) (lf 105563585773596)) (node (lf 118207768879239) (lf 106115691405495) (lf 1007675) (lf 15771959336)) (node (lf 35736342732817) (lf 6241787981) (lf 3424565) (lf 14362116182)) (node (lf 1044931881915957384) (lf 14832853149) (lf 3408241) (lf 1044931881915957384))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ece0bb82e90625 0xbe43dac4f70a29 0x1ee627585148f6f 0x16f22ebc6230bad) (w 0x13bc14f45bd8c56 0x18ac2c247bb88a6 0x1efe31186208f7b 0x81417b81c30535)) (q (w 0x14942a9856f0376 0x1c28e85230a3e 0x1f0625b85128aa7 0x5440aa82b5027d) (w 0x192412c8702827f 0xa723e1c07100e6 0x1f1e07587c58506 0x187c3e4c62b0c51))) (q (q (w 0x13dc209850b0a2a 0x3c407b801a8f97 0x1f3e3df85fe8f9b 0xa423e8c4cf0a0e) (w 0x62c09247d38182 0x1f5e0c481248fab 0x183a3ecc437089d 0x166a3edc6290c56)) (q (w 0x18742d547dd8c46 0x17c62fb85f08fbf 0x181e29b860709e5 0x166429b86290a29) (w 0x15fe30a857e8fc3 0x1a7a3f1c46909a5 0x1f96092819f0316 0xa6c3f3c7bd0af5)))) (q (q (q (w 0x1fae3ee857c8fd3 0xa4a3f6c4f70a21 0x7c14947e98fd2 0x1fc620f83d48fdf) (w 0x14523f9c4f70a25 0x1fde27b87f585d6 0xc5a3fcc62b0b31 0x1fee31485370b32)) (q (w 0x84a3fec7bd0b31 0x8cc14d47ff84d6 0x161414d4233846e 0x16161418292846f) (w 0x16c2400c62b0bf9 0x8141b385730b96 0x81429685749007 0x1fa614187e88aeb))) (q (q (w 0x20162be86230c21 0x145a403c4ef088d 0x188c2be4809896e 0x1b943b4801a9017) (w 0x19b423a86648ed3 0x1fe63fc8628901b 0x1c22407c7fb0a2d 0x67c39f4811833e)) (q (w 0x205630a86129027 0x206627a88178b3a 0x65408f481b862e 0x207e20f83d2903b) (w 0x14522efc62b0bbd 0x15cc102482189da 0x18a640086288ae7 0x2006159823f0615))))) (q (q (q (q (w 0x180427a85330c2d 0x1a8c00d45338fc6 0x3fc07a86a38d2e 0x1f3435347e381f6) (w 0x1f363f186d10eaa 0x1f8e0d782a90d81 0xc4a411c34f0edd 0x15fc31248258ffa)) (q (w 0x209e30a86248aff 0xc4a414c57f0a15 0x14bc2cd882b85d6 0x20b614182910afa) (w 0x1422417c4f70a15 0x1ef430f483189ee 0x13dc175850b0536 0x20d6175829a9067))) (q (q (w 0x209617588250535 0xc4c3eec7dd0c41 0x15f43118562906f 0x17d241cc1ed0afb) (w 0x130441dc3670fbe 0x18bc30a8588907b 0x20fe28a829b0b13 0x148a420c06d0c69)) (q (w 0x210e003856f0c1a 0x142a2b2c6150ac9 0xa3a422c52f0c42 0x13a422248478506) (w 0x8de29b82369093 0xa6a29bc4ef0535 0x14b4295484b8506 0x14b627b85068a57)))) (q (q (q (w 0xca2426c2eb1095 0x1284399484f85fe 0x1fac18948518e56 0x142242ac29110a7) (w 0xb2418c87dd8fba 0x2166252850890af 0x151a42dc4cb0a11 0x148c00345478a6a)) (q (w 0x8f419345238a4a 0x4d40b64525847e 0x1dc42508778826b 0x15a629a856882db) (w 0x160a2c7c5350b1d 0x210c10245358a6a 0x15be2b782049087 0x217637a81d90e4d))) (q (q (w 0xd9a42fc4e90885 0x180c30045ad8b5a 0x218609b83f08c03 0x1a431c4ed0fe9) (w 0x159a28ec51f0a3a 0x1884417451f8c06 0x20ac2cd852f8a5e 0x151630a85448acf)) (q (w 0x1ac2310c283053d 0x102c1ea482b85f2 0x214052486581aa 0x21a6276850a90cf) (w 0x2da435c2710149 0x21be065886d8266 0x49a286c4f70a19 0x214c147487182e2)))))) (q (q (q (q (q (w 0x21d6250850690e7 0x21de25282d30a11 0x17261b387df0b91 0x19fa3efc2b505b9) (w 0x18a4268487985aa 0x107c217487b8a22 0x21fe19d83c690fb 0x1452440c39d085d)) (q (w 0x2216209888385e2 0xa4c443c4ef0889 0x18542c185d91113 0x160e31386250b42) (w 0x1442120c2410135 0x4bc401488b896e 0x1854317412f825a 0x81c1048308911b))) (q (q (w 0x142441385d88613 0x224620e83d0911f 0x224e195819905bd 0x1da244ac10707ad) (w 0x13a42834897820e 0x1bc03486409133 0xb6416d82129137 0x12f425f880285b3)) (q (w 0x22761f9842c85b7 0x1eda44fc04d0249 0x12dc22748a18826 0xcb418082d89147) (w 0xb6442748a58656 0x229413782670426 0x229e25b84d0909f 0x1762454c4e9089d)))) (q (q (q (w 0x22342f145d98c2a 0x22ae2058432911b 0x10ca2f2c6030bc9 0x4043f148ad883e) (w 0xedc20e84328fc7 0x10641ff8430915f 0x8f407e81e49163 0x8f615282a7035e)) (q (w 0x1422459c08f025d 0x180c2ed48b58942 0x49401581208bb7 0xc041378212916f) (w 0x22e6194832d05fe 0x184a0eec1dd0549 0x146426f4613904e 0x209e17f821289bf))) (q (q (w 0x22ee24384710ee5 0x1a45ec4b708a1 0x77c154452b8a56 0x230604a816e917f) (w 0xa92461c2f10f95 0x127c27148c58486 0x232621b8450918f 0x44e00580090225)) (q (w 0x232e0e082e10545 0xc542cfc5a10b3d 0xb8415243158c66 0x233e1df80a8919b) (w 0x23461a4843708a5 0x178a1edc3db0ef5 0xa643f145e38c2a 0x81c10682de8c2b))))) (q (q (q (q (w 0x13dc18a88848fc7 0x16842a8431585e2 0x221627b88848aa3 0x1fee44282f10ff5) (w 0x234e24384830ef1 0x90246ac4130f69 0x6bc0f1405180a2 0x90624e84c483c7)) (q (w 0xd621aac33906a9 0xce41ab43598672 0xd1619b834486af 0x79a0f0c1af03c1) (w 0x6bc0f241e7835e 0xd6e19c835a83cb 0x12c2261c49d0985 0x126c25944b18936))) (q (q (w 0x6fe0d681be8967 0x742256c4930959 0x69c0ea41d1834e 0x74e0d381d283ab) (w 0xd021e2c3330789 0x12542604341865e 0x10e624b84388983 0x23420ddc1a50375)) (q (w 0x125416d44c588ca 0x154e0d2855285b7 0x1a294c529000d 0x149c00345218a42) (w 0x9e2988026800f 0x2c2023c539008d 0x15ac10240b18a7a 0x14c62b682048a4f)))) (q (q (q (w 0x8ea102c5710409 0x1644158423b8aee 0x14f62c982b08a73 0xd9a158c5950561) (w 0x16ac1b3456b8b52 0x15c62d783668adb 0xd9a2bbc5b106cd 0x16d41c243678b66)) (q (w 0xe6e2db839a870b 0xf122c8c5b90789 0x175421c43c58b76 0x16562e884388b27) (w 0x13ca21cc5d30871 0x182c27945a98c12 0x1536315854c89e7 0xe1229cc6230a71))) (q (q (w 0x188c2d443858c46 0x9e30180268b53 0xe6a11dc6030475 0x173c2a7439b8c06) (w 0x152e2d0854a8a9f 0x11a29dc5a10a75 0x168405840478b42 0xac62d082b08163)) (q (w 0x149a2acc61b0ab1 0x186c2b545278c36 0x148630e85208ad7 0x15b2298c61d0a61) (w 0x18742ca456d8c3a 0x155630685548b2b 0x168a2aec60d0ab9 0x18342c845a18c1a))))))) (q (q (q (q (q (q (w 0x168e2fb85ea8b23 0x812003c5f7000d 0x17dc2b842058bee 0x15262e585488ae3) (w 0x14a22d2c5cb0b49 0x172c2bb45298b96 0x16ae3b0801a8aef 0x6a1b8c3710035)) (q (w 0x1b1c00d4337866e 0x16c63af801a8b5f 0x6a19cc3390035 0xddc00d436b86d6) (w 0x16ce379801a86ef 0x6a2dac7590035 0x1cec00d45b78ea2 0x16ee3b6801a8b73))) (q (q (w 0x6a2e5c7650035 0x1c9400d45cf8eaa 0x174e3ad801a8ba3 0x6a2eac65f0035) (w 0x18fc00d45eb8e1a 0x6e341801a8bef 0xdea00cc01906f5 0x541bd400f801e)) (q (w 0xdee36e85aa802b 0x16c20d1c1a30b5d 0x6ac2c945ab8db6 0x10e60d584388b27) (w 0x16ca2cac1ab0b29 0x1b4c2da45af8d72 0x16ce36685b68b63 0x16ea2dac6c50b71)))) (q (q (q (w 0x1b842e545b98dd2 0x172e36885ce8b77 0x174a2e7c6c10ba1 0x194c2ea45d18dae) (w 0x175635e85ea8ba7 0x6a2f5c6370bed 0x6d4444401b8cee 0x180e40c83188bef)) (q (w 0xba43e387fd061d 0x18260da8448861f 0x182e0da8807051d 0x1a4a306c2f11035) (w 0x1dc230dc2c70592 0x210a30ec48708fa 0xa440d98287050a 0x175c3054623852e))) (q (q (w 0x643b4460b9016 0x18ae3d3800f002a 0x18de07e80f3066d 0x18fe07e80f30ed1) (w 0x14d42ec8887051d 0x128428486270c4a 0xa7232fc1b508f2 0xa7233bc2e901d6)) (q (w 0xbe445086330b1e 0x1f1a341c0eb0506 0x201414846b985f2 0xc4a360c28309ea) (w 0xb1c30146c7902e 0x1b1e36384f48dc3 0x3442d746f385e2 0xecc1c2470d8192))))) (q (q (q (q (w 0x129c1fb833d0102 0x1c6c25b87148103 0xece1418676870b 0x1cca392c8190f65) (w 0x1a9239dc72b08ea 0x1dc23a8c6a908f6 0x1c9a3aac4750902 0x1eba3acc72b08f6)) (q (w 0x19ea3adc79708ea 0x10b23afc2c9059e 0x11ec3894761876e 0x11ec3be47658e1e) (w 0x22cc0b2476d8f2e 0x1ff60b2809102c2 0x1162187c2c7061d 0x176c222480583b2))) (q (q (w 0x197c14784e90b02 0x201e25081b508f2 0xca4132826d104d 0x13b44034265865a) (w 0x201e15c865f8cbe 0x175c3df88990889 0x7140e58842902f 0x206e06c85228397)) (q (w 0x2da413c1c91191 0xa2c14e4887820a 0x120c23c87949113 0x226608683d488f3) (w 0x16d2459c4371145 0x234600780150032 0x145246bc1c7053d 0x37c40d48d985ea)))) (q (q (q (w 0x206e06e829c81bf 0x124c24c85090f51 0x237627b88b491b7 0x237e1c680330689) (w 0xb0c470c4fb0a15 0x2396250852c91c7 0x144a44bc10f112d 0x169a473c22d045e)) (q (w 0x11122d3c3410a56 0x13bc2294497892e 0x23ae116829a91d3 0x23b60d381a503dd) (w 0x2322021c04308a5 0x10a477c22f0456 0x125428840438082 0x124c24b48f18932))) (q (q (w 0x23ce1728312892f 0x10f6281843d0c0d 0xaaa281c85f0a11 0x102c1e9485f821a) (w 0x23463a388d091eb 0x35447ac34711e9 0xbb6176831691ef 0x12b247cc4ff0a25)) (q (w 0x130247dc5770be6 0xaf447948fd8bf6 0x3c00a85ca857b 0xf52479c7850032) (w 0x167c18948ff912e 0x240e3f083129203 0x241615581c103dd 0x1ef43e488630539)))))) (q (q (q (q (q (w 0x209c1ca845290c7 0xe560e4843708ce 0x20ba483c34707a5 0x1f741894837906e) (w 0x8de11b85608fbb 0x84a2a2c5450231 0xa72484c26f04ce 0x218a485c5990f7a)) (q (w 0x21c0aa486385d6 0x9a404a80a4921b 0xbb612782ec812b 0xcf619e84a70885) (w 0x243e17381cd0535 0x114a488c3870c55 0x14221a6c34d039e 0xf3c1ab49138592))) (q (q (w 0x1f421e7c0570742 0x21ea3e8c4b709ee 0x48243dc4b709ee 0x13c1ac49158202) (w 0xf541eb841d122f 0x246e07d87f09233 0x18b248ec10107a9 0x49a422c4f7108a)) (q (w 0xf5a48fc0cd00ea 0xe841ac49218202 0x24961eb83d51247 0x1bea493c7b50e09) (w 0x49a494c6f508de 0x1c02495c1210096 0x914462492d8902 0x231602a81e4848b)))) (q (q (q (w 0x222c314c629099d 0x43c1eb492f896e 0x24ce175829c9263 0x144a49ac4f70b51) (w 0x18b430f831110b6 0xb242d486070b36 0x13dc19a83330506 0x24d4308485b85d6)) (q (w 0x24de23e8446926b 0x1d3c23d893509e9 0x1c2c141876b0eae 0x1ed23b5c3350666) (w 0x107444049358816 0x22e045813e9103 0x1c8a09fc3d90e9d 0x14bc30847238ed6))) (q (q (w 0xee4219452f89ea 0x24e60c481208ed7 0xcd419781b5126d 0x24de30884f4865f) (w 0x11ec3a7493b8bae 0x14d42ee493d8eae 0xf541d083d6927f 0x206e141881a9283)) (q (w 0xc4a4a1c2770151 0xbe440d49459216 0x1c8e3918766928f 0x25261e8805707a9) (w 0x16321a8c35107a5 0x1541eb454f8a9e 0x252e14182908b1b 0xa424a6c2c70521))))) (q (q (q (q (w 0x4fc3b3494f85aa 0x5842a7829c827f 0x4fe09f87528a9f 0xc4a4a8c40b0f6d) (w 0x183c27a495382f2 0xd4607f835092ab 0x10ca448c34f1121 0xb3442c4957833e)) (q (w 0x2566141893290b3 0xa3a230c4611165 0x7a424648b38592 0x257617c87cc92b7) (w 0x18324afc35907a1 0x344091496182f6 0xaa40ec891892c7 0x1d9a4b2c7230202))) (q (q (w 0xb1c379493d927a 0x65439c868112cf 0x1a063b38171033e 0x1bc434089650249) (w 0x13d430885d7065e 0x40449e87570ece 0x4fc391891b0d42 0xcbe0ec82a8827f)) (q (w 0x48a09fc13f0e15 0x248201bc02f006e 0x66c03e4681809e 0xdc09181210d02) (w 0x66e1678602806f 0xcc619a83311145 0x98c3ff46a18ec6 0xe0c1f283668de3)))) (q (q (q (w 0xbcc17b88028e73 0x5400c85d28eaf 0x4f23b1c66b001e 0x14ac39c413d856e) (w 0x142c14885090046 0xa40fd42b7851e 0xac0fd40298062 0x4f40b54031806a)) (q (w 0x4f6169850a806b 0x155407688d70375 0x1ce62b9856f0a52 0x836103820d05b9) (w 0xb760d281a91165 0x1ffe35d82c910a6 0x1b2a429c3d90d95 0x22ce32888a387be))) (q (q (w 0x24f628f861709e9 0x1bca451c8a30dc5 0x214c371496582ee 0x25a60bb831290a7) (w 0x29e1df819d014d 0x1b2a4b5c6810249 0x1ef44aa496d890e 0x25be23d86ca92ab)) (q (w 0x25c636f84810d95 0x3c00a80190345 0x25d60cf832a92e7 0x22f60d581a71179) (w 0x25de07a80770345 0x33c14a82d50ce9 0x1aec0d281a90172 0xb7616e86ba852b)))))))) (q (q (q (q (q (q (q (w 0x1afa4bcc48309e9 0x2e443f497b853e 0x25f6405893690ff 0xc4a4bfc39f0869) (w 0x3240d1498185e2 0x7641ac498381a2 0x1dc09343a18742 0x1b6636c8972930b)) (q (w 0x69c06a810112f5 0x25ce42986cf0352 0x1b8a4bdc101065d 0x246c34a496d92da) (w 0xbc420f8694930f 0x214c48e86ce9313 0x26361df84329317 0xf142f8896f0959))) (q (q (w 0x1424303838307ce 0x6a427b882f09ea 0x214c10181ab000a 0x15ec35d82c9098e) (w 0x14d4313880b0c22 0x1637386e305ba 0x19d40cc89730241 0x6ae35d86e705aa)) (q (w 0x554101c8df078d 0x100c1fe86d88be3 0x10641dd86d88ceb 0x1b3c4578431086a) (w 0x1b3c457867510a6 0x67c459467590a6 0x1436186e30cea 0x144b884f4800b)))) (q (q (q (w 0x6ac36140058dc6 0x14d416e828f052a 0x6a400286190b1e 0x22cc37386bb034a) (w 0xae42f840058dc6 0xa56446888a8357 0x1b542058469117a 0x1b3c36f897b1316)) (q (w 0x1b9c27b86e310a6 0x1b8c45980050a32 0x49c07f89768ceb 0x1b6642986cf0242) (w 0x2e43f482f9130d 0x228c328819f0db2 0x214c36781a5034e 0x19d635d86750d7e))) (q (q (w 0x202c16ec2dd0dcd 0xb7236cc9730b0e 0x19d436182dd8af6 0xf541d082a88dbf) (w 0x1a0403b81a3112a 0x1ef441a86bf0246 0x6a40d386d90dbe 0x19d436188530d9e)) (q (w 0x1b9c4c487b48347 0x1b0c3e483d50816 0x1b9a1d0c8530d9e 0x1a5417881790ffe) (w 0xe8441a86bf021a 0x68c32882dd0f7a 0x1b3c0d481a70172 0x69e33a86c310a6))))) (q (q (q (q (w 0xd4c365846f0da9 0x260c37188530d9e 0x202c30884f507ae 0x68c36c88530d9e) (w 0x69c14988a30ca2 0x19d436181a9034a 0x1ada0d1c6e30d76 0x22ca0d3c1a312da)) (q (w 0x13d430c858f12e6 0x47c45942dd8dc6 0x214c36783d50856 0x2e42b488ed00ba) (w 0x13d430c85350526 0x1b8c0d186b7000a 0xb740d286bb0352 0x4fc32e4005834e))) (q (q (w 0x68e19a8438827f 0x16520d2c3350b25 0x118c46441a7866a 0xb760bb830e8353) (w 0x209a176c17b05d9 0x40401b430f88ce 0xe8645d8928806f 0x10ae44d88410cc1)) (q (w 0xabc05680431085 0x7b4149828f045a 0x15a429a884b053e 0x140e482830b1e) (w 0x7b410c828e8873 0xa0c2b485350872 0x8dc0f644398392 0x72423388ef0472)))) (q (q (q (w 0x2b42944237861e 0x111c14f80250086 0x202c2eb87bd0526 0x1c8c14185630ac2) (w 0x119c0da84370532 0x10e2012c0050392 0x1c8c14185350fde 0xe041a040438532)) (q (w 0x111c222802106be 0x940f780430bba 0x119c22985730b4a 0xa0c11b84370392) (w 0x141878495036a 0x14041e184f2804b 0x16b42d08340846f 0x8dc2d343418702))) (q (q (w 0xe0410d80250682 0x1774223844506be 0xe5414c87230086 0xf40f6830f092a) (w 0x724233845303de 0xa4a01ec005086e 0x24fc22342378372 0x14dc228430f8526)) (q (w 0x8b6117822d0683 0x1de21afc19f024d 0xe063aa879308f6 0x17aa1cac8491169) (w 0x191c00a800f0032 0x111e4bf84308873 0x114e115823509a5 0xf12280c5d70bed)))))) (q (q (q (q (q (w 0x242c18843e987d2 0x3ba29bc2eb0506 0x3be14e829b0082 0x164e025804f07a5) (w 0x1edc2cac7db09e9 0x4be002812e8b43 0x188a16dc00505b5 0x140e545a5800a)) (q (w 0x1476002851c8397 0x1482003c005000d 0x142954521800a 0x148e00285228a57) (w 0x15ca294c0050a51 0x143fe4573800a 0x15d600285748b4f 0x149a2b7c0050add))) (q (q (w 0x142984527800a 0x81600282048a63 0x37a2eec0051005 0x143ab40df800a) (w 0xade00282b68bef 0x254a002c0050e71 0x3343b4462385e2 0x157c0e94651818e)) (q (w 0xfc0b1465d8a52 0x904270403f82c2 0x19d6480863282c3 0x155e0dd85290aad) (w 0x7462b7855d03a1 0x7f234ac10707a9 0x10d235bc1ff005a 0x164c08f46bb833e)))) (q (q (q (w 0x170c1fc46bf81fe 0x8c2ab46c38ad6 0x133a2abc28f0522 0x1f2425c85110722) (w 0x1b2e30b86010c1e 0xa72367c22f0981 0x1bfa070c28301c2 0x11d423e87a304ea)) (q (w 0x1ddc1ef87628dab 0xc2a36fc91d0db3 0xa7406a83d5083e 0xa0c27a86190b1e) (w 0xb84108820f0e62 0xdd41b786de8dc7 0x183c3e4893506f2 0x1b7e17086e309ea))) (q (q (w 0x142c371c2d50d1d 0x18b41f984050f7e 0x109427b88d50862 0xde41ba83030d5e) (w 0xd5a373c78505c2 0x3543ea845d009e 0xa7435781c10cd6 0x163c3e3884b01c2)) (q (w 0x1cc414184f50c32 0x127436f87850dce 0x1e9c18e82e106ea 0x1e42070c31f0f56) (w 0x3863d380e10daa 0x1b5618188d50d5d 0x115a36fc1b503e5 0x1b9e24e845900b2))))) (q (q (q (q (w 0x1c6239cc3df0eed 0x40415440e181c2 0x1f560da87908eaf 0x24ac05c81c90fd2) (w 0x1a041ec87848fb7 0x1cc407e8777024a 0xa723edc2e10fb6 0x1cc414187e992aa)) (q (w 0x49423480d501fa 0x1bfc13a80730f46 0x1e6c18e82e10fb6 0xa423edc71901c2) (w 0x48405c80c70dc6 0x163c29a829d01aa 0xa0c3d584f50c32 0x482371c79b08d2))) (q (q (w 0x1cc43f7c0f30192 0xb8413a87a30dc6 0xdec38c80e1063a 0x2cc09346e38fb6) (w 0x7c402e80b3824a 0x724425858b0a3e 0x1bfc23887ef0e62 0x9243ed837b0dc6)) (q (w 0x3843cd831d05c2 0x1dda371c7a70e32 0x1ff63d387db87b2 0x22dc08087ff8f0a) (w 0x49a401c31d0dc6 0xc7403b882781a2 0x1f540f648418dc6 0x162c28f87a708e2)))) (q (q (q (w 0x210437f81c9053a 0x35440187310506 0xb8412486e3116e 0x1c64070879b063a) (w 0x72441c829281c3 0x72442546e38506 0x200e27b87c08fab 0x1b6241cc81509e9)) (q (w 0xdbc1ba837901c2 0x1ed420782da81c3 0x3843d346d98a26 0x49407f837a81c3) (w 0x241c22a48418166 0x214e25285dc9087 0x210609380d11081 0x1dda446c1c903e1))) (q (q (w 0x1c6244dc6ff00de 0x228e23381f3036a 0x1cc438c81b50dc5 0x49409381010172) (w 0x17444d866b033e 0x1e4437f84670492 0x1b8c49e88a28dc7 0x23cc37f84670492)) (q (w 0x1e441b7837506f2 0xbcc10f80248dc7 0x202c14187d5051e 0x11142b085df0f7a) (w 0x10dc0da85630bae 0x2314153402588ce 0x1b8c3d3421f854a 0x226e068835e8dc7))))))) (q (q (q (q (q (q (w 0x1b8e3d387db0dc5 0x12dc12483b50a65 0xdd413984390eee 0x9d43d1836f06f2) (w 0x1dda139c7a70dc6 0x9d43d1827308d6 0x1ce43d342738dc6 0x14ce0d084348873)) (q (w 0xdd41b784390ec5 0xdd41ab436f86f2 0x9fc26d845886f3 0x1dc03a843303c2) (w 0xf3c08080f50672 0xc8c19081270242 0x83c36e849d0416 0x9cc3cd837906de))) (q (q (w 0x9fc26c84588647 0x1dc03a810103c2 0x82c09381210652 0xdbc070820f093a) (w 0xdba070c2730f36 0x3d419c427f833e 0x1b74191812101c2 0x3861bc827f06de)) (q (w 0x210401580c90671 0xdbc36e827f01c2 0xd4c3ff402b86f2 0xae139879b0056) (w 0x7dc080805503c1 0x1e1422e845707ae 0xdbc107849d0ffa 0xae01582730f36)))) (q (q (q (w 0x183202ac055113d 0x101434780e182ee 0x67426c84db086a 0x83c105827b04fa) (w 0x117c01587470492 0xa040ce884083ef 0x1abc0fb81f90916 0x1ddc1ec87851236)) (q (w 0x19ac015820f0416 0xf241ab41f78e72 0x11ec0cd41f986ea 0x65434787910f56) (w 0x1e14420877702e2 0x1d1c12481f503f2 0x116439c866b0056 0x12740fb84570dce))) (q (q (w 0x7e62ca87b48337 0x102c24382f10f56 0x246c48e87770d5e 0x66c37f81e106ae) (w 0x7dc22c86e708ae 0x1d1c1ba820f093a 0x66e39c866b0056 0x1e9a0f0c7db0f09)) (q (w 0x404092419b8336 0x1abc0bc860c83ef 0xac3a38249083e 0x9ee24e880484e7) (w 0x163c3e488210535 0x1eaa13ec6190c1e 0xbac3a3427f8592 0x40415142818056))))) (q (q (q (q (w 0xb8414087310537 0xac3a382490622 0xd5e23787768647 0x5e435782731131) (w 0xc8c140866b0e62 0x180c30c859f0622 0x92413f835709ea 0x1d1c38c819b0f36)) (q (w 0xc420f0c1e10056 0x7843d342738fd6 0x724474883483c3 0x183c2ef86190b1e) (w 0x102c44186ae8503 0x9f2191c91d1236 0x245c08f427d91ea 0x4040f3437587ae))) (q (q (w 0x1e1202ac12500aa 0x1643bb83d91262 0x66c10781e503c6 0x1b8438c41e383c2) (w 0x1540b881950d1e 0x83c23783d90f0a 0x1d1c0cd879b0492 0x7d439c866b0056)) (q (w 0xae3bb81e103c6 0x1e9a02ac0590b19 0x2b42ab402b8056 0xa0c3ea8291053a) (w 0x213442c88b5039e 0x14d42c784f70592 0x200c31687bf0c66 0x704426405985d6)))) (q (q (q (w 0x127413d84590e62 0x82c44983268337 0x4820f0c02b0422 0xec426a41e3819e) (w 0x7d60da828e83cf 0xd62105c5891005 0xa14147405380a6 0x846202887c841f)) (q (w 0x21ba13dc5270bd9 0xb9447c41038206 0xe4425c84d286f3 0x15bc0e385228723) (w 0x13e41f285068763 0x13ec16085088873 0x86610c85dc89b3 0x17c227dc4f71115))) (q (q (w 0xa1429c458d81a6 0x1836298855a8bdb 0x128c283837f099d 0x185c30086110f7e) (w 0x183630681d286ff 0x1f02335c3030655 0xb8436a468f9152 0x107c3db86ae8dab)) (q (w 0x3241b746dd8816 0x1b8e01783c68dc3 0x1e121bdc6e106f5 0x1f241b787fd0646) (w 0x1e9c27a84f70c1e 0x1b0a191c7ab0e8e 0xc4c1cb83e50292 0xbac3fb86c10a26)))))) (q (q (q (q (q (w 0x20bc1c183230e62 0x1eac27b82c90a12 0x183c2cf87bf0f92 0x1d1c27a86190c22) (w 0x1e9c38c875d0922 0x1e8c45a87908647 0x78419285190572 0x13dc0cf802b0daa)) (q (w 0x183c3e486110f7e 0xdbc3d387ab09ea 0x484340837a83c3 0x1e140808125116e) (w 0x7861b7819f03c2 0x3ec14e82f90d5d 0x1b741ea836f01aa 0x1cc414187fd0f0a))) (q (q (w 0x183c2c787c903c2 0xc8c3d584f50c32 0x138a0f0c7a70e32 0x121c3bb4323877e) (w 0x1e9a192c1e10f4e 0x1e8a1abc1e106ae 0x12743bb848109be 0x117c3d3802b0936)) (q (w 0x5ec4c0437b83c2 0xefc357864704fe 0x16643d184e11236 0x66c3bb87bd0902) (w 0x126c24e87fd0f0a 0xd5c3cd836f0056 0x78422f83250dfe 0xdec3a387190f4e)))) (q (q (q (w 0x66e27484508057 0x11420f0c4b71116 0xa3a13fc2310472 0x14d4188884b03d6) (w 0x1502192c59f0b1e 0x7ba077c0ef000e 0x10e0da84370086 0xfea1abc19303c5)) (q (w 0x7521b7c5710b8a 0xdee0f781f30456 0x23221fdc2eb0a25 0x232c404449183d6) (w 0x77c22d449b83c2 0xc040d78212893b 0xac15382a905fe 0xdee2ad837a89bf))) (q (q (w 0x7ca270c4ff11b1 0x12ec28b44e98436 0xa0c0d885528a83 0x24c02d4553836a) (w 0x13fc157851480b7 0x68e0d186068c8f 0x19ca107c2c1041d 0xb4414b46af8316)) (q (w 0xa1430346d58362 0x1b76143852a8c0f 0x180a22ac1c908a9 0x12dc0d1460382fe) (w 0x8740f941a38a1e 0x39607288888a1f 0xb62109c02b0425 0xac45242d98056))))) (q (q (q (q (w 0x1b9e01588b88dc3 0x992007c02b001d 0xac00a42658056 0x660158018802b) (w 0x213a37fc02b1211 0xac37847198056 0x1bc607885b88057 0x1cc60cf818f0c9d)) (q (w 0x19aa39cc00f0ba9 0x4ac058466b84ea 0x4ae0d0898c8163 0x1d1e0cc818f0ce5) (w 0x1ce600c80150e71 0x16be00780190b5d 0x5ba3aec4370889 0xd607b8099006a))) (q (q (w 0xc4204cc4ed051d 0x1dde1478557042e 0x1e160ce83bf1285 0x1122357c1950d5d) (w 0x65433f44498942 0xc141094791833e 0xa1c0584305860e 0xb140db828e8163)) (q (w 0xc1e00a85ae858b 0x74a2d7c2ff0425 0x76415242318462 0x16be18085ae8f37) (w 0xa3a3d1c4bb0a25 0x1b3c18847a7843a 0x146438c47ab8a26 0xc1409a82128e33)))) (q (q (q (w 0x1f0628c874c826b 0x13423edc8e70621 0x62c09047eb8976 0x3dc3b447fd81f2) (w 0xffc31547ff81e2 0xee41de862a87ff 0x20d61df8434900b 0x22a2420c4210c55)) (q (w 0x3c42e7484f896e 0x21be0c0864090b3 0x214a3f5c8e70fd5 0x8d428948538946) (w 0xffe20383fe846b 0x1bc23edc2ef0fb5 0x3dc42c46f181ee 0x9ee13d84ac90b3))) (q (q (w 0x10d2441c3b70c55 0x178426248898776 0x3cc07e85b2898b 0x224e09b81508bc3) (w 0x87a2a9c1b30aa5 0x169210fc2a50a4a 0x233441045258daa 0x1b5623f87948b4b)) (q (w 0x227e3ca84770f59 0x782451c8d30de9 0x16ca0f0c5df0f92 0x229600c800f002a) (w 0x176c3aec4670eb9 0x20863fc88209153 0x145428882e505b5 0x22e607c81249167))))))))) (q (q (q (q (q (q (q (q (w 0x215245dc1b1051d 0x9cc14848219042 0x1da245ec28305d6 0x3e442c407180e2) (w 0x8460c3821090b3 0x229a3c2c0790f09 0x11c444648a788d2 0x1c660cc8718911b)) (q (w 0xd2058c0bf0161 0x124c42940118022 0x8b60e6822c806b 0x169a01ec1b50079) (w 0xdcc00845a782ea 0x214e45485808023 0xf62ef851f0079 0x4d228fc41b1081))) (q (q (w 0xc4a09ac3051182 0x187437a48219042 0x210423d86f89083 0x24b445146f98c3a) (w 0x102c44e484191a6 0x19942318666913b 0x11ec23187729147 0x1dc4237878c9153)) (q (w 0x202c28048a99152 0x23061dc842e8a03 0xa9a462c3db0cdd 0x25c0b748c985c2) (w 0xf6433048cb8842 0xafc1688572919b 0x23661c3834485a3 0xa4246fc2f11041)))) (q (q (q (w 0xf741ed48e9850a 0x23b619d860a87b7 0x121bdc52106f5 0x1c8c14181b50362) (w 0xbc05140058532 0x312051c3450066 0x31609f851d0a7e 0x147617b81c31095)) (q (w 0x235a29fc0f3065d 0xf2c0d148d781da 0x13fc47c829d0a2a 0x1f242a9852905e6) (w 0xa5a0d1c28311ae 0x23f21e5c60b10fe 0x30c294487f8aea 0x15f414b48d7817e))) (q (q (w 0x48402e80b903e6 0x235c16841f3824a 0x9ce13981f485a3 0x8da2bec28303e9) (w 0x1ac3bd48d78186 0x824185406b8c92 0xcec3044207840e 0x2406060894a91fb)) (q (w 0xb72466c3dd1199 0x90427142dd84b2 0x15a40e48042920f 0x6a2021c1b5092e) (w 0x84a0d4c75d03d6 0x12dc0d441eb84d2 0x177c30885d7114e 0x6a630b86010c1e))))) (q (q (q (q (w 0xc62134c1c903c1 0x1302128c2cb04a2 0x13ac3dc85110472 0x52c0a486c08473) (w 0xb2e01180c48297 0x1cf224bc0bf0d81 0x1a22275c74108f6 0x11d43a0451188f6)) (q (w 0xf64387475d8e92 0x229e1ec87268f73 0x1dca484c3d90de9 0x674217490b87b2) (w 0x42608482aa922f 0x218a494c2c712d1 0x1dc2431c41301d6 0xbbc188492d87b2))) (q (q (w 0x4260ef8108926b 0x77e369847b0d99 0x16ca056c0ad0189 0x24f6093892b005e) (w 0x6e429882bb051d 0xb140e9865d0ab6 0x212c072829d01da 0x3b6141858f0a6a)) (q (w 0x13d2162c2c90fb9 0x244c3a2455b8c26 0x1a042d546138e2e 0xb8420585168b57) (w 0x49232ec2a307aa 0x16ae08088b70b56 0x205427a84870ee9 0xf5420588f10c5e)))) (q (q (q (w 0x250e494868c91e3 0x23c63d2810111e1 0x6542cf89430e89 0x1ab41708633033e) (w 0x246c151865d0b56 0x40424a81d90a7e 0x24a43fc85128b57 0x654356868d05e2)) (q (w 0x1ab624a84990316 0x1fe608089190249 0x1fe40cf86ad0e89 0x1c5c47886fd0b56) (w 0xf7c3ba45ab8e5e 0x1e0c2d586690f4a 0x5e417882c48b57 0xec60e183b0858b))) (q (q (w 0x148c2d683f50189 0x4b429c40c5827e 0x144c26589128a73 0x15ec29a87c90c4e) (w 0x13dc1418291117a 0x1bf621088c08d5b 0x4ea335c5190cd5 0x59c05a82b5029e)) (q (w 0x59e4a48358829f 0x7fa15ac3df0edd 0x138a03dc6b700f6 0x72c0f846b78746) (w 0x230617d87a28397 0x23c61ce801506b1 0x24023b5c41d0ed5 0x1244222490185aa)))))) (q (q (q (q (q (w 0x18b431785d70bc6 0x10dc27d84b710f6 0xc0c15344918942 0x22ee16988ba90f7) (w 0x7e24a1c33907a1 0x24ec28149538816 0x16ca41cc8390c4a 0xb5432f493b890e)) (q (w 0x25b6164831092d3 0xca24b7c1bd03f5 0x19aa194c19905b2 0xe1c0b0466b831e) (w 0xbac2e7416186d2 0x5c14dc2e10536 0x25c60d78013001a 0x165627b85950a25))) (q (q (w 0x116425a897103be 0x77e36b86e9035e 0x77c4b8c3d90da1 0x4c00685b30b6a) (w 0xb2435e41df802e 0x344b885b292e7 0x1b0a4b8c0170026 0x1ecc20789778706)) (q (w 0x173c3e6882f0a12 0x24741ea859f0f7e 0x102c1cb86190c22 0x13dc2ca81f909ea) (w 0xf2436d86c912e6 0x1ba40098017001a 0x4c00b800d0b6a 0x5c2da81af0536)))) (q (q (q (w 0x105a14dc013001a 0xa6c4b845c98b92 0x14320efc1df08be 0x16ca14dc3c707e6) (w 0x3400b87b387b2 0xf5a4bdc6e50026 0x248e080891d1246 0xa6e19d84410535)) (q (w 0xf14003834d0ae1 0x1b2421e83e7015e 0x20bc2ef84370db6 0xcf40dc829b1072) (w 0x14d42eb87bf108e 0x1864308860f0172 0x1ba44b984f50d82 0x112c49185cf0506))) (q (q (w 0x5c00685cb0b6a 0x77c23184370026 0x1e35e86d30d9a 0x2be238828109e9) (w 0xbac057827d09e9 0x25ec00340af8392 0x1722003c6530dca 0xe4c2ee41b9897a)) (q (w 0x9f61d2816e83bf 0x2e4067894f0035 0xa06009800d002e 0x3434b87cd0fe1) (w 0x4821a6c3c90ca6 0x14d414e828101aa 0x11bc27a86190b1e 0xd340cf82f90d9a))))) (q (q (q (q (w 0x1ba414180070ca6 0xd361ce83588503 0xa06372828112e1 0x1da21c9c4670921) (w 0x173c30a86d10f66 0x4c00680170502 0xa72140c6bd0ca6 0xbcc47c43e792ba)) (q (w 0x18443df852c887b 0x15ec01e85808883 0x10141e3403d8506 0x12461c4843088c7) (w 0x1da42b8c3df0b65 0x1af61fe84308d2f 0x10644af46c98832 0x14b21b9c3730da7))) (q (q (w 0x128441c46db893e 0x1da424086cc8dcb 0x1ece0098017001a 0x1fa2146c28d0891) (w 0x3542e7828305f2 0x246c35183d5123a 0x102c2d086a28fd3 0x18542e787e91236)) (q (w 0x1ecc2ea86530dd2 0x343b4897b0b96 0x1da42b88013002e 0x15c60098017001a) (w 0x1652374c0fb103d 0x25123d9c469096e 0xf423f4c2830592 0xf5c08a8111083e)))) (q (q (q (w 0x12040fc85b88fe3 0xdc41b5862b0b66 0x207e205857106ee 0x4043e682f90b9d) (w 0xce41eb47cd8792 0x174a3e6c7cd0ae2 0x15c42db48f987be 0x115c12184c28b6f)) (q (w 0x1fc42e9424388b6 0x130e2b883390f9a 0xce41b8848f0485 0x130c0ec84c70ae2) (w 0x102c3f685b8891f 0x13d430787c907a2 0x12d422f87690987 0xdc4121848f08ba))) (q (q (w 0x90e26385710672 0x12dc2b883390985 0x90e12185d108d2 0x18aa134c46d04d1) (w 0xdac1bb83710486 0x11d40fc42438ae2 0xf44121881e88bb 0x13d2121c5710672)) (q (w 0x6dc04c44418882 0x177204cc87705a6 0xfd416182d70fd6 0xf6447942c387ee) (w 0xddc1b583710486 0x90e2db87690ae2 0x46210818b0021 0x25221b8c41d1291))))))) (q (q (q (q (q (q (w 0x5ec3fd448f8832 0xe4425c87ec8987 0xd416b85088723 0xefc29945718aea) (w 0x143c28445338a32 0x22d2129c2d704a6 0x13dc29686cb0586 0x1f2430887bf0942)) (q (w 0xb0e30b86010c1e 0xb5e07980fd0b95 0x143e03980770b95 0x202c3df886903e9) (w 0x9640bd83188b6f 0x1f360e486208ba3 0x21ca211c42307a9 0x96c4b647eb8592))) (q (q (w 0xff420188f08fe3 0x3a3fdc4310866 0xf52204c4090802 0x12c0ff481f8832) (w 0x122c1a981db07ae 0x21a6201888883b7 0x21ce06082d5052d 0x5521d8c2c10761)) (q (w 0xc623efc1510fbe 0x118a18cc2cf02fe 0x30442a4463819e 0x144a444c28302fa) (w 0x1f2406287f7072e 0x166401180bf0082 0x1fac42a894507ee 0xa0c41285670626)))) (q (q (q (w 0xb3c175888909ee 0x2096240870e8627 0xfb41cf83890e71 0x1d7c42287f6873f) (w 0xdb4203808a87db 0x91e123809a8117 0x20da422c19d104d 0xacc185483785e2)) (q (w 0x222620187388617 0x130a41ac19d1069 0x3d42ea48f184b2 0x4144a1494f81fe) (w 0xd02082c3d50216 0x1ce2085c58f0bc6 0x10641a0c3b70776 0x22224a1c431086a))) (q (q (w 0x250c1fe8943115e 0x6a625081a89113 0x1c3a4a1c7b90e39 0x9024aec65707be) (w 0xdca133c4dd04ce 0x13761a084291292 0x12d4283889d0fd9 0x137427384e5093e)) (q (w 0x1efc27b85191112 0x13d430787c90c22 0x11c44a187110e3e 0x137638e87150dd6) (w 0x1a4446821f0e0d 0x67c18e83210cae 0x222412486eb0e2a 0x15a426e82790c76))))) (q (q (q (q (w 0x1c4428c84f50c32 0x1c5437584711286 0x6a438f40698e3a 0x1c4c034871b09ea) (w 0x1c7438a86eb08e2 0x6a61a9893080d3 0x18ba10fc26709cd 0x42e28986330216)) (q (w 0x956242825509a9 0x1c6a133c7b90e21 0xeac123431d904a 0xc8646c83c6848f) (w 0xc761fe83410639 0x1c441fe88910e71 0xeae1c4870f07b2 0x1652238c75f0e49))) (q (q (w 0x1c1c34d82f9070a 0x195c388891d0dd2 0xe7438783df07b2 0xe7c1fe87390682) (w 0xeac18e871f0712 0x97c4b0431d8e3a 0x177c3e4868e8683 0xc742184385896e)) (q (w 0xd4c1eb431d8866 0xe7e08382a88713 0xc8e13c85190645 0x1c6c28c84710e11) (w 0x13d433d87130586 0xc7434d871f08c6 0x253c08e80fb005e 0x1c2c48e870707aa)))) (q (q (q (w 0x1b8a08ec7650e2e 0x1b8a08dc94f0236 0xbc40fc431d81a2 0x1c1c19780370e12) (w 0xf1c38f89190b42 0x46c18e85d50192 0x107c39c869b0806 0x474205841d0832)) (q (w 0x1a438440378eca 0x1c54383848d015e 0x13c1c486eb1262 0x1d9401b80ff00e6) (w 0x11c433d40378e3a 0x57c1f5813080d3 0x1524294808d02ca 0xbb436382cd0ae6))) (q (q (w 0x504422863b02f6 0xa74144828b00d2 0x13d430c858f0aa2 0x1c5c38582e91032) (w 0x49a034c707003a 0x49a057c0d10326 0x1d9403480d11022 0x40407d869b0e3a)) (q (w 0x1c7c01b80d5129e 0x46e067881c80d3 0x1a401b88110249 0x19ec3af8964823b) (w 0x47448d811b0d36 0x1d9403480370e3e 0xde38e895d0e3a 0x2182034c51910d1)))))) (q (q (q (q (q (w 0x1004449411d8802 0x5960cb842e8263 0xa262eb87bf0a05 0x65400580cd0115) (w 0x33612185ba8117 0x1e22121c3530939 0x233415a428b918a 0x198a15ac3db0f12)) (q (w 0xcd4303432f919a 0x17d42b685310666 0x13341c1821b0982 0x236c1cb83e5045e) (w 0xc4427a882f1226 0x184431385150a26 0x202c29a87c90b36 0xcce16484f70af6))) (q (q (w 0x132c1cb83e51079 0xc4428a8513045e 0x183c3e486190b3e 0x13dc489838311b6) (w 0x18443df82c9105e 0xc6612c8318866b 0x20ea1d5c1a10ed5 0x14bc28487ab0706)) (q (w 0x13dc28583e509ee 0x18443df86190b3e 0xe5c27a860f0f92 0xa7a1edc59503f2) (w 0x14221f5c29d0462 0xb3616683110436 0x10061fe84030c55 0x226216bc10105ad)))) (q (q (q (w 0x45415a448d883e 0x12760c688ca856b 0x22e2260c10d10f5 0x216c02c44cb8312) (w 0x133607e896a80b3 0x4d226ec49510fd 0xe2c0b04135830a 0x6164a0837482c3)) (q (w 0xb0a021c4670085 0x16bc3cd42c388ea 0xe2e249861286eb 0x4cc283c00f0199) (w 0x8744234549826e 0x186429a82d31062 0x14b22b6c6110f7e 0x13dc01a857107f2))) (q (q (w 0x14b62b585c306ce 0x15ae19c89210b9d 0x13e627c83e50a15 0x7b22b8c5af0549) (w 0xb543e945bb91d6 0x8400f830e8b87 0x9442381ef007a 0x6d421b82830392)) (q (w 0xff420188a4803f 0x107c24888ac8043 0xee420e842e804b 0x7be20d86bc807b) (w 0x1b7a0b3c16707a1 0x177c3dd430f88fe 0x106e30c860f0b1e 0xcaa248c2f90d69))))) (q (q (q (q (w 0x6cc29545d584ea 0x181e1ec877c8beb 0xb4642382d10b09 0xbfc2d7802b12dd) (w 0x189440a89788c27 0xd0e1a183c68c77 0x21aa0f5c27103d5 0xb840fc4271810a)) (q (w 0x1c7401b82668caf 0x99e1f986da806f 0x59212ac4a504a9 0x9f41ac4165880a) (w 0x14a13ec6bf01f6 0x15a42dd4053874a 0x252a0e1c1c30b1e 0x8f419543a585aa))) (q (q (w 0xff41db88f2847b 0x16ee43484310866 0xdc624783710029 0xe5c2ee87a311f5) (w 0x196a33dc7b50a26 0x54c1f7891d07be 0x175c3df85030572 0x11dc49b84a108ee)) (q (w 0xf540ca81108d1f 0x5540a983ef026e 0x2c34788390572 0x1d343a584a108ee) (w 0x13d209bc7490812 0xe2406641538902 0x1cf4308815287df 0x1a3e427888a88ef)))) (q (q (q (w 0xcec3a084a10c11 0x14fc06486ef078e 0x3441a146098806 0xe243a6860906d6) (w 0x177c3e4868f0e86 0x100c01b81530c1e 0x2504205834711a2 0x40448e83d7103e)) (q (w 0xf6439f84810d8a 0xd0a304c3df0cb6 0x4dc43c469b8806 0xcc3a084a10a06) (w 0xff401b83c70676 0x3443a6869b11a2 0x1efc2eb84c70012 0x3d440f41379122))) (q (q (w 0x1b14468837106ee 0x19fc3c8815486ef 0x128428182b905aa 0xf1c3a0833b071a) (w 0xdc3df85d70e9a 0x3fc1c445038806 0x140c064836b0713 0x1b14448813706ee)) (q (w 0x19fc16a874c826f 0x2e406780370d82 0x175c30487210a06 0xdae24083df0cb6) (w 0x13ec468840b06a1 0xdde3a680ff103e 0xf4c34f818b0ff5 0x2344401841d05f2)))))))) (q (q (q (q (q (q (q (w 0x33407a881f0a36 0x54c30787c906ee 0x1c84263836b0e9a 0x4dc3a185d70c12) (w 0xf7c32d83d90e7e 0x62c13e436b8902 0xbe4205869f0dd2 0x1d0c40184fb05c2)) (q (w 0x1d340a9860f0f92 0x1c8409b836b01a2 0x1cfc24085d70c12 0x11dc1ef865b07b2) (w 0x34c06580cc826f 0x1bd40da88728197 0x127c429887282a7 0x734116823a84fb))) (q (q (w 0x73617b8233097e 0x8b60cc84050861 0x8ce4a385890f6d 0xfcc28288fd078d) (w 0x43c08380cc8477 0xdde2ad883086d7 0xdda23bc2d50c99 0x12c151450385aa)) (q (w 0x12bc483404d809a 0xbfc2d783010dfe 0x67c466450586d2 0x23343b745898ede) (w 0x23c12680a08c13 0x16cc03986f50a4a 0x48402e80b90192 0x35407488b7024a)))) (q (q (q (w 0x19041d781750b4e 0x14d429d8835086a 0x18cc1f983f70aa2 0x1a9420987b50f96) (w 0xb842d78303042a 0xdc3be87750e9e 0x1b9c15c87190d0a 0x115a050c5190d9a)) (q (w 0x136c11e84df079e 0x175421a843109ae 0x3a628c832b04de 0x189440a861d09e9) (w 0x13dc07483f30a16 0xae405085d50dea 0x1dbc2c486090dce 0x1df436687790a32))) (q (q (w 0x21a436488a48143 0x25f40a940e9915e 0x4ec10483750df2 0x1a5401b83f10ee2) (w 0x8445283730832 0x1a14246877d0d9a 0x2ec0e5402186e2 0x46412988e30492)) (q (w 0x151c2b487bf09c6 0x110430c8611093e 0x1bd41d0842b09ea 0x190433087750e9e) (w 0x140a05dc4f70ee6 0x138c01b845f093e 0x7405d827509ca 0x3542d983a307e6))))) (q (q (q (q (w 0x224434a83d1085a 0x841db841d1282 0x6840b8877d06e2 0x664342819f0cc2) (w 0x140a010c51901d2 0x1f8c01b8241118e 0xda428288a9064e 0x76403d40bb84ea)) (q (w 0x9d405d81db0916 0x14d40a9803680f7 0x1ec37c84f50c32 0x1a1401083bb0ee2) (w 0x67c0cc81a10cc2 0x1de428c80a101d2 0x1772010c77d0d9a 0x87414b407b89b2))) (q (q (w 0x1772050c2d31062 0xbf205dc2f505f6 0x5ba074c5310b2e 0x13dc42b405780ae) (w 0x5d6276891282a7 0x8ea0e5c4f70589 0x175c40b85010172 0xef421a41db836a)) (q (w 0x13dc2c188748413 0x5d60ba8290843b 0xf2a11dc62711b9 0x16da11ec1b51016) (w 0x772126c23d07e6 0xdac1f741dd8602 0x175c3df839484a7 0xd741e6426f8942)))) (q (q (q (w 0xbf60bc88de858b 0x1122180c2270965 0x10241a1435d927e 0x8ac0764343801e) (w 0x1ee43b807a86d7 0x33211dc5350475 0xa0c192437181fe 0x92c13984ac864b)) (q (w 0x15dc41e85f30402 0x144c1f28383072e 0x20bc46d89130fee 0x13dc19286270c66) (w 0xb2414182990e46 0xdc61b883d486eb 0xa6439182d30761 0xdc407a83d4872b))) (q (q (w 0xa2414d826e86e3 0xdd2137c7bf0942 0x2124489428985d6 0x6400a85068537) (w 0x8260cb820886eb 0x824458876b06e9 0x20c1e04209832e 0x546004854902a2)) (q (w 0x17da15dc2bb10a9 0xdd625183f50972 0x14d42ed86270535 0xa6e164828f0b02) (w 0xe86284857f1295 0xbdc25d86290f45 0x30416a83a08747 0xb4c3d385088743)))))) (q (q (q (q (q (w 0x20bc0a482908763 0xf2e16782830626 0x82e4a382f90415 0x24e21e6c2eb0fd1) (w 0x1f9c48043cf81f6 0x1be427a43ef9036 0xf5420589268813 0x163c3e4829d01aa)) (q (w 0xdc30c860f0506 0x246c34c840905f2 0x115e07d81208813 0x1a6a259c2c90acd) (w 0x103c05d44d781a2 0xe5c2e440bb882a 0x136e27b85130f6a 0x180430787c90721))) (q (q (w 0x6c414b43918c2e 0x140623d877e89cb 0x49409080c90a1d 0x142c1c185a701aa) (w 0x15443df86431062 0x894319862d0f0a 0xb842d787b5042a 0x1e0c33585d50d4e)) (q (w 0x102c38c86870ea6 0x13dc36886e70572 0x1e2c0cf85190b76 0x1844126877e8a0b) (w 0xae428286f709ea 0xf7c331819f0dce 0x14043c585190da2 0x141601b87870042)))) (q (q (q (w 0xb0c1af80cf0d0d 0x1e0c29f877f0a1e 0x12dc3c0878b0ea6 0x76c01b45078a0a) (w 0x1dfc25088dd0a4b 0x1efc28285070dee 0x141e3c584f50c22 0x10e415788e70431)) (q (w 0x1efc1bb86cb09a2 0x165430b86010c22 0xdfc30787c90fda 0x14b210cc4f709ea) (w 0xabe2e482f505f6 0x22dc06480490b95 0x3e426587fd02de 0x103c20a82ae8873))) (q (q (w 0xb8420584390d4e 0x141c2ca87ed06fe 0x184430787bf0f92 0x1d4c3c184f709ea) (w 0x1e2c282830d1026 0x3444c28841055f 0xc344098505098e 0x1bdc24182ae8873)) (q (w 0x48409280c90a1e 0x204c282843905ae 0x1e2a157c789061a 0x1b0405c877f04de) (w 0xabc39484f50c22 0x1b9216bc0370cc6 0x10e6332866d101a 0x18b43df88dd0f29))))) (q (q (q (q (w 0x5d2265c7b50907 0x1faa0bac80b0f7e 0xbac14187dd087e 0x862268c2c909ee) (w 0x19ba282c4b70942 0x1b62283c6b305fa 0xfd40dc450f89ee 0x6e6297859503f2)) (q (w 0xb3c0dc83f70a5d 0x7b410d88308373 0x1cf20f6c1b105a6 0xfaa10dc74b07be) (w 0x39c14f40d981b2 0x6c427441c7838e 0xa0c16389448363 0x244c1c184ac859f))) (q (q (w 0xb5a1f5c2c90a16 0x1efc1e544ad8902 0x17940cd44e99016 0x12dc085c58b0216) (w 0x1f52296c2eb109a 0xf9a085c1c90216 0x101430d43e781aa 0x22bc43483068a63)) (q (w 0x24740cf85190832 0x1edc17886ed0dde 0x1024376430783f2 0x1c14183840b123a) (w 0xc1e27a860f0f92 0x14fe20784150d85 0xc1e183891b0d31 0x1bec0d4870d0241)))) (q (q (q (w 0x183c2ef87c90d1e 0x102c1eb834709ea 0x1024376891d0202 0x382204c3070e02) (w 0x19e431c86ef04be 0x10240ca819d033e 0x246c34c83070e02 0x63421740e18df2)) (q (w 0x3841ef8654860f 0x242437b40e18dea 0x3ac16740e181c2 0xbc433a40eb85d2) (w 0x10260bb82cf910a 0x742070c0e10e05 0xbbc2a04045808a 0x9ec1cb837883a3))) (q (q (w 0x10541b3437991f6 0x8ac0cd4397881e 0x1043e2419b91ce 0x106431540419096) (w 0x3ae0bb80ea8457 0x212a14ac29508c1 0xbdc3de87c9046a 0xbde23d8660846b)) (q (w 0x19821bcc3791165 0x254c1ea446188de 0x152632b86708a83 0x4bc2b3c2850561) (w 0x10dc25f833d0bba 0x1f242ec86670a26 0x189c30f86251122 0xfcc1fe850b0ec6))))))) (q (q (q (q (q (q (w 0xbc16a869b078e 0xac30980370062 0xbfc1708669027e 0x16bc10a83030c9e) (w 0x11ec33884f70ca6 0x138a015c6650cc2 0xda097c42d04ce 0xd3422586cf061e)) (q (w 0x2042bb85f9025e 0x1bfc09586350856 0x12d42b487bf0cda 0x165430c86110586) (w 0x193401580e109ea 0x105420783d1045a 0xa842e985490816 0x11ec2a08107021e))) (q (q (w 0x19a4329813f0cc2 0xc0c32782ff05c2 0x82015c6710cca 0x198c20983d908ba) (w 0xc0c32782e10056 0x1992015c6710cca 0xac337412b85ee 0x146440681f88057)) (q (w 0x4be20986710cde 0x228c28c85050cd9 0x19bc334813f0cce 0x8b633886650056) (w 0xa434d84b10451 0xe7c12981bd0062 0x1494308402983b2 0xa407084f506ee)))) (q (q (q (w 0x11ec28c866d0942 0x8b433086710cca 0xc7c09786630cde 0x16bc170802b0636) (w 0xa6181864f0ca6 0x142c015c2c9006d 0xc627b80290cb6 0x6e2015c02b0cb5)) (q (w 0xe0c3618177119a 0xf9401586c706ee 0x1efc2ca84bd0062 0x11840fc84f50c22) (w 0x196c1708669027e 0xcd401b402b8052 0x4ac32d813f09ea 0xae01582e10052))) (q (q (w 0xcd2018c133110d 0xf9420b412f85d6 0x6f623f824c8267 0x8a620a809102c5) (w 0x8b633985a10cf9 0x1a12133c2810dad 0x3fc3b442818a22 0x1cc07042a181ea)) (q (w 0x101c1dd86ba80e7 0x173c30a856a8587 0x3fc0cf812485ef 0x163c1b5884a863f) (w 0x2b601180ac86d7 0x12043cf44178082 0x1f2426d445d88d6 0x6c31b846288c3))))) (q (q (q (q (w 0x19ba235c0f301fa 0x19ba258c6b302f2 0x23e2282c69102fa 0x100c06685190d76) (w 0x14441ef80068a23 0xd142d983370ed2 0x12641c5433791b2 0xd0e06983428717)) (q (w 0x9ea0c6c18d0df9 0x124c47d427b8926 0x11c60a084708a23 0x66a292c17712cd) (w 0xb240ba419b845e 0x8be16486ac82eb 0x1f6a00fc467003d 0x6cc002446789ee))) (q (q (w 0x76e0ed824c800b 0x382135c26b01c1 0x9d4070426384c6 0x122e24580e084eb) (w 0x38213bc27701c1 0x1dc070407980f2 0x7660ec80e080ef 0x3820ebc1d701c1)) (q (w 0x7ec07041fd83fa 0x3860ff80e083f7 0x1f20f2c1e903c9 0x124c33d407d83d2) (w 0xb4c0d8883083d3 0x38613a80e083ff 0x6bc133848b03f9 0xb7a0d6c115035a)))) (q (q (q (w 0x1464196832b0566 0x6b20d7c463033e 0x1e08a800704ea 0x9dc2da86030bd5) (w 0x16c423d824904ea 0x16cc231801b05aa 0x6b62dc8337019a 0x15ac37484710d45)) (q (w 0x172a133c3390b72 0x16c423d826707b2 0xcdc2d984630036 0x81a133c0cd000e) (w 0x172c2b586e90532 0x14640d7832b07b2 0x6b413385b5033e 0x33400383390b66))) (q (q (w 0x118c00d4007866e 0x13d430881bd05aa 0x16c400385b9066e 0xdc003893b0b66) (w 0x174a00dc769000f 0xcaa066c01b0d2e 0xc3c13a41ad84ea 0x65c46741af8492)) (q (w 0x3320cbc08304ee 0xb60168267873e 0x1f62133c07704cd 0xb244a54337897a) (w 0x1ec416485068673 0x8ae20e822a8a0f 0x12605480490149 0xfe413084a303cd)))))) (q (q (q (q (q (w 0x15d429385c70af2 0x1acc34180368153 0x79e3c487350f62 0x1a92130c6830c0d) (w 0x12b2293c26107b2 0x1e2c3b7878705aa 0x79c01b85270a32 0x6ac16b44ad856a)) (q (w 0x1a1c2408405019e 0x12b4293876f0f0e 0x1464197819f006e 0xd215ac1e7056a) (w 0x229c39442d787ea 0x1a0f3c1e7056a 0x48409280c9009a 0x18ec28540078bc2))) (q (q (w 0x49c1e3807707e6 0x2e00580d1127a 0x33215ac0771135 0x2ce059812501fa) (w 0x136059804d0199 0x118c197c3d90d09 0xb84026889b005e 0x12060cf87ef11aa)) (q (w 0xd5c093802f08d5 0x11ae0cf8463019e 0x12b605980730199 0x120400382d50015) (w 0xbc43e4873d033e 0x25e40fc860f05c2 0x984393841311a6 0x2e263877d09ee)))) (q (q (q (w 0xb8415a819f000d 0x1df444288d50e7a 0x12061c084f4800f 0x2c003862f102a) (w 0xf6435282610e4e 0x332003c8cd098e 0x22dc266800b818e 0x4040c98261922a)) (q (w 0xa8c02a89248a4f 0xff4201876280ab 0x1f1406a88b68a83 0x76e25081da8a93) (w 0xc7a2b5c09b0149 0x43c151431f80e6 0x1e4092410f83ae 0x484340800a8aef))) (q (q (w 0x1cf2005c101024a 0x3240664137826e 0x56c0ae85148af3 0x536148814d09da) (w 0x2f605e82870525 0x3de07b80f10199 0x11f4164824d126d 0x76c308897882b7)) (q (w 0xba43e2415d88fa 0x11f60f282a48527 0x1842276c07712c5 0x1b0427a80b904de) (w 0x160e03987e48aff 0x197420581c11085 0x12dc2ef87c90936 0x16261a283c68937))))) (q (q (q (q (w 0x5be1e9805302dd 0x1f2440488f50709 0x2ce41380b2870b 0x12e025804f07ad) (w 0x792027c1d904cd 0x41c1cf82a7047e 0x243c1b5877683cb 0xc94020831101ca)) (q (w 0x163c2cf82e70506 0xb04474423f8a6a 0x83c2fa836684cf 0x9ea01ac0350946) (w 0x12fc3f9420f8706 0x72429642a785de 0x9fc0ef41c988da 0xb6c28987d90fda))) (q (q (w 0x11120efc4f7086e 0x12a444784a9036e 0xe7435b41b785a6 0x88e11181be84ff) (w 0x3c00a80190199 0x5620e8760801f 0xcb200cc27f07a1 0x12bc271427f833e)) (q (w 0x123c36942ef8776 0xdae434800e865b 0x10c41db83fd001d 0xe760cf895710d2) (w 0x940f788af001d 0x2423e4025831e 0x1fbc195804d04ea 0x1fbc15a84ac8013)))) (q (q (q (w 0x1b241b5418f833e 0x1084007436b915e 0xb0c00743d383de 0xb0e0cf88af1162) (w 0x63c0fe880112e9 0xf4c245827504fe 0xff60cf839d10d2 0x1ce03980770199)) (q (w 0xfac0dd85550bdd 0x39c0e7841a80ef 0x9ec0ba43eb8696 0x98c194417584ce) (w 0x148a131c1990656 0x17742d682bf092e 0x116c1a982468653 0x1ca1a9c05108b2))) (q (q (w 0x2432078c12701e2 0x247c31e41918322 0x70c168441b8cfa 0x13d430c85350506) (w 0x13645b804c8387 0x22ea168c7f1006d 0xb0447044458506 0xc96164832488b3)) (q (w 0xa4e39b82930d69 0x5c00680130199 0x14c02b8358801b 0x1a4c30d87248027) (w 0x5e39b874d0d6a 0x1da029c0df0c41 0x33c0c840578f7e 0x6e068801a80ef)))))))))) (q (q (q (q (q (w 0x1e5a0c8c39f04a5 0x1dc1e382b911da 0x1d0203bc00f019e 0xb2443c445b849a) (w 0x2f60dd80bc88db 0x1d5a0ddc303021d 0xfec2d5447d83b2 0x193a1fdc499092a)) (q (w 0xa1415d448f821a 0x123e080848e8577 0x1da224bc8ff0e69 0x33224cc0c90712) (w 0x250421183430062 0x19bc06780fb0712 0x98608082608063 0xee61dc83bd001d))) (q (q (w 0x14fa1dec91b0d39 0xbc40e589030706 0x1d9c3d286b30962 0x108e27b82c90cde) (w 0xeec1db832d0c55 0x50422584230422 0x4741a1432d8f62 0x2244211841f020a)) (q (w 0x1ec40a0832d0f3e 0x12843ca432d801a 0x19240c0825f02a6 0xcb43d6851b0412) (w 0x1ec4337830d07e6 0x21c024856a8303 0xefc01e89170456 0xc442e882490c92)))) (q (q (q (w 0xb243bd81bd0b36 0xc342f8820d0f62 0x65417880cf0f2a 0x240a01ec91b0d66) (w 0x46c03c864902f6 0x107420c83430542 0xbc43d884f70816 0x19240bd83cc810f)) (q (w 0xf541df873501aa 0xf4043842f123a 0x1acc0ca87b10592 0x21e1f981811236) (w 0x21c186851b0411 0x1edc1b7420987e6 0x12e43e487f509fa 0x1cd418b880f0b32))) (q (q (w 0x19240bd825f0016 0xdf404582f10412 0x1d9c3d2840b0456 0x246c35981950282) (w 0x2e04387ad0302 0x654218830d0a35 0x6041f9800b010e 0x107c17e86b28017)) (q (w 0x19bc06082c70816 0x123439a40878d22 0x2c34887a50626 0x167406a85448117) (w 0x22c359862307aa 0x19bc0608505058e 0x21e0058691010e 0x105442a86dd06cd))))) (q (w 0x184359850705e2 0x1dec043808b00ca 0x1e943d883f507ee 0x30428282c70ece) (w 0x18600586910cde 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,51509734987502575441508606129801043986),(3,711635269162033205),(4,5192893615154119108661173332213913),(5,7932807082813543686197),(6,163),(7,14631420108),(8,932332544510337159),(9,69521425910060841983803551),(10,1153054010523705551),(11,475423987040252248200642887733),(12,77380144848951367465296048),(13,84122639941766),(15,3800484175735572308009),(16,869295341517537352),(18,1153054010187980959),(19,128450877253388956818538501),(20,869299743725125656),(21,7047480478460130828312),(22,7932924201697455186054),(24,8523364123395408986136),(26,28135300469020532069232304747031250388287192449030),(27,52),(30,4888605473082893910534424162115625),(31,86441664369572614550798343),(32,1396149973036736519),(33,1072164286016540534145626316841),(34,262464748901864310168371920935),(35,130868802688602808906743815),(36,7674638256168252833927),(37,14429528199),(38,7010586994712637522066),(39,69823399006939383589814312),(40,113260906135695),(41,983018085378830016879719030788),(42,1035946124547383446),(43,567611759686290796807270489894932118282244),(44,4612194981814492127285),(45,59847953106111429574983815),(48,7932784564815406833717),(52,132504910045344),(53,79172890468361),(56,5645361291824506896504),(57,84122438541352),(59,567627546216084814591647205634979205128233),(60,84122371432488),(61,4237311749177297981555786200275051154778791982),(62,648593671881523241),(64,126035128835749417312296977),(74,72845455265533977341075596),(76,114859316620751259287593005),(80,14020912673427523215380),(81,7674764377299790995598),(83,8892123361184792559752),(84,2255926982582414972008194582793597851652731617487978987536),(86,1365185175439756402694),(87,869281050014056581),(88,130869245478019521155612691),(89,100616052613256),(93,32040039443471537736613919),(94,6247705145132758196074212579500036),(98,20771337599837721755763337266649415684),(101,131951932645510),(102,9798992004),(108,6288274916704755402248413868351494),(111,14647012062339038109700),(112,8892375584755567099944),(114,1396163717401862163),(116,262462633466165444101101944862),(117,3210026233041367851037),(118,4828255632155160073100154185134072239816556584),(119,421964425521710937570674693505602948218884),(120,5903674260050582601768),(123,87421443301508),(129,100615985537171),(130,999917325649174660),(132,1040435979809448071),(133,33249297426074484062199849),(135,968378385771323432),(137,963870386419851397),(141,86321931665544),(142,122060488827037),(149,83571004743704),(151,113945870644100677341995061),(152,8080394567646874599564),(153,12913148744694349021214),(154,549700692145365843257385468049),(155,105561237364800),(158,14020088513049064284205),(159,548888),(165,36573843384974869593858077),(166,520002637693463817973288900322646709952532),(167,103914654621847),(168,39881302521181483182598833949612605573),(169,4612172442924828983328),(173,4612231009511999447081),(174,4612231016111485132841),(176,72846340956972236466946222),(178,122059750613137),(179,126458737123534),(182,131949784834120),(183,69521425950588288814538902),(186,567642165837541605569224058171043128639508),(194,8486470635797477507220),(198,120960171892881),(199,106115154255912),(200,8855477605104289628292),(203,8892037788393221955624),(205,14094924818162213330991),(209,37728467782934947970384270282890716708979863601156),(210,224307217989731),(211,216060880781411),(212,127008022913159),(213,990879889489035325),(214,9445818439365110792232),(215,732933348158817309264225673224),(216,89464532510094128935411720),(219,37783433336941040000999469),(220,170161290184098419232526390163951487008797),(221,7932969247039175057448),(222,126035128835747217416822825),(223,11544076420),(225,20106723629176317131498320186482860038),(227,11437229051169969790983),(228,4169428067157797150761),(229,4612172442924828844057),(230,1052357243690878499665100554287),(232,1720437186371264559),(233,10847144907794660253702),(234,10847144912193109417990),(235,100616522227752),(236,127005875298344),(237,126035128889807458126962729),(238,127006546518191),(239,4259929638040117430992961071562445587168575532),(240,15237519568823500128294),(241,87971467567254),(242,8486470648441458442281),(243,1157542764931891358),(244,519972228317351984283084773371408185507884),(245,1085469776657268881),(246,940923894979694913410975473702),(247,140752186507423),(249,3245564391574844022756722897920036),(250,11363649245956354228265),(251,968374535937269896),(252,563016480854884414),(253,792724804889280552),(254,1044931881714614312),(255,940923894979694913410975473672),(257,14765162637),(258,1806001728584532012),(259,105015575683230),(261,37783101291018821814181913),(262,12886450351),(263,33853944789828779494457388),(264,118211459932317),(265,102266259734690),(268,309521583996848027255427629122),(269,12885426201),(270,2535581007550171806211996372992020),(271,633898146602654646518383493313),(273,12684927108),(276,86441110967250403264249873),(277,122609976574072),(278,450657932625700365393917100060),(279,37783101119885884399198228),(280,10847144917140509089798),(281,4612109387032487518233),(282,1860053720004730927),(283,11363649242107861958661),(284,115465919294318281243648078),(285,1391681011918348348),(286,126038633730647414276530217),(287,8782545827966073633790317451190319),(288,131407076245678),(289,1044962121572868231),(290,16040517807),(291,131402243891334),(294,126035128849273409461723177),(296,11806208965891655467037),(297,8855477605104289464452),(298,111225787599515054718165033),(304,968374535937302681),(305,9445602264931850493992),(306,77378373745326065200660625),(307,1387177408666705940),(308,15237519568273140015145),(309,106114751766568),(311,126035977494082992298827836),(312,72845455256526777952116878),(313,250083535267882063511752671273),(314,132504104607784),(315,132503030603816),(317,33853944789819433645621292),(318,4807240592208833571637136569114649),(319,1153027620096835737),(320,85770027999260),(324,37783064393032572460245033),(325,14362542200),(326,7220847338065807797775501864902677),(329,93698466346613506524487702),(330,4501514517374651056198),(333,309517654655852330344134361124),(336,968358042658701432),(339,1720443784045010991),(343,963876435411542102),(344,130870721258093759498174490),(346,106113140826152),(347,34714098371530974360876913147404806476809793323014),(349,2398355985198288732180),(350,1441220604597854240),(353,9445818451459939999897),(354,103366625956794904290566166),(357,1365185175439622160390),(358,114859759342613973703311405),(359,4612077867333123833887),(360,11806479219254303899689),(363,2535581007851997329148947311476765),(364,869298643609600157),(365,33551491928950896100589612),(366,215421213909605466986906886161),(374,1441187618040832017),(375,9445818464105129181357),(379,7932789082711437377590),(382,28412155107918484628250644),(384,15906472125),(386,860288145685758111),(387,999920077515251857),(388,105565935476894),(389,860291444891828382),(391,89464237222577361335427080),(393,37782842865465004040388637),(394,37782141889192951520952351),(396,11806479192864413949969),(398,120956547833989),(399,968380033025499176),(400,120960306020484),(401,1085498367919267985),(402,130870831952070099880812585),(404,90552633044032679757586308832677235061417642263887876),(407,85770027851804),(408,1612350795985772611),(409,93394131796240165501386805),(410,113945870644100677342052405),(411,13208337187768912961606),(412,11363757335096324431892),(414,107599010100150317097787465),(416,4464621029774571331601),(417,119860593139845),(418,13691822212),(422,126457864577158),(424,999917328669024391),(425,8560329699926480240783),(426,126458200178887),(427,106113409425558),(428,126457663250566),(429,126458200121478),(430,93394131760212470410018852),(431,106113140949128),(437,140753663352992),(440,1080985970789261444),(441,126458535796870),(442,170159961057527062642257311406280287813661),(443,563016481123401788),(444,34894712089197030802338074031912127028860601876524),(445,402911604467305548626650698080924291088388),(447,113945870734198511432958029),(448,16107118697),(450,124829523650764230888316990),(452,127008022667399),(453,208920095203435),(456,13909408043659810168880),(457,4612194981816908365865),(458,2535563662182935433296210846433284),(459,15053020597939398524959),(461,128452427041132916653998094),(462,1153054010657743001),(463,118209782268051),(464,37783433354930146722947097),(465,36876406948852787917021231),(466,11363757329598631878676),(469,1153039715999948945),(472,114859316620756203868667949),(473,11437373174605322559519),(476,14631444625),(478,968373985710882846),(482,1801489334743490578),(485,940927521757162771095495286813),(487,968380033428299924),(489,1153044113844863135),(493,20771641883031961537770422966644359228),(499,93697396403936433434714162),(500,1801492083522560018),(501,113945095885357028787609607),(502,5755947152634022469687),(503,37781219506949420338094105),(509,210013902258241),(510,77380144826417422986846248),(511,121509860581496),(512,14832746616),(516,4612077867333123825693),(523,6287700498321574759799280741048341),(525,55012028439693078640689168),(533,83572547723273),(540,72541157550092636624748568),(542,210014103363639),(544,563016481123401820),(546,11363757329598632009769),(547,140752254001312),(548,107599010140684363212816420),(553,13577312602188096593959),(554,108202919607636518030991401),(555,968361891486441620),(556,1711436584052023349),(557,1032500025815503079443288989737),(558,126451421356105),(560,8376944683357816251231234236596254),(561,13154623641),(563,14094753692918695297071),(565,7121267460254674919452),(566,864776898751209525),(568,37783396443433098486734877),(571,5756068766864311230488),(572,7584161833),(574,1040449723704746024),(576,25234899065),(577,1724947384813625404),(581,132506789404712),(582,14429905055),(583,968374535332282392),(584,86869740609591),(587,999917323635589174),(588,8523364120096337330296),(589,124829523799403360160645223),(590,932349587141869713),(601,4612100385330925314080),(608,118210453495967),(609,4612077867332318519313),(610,15348154995619142377510),(613,4612226512511388074044),(614,968374535937269895),(616,37782806134111940899151904),(619,13758570629),(620,1711436585125765173),(621,7748189985644614468088869446729758),(622,33854018585804027250196524),(623,106115154411670),(624,210013029621791),(626,11363464594522804396052),(628,126035128858260817171619869),(629,105561237299264),(630,84122706944040),(633,1945622115810689074),(636,1711436584253612092),(637,1720443784716410974),(640,963836847757901897),(641,4612231013362907389981),(646,1711436585126035516),(647,7748189984737403504464144032432159),(648,277331515718263861816842534956),(654,1396146124611772457),(655,122609238007928),(656,1769950938648330244),(657,1787965337157812228),(658,4464580475936642949149),(659,968380035038945433),(660,1823994134176776196),(661,1842008532686258180),(663,563016480854868028),(664,121500397445173),(665,132505916678289),(666,3547445),(667,2398346975800010866710),(668,1032478867289171909012273487901),(669,3547409),(670,126941712344346214680379418),(672,121509860540440),(675,3547417),(676,93697654667361212768378933),(677,3547421),(678,3383583),(679,232751467765222564116929134614),(680,3547423),(681,51509734935509093791522631834990166022),(682,3252517),(683,51177306242105847302383458256748167174),(684,3186983),(685,25569468520),(686,3252519),(690,3449129),(691,130870721258093759498199066),(692,3547433),(694,1697925782686834733),(695,1783483730447679532),(696,869295344940531874),(697,1819512527466643500),(698,1842030525603495980),(699,720660063086321704),(700,84122639843460),(702,11363649245956488470569),(703,309521583996821001806285299765),(705,5645379300720558538782),(706,1387138925356941332),(708,120959970476164),(710,990895282853224581),(711,3547447),(712,1787978535861379090),(713,122060220211335),(714,563016481257619518),(719,3547457),(720,4612231011163213062175),(721,3285353),(722,1720475674110312499),(723,389300641935232441916208542080267184160785),(724,1878068121400131634),(727,869299743725289634),(734,3383639),(737,11363757328498918924313),(747,3416421),(748,3449189),(749,3481957),(750,262470492037476332793191841836),(751,3383655),(753,3449191),(758,126035017979635242799374362),(760,990895282853224596),(768,3481969),(771,8322490455),(773,126034354072493372836585513),(774,262474118076930293647676858374),(781,85766269542453),(782,8121032745),(784,1396146124611698710),(785,1441187618913247257),(789,119860593524856),(799,824242854582845560),(803,210013029638203),(808,707149264137011320),(815,4612194980714644938793),(827,11437373174605322534943),(833,562997785868541983),(845,13758529669),(848,1612420614974136387),(855,88520953937948),(860,1396163716932083743),(864,4464580473187998277652),(865,32039965719552235623956508),(867,4464580475937247166496),(868,140752186957984),(869,13909394532861196697679),(874,65977744695337),(880,77378373722804218773110941),(883,77380144655277889642840224),(884,118210788843673),(888,716156463525953660),(889,4464580475937112719391),(908,1085473625350619293),(913,1491011),(920,106113676853272),(925,1080963974248079414),(931,106113676853276),(936,86869539627038),(938,8121098345),(940,100063679160374),(941,131949717823593),(942,1080969471806218304),(948,80273342496888),(950,8322490473),(968,88520954216476),(985,563016481458937918),(986,210015110283326),(987,1720443783440949279),(990,3383607),(991,3416445),(992,141303418421312),(993,5645320753929161023537),(994,1396149973036736534),(995,11437373172956055117855),(996,3383679),(997,4612100397426023039007),(998,11437445226701668032534),(999,3121521),(1000,37783101313563761341857872),(1002,11437445230550093045801),(1003,869282149525799048),(1004,13208364209916567396422),(1007,66498004403236016451911820),(1008,176479804309566),(1009,12685009052),(1014,210015110414430),(1015,100616052613267),(1016,96718677764131257546350633),(1017,210015110414398),(1019,1720443783441031223),(1020,1035946124077432985),(1021,1153047963343839392),(1022,100615985504404),(1023,716156463525953656),(1026,119860794368120),(1027,6973432271944817221673),(1029,3416373),(1030,1080947481573662744),(1033,963858841211682880),(1034,3449209),(1039,14698602646),(1040,28412155116929533650141204),(1041,1040445326731427912),(1044,1391681012522254396),(1045,1080950779504222263),(1046,2398346975800010735636),(1047,208915598639164),(1048,208915598770236),(1049,37782326356633689086378022),(1051,4612100385331260686367),(1055,4501428926438655279142),(1059,1387141674270367780),(1061,1396149973036736550),(1062,1396151622304178214),(1064,1080963974516547638),(1068,716156463525953590),(1070,1040423327975784488),(1071,968378385771577503),(1073,1860034479222349855),(1074,14429184023),(1075,62870636653085369849487502),(1078,716158662482231443),(1079,648557933122297881),(1080,84122572750881),(1081,11363757328497979400217),(1082,14020088513050473963612),(1083,14020088513050473570349),(1086,990910129481449631),(1088,990910129414660256),(1089,1085487370991140984),(1090,1720443782971269151),(1093,1720442135448969310),(1096,15503909071),(1098,118210789040275),(1099,968374535333118072),(1103,131949449257033),(1104,1720443782971187231),(1107,100063679012918),(1108,15436030057),(1109,140751448309855),(1114,14020088513050473963580),(1115,87971199107205),(1117,11363757328498919055401),(1118,2398346975800010866708),(1119,127005875159175),(1120,1720442135448510495),(1121,4612100397426224365599),(1124,12282150975),(1129,131949516365865),(1131,11363649242107862032389),(1132,14027366532),(1134,1711436585461653564),(1138,1711436585461653596),(1143,13208337187768912715823),(1144,4612077867331848757265),(1147,118203875909655),(1151,999917327058239608),(1152,11363757329598631878681),(1153,4501428928088392564768),(1154,732917933985560745725237952520),(1157,126451958202455),(1160,981899631557910648),(1161,14020088513050138124341),(1162,968374535937269908),(1165,14429708441),(1166,122060220588185),(1169,1035946124077375622),(1170,126458266828934),(1172,11806208975238309601309),(1173,87971199090823),(1174,8120991831),(1175,36876406948852789460844624),(1177,1396151622304153622),(1178,1441187618913386543),(1184,14430101654),(1187,1396146124611641369),(1188,14899929223),(1189,1387141674270367764),(1190,11363487112521276694548),(1192,1720497661591085087),(1194,20871848040),(1196,1396151622304178198),(1197,15638249513),(1200,4464580475936307404817),(1204,4612194980714175078429),(1210,1153027620231053465),(1211,32947139713126520039424028),(1216,1441187618913255455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526963,get4 s2526963 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526963 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x312032c19d0aed 0x58c01f85170732 0x50c2cc854d0f92 0x208449480bf0186) (w 0x107c359817705e2 0x45416387a50816 0x1a443d883f700c2 0xefc324403f8016)) (q (w 0xc4c0b8817f085e 0xfcc01f891d0e6a 0x1a443d880610f4a 0xbc4265403f8016) (w 0xb1c205841f0d66 0x5c418940878f5a 0x21c48e84310e6a 0xfcc3d8803f0a36))) (q (q (w 0x2c34887a5061a 0xb4c272400b80c2 0x202c0a38290807f 0x37417c85870a9e) (w 0x1860608283128e 0x7040ec81e10f3d 0x13840db81de8117 0x177c27b843708ca)) (q (w 0x16942e140dd8f92 0x187c29a87c90116 0x1cd43ca88b50c4e 0x107c359817300c2) (w 0x1ec416a84f70816 0x110c1b18118828f 0x1acc277817302c7 0x14d42ec848d0b86)))) (q (q (q (w 0x189c31287350a8e 0x35425088b50742 0x13dc0a383d50f2a 0x1dec16a866f0182) (w 0x1dec44f87b10d22 0x136410241478f5a 0x17fc29a87bf0132 0x12e42e284cf0c0a)) (q (w 0x60625086c307f2 0x1e7c44883430209 0x341f183e5125e 0x54444083d083c3) (w 0x4140a8c42f01a6 0xe8c0f0818106fa 0x1d9c3d2848d0e6a 0x10bc1d7814109ee))) (q (q (w 0x1ec4250819907e6 0x343d6800b0e96 0x17c40ee82d883c3 0xf444a480d3069a) (w 0x340cc842f11fe 0x136404e80a883bb 0x18041be83c10132 0x604448880b0f7e)) (q (w 0xf943cf85870b16 0xe8c119820b128e 0x78435981dd0e6a 0xebc3ca889f0942) (w 0x1d9c3d283f3085e 0x5043d887ad09ee 0x1dec005874b0332 0x1e7c0ec81908133))))) (q (q (q (q (w 0x225c1eb8347052a 0x1acc3ca82330e6a 0x107420c841f0686 0x1eb427b80990816) (w 0x26633781470f62 0xb5404ec65f0f29 0x1eb404c86910153 0x251c24b41478f62)) (q (w 0x17c4359858701a6 0x6641f981e103b6 0x1ec43d6865f0572 0x17c2069c00b0e96) (w 0x6641f981a90196 0x1d2c3d882330e6a 0xe4c359879f0016 0xae4069840b083e))) (q (q (w 0x51c3ca84790cbe 0x2643d687b10cde 0x44417f83268133 0xfc405a813b029e) (w 0xeec31583d51292 0x941b5842d002a 0x1d2c13a851907e6 0x1c6205ac0990016)) (q (w 0x6641b540d3801a 0x1d2c28c80b50223 0x90205ac0990016 0x142424f84e3048a) (w 0xb5427b80dd0c3e 0x1d9c3d280610e6a 0x107420582750a32 0x5cc1fa83bb06fa)))) (q (q (q (w 0x1ec4348841f0d66 0x8ac3ca879f0cde 0x2c3a58099016a 0x340ec857081bb) (w 0x4ec03087348277 0x37424584e7095e 0x1464337869102e6 0x102c005874b04ea)) (q (w 0x8ac1dd841f0d66 0x1cd206ec099016a 0x1acc06e80d30466 0x19bc05a840b083e) (w 0x2c3a580990f62 0x6d413e821e816b 0x59c214879512b6 0x1a443d8866f0f3e))) (q (q (w 0x5628c801506d6 0x46423f823d0a85 0x1bc1ea80d50f2a 0x19bc34880c10ef6) (w 0x1fc19f802681bb 0x46406b80db06f6 0x21cc2a185630b02 0x1b543ca81b5047a)) (q (w 0x112c06e840b00c2 0x1acc0b88649002a 0xb54012836b0a66 0x1d9c1f986910182) (w 0x2d403785190f62 0x2c3a580990ef6 0xb6c3f640158cde 0x14640888014804f)))))) (q (q (q (q (q (w 0x56005874b0132 0x34370826b0b5d 0x48407a807280c3 0x1fe00a806f824e) (w 0x26618f82b50af1 0x1d2c00a819f00fe 0x7c3ca407f8016 0x12643cf87f90e6a)) (q (w 0xb5403f819f01a2 0x2c3a580150f62 0x2d628c836a803f 0x16042ed84490f5a) (w 0x1e540fa847f036a 0xf1c39a833b0506 0xb543bd801f122a 0x543d8819f07e6))) (q (q (w 0x7e03f800b0e96 0xd7206bc5190585 0x12143ca81f5036a 0x17c43bd833b0572) (w 0x67c1f980cf08c6 0x1cd4141807f0f62 0x1a4406b87ad0a4e 0x54005874b003e)) (q (w 0x56414894a8017 0x7e16082d30add 0x170c277814d02c5 0x152c29a85470182) (w 0x176430f87c90c4e 0x5cc16a850d0c4a 0x1004402843480ff 0x36e0d083ab0d92)))) (q (q (q (w 0x1234359807f0ef5 0x30429a894b0e6a 0x128428686270cde 0x2c3d882d50f5a) (w 0x1a443bd8795113e 0x1f4401c823080ff 0xebc06587c5053e 0x21f42f8855d01be)) (q (w 0x8dc35982b9003e 0xa0c4a38015046a 0x227c27b87670f4a 0x163c30f84a10ef6) (w 0x1e5447286270a6a 0x2c3d684050cde 0xe7c129879e8073 0x106404584fb0686))) (q (q (w 0x1ec40ee840b083a 0x22e3e484050f5a 0xf1c46c838702a1 0x1acc05c841f10fa) (w 0x22c39a89470072 0x2394313861f0b1e 0x19bc0058795113e 0x6643bd87ad0f62)) (q (w 0xe63a5807f080a 0x1e540da84a10439 0x1fe3d687b10016 0x22e2f888070f29) (w 0x3043488199080a 0x19bc3d8807f0172 0xe43bd87ad090a 0x3410940398e96))))) (q (q (q (q (w 0x37600686e680ff 0x16ba09dc00d04c9 0x341824147801a 0x4d60068134829f) (w 0x7aa082c00d0209 0x342354151801a 0x36006826282c7 0x30416a84f70029)) (q (w 0x19bc3d8800b0d22 0x1d2c01c85190222 0x46406d806a8303 0x13043598173029a) (w 0x19bc06080390a32 0x189c2a585350a8e 0x13dc285861f0f92 0x1d2c3d882d50016))) (q (q (w 0x60439a80d30d22 0xc8a01cc74b0072 0x89c02480a5048e 0xcac1818147044a) (w 0x14641df81a10276 0x256408b84b280d7 0x1acc24687350672 0x167c2c785350c46)) (q (w 0x19bc005882f0c4e 0xe63d880390592 0xf3c06dc0c900e5 0x17f208bc0fb0fae) (w 0xad41b8413b8936 0x246c35987b70816 0x13dc285861f0f92 0xe43d882d50016)))) (q (q (q (w 0x5340c78734829b 0xb5404e80390e96 0x1ec204ec7ad0f62 0x2743d6805980b2) (w 0x134a0a6c79f0d22 0x11743cf84b70276 0x19241da809d04be 0x1dec01c810100ca)) (q (w 0x1a440a687350f5a 0x1ec40bb84b28277 0x536005891b0d66 0x5ce04e87350072) (w 0x5ca0c0c1d90551 0x1a4401c813b08fa 0xba413987948277 0x1cd4141891b0d66))) (q (q (w 0x4ec12d82c70072 0x4ee3d68691013a 0xe448e80870f61 0x21e09d8691013a) (w 0x1d2c04ec19f0169 0x3ba05ac0870072 0x3be14180bf0186 0x73c2c785350672)) (q (w 0x20bc41981770c4e 0xa0c16382eb0626 0x1e9400583c90f62 0x1a4401c81150ece) (w 0x1aca09dc79f016a 0x1ec4005848d106e 0xb1c032864902fe 0x1cd40808691016a))))))) (q (q (q (q (q (q (w 0x1a42032c0390276 0x11f439a80b5029a 0x20da032c0650072 0x123435987b102ee) (w 0x2d434882c70016 0x4ee09d814d8e6a 0x21c26382890299 0x4ec22580b500ca)) (q (w 0x31c03940658f62 0x2ba043c1250242 0x21c07a82a100e6 0x1d2c01c80650326) (w 0x39c0718522816b 0x1cd402c80b4818f 0x19401c819504c2 0xe202cc79f0f5a))) (q (q (w 0x46c032413b9236 0x1e40cb82a10072 0x2c259817b0c92 0x1ec405a82610e6a) (w 0x1acc0328039032a 0x16602c814d8276 0x3ec0b9c41f02dd 0x42c17082f90d66)) (q (w 0x35c39a87ad096e 0xe403281950a4e 0x1dec3cf805908e6 0x16643f887b08217) (w 0x4ec35982f1070a 0xe40e487350202 0x1eb43bd879f08e6 0x4ee02c810b0e96)))) (q (q (q (w 0x10741a8865108ad 0x1d2c02c803d07fe 0xe40ca813b0216 0x4040c2417780ca) (w 0x1acc17887d50e6a 0x20bc313858f02ee 0x10741a882c90ca2 0x4ec01e83ff0f62)) (q (w 0x2c02c810b0e96 0xe403281950f3e 0xc608a803080b3 0x65420280cf0115) (w 0xce2045c03900ca 0xa7429a80e7015a 0x143414d85870c4e 0x1284137828305d2))) (q (q (w 0x9843ca889f0e6a 0xc43d886b30592 0x50408a800b019e 0x1eb403281950ef6) (w 0x1ec2005c03900b2 0x2c3d680b50116 0xffa018c14d0017 0x1d2c018803d1122)) (q (w 0x19401c800b01ae 0x66c0f8400b80b2 0x4344924031838a 0x123435440398376) (w 0x664030800c807b 0xb5411d85c2801b 0x186005828a80b3 0x1422032c51f060d))))) (q (q (q (q (w 0x22e27b882f12ee 0x1f5c09380d10ffd 0x1f3c12a40b58312 0x1f8416840d190ee) (w 0x32400d410b89ee 0x1c2049c0930037 0x6c090407180ea 0x55c3ff80758b06)) (q (w 0x4363a582b5033e 0x2c3c484831141 0xb543d686b30f62 0x1cd4030810d0f62) (w 0x79c21a413b8d22 0xad408680cf0642 0x5363a5819f080a 0x4ee030800b0276))) (q (q (w 0xacc16f810d040d 0x146413a827f12ea 0x5343a580610276 0x22aa086c0610016) (w 0x52432483ed0772 0x1ec4189822f02fe 0x62c3d687a503de 0x1e2434880eb0d66)) (q (w 0x146c03082eb0016 0x1cd4086813b861a 0x10d42238910829b 0x61628d817783de) (w 0x10140ca810d061a 0x536030814d08c6 0x163c31987f70f61 0x53435983b30826)))) (q (q (q (w 0x2c08687350f12 0x163c3198884829b 0x4820c8c6b30766 0x9dc03c80a70126) (w 0x100421740938316 0x29c0498169012e 0x19241df827700f2 0x62c3d8831302fe)) (q (w 0x53408687350f4a 0x3ac359409380c2 0x43400587890126 0x220c21740938e6a) (w 0x135c019851f0262 0x33c2318405032a 0x46c43680728067 0x18406780330ffe))) (q (q (w 0x24c34887b10322 0x43439a800b0f12 0x36c0594033829a 0x1ca049c18b0ffa) (w 0x63c03040eb81e6 0x6fc0fd410d8066 0x1e2418483150492 0xa8c359874b0016)) (q (w 0x13b4091801b03ae 0x1a4416381710126 0x18401980b3032a 0x169a091c10d0e96) (w 0x18cc1fb82570aa2 0x221420988c3062a 0x1ec409180d505e2 0x6543248691058e)))))) (q (q (q (q (q (w 0x1d9c0598171033a 0x1d2c00587890f4a 0xcc04986b3021a 0x17b42ee412380c2) (w 0x93c12b85510452 0x18cc31683f507ee 0x221446184f7062a 0x1a44164817b05e2)) (q (w 0x4843d88129032a 0x3240798649016e 0x1acc091807300f2 0x1e243d287670126) (w 0x1d2c03080330016 0xdd40724033821a 0x68c26984d50a16 0x1ef430086270366))) (q (q (w 0x160429a81f301a2 0x252c12e83b50af6 0x1c44b482d50c92 0xd5c05c80c90d22) (w 0x1e943b380b50242 0xcc242800b0f12 0x1ec427b8061033e 0x1e243d886830d66)) (q (w 0x1eb439a800b0ef6 0x3960ca81e281a3 0x184068874b0276 0x2a401940d18e6a) (w 0x101418e80b4821b 0x1ec4030810d0d22 0x1e2434186b30ffe 0x1ec403087350016)))) (q (q (q (w 0x17c205ac0d10f5a 0xae4202810d819e 0x4ec29b81950247 0x34406a873500c2) (w 0xcc05a874b04b6 0x15f43ca40b58f5a 0xbe43e385871016 0xe7416a851f0d66)) (q (w 0x67c28c80690f62 0x184019800b0f12 0xb7432440d18d22 0x1e240c5819d0d66) (w 0x4c601980610016 0x2e400d87c31179 0xb1c09881250242 0x1cd434880d10e96))) (q (q (w 0x39603080e500c2 0x24cc2c384e90f61 0x1e9434880d10e96 0x44c1a240d18506) (w 0x65428c806902ee 0x1e52089c463080a 0x24cc2c38131837a 0x1ec4089874b0592)) (q (w 0xcc07280d501a2 0x1cd4141800b0ef6 0x1ec205ac061016a 0x2a63d680330152) (w 0xbc4209810b0f61 0x34600587890066 0xd7c495831d0ed1 0x33c20281950fde))))) (q (q (q (q (w 0x10140ca818481cb 0x18405a80e508c6 0x3943a580d10d66 0x2d403080a90d22) (w 0x12404d40a98f5a 0x834110808510ce 0x1ec2024c1550fbe 0x1d2c359864911e2)) (q (w 0x1e240cf818b033a 0x21601980610016 0x144404884bd0735 0x8f421a8509075e) (w 0xfcc1fa83f70f7e 0x1f2c10a862d0c62 0x2417081470f6a 0x102c28f87e30d66))) (q (q (w 0x14641ce806901ba 0xd2426380b50ece 0x1ec427b82d508e6 0x2a400587890066) (w 0x1dec348879f010a 0xfdc1bc400980c2 0xa9c41781b107ea 0x1f243df824d0aca)) (q (w 0x54c2cc859b0b3a 0x1d2c12c817f0632 0x1ec416a84f70012 0x2a426387a50ece) (w 0x1b4348879f08e6 0x26324877b0066 0x1312048c27900d5 0x16c0e08795047a)))) (q (q (q (w 0x1e24064801b00e2 0x1dec01984730016 0x4e40a8405b80c2 0x1c404a8161016e) (w 0xf1c08f838d12b6 0x634032835500b6 0x241df80330016 0x21405487b105aa)) (q (w 0x16e34880610f3e 0x1f241d684b50fe5 0x25c30f835b05c2 0x20bc0088421093a) (w 0x3e402d83f30802 0x1ec416a84090d66 0xefc348800b0f12 0x2a400480910e96))) (q (q (w 0x1f2004c061016a 0x2cc18e863f117e 0x18405a8033033e 0x7d427882c48023) (w 0x354405860b0b7a 0x6bc0f985630ac2 0x6d423f84e30492 0x109c1d387950602)) (q (w 0xe7403484010816 0x1dec019800b0f12 0x2d4054851901ba 0xb540088061033e) (w 0xcc324806d0f62 0x4c42cd40118ef6 0x1924008874b0632 0x1dec3d882d50066)))))))) (q (q (q (q (q (q (q (w 0x47c02e89048023 0x145417081090036 0x11fc0de85630c5a 0x10bc2058795036a) (w 0x102435980f909ee 0x2443a583bf05aa 0xcc3d880b50152 0x67400587890ef6)) (q (w 0x18434880090022 0x119c2b384dc80b7 0x1f243f982150252 0xb840a7816b0b3e) (w 0x127404b86270c3e 0x1004417838f0842 0x1acc07c805b07e6 0x674048874b0812))) (q (q (w 0x1ec416a84f70022 0x2c3c480090896 0x2a426380b500c2 0x8f42b140098d22) (w 0x1ec41648795061e 0x9643bd806d080a 0x24069874b0066 0x28a008c0b50152)) (q (w 0x5940ca83690752 0x1c408d405b88c6 0xd1202ec0f90206 0x1094024836d0106) (w 0x118c067805b00ba 0x65405a80d302ca 0xefc00580610012 0x9c409a405b8152)))) (q (q (q (w 0x1acc07c851f012e 0xfcc20383ff1186 0x1dec36a801080bb 0x16c008c6490066) (w 0x1e2400883bf00ba 0x2c0ca87b10592 0x2a400480d30e96 0x2ca004c061016a)) (q (w 0x132005c19d00f2 0x3c4043401181f2 0x211a019c0cf0306 0x13614182910596) (w 0x1c8c2b7860d00a5 0xc6c15240538532 0xbd40ac82b080b7 0x1864160828509c2))) (q (q (w 0x17627b860f0f92 0x116227804508a1 0x17c2030c3df0011 0x10140d480cb00b6) (w 0x1634082405b8332 0x2522032c41f080a 0x194065864f12a2 0x193415c81990be2)) (q (w 0x22442a083a51296 0x183c3e486190a6a 0xa3421c406d8ce2 0x2e41e3833b0cca) (w 0x1504336867100da 0x13d430885d71122 0x19c2036c009101a 0x1b432d8071825e))))) (q (q (q (q (w 0x203427a8667027e 0xa4152406d8012 0x19c2041c6590cb6 0x193c04182f1066a) (w 0x1b432c81d9091a 0x24406813f09ea 0x241ec86630cce 0x1284332406d80c2)) (q (w 0x19a409f86710432 0x20340368009096e 0x1b6030866d0012 0x19c433681db0cc9) (w 0x203403684f50c22 0xb2036c00900c2 0x9d407081fd0486 0x8e2016c1d90916))) (q (q (w 0x20e2c883e906ca 0x86c28c874706d5 0x13644bb8458810b 0x138427c84150123) (w 0x146408840958582 0x25c1d2864c812f 0x13d430c85350ce2 0x198c32d802d0cb2)) (q (w 0x2403680610cce 0x26e03080090256 0x18427a813f00e1 0x123c15540718012) (w 0x4fc19a802b05e2 0x19640ec86710012 0x18433384f500e2 0x198c004812b0012)))) (q (q (q (w 0xca2038c09b00c2 0xe0c27c84150082 0x140c2d082f90a16 0x1cc411a82d50186) (w 0x25c1b584f70c9a 0x163c3df86710a32 0x13d430c86110c1e 0x19640388669027e)) (q (w 0x199c331865b005a 0x4ac004806d00c2 0x19c2038c0610012 0x18432c84f50ada) (w 0x4ac004806d005a 0x198c333865b00e2 0x217a038c0610012 0xbc432c864f03b2))) (q (q (w 0x19c419a812f05c2 0x198c27a8667027e 0x4ac004807100c2 0x22038c0610012) (w 0xf64038409b87b2 0x18433840718012 0x168429583968147 0x193c285838307d6)) (q (w 0xe940618503017e 0x1464326802505aa 0x184429a87bf012e 0x4fc03684f50c32) (w 0x196c038846f0cd2 0x2433180a309ee 0xe5c01340a980c2 0x20c428584a707ea)))))) (q (q (q (q (q (w 0x77a013c2d509ee 0x177c2ec83c3067a 0x189c30f86250162 0x10dc004846f004e) (w 0xf0c16d8044816b 0x18bc05880810bc6 0x11bc05a86330c5a 0x1162ba84370012)) (q (w 0x189c02381c10549 0x11e02f808d0696 0x18bc2ee85e3066d 0x142c01384a707ea) (w 0x14a41a580471062 0x11bc2b98575008a 0x9e16a84f70012 0x23bc0a28361013d))) (q (q (w 0x178c0af850b0fb2 0x18bc2a8853b0f7e 0x23c3f986330c5a 0x2423784bf05f6) (w 0x62022c2d509ee 0x660078301083a 0xbbc01382ad00fd 0x11400c83690482)) (q (w 0x5c43f1801d0cca 0x6b41938635019a 0x193c06a81070c9a 0x25c1b9851900d6) (w 0xa4087803900aa 0x9d405180a90cb2 0x19a409f806d0cb6 0x18433180710896)))) (q (q (q (w 0xce420b88468033 0xb2417589590796 0x149404a850e804f 0x4fc246864f05e2) (w 0xe0c30787c90cd2 0x13dc48982c90a5e 0x2427a86110f7e 0x28c014c0270cb2)) (q (w 0x18442c785350f7e 0x19a400c84f50c32 0x24331807108de 0x41c26f401980c2) (w 0x199421b81b68073 0x1c423780a309ee 0xf6400c80610012 0x11dc0de40198012))) (q (q (w 0x13d4308806d012e 0x2400c848700c2 0x11e0308665008b 0x14bc23382e5041d) (w 0xb241ed891302b6 0x28c27b80470cb6 0x19a409f806d098e 0x18443df86190b3e)) (q (w 0x18427a860f0f92 0x11e0048019090e 0xa1417a812d0a79 0x142c1c1803104f6) (w 0x68416a85030856 0x1141b5864d0e62 0x1b42638519012e 0x1efc30c8569102a))))) (q (q (q (q (w 0x183c3e485df0c22 0x11c00c848709ea 0xc6030800909ee 0x28c01880290cb5) (w 0x14d42c78669008e 0x13d430887bf0c32 0x6424380610cc6 0x12f43f640298012)) (q (w 0x193c1cb80c503aa 0x14ac42f84ab0abe 0x4f4284802b0a52 0x19c32c82870382) (w 0x7b427b82d300c6 0xfc0ff84451176 0x1f2401482010146 0x183c2b485350f7e))) (q (q (w 0x198c27a86190c22 0x121c0308669027e 0x241ec80090032 0x1cf401687268033) (w 0xae1ee80088053 0x282016c0190ef9 0x18443df86190a6a 0x1dbc01487728063)) (q (w 0x400180528053 0x6942798591007f 0x8d421e85750ade 0x13241fa87bd0f92) (w 0x542bd8535094a 0x24041d080590d82 0xa0c27b800905aa 0x188401d8118808b)))) (q (q (q (w 0x151c2b7805301be 0x86430c84bb0b1e 0x128423a823709ea 0x99c4a582d30ee2) (w 0xee00482830e9e 0x6400484750ee1 0x1a1403286a4808f 0x14d401d81710ede)) (q (w 0x13d436086190572 0xb400c8045008e 0x1734099403b8012 0x1f2407485750f6a) (w 0x183c01884bb0582 0x110410c86cb06ee 0x1dc4250847509ea 0x6427b874f0076))) (q (q (w 0x36201dc009005a 0x156427983c50006 0x17a42f385a3034e 0xfc04140038912) (w 0x15bc10284f30bf6 0xc254843b0aea 0x1f2411a84db05e6 0x14d41c183f50f7a)) (q (w 0xe8436080150af6 0x243a782d51202 0x1dba001c28309ee 0xa200ac019010a) (w 0xec3bc80150006 0x2372001c019005a 0x1dc43a384050356 0x156c00c873d0d0a))))))) (q (q (q (q (q (q (w 0x30400a8779008e 0x2400c80030172 0x131c0b64003805a 0x177c19884b70432) (w 0x2423484f50c1e 0x1cf404b8684802b 0x1a9428c80248077 0x1de43b780258e7a)) (q (w 0xc00c802d002a 0x1cf401087268007 0x1dd40158002802b 0x405e40038032) (w 0x6942aa85a90b22 0x24423a85750ade 0x18cc43b84f51182 0x105440587bf0c1e))) (q (q (w 0x161c3de858f081e 0xbe44a3823307de 0x627b80090506 0x140c342805b0019) (w 0x2174393875502da 0x243b787730e7a 0x11d4281400d898e 0x3201fc0090942)) (q (w 0x1d3c001802d0002 0xec3b740018032 0xa417c83ef001b 0xb400c80010ef2) (w 0x2ec44540018006 0x177c3e488770d42 0x1844307837f0f7e 0x12dc23487b309ea)))) (q (q (q (w 0xa627b8009098e 0x5417c83ef0075 0x1163bc80090ede 0xb400c80010052) (w 0xac00c87750006 0x103c20a808a8003 0x166c24989030f7e 0x5e431181cb05e2)) (q (w 0xe27b80c10592 0x47434d8823001d 0x1a1420f810507a2 0x643b787730d4a) (w 0x643a780030172 0x3040158001005a 0x146c1db8166808f 0x8440c384050862))) (q (q (w 0x1dbc3528685083e 0x4186802d0006 0x1d3c023844b0182 0x22a001c0190056) (w 0x103c20a87bf0e9e 0x72c17e859b0926 0x21ba023c2c90c46 0x1c9c28d882d077e)) (q (w 0x107c24684050862 0x1a943428211030e 0xb2418680470ede 0x28421f81e8808f) (w 0x1f2440587bf052e 0x166c1c182bb081e 0xbf429288370b32 0xb2431181cb05e2))))) (q (q (q (q (w 0x14e0be84f70012 0x1dbc352848d0e4d 0x11c0be882d00a6 0xc16480190e9e) (w 0x601680010056 0xe004815b0ee1 0x234c24686c10e4d 0x9600480250d4a)) (q (w 0x114015c15d0ee1 0x2406082d5004a 0xb400080030ede 0xac3bc40258032) (w 0x640018025001a 0x601680090002 0x14d4308803102e9 0xf7400040038c32))) (q (q (w 0x6433040018012 0x23dc22a40018002 0x1dba006c2690f9a 0x2423e80198a02) (w 0x9600488a90002 0xea015c7550011 0x14840e988d705da 0x167c2c785350082)) (q (w 0x102c3da883f0c66 0x2ac07a83d50c82 0x45409f807300f2 0x13dc17c80010506) (w 0xb62df85590b82 0x1342018c277014d 0xd7c275403b82f6 0x401886410076)))) (q (q (q (w 0xc63b880090702 0xd4c018802d07c1 0xe0422f81150ee2 0x1d6448d87511122) (w 0xe2400d876d004a 0xb600480190002 0xb2414080d70e81 0x241c0800105aa)) (q (w 0x1041d885568063 0x18b42c785350f7e 0xf5420587b50c66 0x4fc03980ab01ea) (w 0x13dc1418001022a 0x5c418982808077 0x4004811f0236 0x161c10b8056808b))) (q (q (w 0x11406a89590a6e 0xccc19c828f0046 0x1e3c27b80090506 0x8c1af87408047) (w 0xb423d80310076 0x6c3a882f90eda 0x943ac83891236 0x22a400480190002)) (q (w 0xc2c13f40198012 0x246c13a851912ea 0x9604e87428047 0x3fc03980af0199) (w 0x62016c08701ea 0x4bc27a40198056 0xbc4353402b8e52 0x240c080f907b6)))))) (q (q (q (q (q (w 0x1e0c0008115027e 0x2401582c90f02 0xae0008115027e 0xad413f822307f9) (w 0x1cfc018c2750a32 0x1e043c3878b0056 0xef2015c0190002 0x4fc097833505e2)) (q (w 0xee000847d022a 0x65420281ab0099 0xbac07380e31252 0x1cdc14986b5002e) (w 0x4541c4891b0036 0x163c2cf830d0002 0x2427a86190a6a 0x1494077894c808b))) (q (q (w 0x14d40008115027e 0x163c17580410506 0x11e00484f50c32 0x11f427a803b0089) (w 0xee00c80090002 0x146401187e304fd 0x423e80d704ea 0x1edc43287c48047)) (q (w 0x448d869f05f2 0x1864307858f0f92 0x8c39084f5009b 0x8e000800908fa) (w 0x246c0ca819f002d 0x1f04000800906d6 0xec011800108fa 0x246c35840238032)))) (q (q (q (w 0x45409f833505e2 0x2427a87af0002 0x133402781f68077 0xdc42c78548809f) (w 0x168427a840b0c32 0x1ac4027873305f2 0x1d240cf87af1236 0x6400480230076)) (q (w 0x2322011c02b0002 0xcd43d0403b8202 0x408a813f0076 0x1e8201dc00909ea) (w 0x1efc01d872d004e 0x1864308858f0a6a 0x64000811509ea 0x9401dc0090f32))) (q (q (w 0xac00080230f3a 0xfcc15c810c8047 0x237448986870f22 0x13dc250803f10ea) (w 0x18443df878b0002 0x643bf800909ea 0x246c35440258046 0xb2419a88dd05e2)) (q (w 0x1efc0008115027e 0x11f4000402b8c22 0x13d40158045009f 0x9401180190076) (w 0x2642f8402b8012 0x237433e83f30572 0x1cac0cf803f10ea 0x13dc02780010e42))))) (q (q (q (q (w 0x2427a86110f7e 0x1d0401f867e8077 0xfd415881e8808b 0x142c0a184a305f2) (w 0xb541d285030d52 0x408a813f007e 0x183c3e486190a6a 0x18443df84f710ee)) (q (w 0x14e141800909ea 0x7c3e2801d018d 0x102c46e82f906e2 0x1a3411686890ce6) (w 0x45409f891b00a6 0x163c263804f0002 0x8d430887bf0c32 0x2427a860f09ee))) (q (q (w 0x15609b800880a7 0xec0298195005a 0x264090403b8002 0x1ad417c87c501aa) (w 0x1cdc02a819f1236 0x13d430c858f0076 0x401580090032 0x660118025009e)) (q (w 0x67c01f802d0d15 0x1e343a180010f42 0x94011802b0032 0x8e01680008033) (w 0x6c0398871059d 0x24c07e80f30ea2 0x2416487590302 0x96004876d0002)))) (q (q (q (w 0xb8445381d90549 0x13d408a813f066a 0x2400c8001004a 0x9600480190c0e) (w 0x9400483d90029 0x8fc07640158032 0x1dd421f89130c4e 0x13d442383d90ee2)) (q (w 0x13dc09782c90666 0x400c8115027e 0x2430382eb0012 0xf4c1ce40258032) (w 0xae0cf851900d2 0x64016c09b0e79 0xec01880008077 0x120200ac015004a))) (q (q (w 0x2408a813f025e 0x26c3bc40258002 0x130a00ac019002a 0x24c32286a904be) (w 0x131c39d84750016 0x1aa2018c0090002 0x128442882f10126 0xc427a8377066a)) (q (w 0x6408a813f0592 0xc600484c70002 0x24c32583410d69 0xc43ad87370016) (w 0x2e0048001098e 0xebc205818b0865 0x213422981d10d6a 0x3b43e488630c02))))))))) (q (q (q (q (q (q (q (w 0x186430786170b1e 0x1d6c3cb87a909ea 0x146c00582eb004a 0x131c08a813f061a) (w 0x2e00080190012 0x40c780930d3d 0xad442c8074804b 0x94390869d033e)) (q (w 0x55c00340258002 0x15fa012c009004a 0x1d043a680450246 0x62c00484c70eba) (w 0xfc19740318002 0xee004892d0012 0xcc01d86f100e9 0x640c58031056a))) (q (q (w 0x64003800b0002 0x1d6c4aa40318012 0x9401886830d72 0x131c00480190016) (w 0x186c360400b802a 0x400480b9019e 0x964538008802b 0x409080db0249)) (q (w 0x64005890a8063 0xa42005c44b0012 0x408a828f015a 0x8e0c980228067) (w 0xba41f580330539 0x14d42c7828308e2 0x2423784f50c32 0x3ac018403b8592)))) (q (q (q (w 0x1b0a01fc0010166 0xe0c208840d0296 0x14bc0fc86c70926 0x45409f800906ee) (w 0x22a417582c90002 0x9401680090016 0x1a92022c0090c0e 0x229c341804f8136)) (q (w 0x67c15a803101ee 0x181c00080450012 0xb3c02740458012 0x11b40b88093005a) (w 0x114000803f032a 0x1160008045031e 0x114027c09b0ef9 0xe0c1f28460808b))) (q (q (w 0xddc29781f90c1e 0x4fc237803b09ea 0x243c18001022a 0xee3b782eb0592) (w 0xfc35381711301 0x13d430c859f0126 0x1ca4164876f08de 0x2400587810076)) (q (w 0xc201dc001008a 0x163c40982b507ce 0x1dbc23784f50c32 0xec39f800b0f02) (w 0xa0c0048001008a 0xfc1578728807f 0x114000803b0e7e 0x15d201dc0450f16))))) (q (q (q (q (w 0x1bcc1cb805d059a 0x408a813f05e2 0x167c164800909ee 0xfe30887bf0c32) (w 0x1a4c29881950be1 0x10401982b9002a 0xa0c175804712b2 0x13d430c85350b1e)) (q (w 0xec1e480010012 0xfc0fc40338e6e 0xb24285838305e2 0x1efc00484f71226) (w 0x6e433e403f8c22 0x4c2c982e10236 0x62c20f888106b2 0xfc34e86e901f6))) (q (q (w 0xa9c164850b07e6 0xfec01984f7004e 0x14d42c78115027e 0x1f2430887bf0c32) (w 0x2400584f50c1e 0xec1e480190002 0x1c84026874c8027 0x2401d84f50026)) (q (w 0x2400588a88027 0x8c00040138026 0x67c01840238076 0xbe414e80d50002) (w 0x13d430c858f0506 0x45c35a40338012 0xce01980010076 0x16a415b8591003d)))) (q (q (q (w 0x103c24a844d01c6 0x212c14e8041082a 0x4fc17c85a10b2a 0x14d41e48001022a) (w 0x177c0e686110f7e 0x18642c782830c1e 0xec27b84f50c2e 0x45c339401f8012)) (q (w 0x8e01180010076 0x8c1d280b900dd 0x7c000819f0076 0x13d430c85350066) (w 0xec1e480190012 0x11a404e8778803f 0x2400c801f08de 0x4c000803b0792))) (q (q (w 0xc407a82f68033 0x4c0cf831f056a 0x4e000803b0032 0xaa200cc5250011) (w 0x4009810103ae 0x2c00089230076 0x1622005c0130076 0x92c49a4013819e)) (q (w 0x9644b0401f8016 0x44ac841b0d3a 0x163c06680090016 0x186406a80f501f6) (w 0x2427a81211256 0x8e00081950282 0xc7446c804900f9 0x118c02589410406)))))) (q (q (q (q (q (w 0x65408f800b080a 0x4018c1010002 0x8e011848d0046 0x8e01180cf0001) (w 0x5c013803f0d39 0x14d42c78001022a 0x1f241fd86110f7e 0x167c30d801f0c1e)) (q (w 0x5e00484f50c32 0x7c00c803f0d25 0x13d430c859f0c36 0x8f401e40198012) (w 0x6435a852f07e6 0x1844011861b002e 0x13d430787c907f6 0x246c00483c90016))) (q (q (w 0x191c2a940178002 0xf5436085850816 0x35407181210172 0xa0c17c81c7053a) (w 0x408a813f0e42 0x186429a858f0e8a 0x5c27a860f0f92 0x1a7c01880090016)) (q (w 0x33c0008017032a 0x66000891b0002 0x154c27f82bf0a71 0x71c14e81c301c6) (w 0x45409f828305f2 0x18642c786110002 0x7e004800b09ea 0x13d4308846d08b5)))) (q (q (q (w 0x5c00c80090016 0x2200bc0170e9a 0x5e00b800b0c3a 0x177c30c858f0019) (w 0x2400584f50c1e 0xb840b9400d896e 0x27400040198faa 0x640054023802e)) (q (w 0x62407d86190b1e 0x20aa00cc0170002 0x18642c787d5001a 0xc6004800b09ea) (w 0x1864021800d0f25 0x183c2ef86110bae 0x1e84004800b09ea 0x74009400d8046))) (q (q (w 0x1ec1ca83f306fa 0x38c01a82b70882 0x212c3e28415081e 0xbe43db81c70d16) (w 0x1aac3cc879d003e 0x408a813f0062 0x183c3e486110f7e 0x163c28e80230506)) (q (w 0x2c27a86190a6a 0x4e00684f70012 0x66004801909e9 0x184400581db0f19) (w 0x3400980190f3a 0x36011800909ea 0x8c39940138e6e 0x1cbc34e80130052))))) (q (q (q (q (w 0x1cca00cc00d0e5a 0x5bc28c82e10f66 0x24374841f0ff6 0x62407d800d0e5a) (w 0x4c00b80010032 0x1f403b8692801b 0x1ad434d8403003e 0x67c3d4800f023e)) (q (w 0x18444a083d50832 0xe2400d800b09ea 0x5c0048001001a 0x35424887c48027) (w 0x13d430c858f0026 0x57435840138012 0x207c00786a900d2 0xf5420585a1033e))) (q (q (w 0x2400b800b1282 0x1ac200cc0130002 0x3c0ae86c90a32 0x224417c84d70d52) (w 0x3d43e280cd033e 0x163c00b801901aa 0x2400584f50c32 0x4c000800d0712)) (q (w 0x1cdc006c0011236 0x18440ed872a8027 0x4c004800b09ea 0x3600680230e66) (w 0x14400780890149 0xe41cf834f04da 0x3341dc889503ca 0x22dc09284cd00fa)))) (q (q (q (w 0x5c005819f103e 0x1304000800d0202 0x2430e8017001a 0x13c3c5400d8016) (w 0x9c39f400f801a 0x163c0068001022a 0x1efc1c586190a6a 0x4e00484f50c22)) (q (w 0x33401784630d11 0x2fc357892b024e 0xb8c42380050156 0xce400a815b05ce) (w 0x163c19286770592 0x2c27a86190a6a 0xb414180010012 0x18443df838b0026))) (q (q (w 0x16004800f09ea 0x14390815b0e55 0x1600780090016 0xac20585a10d4d) (w 0x240008519073a 0x76c3bf4013801a 0x13d430880130f0e 0x4e00680090016)) (q (w 0x43bc802b0d49 0x18642c786b907b2 0x56004801309ea 0x2430881db1259) (w 0x2427a80150016 0x16002800f0026 0x1400680250e51 0x3e006878a800b))))))) (q (q (q (w 0x1dfc004815b0015 0x14157873f001e 0x181c006c00d0002 0x56c496400f8012) (w 0x3c0058009001a 0x40b1873c801f 0x341ec800f000a 0x24006832f0012)) (q (w 0x94415e827a801f 0x119c1fb80030292 0x18642cf85030a5e 0x2c27a860f0f92) (w 0x8439e82d50012 0x3c3be82d5049a 0x2400584f50c22 0xb9416b4003800a))) (q (q (w 0x140c29784670722 0x1f240008115027e 0x167c3f882d50c1e 0x96c00484f50c32) (w 0x3c3be80030016 0x1c1818010801f 0x3c39e819f0fde 0x2400680050006)) (w 0x3400483d90002 0xdc00580090c3a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h59 h63 h64 h92 h100 h106 h112 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2526963 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1044 21),(R u106 Z2362 106),Z3829⟩,⟨Z262,Z1232,Z2664,Z3947⟩,⟨Z548,Z1584,(R u57 Z3124 57),Z4030⟩,⟨Z794,(R u37 Z1911 37),Z3568,Z4126⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1104 85),(R u112 Z2417 112),Z3874⟩,⟨Z378,Z1384,Z2764,Z3967⟩,⟨(R (R Z614 u92 92) u108 108),Z1646,Z3319,Z4050⟩,⟨(R u112 Z823 112),(R u101 Z1995 101),Z3620,(R Z4152 u126 126)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1167 85),Z2560,(R Z3906 u100 100)⟩,⟨Z471,Z1507,Z2829,Z3986⟩,⟨Z671,(R Z1734 u42 42),Z3427,(R Z4071 u114 114)⟩,⟨Z936,(R Z2060 u100 100),Z3726,Z936⟩⟩,⟨⟨Z150,Z1203,Z2648,(R Z3928 u100 100)⟩,⟨Z522,Z1553,Z2908,Z4010⟩,⟨Z747,(R u44 Z1827 44),Z3508,Z4094⟩,⟨Z983,(R (R u44 (R Z2245 u42 42) 44) u48 48),Z3786,Z983⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1062 85),(R u106 Z2373 106),Z3835⟩,⟨Z289,(R u57 Z1248 57),Z2670,(R Z3953 u114 114)⟩,⟨Z555,(R Z1603 u127 127),(R (R Z3180 u58 58) u64 64),(R Z4035 u90 90)⟩,⟨Z809,(R u101 Z1933 101),Z3575,(R Z4130 u124 124)⟩⟩,⟨⟨(R u65 Z62 65),Z1128,(R u112 Z2470 112),Z3880⟩,⟨Z405,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2771,(R Z3973 u114 114)⟩,⟨Z618,(R Z1655 u92 92),Z3325,Z4055⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1999 101),Z3661,(R Z4158 u126 126)⟩⟩,⟨⟨(R u65 Z115 65),Z1182,(R Z2567 u58 58),(R Z3915 u124 124)⟩,⟨(R u106 Z489 106),Z1513,Z2860,Z3991⟩,⟨Z684,Z1773,Z3447,Z4075⟩,⟨Z945,Z2170,Z3752,Z945⟩⟩,⟨⟨Z158,Z1218,Z2652,Z3934⟩,⟨Z530,Z1559,(R u57 Z2923 57),(R Z4014 u126 126)⟩,⟨Z768,(R u101 Z1889 101),Z3515,(R Z4098 u124 124)⟩,⟨Z989,(R u37 Z2287 37),Z3794,Z989⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1073 85),(R u63 Z2399 63),Z3859⟩,⟨Z309,(R (R Z1311 u28 28) u58 58),Z2700,(R Z3958 u124 124)⟩,⟨Z559,(R (R Z1628 u28 28) u64 64),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R Z4040 u90 90)⟩,⟨Z814,(R u37 Z1960 37),Z3591,(R Z4143 u114 114)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1140 21),(R u112 (R Z2484 u108 108) 112),Z3884⟩,⟨Z429,Z1470,(R (R Z2800 u114 114) u126 126),Z3977⟩,⟨(R Z643 u5 5),(R u37 (R u1 Z1672 1) 37),Z3334,Z4060⟩,⟨Z894,Z2023,Z3668,(R (R Z4165 u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z126 65),Z1193,(R Z2616 u59 59),Z3920⟩,⟨(R u106 Z500 106),Z1517,(R Z2881 u64 64),Z3998⟩,⟨Z719,Z1809,Z3467,(R Z4080 u100 100)⟩,⟨Z957,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3767,Z957⟩⟩,⟨⟨Z172,Z1224,Z2656,(R Z3938 u126 126)⟩,⟨Z539,(R u63 Z1563 63),(R u57 Z2928 57),Z4020⟩,⟨Z777,(R u101 Z1894 101),Z3522,(R (R Z4106 u100 100) u114 114)⟩,⟨(R Z1014 u28 28),(R (R Z2325 u105 105) u125 125),Z3814,(R Z1014 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1078 21),(R u112 Z2409 112),Z3864⟩,⟨Z344,Z1341,(R u37 (R u21 Z2720 21) 37),Z3963⟩,⟨(R Z586 u28 28),(R (R Z1632 u28 28) u64 64),(R u112 Z3310 112),(R Z4045 u90 90)⟩,⟨(R u112 Z819 112),(R u37 Z1974 37),Z3614,Z4148⟩⟩,⟨⟨Z88,(R u21 Z1144 21),Z2511,Z3900⟩,⟨Z459,Z1500,(R u63 Z2814 63),Z3982⟩,⟨Z656,(R u101 (R u65 Z1698 65) 101),Z3349,Z4065⟩,⟨Z903,(R u112 Z2046 112),Z3701,Z903⟩⟩,⟨⟨(R u65 Z130 65),Z1199,(R (R Z2642 u113 113) u123 123),Z3924⟩,⟨Z515,Z1529,Z2903,Z4006⟩,⟨Z728,(R Z1814 u100 100),Z3498,(R Z4088 u114 114)⟩,⟨Z971,(R u44 Z2231 44),Z3778,Z971⟩⟩,⟨⟨Z184,Z1228,Z2660,Z3943⟩,⟨Z544,(R u63 Z1572 63),(R u57 Z3111 57),(R Z4026 u114 114)⟩,⟨Z783,(R u101 Z1901 101),Z3545,(R Z4110 u100 100)⟩,⟨Z1034,(R (R Z2351 u42 42) u48 48),Z3824,Z1034⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1045 21),(R u112 (R u106 Z2366 106) 112),Z3830⟩,⟨Z284,(R u57 Z1239 57),Z2665,Z3948⟩,⟨Z550,Z1585,Z3166,(R Z4031 u124 124)⟩,⟨Z804,(R u37 Z1913 37),Z3570,Z4127⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1107 85),Z2421,Z3875⟩,⟨Z401,(R (R Z1388 u89 89) u92 92),Z2767,Z3968⟩,⟨(R (R Z615 u92 92) u108 108),Z1647,Z3321,Z4051⟩,⟨Z830,(R u101 Z1996 101),Z3635,Z4155⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1168 85),(R Z2562 u58 58),Z3908⟩,⟨Z476,Z1510,(R Z2856 u127 127),Z3987⟩,⟨Z678,(R u106 Z1756 106),Z3433,Z4072⟩,⟨Z941,(R u57 Z2083 57),Z3742,Z941⟩⟩,⟨⟨Z151,Z1213,Z2649,Z3930⟩,⟨Z524,Z1554,Z2909,(R Z4011 u124 124)⟩,⟨Z748,(R u44 Z1833 44),Z3509,Z4095⟩,⟨Z984,Z2276,Z3787,Z984⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1064 85),Z2382,Z3841⟩,⟨Z291,(R u57 Z1251 57),Z2680,Z3954⟩,⟨Z556,(R Z1605 u127 127),(R (R Z3181 u58 58) u64 64),(R Z4036 u90 90)⟩,⟨(R u112 Z810 112),(R u101 Z1937 101),Z3577,(R Z4131 u126 126)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1130 21),(R u112 Z2471 112),Z3881⟩,⟨Z406,(R (R Z1393 u89 89) u123 123),Z2773,Z3974⟩,⟨Z619,(R Z1657 u92 92),Z3327,(R Z4057 u114 114)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z2000 101),Z3663,(R Z4159 u126 126)⟩⟩,⟨⟨(R u65 Z116 65),Z1187,Z2594,(R Z3916 u126 126)⟩,⟨(R u106 Z492 106),Z1514,Z2863,(R Z3993 u100 100)⟩,⟨Z687,Z1775,Z3458,(R Z4076 u124 124)⟩,⟨Z946,Z2183,Z3756,Z946⟩⟩,⟨⟨Z159,Z1219,Z2653,Z3935⟩,⟨Z531,(R u63 Z1560 63),(R u57 Z2924 57),(R Z4017 u90 90)⟩,⟨Z772,(R u101 Z1890 101),Z3517,(R Z4099 u126 126)⟩,⟨Z990,(R u37 Z2291 37),Z3797,Z990⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 (R Z1075 u69 69) 85),(R u63 Z2401 63),Z3860⟩,⟨Z331,(R (R Z1312 u28 28) u58 58),(R u37 (R u21 Z2710 21) 37),(R Z3959 u126 126)⟩,⟨Z564,(R (R Z1629 u28 28) u64 64),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R (R Z4042 u90 90) u114 114)⟩,⟨Z815,(R u37 Z1969 37),Z3593,(R Z4144 u114 114)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1141 21),(R u112 (R Z2486 u108 108) 112),Z3886⟩,⟨(R u65 Z434 65),(R u85 Z1475 85),(R (R Z2804 u114 114) u126 126),(R Z3978 u124 124)⟩,⟨Z645,(R u37 (R u1 Z1677 1) 37),Z3335,Z4061⟩,⟨Z897,Z2024,Z3670,Z897⟩⟩,⟨⟨(R u65 Z127 65),Z1194,(R Z2618 u59 59),Z3921⟩,⟨(R u106 Z503 106),Z1518,(R Z2884 u64 64),(R Z4002 u114 114)⟩,⟨Z722,Z1811,Z3488,Z4083⟩,⟨Z959,(R (R Z2218 u105 105) u108 108),Z3773,Z959⟩⟩,⟨⟨Z175,Z1225,Z2657,Z3940⟩,⟨Z541,(R u63 Z1566 63),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4021⟩,⟨Z778,(R u101 Z1895 101),Z3524,(R Z4107 u100 100)⟩,⟨(R Z1015 u28 28),Z2329,Z3816,(R Z1015 u28 28)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1080 21),(R u112 Z2412 112),Z3866⟩,⟨(R Z352 u69 69),(R (R Z1363 u28 28) u59 59),(R u101 (R u85 Z2736 85) 101),(R Z3964 u90 90)⟩,⟨Z593,Z1636,(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z4046 u90 90)⟩,⟨Z820,Z1983,Z3615,Z4149⟩⟩,⟨⟨(R u1 Z91 1),Z1154,Z2542,(R Z3901 u90 90)⟩,⟨Z460,Z1501,(R u63 Z2815 63),(R Z3983 u90 90)⟩,⟨(R Z665 u69 69),Z1712,Z3399,Z4066⟩,⟨Z906,(R u112 Z2051 112),Z3703,Z906⟩⟩,⟨⟨Z139,Z1200,(R (R Z2644 u113 113) u123 123),Z3925⟩,⟨Z517,Z1540,Z2904,Z4007⟩,⟨Z736,(R Z1815 u100 100),Z3500,Z4090⟩,⟨Z972,(R u44 Z2232 44),Z3780,Z972⟩⟩,⟨⟨(R Z189 u100 100),Z1229,Z2661,(R Z3944 u90 90)⟩,⟨Z545,(R u63 Z1573 63),(R u57 Z3112 57),Z4027⟩,⟨Z785,(R u101 (R Z1904 u69 69) 101),Z3563,(R (R Z4111 u100 100) u124 124)⟩,⟨(R Z1036 u92 92),(R Z2353 u48 48),Z3825,(R Z1036 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u21 (R Z1059 u5 5) 21),(R u112 (R u106 Z2368 106) 112),Z3832⟩,⟨Z287,(R u57 Z1242 57),Z2666,(R Z3949 u100 100)⟩,⟨Z551,Z1591,Z3178,(R Z4032 u126 126)⟩,⟨Z805,Z1931,Z3572,Z4128⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1110 85),(R Z2434 u127 127),Z3876⟩,⟨Z403,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2768,(R Z3969 u100 100)⟩,⟨(R (R Z616 u92 92) u108 108),(R Z1653 u92 92),Z3322,Z4052⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1997 101),Z3639,(R Z4156 u124 124)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1170 85),(R Z2563 u58 58),(R Z3910 u114 114)⟩,⟨(R Z481 u42 42),Z1511,(R Z2858 u127 127),Z3988⟩,⟨Z680,(R (R Z1761 u100 100) u114 114),Z3434,Z4073⟩,⟨Z943,(R Z2086 u42 42),Z3746,Z943⟩⟩,⟨⟨Z156,Z1216,Z2650,(R Z3932 u114 114)⟩,⟨Z528,(R u63 Z1557 63),Z2910,(R Z4012 u124 124)⟩,⟨Z749,(R u37 Z1879 37),Z3510,Z4096⟩,⟨Z985,(R u37 Z2278 37),Z3789,Z985⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1066 85),(R u63 Z2394 63),Z3854⟩,⟨Z305,Z1305,(R (R (R Z2697 u100 100) u114 114) u124 124),Z3955⟩,⟨Z557,Z1606,(R Z3182 u64 64),(R Z4037 u90 90)⟩,⟨(R u112 Z812 112),(R u101 Z1938 101),Z3578,(R Z4141 u114 114)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1131 21),(R u112 (R Z2482 u108 108) 112),Z3882⟩,⟨(R u1 Z408 1),Z1447,Z2776,Z3975⟩,⟨Z621,(R Z1658 u92 92),Z3328,Z4058⟩,⟨(R u85 (R u65 Z862 65) 85),Z2009,Z3665,(R Z4162 u124 124)⟩⟩,⟨⟨(R u65 Z117 65),Z1188,Z2607,Z3918⟩,⟨Z496,Z1515,Z2866,(R Z3994 u100 100)⟩,⟨Z694,Z1784,Z3460,(R Z4077 u126 126)⟩,⟨Z954,(R Z2196 u59 59),Z3757,Z954⟩⟩,⟨⟨Z160,Z1222,Z2654,Z3936⟩,⟨Z532,Z1561,(R u57 Z2925 57),Z4018⟩,⟨Z773,(R u101 Z1891 101),Z3519,(R Z4100 u126 126)⟩,⟨(R Z1011 u28 28),(R u101 Z2304 101),Z3810,(R Z1011 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1076,(R u63 Z2402 63),Z3861⟩,⟨Z334,(R Z1313 u58 58),(R u37 (R u21 Z2716 21) 37),Z3961⟩,⟨Z565,(R Z1630 u64 64),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R Z4043 u90 90)⟩,⟨(R u112 Z816 112),(R u37 Z1970 37),Z3596,(R (R Z4145 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1142 21),(R u112 (R Z2487 u108 108) 112),Z3895⟩,⟨(R u65 Z443 65),(R u85 Z1481 85),Z2806,(R Z3979 u126 126)⟩,⟨Z647,(R u37 (R u1 Z1678 1) 37),Z3339,(R Z4062 u124 124)⟩,⟨Z898,Z2030,Z3672,Z898⟩⟩,⟨⟨(R u65 Z128 65),Z1195,(R Z2619 u59 59),Z3922⟩,⟨Z512,Z1519,(R Z2885 u64 64),Z4003⟩,⟨Z723,(R Z1812 u100 100),Z3491,Z4084⟩,⟨Z962,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3774,Z962⟩⟩,⟨⟨Z178,Z1226,Z2658,Z3941⟩,⟨Z542,(R u63 Z1569 63),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R Z4022 u100 100)⟩,⟨Z779,(R u101 Z1896 101),Z3525,(R Z4108 u100 100)⟩,⟨Z1021,Z2339,Z3820,Z1021⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1083 21),(R u112 Z2413 112),Z3868⟩,⟨Z353,(R (R Z1364 u28 28) u59 59),(R u101 (R u85 Z2742 85) 101),Z3965⟩,⟨Z596,Z1640,Z3317,(R (R Z4047 u90 90) u124 124)⟩,⟨(R u112 Z821 112),(R u101 Z1985 101),Z3616,Z4150⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1156 85),Z2548,Z3902⟩,⟨Z462,Z1504,(R u63 Z2823 63),(R Z3984 u90 90)⟩,⟨(R Z669 u69 69),Z1724,Z3410,(R Z4067 u100 100)⟩,⟨Z921,(R u112 Z2052 112),Z3716,Z921⟩⟩,⟨⟨Z141,Z1201,(R (R Z2646 u113 113) u123 123),Z3926⟩,⟨Z518,(R (R Z1548 u90 90) u126 126),Z2906,Z4008⟩,⟨Z737,(R u44 Z1820 44),Z3501,Z4092⟩,⟨Z980,(R u44 Z2233 44),Z3783,Z980⟩⟩,⟨⟨(R Z190 u100 100),Z1230,Z2662,Z3945⟩,⟨Z546,Z1574,(R u63 (R u57 Z3117 57) 63),Z4028⟩,⟨Z789,Z1905,Z3564,(R (R Z4112 u100 100) u126 126)⟩,⟨(R Z1037 u92 92),(R u112 (R u106 Z2356 106) 112),Z3826,(R Z1037 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1060 85),(R u112 Z2370 112),Z3833⟩,⟨Z288,(R u57 Z1245 57),Z2667,Z3951⟩,⟨Z554,Z1596,(R (R Z3179 u58 58) u64 64),(R Z4034 u90 90)⟩,⟨(R u112 Z807 112),(R u101 Z1932 101),Z3574,Z4129⟩⟩,⟨⟨Z61,(R u85 Z1111 85),(R u112 Z2463 112),Z3879⟩,⟨Z404,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2770,Z3971⟩,⟨(R (R Z617 u92 92) u108 108),(R Z1654 u92 92),Z3323,(R Z4053 u100 100)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1998 101),Z3641,(R Z4157 u124 124)⟩⟩,⟨⟨Z113,(R u85 Z1171 85),(R Z2565 u58 58),Z3913⟩,⟨Z486,Z1512,Z2859,Z3990⟩,⟨Z681,Z1765,Z3439,Z4074⟩,⟨Z944,(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3749,Z944⟩⟩,⟨⟨Z157,Z1217,Z2651,Z3933⟩,⟨Z529,Z1558,Z2911,(R Z4013 u126 126)⟩,⟨Z751,(R u37 (R Z1888 u5 5) 37),Z3512,(R Z4097 u124 124)⟩,⟨Z988,(R u37 Z2281 37),Z3793,Z988⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1068 85),(R u63 Z2398 63),Z3858⟩,⟨Z308,(R (R Z1310 u28 28) u58 58),(R (R (R Z2699 u100 100) u114 114) u124 124),Z3956⟩,⟨Z558,(R Z1627 u28 28),(R u63 Z3225 63),(R (R Z4038 u90 90) u100 100)⟩,⟨(R u112 Z813 112),Z1958,Z3579,(R Z4142 u114 114)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1133 21),(R u112 (R Z2483 u108 108) 112),Z3883⟩,⟨(R u1 Z415 1),(R u21 Z1449 21),Z2795,Z3976⟩,⟨Z622,(R u37 (R u1 Z1666 1) 37),Z3331,Z4059⟩,⟨(R u85 (R u65 Z868 65) 85),Z2011,Z3666,(R Z4163 u126 126)⟩⟩,⟨⟨(R u65 Z118 65),Z1190,(R Z2615 u59 59),Z3919⟩,⟨(R u106 Z498 106),Z1516,(R Z2880 u64 64),Z3997⟩,⟨Z700,Z1808,Z3465,(R Z4079 u100 100)⟩,⟨Z956,Z2214,Z3763,Z956⟩⟩,⟨⟨Z161,Z1223,Z2655,(R Z3937 u124 124)⟩,⟨Z534,(R u63 Z1562 63),(R u57 Z2927 57),Z4019⟩,⟨Z775,(R u101 Z1892 101),Z3521,(R Z4104 u100 100)⟩,⟨(R Z1013 u28 28),(R u101 Z2317 101),Z3813,(R Z1013 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1077 21),(R Z2404 u48 48),Z3862⟩,⟨Z335,(R (R Z1314 u28 28) u58 58),(R u37 (R u21 Z2719 21) 37),Z3962⟩,⟨Z566,(R (R Z1631 u28 28) u64 64),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z4044 u90 90)⟩,⟨(R u112 Z818 112),(R u37 Z1972 37),Z3608,(R (R Z4146 u114 114) u126 126)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1143 21),(R u57 Z2490 57),Z3899⟩,⟨(R (R Z455 u89 89) u105 105),(R u85 Z1487 85),(R u63 Z2811 63),Z3981⟩,⟨Z648,(R u101 (R u65 Z1692 65) 101),Z3341,(R Z4063 u126 126)⟩,⟨Z901,(R u112 Z2045 112),Z3684,Z901⟩⟩,⟨⟨(R u65 Z129 65),Z1196,(R (R Z2641 u113 113) u123 123),(R Z3923 u90 90)⟩,⟨Z513,Z1520,Z2895,Z4004⟩,⟨Z724,(R Z1813 u100 100),Z3495,(R Z4087 u114 114)⟩,⟨Z970,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3776,Z970⟩⟩,⟨⟨Z181,Z1227,Z2659,Z3942⟩,⟨Z543,(R u63 Z1571 63),(R u63 (R u57 Z3106 57) 63),Z4024⟩,⟨Z780,(R u101 Z1898 101),Z3540,(R Z4109 u100 100)⟩,⟨Z1022,Z2349,Z3823,Z1022⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1085 21),(R u112 Z2415 112),Z3873⟩,⟨Z374,(R (R Z1365 u28 28) u59 59),Z2753,Z3966⟩,⟨(R Z613 u108 108),Z1641,Z3318,(R (R Z4048 u90 90) u126 126)⟩,⟨(R u112 Z822 112),(R u101 Z1986 101),Z3619,(R Z4151 u124 124)⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1166 85),Z2554,Z3905⟩,⟨Z465,Z1506,(R u63 Z2824 63),Z3985⟩,⟨(R Z670 u69 69),Z1728,Z3412,Z4069⟩,⟨(R (R Z934 u90 90) u114 114),(R u112 Z2057 112),Z3725,(R (R Z934 u90 90) u114 114)⟩⟩,⟨⟨Z148,Z1202,Z2647,Z3927⟩,⟨Z520,(R (R Z1551 u90 90) u126 126),Z2907,Z4009⟩,⟨Z745,Z1822,Z3505,Z4093⟩,⟨Z982,(R u44 Z2243 44),Z3784,Z982⟩⟩,⟨⟨Z258,Z1231,Z2663,Z3946⟩,⟨Z547,Z1580,(R u63 (R u57 Z3118 57) 63),Z4029⟩,⟨Z791,(R u37 Z1907 37),Z3566,(R Z4125 u114 114)⟩,⟨(R Z1040 u92 92),(R u112 Z2359 112),Z3827,(R Z1040 u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
