import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2695528 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 57349) (lf 57349)) (node (lf 8412490009117514285188) (lf 589891) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 565315) (lf 62129454243941)) (node (node (lf 4899282953) (lf 3342691) (lf 4899282953) (lf 4899282953)) (lf 15906218125) (lf 15906611405) (lf 139104127393965)) (node (node (lf 3691241495) (lf 117657408552976) (lf 3691241495) (lf 3691241495)) (lf 12148170899) (lf 6510272585) (lf 1728691)) (node (node (lf 86441664369572614550765582) (lf 15435874339) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738221977645) (lf 123710025162911) (lf 210014909087806))) (node (node (node (lf 873787397950718084) (lf 3473719) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059360903) (lf 16644595832) (lf 100617059360903) (lf 100617059360903)) (lf 1026932878448541828) (lf 66528037642313)) (node (node (lf 87420906365063) (lf 3309933) (lf 87420906365063) (lf 87420906365063)) (lf 16040468655) (lf 13893165199) (lf 131407143362735)) (node (node (lf 1543675913) (lf 13087506460) (lf 1543675913) (lf 1543675913)) (lf 16443220149) (lf 16846135515) (lf 2007269)) (node (node (lf 6509830175) (lf 117659019165736) (lf 6509830175) (lf 6509830175)) (lf 106115557138605) (lf 141302345474257) (lf 3187075))) (node (node (node (lf 11074117765) (lf 3342661) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824393) (lf 15772336214) (lf 97318121824393) (lf 97318121824393)) (lf 4899512329) (lf 1117020816129425576)) (node (node (lf 7674638256168252850316) (lf 3252619) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416572945) (lf 132506252353741) (lf 141303419314353)) (node (node (lf 120407194837147) (lf 10603749406) (lf 120407194837147) (lf 120407194837147)) (lf 12282405033) (lf 12839492374438441746460) (lf 2056315)) (node (node (lf 106113677893777) (lf 125356405981236) (lf 106113677893777) (lf 106113677893777)) (lf 35738356211743) (lf 59930430972003) (lf 3293455))) (node (node (node (lf 10134610055) (lf 3424599) (lf 10134610055) (lf 10134610055)) (node (lf 3288703013) (lf 138553766936676) (lf 3288703013) (lf 3288703013)) (lf 1925339) (lf 68727060930637)) (node (node (lf 29139004465171) (lf 3359103) (lf 29139004465171) (lf 29139004465171)) (lf 132503030833297) (lf 134155184259268) (lf 679987)) (node (node (lf 103914386186381) (lf 12214255651) (lf 103914386186381) (lf 103914386186381)) (lf 4228341787) (lf 139103053652125) (lf 14020088513050138345532)) (node (node (lf 29140078370853) (lf 15772074038) (lf 29140078370853) (lf 29140078370853)) (lf 864796144299262110) (lf 13208364209916567371846) (lf 3359007)))) (node (node (node (node (lf 548871) (lf 3457327) (lf 548871) (lf 548871)) (node (lf 30239321546759) (lf 15033172035) (lf 30239321546759) (lf 30239321546759)) (lf 1614019) (lf 66528037642343)) (node (node (lf 15944059559941) (lf 3457381) (lf 15944059559941) (lf 15944059559941)) (lf 4228259887) (lf 1695823) (lf 1957999)) (node (node (lf 47832447049751) (lf 15771762704) (lf 47832447049751) (lf 47832447049751)) (lf 6863008549520194945170) (lf 991319) (lf 8121131109)) (node (node (lf 7010483411371519295630) (lf 16107044899) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 68723839311901) (lf 1008928926708908190) (lf 141304224751841))) (node (node (node (lf 4630585349) (lf 3277117) (lf 4630585349) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 15033172040) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 56629748359175) (lf 108807456308923179341512744)) (node (node (lf 113810124972175) (lf 3342703) (lf 113810124972175) (lf 113810124972175)) (lf 16040583343) (lf 8781650092566125265038) (lf 62129856946281)) (node (node (lf 188425) (lf 125354795368476) (lf 188425) (lf 188425)) (lf 34638307581975) (lf 14967070875) (lf 16712130775)) (node (node (lf 4362346525) (lf 11275165736) (lf 4362346525) (lf 4362346525)) (lf 103915996946589) (lf 1153045214564942032) (lf 3293443))) (node (node (node (lf 13221798021) (lf 3375433) (lf 13221798021) (lf 13221798021)) (node (lf 8560081976655523119240) (lf 125359358771296) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 647235) (lf 893035)) (node (node (lf 82814444134824463330082835) (lf 3449251) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 91880723694654925561987088) (lf 1080987069898670284) (lf 8892402629997261095088)) (node (node (lf 981886983818403986) (lf 123155906297886) (lf 981886983818403986) (lf 981886983818403986)) (lf 16711606441) (lf 16980353243) (lf 1007707)) (node (node (lf 864779649745649808) (lf 131953475846196) (lf 864779649745649808) (lf 864779649745649808)) (lf 4362592287) (lf 107598678058756990325784612) (lf 3293463))) (node (node (node (lf 13355901063) (lf 3227993) (lf 13355901063) (lf 13355901063)) (node (lf 7315234853) (lf 136354877866086) (lf 7315234853) (lf 7315234853)) (lf 6241787981) (lf 110016382146554406048989228)) (node (node (lf 99516339626131) (lf 3473791) (lf 99516339626131) (lf 99516339626131)) (lf 7084346957107568115856) (lf 1098999269451923604) (lf 2007267)) (node (node (lf 8117288054694580748428) (lf 548899) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12819325083) (lf 6510338135) (lf 141304224768221)) (node (node (lf 55528088969221) (lf 12885450816) (lf 55528088969221) (lf 55528088969221)) (lf 35738356260897) (lf 13208364209366475784230) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 56628540137479) (lf 15435874371) (lf 56628540137479) (lf 56628540137479)) (lf 1613893) (lf 66527500754985)) (node (node (lf 95118293082253) (lf 3408231) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 7449731143) (lf 7584211023)) (node (node (lf 118209782145171) (lf 86871887822876) (lf 118209782145171) (lf 118209782145171)) (lf 11363716799950764785700) (lf 1549304248956272712) (lf 7852564533)) (node (node (lf 8191210140627843072142) (lf 16912449571) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 68723570745373) (lf 6510338129) (lf 141304224555201))) (node (node (node (lf 4630683653) (lf 3408193) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 1925192) (lf 26940786663461) (lf 26940786663461)) (lf 127007486173319) (lf 136905372803303)) (node (node (lf 927837190414786694) (lf 3457393) (lf 927837190414786694) (lf 927837190414786694)) (lf 26941189333009) (lf 62127843418185) (lf 111225344864161882050265136)) (node (node (lf 1269787) (lf 131951865233436) (lf 1269787) (lf 1269787)) (lf 1396149973036613654) (lf 1810525) (lf 16577650871)) (node (node (lf 4362346513) (lf 138549740404776) (lf 4362346513) (lf 4362346513)) (lf 7084401006900703232156) (lf 1153045214564843680) (lf 3416479))) (node (node (node (lf 2617434119) (lf 3539273) (lf 2617434119) (lf 2617434119)) (node (lf 1532077) (lf 131956428636256) (lf 1532077) (lf 1532077)) (lf 1695949) (lf 1941739)) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 1761491) (lf 1007733)) (node (node (lf 33537051025429) (lf 15771877406) (lf 33537051025429) (lf 33537051025429)) (lf 16711688361) (lf 16980386013) (lf 16980598971)) (node (node (lf 319523) (lf 12214362166) (lf 319523) (lf 319523)) (lf 4228309023) (lf 9003074085041039229124) (lf 3490073))) (node (node (node (lf 2751537159) (lf 3342685) (lf 2751537159) (lf 2751537159)) (node (lf 12685025453) (lf 16643981419) (lf 12685025453) (lf 12685025453)) (lf 7315628109) (lf 132507057823949)) (node (node (lf 10537312389) (lf 10939924496) (lf 10537312389) (lf 10537312389)) (lf 3691421747) (lf 12617996332616565440534) (lf 2023651)) (node (node (lf 1302559) (lf 589859) (lf 1302559) (lf 1302559)) (lf 9224227824150620029082) (lf 6376087583) (lf 9445872513900345131228)) (node (node (lf 88255274414894044026257412) (lf 123158187999296) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1441187619047604256) (lf 131407143297191) (lf 3227943)))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 1335431) (lf 1335431)) (node (lf 96218610196615) (lf 1597547) (lf 96218610196615) (lf 96218610196615)) (lf 15369609413) (lf 62129454227497)) (node (node (lf 1171471) (lf 3178857) (lf 1171471) (lf 1171471)) (lf 91277957943850287122137102) (lf 16040730831) (lf 110620845065368920025317422)) (node (node (lf 118209782145159) (lf 98966515908636) (lf 118209782145159) (lf 118209782145159)) (lf 12148170917) (lf 6376087635) (lf 16712114357)) (node (node (lf 18144022470673) (lf 105564391079976) (lf 18144022470673) (lf 18144022470673)) (lf 139101174472891) (lf 123710025212065) (lf 141303419248833))) (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (node (lf 10920940892388331929608) (lf 123159664394326) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 44535120453701) (lf 132506789388457)) (node (node (lf 82209907429036952849072136) (lf 3391859) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35737416605737) (lf 62128917192721) (lf 141303419363565)) (node (node (lf 10404369013426366930962) (lf 92369580261406) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12282290327) (lf 68725987057693) (lf 17249018101)) (node (node (lf 106113677910173) (lf 13087703092) (lf 106113677910173) (lf 106113677910173)) (lf 35738356244535) (lf 106993846205060452603936802) (lf 3547567))) (node (node (node (lf 9597689991) (lf 3293515) (lf 9597689991) (lf 9597689991)) (node (lf 1925295) (lf 15301697636) (lf 1925295) (lf 1925295)) (lf 1695939) (lf 1941613)) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318390276241) (lf 14430134419) (lf 1007699)) (node (node (lf 85837127663781805736280084) (lf 11274616867) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136352328237224) (lf 139103322218653) (lf 68726792364093)) (node (node (lf 1368227) (lf 123157516910646) (lf 1368227) (lf 1368227)) (lf 106115691307167) (lf 9003074083391570215076) (lf 3326235))) (node (node (node (lf 4899020805) (lf 3342687) (lf 4899020805) (lf 4899020805)) (node (lf 11611185293) (lf 136355548954736) (lf 11611185293) (lf 11611185293)) (lf 15906513101) (lf 132507057627309)) (node (node (lf 1237015) (lf 105562780467216) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 1108007568553951382) (lf 2056403)) (node (node (lf 52228882915351) (lf 15033172003) (lf 52228882915351) (lf 52228882915351)) (lf 68723839311931) (lf 105784551419033653416149022) (lf 9335178535360133824700)) (node (node (lf 125906229502117) (lf 15772155968) (lf 125906229502117) (lf 125906229502117)) (lf 12953559201) (lf 9076843046387410583718) (lf 3457321))))) (node (node (node (node (node (lf 155653) (lf 3260715) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 1597512) (lf 1368103) (lf 1368103)) (lf 581699) (lf 66527500755045)) (node (node (lf 92918464454791) (lf 3375461) (lf 92918464454791) (lf 92918464454791)) (lf 8707709976289488437388) (lf 14832738445) (lf 8855504637150434525356)) (node (node (lf 5838725143) (lf 123154966773776) (lf 5838725143) (lf 5838725143)) (lf 12550856883) (lf 794711) (lf 9224480056518695862450)) (node (node (lf 122606352326799) (lf 15436374118) (lf 122606352326799) (lf 122606352326799)) (lf 35738221977629) (lf 123710025097375) (lf 210014908956734))) (node (node (node (lf 1089541) (lf 3506487) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 16912449603) (lf 127005875364007) (lf 127005875364007)) (lf 1630279) (lf 66528037642281)) (node (node (lf 96216999387271) (lf 3342701) (lf 96216999387271) (lf 96216999387271)) (lf 12819226791) (lf 16040845519) (lf 1080995317913600174)) (node (node (lf 188437) (lf 10469572636) (lf 188437) (lf 188437)) (lf 12148056213) (lf 14832853147) (lf 16443547829)) (node (node (lf 35736342749201) (lf 123156577386536) (lf 35736342749201) (lf 35736342749201)) (lf 139101174472885) (lf 123709890896033) (lf 3195139))) (node (node (node (lf 13221601413) (lf 3211591) (lf 13221601413) (lf 13221601413)) (node (lf 11342766217) (lf 131955757547606) (lf 11342766217) (lf 11342766217)) (lf 5436416009) (lf 1117024664621465768)) (node (node (lf 7674638256168252850312) (lf 3375481) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446953) (lf 123709085556881) (lf 132506789224625)) (node (node (lf 837756402579759250) (lf 13087522846) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711606453) (lf 15101305051) (lf 1024123)) (node (node (lf 123705863938193) (lf 126455917625396) (lf 123705863938193) (lf 123705863938193)) (lf 4362592311) (lf 59930430971941) (lf 3457297))) (node (node (node (lf 11208351879) (lf 3473751) (lf 11208351879) (lf 11208351879)) (node (lf 4094042157) (lf 15435915366) (lf 4094042157) (lf 4094042157)) (lf 1053962173398220994) (lf 68727060930605)) (node (node (lf 1946329093) (lf 3383707) (lf 1946329093) (lf 1946329093)) (lf 106114751733905) (lf 120960373522580) (lf 13651140117477859147826)) (node (node (lf 88521223348365) (lf 12215148598) (lf 88521223348365) (lf 88521223348365)) (lf 12819341499) (lf 9298167940976811278492) (lf 114852565098911132447113276)) (node (node (lf 55528357437477) (lf 131953610063926) (lf 55528357437477) (lf 55528357437477)) (lf 860289795624386718) (lf 13208364209916567371814) (lf 3490079)))) (node (node (node (node (lf 548883) (lf 3178801) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 15033983072) (lf 56628540153895) (lf 56628540153895)) (lf 1630403) (lf 62129454243913)) (node (node (lf 42333143965709) (lf 3506533) (lf 42333143965709) (lf 42333143965709)) (lf 7449485359) (lf 5436465223) (lf 7584211047)) (node (node (lf 84023517546408279781031942) (lf 131951059927056) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1482805) (lf 794697) (lf 8121131061)) (node (node (lf 8191075032088930599054) (lf 16107462768) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 33538661785629) (lf 1004422578034032798) (lf 141304224751809))) (node (node (node (lf 2483134469) (lf 3211583) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707362447522) (lf 15301640264) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 98530627489893313900199942) (lf 132506789404901)) (node (node (lf 113811198713999) (lf 3375473) (lf 113811198713999) (lf 113811198713999)) (lf 16040452239) (lf 1712209) (lf 62129856946225)) (node (node (lf 270357) (lf 126454307012636) (lf 270357) (lf 270357)) (lf 1396149973036711974) (lf 14698569883) (lf 16712130743)) (node (node (lf 6509830173) (lf 15771959336) (lf 6509830173) (lf 6509830173)) (lf 139100905971885) (lf 1013431976714698912) (lf 3318163))) (node (node (node (lf 1105927) (lf 3408201) (lf 1105927) (lf 1105927)) (node (lf 10994736881380318609442) (lf 126458870415456) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 745551) (lf 909419)) (node (node (lf 10134659219) (lf 3473785) (lf 10134659219) (lf 10134659219)) (lf 91882494582086001678942224) (lf 1080978823360118928) (lf 9445818464107209818288)) (node (node (lf 981886983952621714) (lf 125354929586206) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953493673) (lf 14832853149) (lf 1007675)) (node (node (lf 1008911880453079196) (lf 136351522422836) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 4228341815) (lf 107598678076773038304034852) (lf 3375385))) (node (node (node (lf 13356032135) (lf 3178845) (lf 13356032135) (lf 13356032135)) (node (lf 7315365933) (lf 138553901154406) (lf 7315365933) (lf 7315365933)) (lf 7315529805) (lf 110016824881924623630434348)) (node (node (lf 10537312403) (lf 3506559) (lf 10537312403) (lf 10537312403)) (lf 8855301943827497320616) (lf 134155184144532) (lf 2007251)) (node (node (lf 8117414157133615939732) (lf 1597475) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16845889723) (lf 6510338127) (lf 141304224768189)) (node (node (lf 55528894341157) (lf 13087801408) (lf 55528894341157) (lf 55528894341157)) (lf 1441187619047702576) (lf 131407277777095) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 15436636262) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 55530505183301) (lf 57731273269289)) (node (node (lf 112710479126669) (lf 3424615) (lf 112710479126669) (lf 112710479126669)) (lf 4228243471) (lf 7449862223) (lf 7584210991)) (node (node (lf 100615985488007) (lf 10469269532) (lf 100615985488007) (lf 100615985488007)) (lf 11363716799950764785684) (lf 1794139) (lf 16980582645)) (node (node (lf 8191210140077751713934) (lf 16912769148) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 95507501207548606221221916) (lf 6510321697) (lf 141303956250849))) (node (node (node (lf 4630814725) (lf 3440961) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 16107044936) (lf 22542605918217) (lf 22542605918217)) (lf 127008023044231) (lf 132506789404841)) (node (node (lf 927837191354310790) (lf 3482023) (lf 927837191354310790) (lf 927837191354310790)) (lf 62125695688745) (lf 62128917192781) (lf 13577312605488510795824)) (node (node (lf 17044376608787) (lf 136349911810076) (lf 17044376608787) (lf 17044376608787)) (lf 11437260579116744491030) (lf 68725987057755) (lf 2039929)) (node (node (lf 6509830161) (lf 100067638165556) (lf 6509830161) (lf 6509830161)) (lf 9298023808194401697964) (lf 1153045214430625952) (lf 3449251))) (node (node (node (lf 4764917767) (lf 3162443) (lf 4764917767) (lf 4764917767)) (node (lf 1925293) (lf 136354475212896) (lf 1925293) (lf 1925293)) (lf 1679555) (lf 1958123)) (node (node (lf 12013723795) (lf 3375485) (lf 12013723795) (lf 12013723795)) (lf 106114751783057) (lf 1794259) (lf 958563)) (node (node (lf 51129237069845) (lf 131951999451166) (lf 51129237069845) (lf 51129237069845)) (lf 105565331554472) (lf 15101304989) (lf 16846119099)) (node (node (lf 417827) (lf 13087719478) (lf 417827) (lf 417827)) (lf 4228243487) (lf 9003074085041039229092) (lf 3522841))) (node (node (node (lf 4899020807) (lf 3211615) (lf 4899020807) (lf 4899020807)) (node (lf 11879686285) (lf 16644923512) (lf 11879686285) (lf 11879686285)) (lf 7315496973) (lf 132507057823917)) (node (node (lf 12147990677) (lf 92368640737296) (lf 12147990677) (lf 12147990677)) (lf 3959857203) (lf 122609976533143) (lf 2023635)) (node (node (lf 52229017165847) (lf 1335368) (lf 52229017165847) (lf 52229017165847)) (lf 1548349) (lf 6376054863) (lf 9445872513900345131196)) (node (node (lf 125905692598437) (lf 125357211287616) (lf 125905692598437) (lf 125905692598437)) (lf 1441187618913386528) (lf 9076870068535266394310) (lf 3375401)))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 16107044931) (lf 127005338443943) (lf 127005338443943)) (lf 13758931077) (lf 66527500738633)) (node (node (lf 17043571204103) (lf 3211625) (lf 17043571204103) (lf 17043571204103)) (lf 11879702695) (lf 14027448463) (lf 132507192058063)) (node (node (lf 819742003734659206) (lf 100066027552796) (lf 819742003734659206) (lf 819742003734659206)) (lf 12148170901) (lf 6376087579) (lf 16980549861)) (node (node (lf 35736342749213) (lf 11274838056) (lf 35736342749213) (lf 35736342749213)) (lf 103916399665309) (lf 141302345490641) (lf 1157563659344281792))) (node (node (node (lf 11074084997) (lf 3178821) (lf 11074084997) (lf 11074084997)) (node (lf 10920940892388331913224) (lf 125358687682646) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 40136939708425) (lf 136904835899561)) (node (node (lf 6493974569610265067656) (lf 3473779) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941055115281) (lf 132506252353743) (lf 141303419363537)) (node (node (lf 10404369013426501148690) (lf 98966650126366) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16577388695) (lf 68725718491165) (lf 16712114409)) (node (node (lf 123705863954589) (lf 12080185396) (lf 123705863954589) (lf 123705863954589)) (lf 35738356244511) (lf 15504023779) (lf 3383707))) (node (node (node (lf 10134560903) (lf 3342667) (lf 10134560903) (lf 10134560903)) (node (lf 1532067) (lf 15772450916) (lf 1532067) (lf 1532067)) (lf 1794255) (lf 68727060930661)) (node (node (lf 1220629) (lf 3473789) (lf 1220629) (lf 1220629)) (lf 132503030833321) (lf 14832787653) (lf 1007667)) (node (node (lf 85837127663781805736230924) (lf 11275624488) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 136352328220840) (lf 16980353229) (lf 14020088513050675347548)) (node (node (lf 1466531) (lf 125356540198966) (lf 1466531) (lf 1466531)) (lf 105015911309471) (lf 9003074085041038983332) (lf 3391773))) (node (node (node (lf 2751602697) (lf 3490145) (lf 2751602697) (lf 2751602697)) (node (lf 15906218149) (lf 138554572243056) (lf 15906218149) (lf 15906218149)) (lf 14832738501) (lf 139104127590605)) (node (node (lf 2080563219) (lf 9664225296) (lf 2080563219) (lf 2080563219)) (lf 92484965266054652776169490) (lf 1108003719927611542) (lf 2056371)) (node (node (lf 86440483642843358226989070) (lf 15033720928) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 33539064504349) (lf 123710025195735) (lf 9445872510601273245884)) (node (node (lf 125905692565637) (lf 131954281152576) (lf 125905692565637) (lf 125905692565637)) (lf 17248559281) (lf 9076870068535266164902) (lf 3522857))))) (node (node (node (node (node (lf 548869) (lf 3309867) (lf 548869) (lf 548869)) (node (lf 30239724216359) (lf 14362001475) (lf 30239724216359) (lf 30239724216359)) (lf 680003) (lf 57731273498697)) (node (node (lf 92918464454789) (lf 3391845) (lf 92918464454789) (lf 92918464454789)) (lf 1433647) (lf 15906480269) (lf 9298240007368015970476)) (node (node (lf 3691175943) (lf 126453501706256) (lf 3691175943) (lf 3691175943)) (lf 12282388627) (lf 8120885321) (lf 2007157)) (node (node (lf 122606218076311) (lf 1335403) (lf 122606218076311) (lf 122606218076311)) (lf 68723839311925) (lf 122610245099679) (lf 210014103650366))) (node (node (node (lf 1409359877) (lf 3522871) (lf 1409359877) (lf 1409359877)) (node (lf 127005338427527) (lf 16913031292) (lf 127005338427527) (lf 127005338427527)) (lf 56630151028807) (lf 62129453998121)) (node (node (lf 113809185431687) (lf 3211631) (lf 113809185431687) (lf 113809185431687)) (lf 11745419407) (lf 14966972559) (lf 1076488969238724782)) (node (node (lf 2214780937) (lf 117658213859356) (lf 2214780937) (lf 2214780937)) (lf 9002857884217955877012) (lf 14967070931) (lf 2007221)) (node (node (lf 53330676293663) (lf 125355600674856) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472877) (lf 141302345474209) (lf 3227907))) (node (node (node (lf 11074183301) (lf 3227975) (lf 11074183301) (lf 11074183301)) (node (lf 11879653541) (lf 136353804124246) (lf 11879653541) (lf 11879653541)) (lf 99135754491495030974873608) (lf 1117024664621449384)) (node (node (lf 7674638256168252833928) (lf 3408249) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695639569) (lf 132505178579089) (lf 9445818464107210014928)) (node (node (lf 981871590655615122) (lf 10603790366) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953510057) (lf 139103322218715) (lf 8389615707)) (node (node (lf 123708011454621) (lf 12080472116) (lf 123708011454621) (lf 123708011454621)) (lf 35738356146207) (lf 107598678076773038304280644) (lf 3522833))) (node (node (node (lf 13355835527) (lf 3490135) (lf 13355835527) (lf 13355835527)) (node (lf 7315267629) (lf 15772467302) (lf 7315267629) (lf 7315267629)) (lf 1679437) (lf 68726792429645)) (node (node (lf 3557007381) (lf 3408255) (lf 3557007381) (lf 3557007381)) (lf 132504104607913) (lf 134155184259220) (lf 2023669)) (node (node (lf 103914654638229) (lf 12885426211) (lf 103914654638229) (lf 103914654638229)) (lf 12685107355) (lf 1826911) (lf 14020088509751603462204)) (node (node (lf 29139809902597) (lf 136351656640566) (lf 29139809902597) (lf 29139809902597)) (lf 1581121) (lf 13208337187768711561254) (lf 3522847)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227955) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56627600613383) (lf 15301640259) (lf 56627600613383) (lf 56627600613383)) (lf 1728707) (lf 62129454243881)) (node (node (lf 86321394720901) (lf 3539301) (lf 86321394720901) (lf 86321394720901)) (lf 4228243495) (lf 6376005711) (lf 62129856897103)) (node (node (lf 100615985488019) (lf 136349106503696) (lf 100615985488019) (lf 100615985488019)) (lf 33538661720085) (lf 991329) (lf 8389566565)) (node (node (lf 8191210140627843104918) (lf 16643981347) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810925) (lf 1843297) (lf 141304224686305))) (node (node (node (lf 4630618117) (lf 3350935) (lf 4630618117) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 15435874376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 127008023109831) (lf 136904835916005)) (node (node (lf 113810124955783) (lf 3408241) (lf 113810124955783) (lf 113810124955783)) (lf 1450033) (lf 62127843434569) (lf 13577312605488510992464)) (node (node (lf 270345) (lf 10469859356) (lf 270345) (lf 270345)) (lf 1396149973036711958) (lf 16846119067) (lf 16577781975)) (node (node (lf 35736342732817) (lf 131952670539816) (lf 35736342732817) (lf 35736342732817)) (lf 139100905971869) (lf 1153045214564941984) (lf 3326211))) (node (node (node (lf 2617319431) (lf 3424585) (lf 2617319431) (lf 2617319431)) (node (lf 1433773) (lf 15033262176) (lf 1433773) (lf 1433773)) (lf 745539) (lf 876643)) (node (node (lf 10403094675) (lf 3539321) (lf 10403094675) (lf 10403094675)) (lf 91882494649641645491191824) (lf 6107586579) (lf 9445818464106941382832)) (node (node (lf 1286173) (lf 126454441230366) (lf 1286173) (lf 1286173)) (lf 16711688373) (lf 139103053766813) (lf 8255135803)) (node (node (lf 1335331) (lf 138550545711156) (lf 1335331) (lf 1335331)) (lf 4228341791) (lf 130307766132933) (lf 3408153))) (node (node (node (lf 1122313) (lf 3277149) (lf 1122313) (lf 1122313)) (node (lf 7315234829) (lf 16107044971) (lf 7315234829) (lf 7315234829)) (lf 6241755205) (lf 110016824868412175078228012)) (node (node (lf 12147925139) (lf 3539327) (lf 12147925139) (lf 12147925139)) (lf 8855234388183685070992) (lf 1761367) (lf 2007219)) (node (node (lf 8117414157133615939724) (lf 1335363) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12550824091) (lf 6510338079) (lf 139105067180253)) (node (node (lf 55528894275589) (lf 12885491776) (lf 55528894275589) (lf 55528894275589)) (lf 1441187619047702560) (lf 128108608413863) (lf 3162407)))) (node (node (node (node (lf 1597573) (lf 3473717) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 876611) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 55530236715013) (lf 66528037642341)) (node (node (lf 112711552868493) (lf 3457383) (lf 112711552868493) (lf 112711552868493)) (lf 7449600047) (lf 14027448519) (lf 7449927759)) (node (node (lf 118208171532423) (lf 10940022812) (lf 118208171532423) (lf 118208171532423)) (lf 11363716796102272647188) (lf 6376104027) (lf 16712114405)) (node (node (lf 1318945) (lf 98967321215016) (lf 1318945) (lf 1318945)) (lf 95509714830349899919622172) (lf 12986944728738600452128) (lf 141303956250817))) (node (node (node (lf 78582687194285503361908741) (lf 3473729) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 10920940892388331929636) (lf 16643981384) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 963883583311200390) (lf 136904835915945)) (node (node (lf 1187857) (lf 3539313) (lf 1187857) (lf 1187857)) (lf 35737416622097) (lf 62128917192777) (lf 13577312605488242360368)) (node (node (lf 32437673631771) (lf 138548935098396) (lf 32437673631771) (lf 32437673631771)) (lf 12282388647) (lf 68725718605853) (lf 206716307144808)) (node (node (lf 6510092321) (lf 105565196386356) (lf 6510092321) (lf 6510092321)) (lf 9298023808194401632412) (lf 1859683) (lf 3457285))) (node (node (node (lf 4765048839) (lf 3195211) (lf 4765048839) (lf 4765048839)) (node (lf 1433763) (lf 138553498501216) (lf 1433763) (lf 1433763)) (lf 1794253) (lf 1925347)) (node (node (lf 12013756563) (lf 3391869) (lf 12013756563) (lf 12013756563)) (lf 132504104607919) (lf 1728659) (lf 958515)) (node (node (lf 51131384569883) (lf 136350046027806) (lf 51131384569883) (lf 51131384569883)) (lf 136352328237236) (lf 139103322218701) (lf 1135045110511911098)) (node (node (lf 811043) (lf 12214403126) (lf 811043) (lf 811043)) (lf 96111964126363120197550110) (lf 8707908163813707907236) (lf 3277083))) (node (node (node (lf 1140924421) (lf 3244383) (lf 1140924421) (lf 1140924421)) (node (lf 15906250925) (lf 16912449643) (lf 15906250925) (lf 15906250925)) (lf 14027432133) (lf 139104396091597)) (node (node (lf 12147925125) (lf 98965710602256) (lf 12147925125) (lf 12147925125)) (lf 3557187603) (lf 1108007568553951430) (lf 2023603)) (node (node (lf 17044242358287) (lf 14362001443) (lf 17044242358287) (lf 17044242358287)) (lf 35738222026805) (lf 6376054815) (lf 9445872513900345000124)) (node (node (lf 125906229469349) (lf 126456722931776) (lf 125906229469349) (lf 125906229469349)) (lf 12953575601) (lf 9076870068535266394278) (lf 3408169)))) (node (node (node (node (lf 1335443) (lf 3408183) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 16107724912) (lf 127005875314855) (lf 127005875314855)) (lf 125907840311429) (lf 66527500738601)) (node (node (lf 25840603766799) (lf 3260777) (lf 25840603766799) (lf 25840603766799)) (lf 12819243183) (lf 14966972615) (lf 132507192058031)) (node (node (lf 963870385950048390) (lf 105563585773596) (lf 963870385950048390) (lf 963870385950048390)) (lf 12685058213) (lf 14967087323) (lf 2072821)) (node (node (lf 2214846481) (lf 13087604776) (lf 2214846481) (lf 2214846481)) (lf 139100906021045) (lf 123710025113761) (lf 1157563658807279808))) (node (node (node (lf 13221568645) (lf 3227973) (lf 13221568645) (lf 13221568645)) (node (lf 11342766245) (lf 126458199326806) (lf 11342766245) (lf 11342766245)) (lf 5436416071) (lf 136905372803241)) (node (node (lf 7674566190327676371080) (lf 3506547) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695672361) (lf 123709085573265) (lf 132507057856721)) (node (node (lf 87421711769747) (lf 100066161770526) (lf 87421711769747) (lf 87421711769747)) (lf 9076653868811560468630) (lf 12839366271999406604316) (lf 17249018089)) (node (node (lf 123705863954577) (lf 117659824472116) (lf 123705863954577) (lf 123705863954577)) (lf 4362592315) (lf 8634112179769926238370) (lf 3490055))) (node (node (node (lf 11208302727) (lf 3227987) (lf 11208302727) (lf 11208302727)) (node (lf 1925307) (lf 131956697071716) (lf 1925307) (lf 1925307)) (lf 1925327) (lf 62129722662989)) (node (node (lf 1946329107) (lf 3506557) (lf 1946329107) (lf 1946329107)) (lf 106114751766673) (lf 14161584277) (lf 811091)) (node (node (lf 88521223397525) (lf 12080021539) (lf 88521223397525) (lf 88521223397525)) (lf 4228358203) (lf 14832738461) (lf 14020088513050675347516)) (node (node (lf 1859747) (lf 126456051843126) (lf 1859747) (lf 1859747)) (lf 105015642808479) (lf 1892455) (lf 3440925))) (node (node (node (lf 4899086345) (lf 3514795) (lf 4899086345) (lf 4899086345)) (node (lf 12684992653) (lf 138555109113976) (lf 12684992653) (lf 12684992653)) (lf 15906480325) (lf 139104127590573)) (node (node (lf 3691175955) (lf 13087408144) (lf 3691175955) (lf 3691175955)) (lf 12282405043) (lf 1108007568553853078) (lf 1859795)) (node (node (lf 86441664369572614550798358) (lf 15301640227) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570860085) (lf 123710025195679) (lf 7449862207)) (node (node (lf 125906229436549) (lf 136352327729216) (lf 125906229436549) (lf 125906229436549)) (lf 9445602264933595480224) (lf 9076870067985174806694) (lf 3162411))))) (node (node (node (node (node (lf 155655) (lf 3326251) (lf 155655) (lf 155655)) (node (lf 56628003282983) (lf 14362894422) (lf 56628003282983) (lf 56628003282983)) (lf 811075) (lf 57731273498665)) (node (node (lf 92368171745412) (lf 3424613) (lf 92368171745412) (lf 92368171745412)) (lf 3288719399) (lf 8707854109071898083468) (lf 9298226494919463764140)) (node (node (lf 5838921751) (lf 9664552976) (lf 5838921751) (lf 5838921751)) (lf 12550824083) (lf 712777) (lf 8389599349)) (node (node (lf 105014032031887) (lf 1925283) (lf 105014032031887) (lf 105014032031887)) (lf 68723839311917) (lf 122609976598687) (lf 141304224751857))) (node (node (node (lf 2483101701) (lf 3178813) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298439) (lf 14362001480) (lf 127005875298439) (lf 127005875298439)) (lf 56630687899719) (lf 66527500509225)) (node (node (lf 96217938927759) (lf 3285391) (lf 96217938927759) (lf 96217938927759)) (lf 16040452263) (lf 16040714383) (lf 1974385)) (node (node (lf 270359) (lf 123155772080156) (lf 270359) (lf 270359)) (lf 1499191) (lf 16846151899) (lf 16712130791)) (node (node (lf 2214830097) (lf 126455112319016) (lf 2214830097) (lf 2214830097)) (lf 139101174472861) (lf 141302345375905) (lf 3252619))) (node (node (node (lf 13221666949) (lf 3293511) (lf 13221666949) (lf 13221666949)) (node (lf 15637815465) (lf 138552827412566) (lf 15637815465) (lf 15637815465)) (lf 745549) (lf 1925227)) (node (node (lf 1543675923) (lf 3424633) (lf 1543675923) (lf 1543675923)) (lf 62126769446929) (lf 132506252353681) (lf 9445818464107210014896)) (node (node (lf 981886983952629915) (lf 117658348077086) (lf 981886983952629915) (lf 981886983952629915)) (lf 16711688375) (lf 123709890977949) (lf 8389615675)) (node (node (lf 123708011454609) (lf 15772057652) (lf 123708011454609) (lf 123708011454609)) (lf 4362592303) (lf 107598678076773038304280612) (lf 3391763))) (node (node (node (lf 11208417415) (lf 3539287) (lf 11208417415) (lf 11208417415)) (node (lf 4094009381) (lf 131956831289446) (lf 4094009381) (lf 4094009381)) (lf 5436448837) (lf 68726792429613)) (node (node (lf 3556941829) (lf 3441023) (lf 3556941829) (lf 3556941829)) (lf 132503030800529) (lf 134154513055892) (lf 2056437)) (node (node (lf 121506572181645) (lf 12886237248) (lf 121506572181645) (lf 121506572181645)) (lf 16845873339) (lf 6510338139) (lf 141304224768237)) (node (node (lf 55528894308389) (lf 138550679928886) (lf 55528894308389) (lf 55528894308389)) (lf 35738356260913) (lf 13208364209916567142438) (lf 3178789)))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 1106053) (lf 1106053)) (node (lf 56628540203047) (lf 15302418532) (lf 56628540203047) (lf 56628540203047)) (lf 1859779) (lf 66527500755017)) (node (node (lf 112709673787525) (lf 3359079) (lf 112709673787525) (lf 112709673787525)) (lf 3154436111) (lf 6375989319) (lf 62129856897071)) (node (node (lf 118208171532435) (lf 138548129792016) (lf 118208171532435) (lf 118208171532435)) (lf 11363464594523139899412) (lf 991305) (lf 8389566517)) (node (node (lf 8191210140627843104910) (lf 16644333688) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 68723570810909) (lf 53332690051153) (lf 141304224686273))) (node (node (node (lf 2483200005) (lf 3375425) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 876616) (lf 1384489) (lf 1384489)) (lf 118211393151111) (lf 128108608659625)) (node (node (lf 113811198828687) (lf 3441009) (lf 113811198828687) (lf 113811198828687)) (lf 35737416622121) (lf 62128917192783) (lf 13577312605488510992432)) (node (node (lf 1261025489326342152) (lf 15771861020) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 1396146124410372118) (lf 9224371956933029675162) (lf 16577781943)) (node (node (lf 53330676293661) (lf 136350717116456) (lf 53330676293661) (lf 53330676293661)) (lf 139100905906333) (lf 9445746397716005126304) (lf 3350935))) (node (node (node (lf 4764803079) (lf 3490121) (lf 4764803079) (lf 4764803079)) (node (lf 1417379) (lf 15772418144) (lf 1417379) (lf 1417379)) (lf 12175328519692063703106) (lf 1007723)) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (lf 97318524493969) (lf 12470404365078690807826) (lf 9445818463007429755056)) (node (node (lf 33537319477275) (lf 10604077086) (lf 33537319477275) (lf 33537319477275)) (lf 16711590057) (lf 15101305037) (lf 16980599003)) (node (node (lf 303139) (lf 105565330604086) (lf 303139) (lf 303139)) (lf 4228309039) (lf 130307497435301) (lf 3424537))) (node (node (node (lf 1140924423) (lf 3293533) (lf 1140924423) (lf 1140924423)) (node (lf 11879686309) (lf 16108052592) (lf 11879686309) (lf 11879686309)) (lf 7315497029) (lf 139104396091621)) (node (node (lf 99516339626117) (lf 86871082516496) (lf 99516339626117) (lf 99516339626117)) (lf 1466419) (lf 6376054855) (lf 2056439)) (node (node (lf 8117414157133615890572) (lf 1597603) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 16845856923) (lf 6376087639) (lf 141304224653533)) (node (node (lf 88255274378863047984037892) (lf 117660629778496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11806208975238779502624) (lf 127008828350631) (lf 3211559)))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 1925187) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 11953832472922519257092) (lf 62129454227529)) (node (node (lf 918828892453707908) (lf 3539303) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449468943) (lf 14966989007) (lf 7449927727)) (node (node (lf 118209782210711) (lf 92369446043676) (lf 118209782210711) (lf 118209782210711)) (lf 11363716799950764670996) (lf 6241869851) (lf 2040053)) (node (node (lf 2214846493) (lf 100066832859176) (lf 2214846493) (lf 2214846493)) (lf 106115557187765) (lf 141302345490653) (lf 141303956119745))) (node (node (node (lf 9463472261) (lf 3522881) (lf 9463472261) (lf 9463472261)) (node (lf 10920940888539839889416) (lf 16912449608) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1035941177349128326) (lf 136905372803301)) (node (node (lf 44533509398541) (lf 3359091) (lf 44533509398541) (lf 44533509398541)) (lf 62126769446959) (lf 62127843385361) (lf 13577312604388730732592)) (node (node (lf 50029859676187) (lf 10940039198) (lf 50029859676187) (lf 50029859676187)) (lf 12282388631) (lf 68725987057741) (lf 17249018103)) (node (node (lf 88521357631633) (lf 12080144436) (lf 88521357631633) (lf 88521357631633)) (lf 1564735) (lf 6913040483) (lf 3514795))) (node (node (node (lf 79187223900077411688054791) (lf 3244363) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1532079) (lf 126459138850916) (lf 1532079) (lf 1532079)) (lf 1925325) (lf 2056427)) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (lf 132503030849681) (lf 14698602707) (lf 1007715)) (node (node (lf 85835946946058649289785356) (lf 138549069316126) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 136351657132200) (lf 123709890863261) (lf 2072701)) (node (node (lf 1351843) (lf 117659958689846) (lf 1351843) (lf 1351843)) (lf 106115691405471) (lf 9003056068993060733092) (lf 3293467))) (node (node (node (lf 2751537157) (lf 3318163) (lf 2751537157) (lf 2751537157)) (node (lf 12684992677) (lf 16913358972) (lf 12684992677) (lf 12684992677)) (lf 14832771277) (lf 139104396091565)) (node (node (lf 810733704834072708) (lf 100065222246416) (lf 810733704834072708) (lf 810733704834072708)) (lf 3959873587) (lf 999917328870719638) (lf 2056419)) (node (node (lf 34636696870935) (lf 14362632278) (lf 34636696870935) (lf 34636696870935)) (lf 35738222026781) (lf 6375989279) (lf 9445872513899808129212)) (node (node (lf 125905424130181) (lf 12885778496) (lf 125905424130181) (lf 125905424130181)) (lf 12953559217) (lf 8781695141208057757862) (lf 3424553)))) (node (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (node (lf 127004935774343) (lf 16643981379) (lf 127004935774343) (lf 127004935774343)) (lf 15369543813) (lf 57731139051561)) (node (node (lf 9961593105863934074886) (lf 3178861) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879702671) (lf 16040714439) (lf 132507191861423)) (node (node (lf 2214780949) (lf 10469531676) (lf 2214780949) (lf 2214780949)) (lf 12685058197) (lf 14832853203) (lf 16980549813)) (node (node (lf 4362346527) (lf 11274879016) (lf 4362346527) (lf 4362346527)) (lf 139100906021021) (lf 141302345490593) (lf 3162371))) (node (node (node (lf 10000375941) (lf 3293509) (lf 10000375941) (lf 10000375941)) (node (lf 11879653543) (lf 14362173526) (lf 11879653543) (lf 11879653543)) (lf 4899528713) (lf 1080992019110461608)) (node (node (lf 7674638247921714299016) (lf 3539315) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446957) (lf 132505178595473) (lf 132507057856689)) (node (node (lf 102815008792731) (lf 105563719991326) (lf 102815008792731) (lf 102815008792731)) (lf 12953510069) (lf 12839492374438441861148) (lf 1153058410315284712)) (node (node (lf 123708011454623) (lf 123157382692916) (lf 123708011454623) (lf 123708011454623)) (lf 35738356211759) (lf 1876069) (lf 3211535))) (node (node (node (lf 13355786375) (lf 3277139) (lf 13355786375) (lf 13355786375)) (node (lf 1053944579064430754) (lf 136354743648356) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 1794243) (lf 62129722662957)) (node (node (lf 3556941843) (lf 3539325) (lf 3556941843) (lf 3556941843)) (lf 132504104607917) (lf 14832672917) (lf 811059)) (node (node (lf 121506840682651) (lf 12080930868) (lf 121506840682651) (lf 121506840682651)) (lf 4094124083) (lf 16980353181) (lf 14020088513050675216444)) (node (node (lf 1351717) (lf 12214689846) (lf 1351717) (lf 1351717)) (lf 864796144299327662) (lf 61029942616103) (lf 3490077))) (node (node (node (lf 40134926016521) (lf 3195235) (lf 40134926016521) (lf 40134926016521)) (lf 15906349229) (lf 13758931085) (lf 130307497500845)) (node (node (lf 2080563207) (lf 9664266256) (lf 2080563207) (lf 2080563207)) (lf 12550840499) (lf 9076798001593970114710) (lf 1859763)) (node (node (lf 86441664369572614550798350) (lf 15302156388) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 68723570860061) (lf 123710025162959) (lf 210014909087838)) (node (node (lf 6641602578041397330052) (lf 138551351017536) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1597507) (lf 1908841) (lf 3195179))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29fe0cd83c107d9 0xe0c3bc855f1265 0x1d0c3c14a8186e6 0x1e0a542c3d11507) (w 0x235c4424a878db2 0x1dda544c8ad110b 0x206a3bbc77b0dce 0x15b4542477b91c6)) (q (w 0x2a3646b88d49517 0x17562ea86e90bb5 0x92c1e782050655 0x1e9c3f3880103de) (w 0x343cf87a50f42 0x1bd437f85f48bb7 0x2a463458780951f 0x118c04b80a5017d))) (q (q (w 0x19bc02384209527 0x1d3c3b884e109ca 0x50a54ac4d30e3a 0x52a0a1c15d019a) (w 0x5760b4816f06ca 0x1e0c54bc6db0659 0x1edc47388231533 0x1ece43088650f66)) (q (w 0x2a6e2c1857d08c5 0x139402380eb0041 0x1bac2714a9d89c2 0x1be427244e389d6) (w 0x2a7e38e877109d7 0x424550c2f10659 0x13e439684369547 0x238c4704aa589ee)))) (q (q (q (w 0x13f2554c8d3154f 0x22b227bc4f70de6 0x1ab43ad84fd951a 0x2ab607283129557) (w 0x2abe38c871f14f9 0x2ac63c5878913e1 0x2ac452a879713fd 0x2ad637787709567)) (q (w 0x29544ff81bf12ad 0xf5c1ec825e956f 0x2aee2db85e09573 0x230a3edc8d70fb5) (w 0x27f255ec8e111c6 0x2afe5298955037e 0x1f7640988c90fb9 0x2152560c8d71061))) (q (q (w 0x22dc3714ac391a2 0x1c4c39f48b78f76 0x2b1e38b873e958b 0x2b263dd88e10f05) (w 0x23244094acb905e 0x2b3630486b49027 0x27ca567c77b101d 0x2b464cc89fd0c76)) (q (w 0x21ea569c7bb101d 0x2b04408487b90fa 0x23ac43d859495ab 0x2b663a1877e95af) (w 0x13e256dc0250629 0x1d0c3c04add8b02 0x2b8641883f295bf 0x1d0c571c3c30f05))))) (q (q (q (q (w 0x2b9e471882e95cb 0x23843dd882f07e1 0x2bae47188d295d3 0xcaa576c77b105d) (w 0xfc2149c293051e 0x206c1954aef8786 0x2bce178831495e3 0xc3e18b86d5061d)) (q (w 0x223c18bc8e31155 0x1c6438989cc95eb 0x2be636d878095ef 0x1f2257dc66f0eed) (w 0x1edc3ef47ab8f56 0x1f2638e87748f6f 0x113c402887710b1 0x3b401047df8496))) (q (q (w 0x1c7c1d1877495fb 0x92c3d7880695ff 0x2c0637584fa900f 0x2c0e40888d71189) (w 0x1722582c4d109c9 0x1c7c3ba4b078dbe 0x1d4412f4b09875a 0x2c3634587849617)) (q (w 0x2c3e2af871d09c9 0x2c462a5855d08c5 0x82589c8d71021 0x1dda510c98f1442) (w 0x2c5e2b08b158cea 0x1e12573cae711c1 0x2b541f94b1995d2 0x2c7638084fa9637)))) (q (q (q (w 0x1dda58fc59f0ee9 0x23244634b218cb2 0x1cd4592c8331647 0x13da594c3f1164f) (w 0x238c4474b2b8b02 0x1e0a597c883165b 0x1b6c3c14b318e92 0x2cd659785e49667)) (q (w 0x16a259bc74f0a5d 0x20141254b398aaa 0xc5e18b88e0900b 0x11ec2314b3b8f02) (w 0x16c42d9849d0a3a 0x2cfe3768770967b 0x1a2c3dd888f0bc1 0x2ba45484b418b6e))) (q (q (w 0x24dc4a180209687 0x2d162168a269287 0xd3411482570611 0xcc25a3c1d906a2) (w 0x1eec40d8b498786 0xfb25a5c313101e 0xf0c1978b4d95da 0x34c5a389ed0712)) (q (w 0x28dc38181ab05de 0x152c2a485211246 0x1394273847b08c6 0x3e438b8a310406) (w 0x2d2a5a7c33913aa 0x1d525a5c2f10706 0x8a438182570a42 0x27b41a8878b168e)))))) (q (q (q (q (q (w 0x175c51587111696 0x11449184e11376 0x84078804701ea 0x27545a780db0196) (w 0x76455280f90672 0x1cfc2688a310406 0x204c46c4aa58e2e 0xe3c3af83131027)) (q (w 0x2d2e38780e50a72 0x2d2a54ecb111539 0x2d2e1788b118e86 0x1d7a5a7c8c911b1) (w 0x2d4e1878b519026 0x267c38181e70e82 0x2d2c4ea8349066a 0x2bf25aac70d071e))) (q (q (w 0x36c5aa89bb01ea 0x28dc2e884e71456 0x118c2ad848108f6 0x2a7449185310a3a) (w 0x76451884d10e2e 0x2d5629c8b5495fb 0x79c1618b1b061d 0x8f4141825e9637)) (q (w 0x2c6c4cf821b047e 0x1dac4f68a330706 0x28dc3c587870ea2 0x11f423f8a2b16aa) (w 0x1c0c29384630832 0x8407680cf1376 0x139427080db008e 0x2a7449181ab15fa)))) (q (q (q (w 0x134438b873f154a 0x1c9c2058a31086a 0x17bc2f6806b03b2 0x17be1e183ec8507) (w 0xc4c40887b11062 0x2d14141476b85e2 0x1d0c3af42838a16 0x2a963a1875c953b)) (q (w 0x96412b85270ea9 0x2d563bd88d295fb 0x234c1f685930ebd 0xcac40d88e3105e) (w 0xcaa2c9c7430786 0x1d0c1e1875f16aa 0x2d5e1e1832a96ab 0xcaa5acc82f07d9))) (q (q (w 0x23525adc3c3169a 0x2d761f68ac19582 0x2d7e40888d70fe9 0x2d863fb88c91065) (w 0x209427887b910cd 0x2d963a9870296c7 0xc425b3c7b911bd 0x1c3c1c7853916a2)) (q (w 0xa0e281828296d3 0x825b5c74316d1 0x139427c80470196 0x1344290852709c2) (w 0x113c56188a496db 0x21825b7c699114b 0x232442648619192 0x20945b3875c909b))))) (q (q (q (q (w 0x239c464881e96cf 0x2dc63c1832b103f 0x3440088c10f49 0x175c13d868496e7) (w 0xeac12f4b758ba2 0x1fde46487f696ef 0xe745bb4b79915e 0x2dee20f8b7496ef)) (q (w 0x1d725bec2f10621 0x1b5c2e34b7f91aa 0x1eee3dd8af09703 0x15360a0854d0a5d) (w 0xcaa578c6df0655 0x24c05e4b8385e2 0xe7c1d7825e970b 0x2e1e0f385c8875f))) (q (q (w 0x6440c5836907bd 0x1eb63d787ac87bf 0x21923d7c30101b1 0x79c11a486590fa) (w 0x1d0c3ad4b898c32 0x2e361e18b829717 0x17225c7c74f0e05 0x1d7a5c8c1e70c3e)) (q (w 0x1c5439f4b9391a6 0x2e5e5ae875e972b 0xc4c5cccad507d9 0x1b3413a86c49737) (w 0x2e7e16183f0973b 0x2e763628b9d0d0d 0x2e8614d823f0451 0xfcc5d1cac10eb9)))) (q (q (q (w 0x1d725d2c3850e1e 0x1ec45bf4ba78cc6 0x213e43e884e96ff 0x1f4a5d4c6ab0eb9) (w 0x196c5d247d38f72 0x1e940064bab8586 0x1c542e847a58f4e 0x2eb609f818c8f4f)) (q (w 0x2ebe515865b1465 0x28cc0da83c3173d 0x2e7e4cf89ed13aa 0x1d6a5b2c4d716c9) (w 0x2044914bb188de 0x1ee43fd4bb3922e 0x20963dc88248ff7 0x86c12f4bb58656))) (q (q (w 0x1ee63dc8818976f 0x92a5b9cb730495 0x1b5c2e248019002 0x2eee30f8a5c9773) (w 0x97a42bc857089d 0xe6c12f4397872e 0x2b043b2439b8752 0x22c645988b0977b)) (q (w 0x2d1a5dfc1410a5d 0x2e225a3c703068e 0x22143fa4b898586 0xee01d80869783) (w 0x2b8a06ac0d50611 0x19f42e94bc38db6 0x2f1e0808330978b 0x2f260da81ab1239))))))) (q (q (q (q (q (q (w 0x325e5cb3316ad 0x2f1a3cfc7a10f3e 0x79c53047a187a2 0x1fe25e6c71515ee) (w 0xe241f647f99166 0x1ec446a8a9c979f 0x17bc5e9c83117a3 0x2f5e0a0846297ab)) (q (w 0xcc23e7c8c90f9d 0x7645d04bd98782 0x27bc1a389d69743 0x2f76081893c97b7) (w 0xcba5efc27f0761 0x14c42724be185e2 0x118a5f2c0db17c7 0x139c272847b0a92))) (q (q (w 0x1c4c205843509a2 0x2fa620f85d697cf 0x2d6c1e186d5172d 0x1c542e94beb8e86) (w 0x79c30f823697db 0x2fc609e816a97df 0xc4c5f9c6db0ebd 0x1ec440888d517eb)) (q (w 0x204617080c08f63 0x2fba46ac41f09c5 0xc143814bf78102 0xe245f54bf989aa) (w 0x1d863a1876097f7 0x1c3c46e881717e9 0x2fd647187f291bb 0x157c272481b9036)))) (q (q (q (w 0x2ffe0a0816a97fb 0xc42600c0f9065d 0x196c3ad4c039732 0x301e26884f8980b) (w 0x30261b7836d0e05 0x302e331838d0eb9 0x2b0e2278ac310e5 0xfca058c2a50161)) (q (w 0xe3c48e4c0d8582 0xe5e1d08396981f 0xe863bf83170d5d 0xcc2608cacf0625) (w 0x2f5a609c3f115da 0x2a6c0c8818d0942 0x16042d54a9b8816 0x305620884e297af))) (q (q (w 0x139a60bc4950b55 0x6a41f94c1989a2 0x238c4414c1b8712 0x307e0ca83ec983b) (w 0x30862ba83c90f05 0xc54611c6df0b8d 0x232440c8887184b 0x206646f88d91072)) (q (w 0x1894613c0810471 0x2cee59d86ae9853 0x2382615c68b0efd 0xc5c35a4c1d983a) (w 0x239a617c77f185b 0x9441f04c319192 0x16ec2fc4c33849a 0x221a61ac7270c5a))))) (q (q (q (q (w 0x13d261bc75d169e 0x15ec27a4c398afe 0x136427d4c3b89ae 0x30fe3988111187b) (w 0x1d6a620c1111441 0x31162e28c438dae 0x311e040807b11fd 0xe5e1d18a77072d)) (q (w 0x178c3ae8aeb111d 0x2bae38685b70cb6 0x1f7a624c49f0d45 0x17d2625c6950d2e) (w 0x23244574c4d8b76 0x196c2f188930d5e 0x2a12457c5b70d16 0x1b842784c4f8aea))) (q (q (w 0xcce41088630666 0x1782370ca890d5d 0x1a2c35748638d16 0x314636b85e09513) (w 0xf4408485750665 0x221e46488868667 0x224a470cad311c1 0x15942d84ad39862)) (q (w 0x30be3a18c2e9863 0x16c244ac8b31129 0x16042d84c538976 0x12ec2bf85b098ab) (w 0x31662ab85b298af 0x316e2bd85470b59 0x2dca447cbf5111d 0x4d4099809b013a)))) (q (q (q (w 0x2760cc817d0302 0x2222099c65b0eb9 0x14c427141999166 0x231e5a788c69113) (w 0x5aa1b8c13f06e1 0x18445164b4f827e 0x19bc3b94bf58c4e 0x317e3b98a7698bb)) (q (w 0x17e2630c68b0bc5 0x13f435b4c6380be 0x1eb40064c658eb6 0x31963a18c648f5b) (w 0xf82633c0a70321 0x95c1da436386c6 0xf8625585b0876b 0x13c2634c5b70bc5))) (q (q (w 0x242a635c8eb10ca 0x20da636c2c30582 0x23b41f788379072 0x31be25b86b687df) (w 0x1de2638c04102dd 0xb1453d4c738e82 0x141c51a4c75921e 0x31e6569878498ef)) (q (w 0x1392449c8c91125 0x15942d648c98aa2 0xe941cc825e98f7 0x31f62dd85f28733) (w 0x23e463fc2c513f5 0x1f9641c87e49903 0x3082641c5cd0ee1 0xe2448d4c858e86)))))) (q (q (q (q (q (w 0xe244954c8793ce 0xe244914c8994d6 0xf245744c8b946e 0x188c5194ae9990a) (w 0x1bdc2ec4c8d8c4e 0x2a0a648c771191f 0x9e41004c938aea 0x18c0584c958082)) (q (w 0x32560eb8c948163 0xc22115c1d90455 0x195c3aa430983b6 0x1a9632986a48eab) (w 0x16f221bc40b086d 0x102c21a45bd881e 0x10862048420886b 0x8b2114c1d90451))) (q (q (w 0x194c351422d83b2 0x1a0e32886828d47 0x1a1a342c6510d09 0x75c10046878ca2) (w 0x7fe0eb81fe8403 0x2f3264bc729158d 0xdb406a4bcd8e26 0xdb63298c4881ab)) (q (w 0x19aa336c6490cd9 0x1924334466b8c92 0x84e0e882128cd3 0x85210bc1d1042d) (w 0x74c17d421583a2 0x133e20284ce85f7 0x105a215c4030855 0x192c34c44178802)))) (q (q (q (w 0x16e632685b88d33 0x7c20f7c1cf03dd 0x1c2c57941f1839e 0x2f1638d8bc495e7) (w 0x2e425f4c72117d1 0x1c6c6484b918e22 0x2cf62048b3c9893 0x2a6a40cc7111031)) (q (w 0x18044574a9b8376 0x2a5622f8a94915f 0x2dea540c71d1501 0x117c5b64b7b8e42) (w 0x312e3258c4a96db 0x2a4a575c60115d5 0x73c2ed4a938036 0x1ea63d4800c8bb7))) (q (q (w 0xd2006c7a30019 0x1ef402b40358f6a 0x3263e380c880af 0x92a3d1c7fd0495) (w 0x200c12547b58ffe 0xa6640482988497 0x113a17dc80d05f5 0x215422747bd90a6)) (q (w 0x1ff642c844e8f8f 0x133a227c85b089d 0x217c26747ff90ba 0x200e44085b8899f) (w 0x1b8a2dcc87f0b71 0x22fc37148099172 0x214e45e86e2901b 0x1f82371c8bb0dc5))))) (q (q (q (q (w 0x235c06447e191c6 0x202646b88088193 0xd23e1c8b30f85 0x22cc14c40359166) (w 0x1f4643e87d08533 0x15a3f1c87d0fc5 0x20e43e2405790fa 0x1fb646787ec8f8b)) (q (w 0x1ef23d1c8cf0f45 0x234400647bd919e 0x1ed646887b4801b 0x16e23e3c8d10f8d) (w 0x23043f445b991a2 0x1fc646087f08fd3 0x211241cc8c11079 0x2304434483d9182))) (q (q (w 0xbee46082fa908b 0x22723ffc8c10ffd 0x229c1254855914e 0x1f0643b87c08497) (w 0x20fa3ebc8770fad 0x21dc423483f90ee 0x216643b886e908f 0x1ff23d4c8770f51)) (q (w 0x20b43ec47fd90ee 0x116622c80208fb3 0x82206c40d0041 0x25ac01044098812) (w 0x216e50c8020905b 0x821ffc3ff0041 0x103c010440b8816 0x114e2298020881f)))) (q (q (q (w 0x8222fc45f0041 0x283c010485d933a 0x21a6501802090bf 0x82437c9eb0041) (w 0x28740104877944a 0x21fe503802090fb 0x82440c9d30041 0x282c010489d9426)) (q (w 0x22ce4dc8020914f 0x8245cc8fd0041 0x7c23140219242 0x22ee4b78462803f) (w 0x118a00ac01508c5 0x261c45d401b8036 0x16f60ee85bc88c7 0x20b206ac1db01a9))) (q (q (w 0x261442d41cd839a 0xffe4b683fe905b 0x200a207c1dd081d 0x7542dc480383aa) (w 0x216e4ad885c8b73 0x21a242ec97f10bd 0x259c437485f92e6 0x21de4c9887690df)) (q (w 0x21fa43ec98b10f9 0x258c440487f92ee 0x22764c1889c9103 0x22ca453c97b114d) (w 0x23c445c48b392be 0x8648a80209173 0x2db245dc4551529 0x3c54948bd8dde)))))))) (q (q (q (q (q (q (q (w 0x23060f38c24917f 0x172a467cb2707e5 0x2c1c18848d183ce 0xf2459448d783ce) (w 0xe0c1c2893491c7 0x189c30e8a2a91e3 0xbd41798b7291fb 0xc3c18981e5122b)) (q (w 0x2c4c44288d69243 0x7c51048d78e22 0x25ae53980150036 0x1b5c41888850b8d) (w 0x79c32d8bab07e6 0xc424b7c6190e22 0x23643dc88871846 0x186432d875d11be))) (q (q (w 0x4ca4cec70f03ce 0x1cbc2fc41338e1a 0x274e412832c9373 0x27ae341827f0ee9) (w 0x1394271847d0df2 0x280e2a88a9f0e3a 0x5f409981550eb5 0x23b447287e5151a)) (q (w 0x1d0c2ba83d1189e 0xf445514a078cb6 0x1cd458183129417 0x2c941f64a0f85e2) (w 0x28661c188ce9427 0xf24509ca130e69 0xb1c32d8c6e943b 0x272434589c2944b)))) (q (q (q (w 0x2a561638b289527 0x2a8e4ed861513c5 0x2c0e30a86211455 0x2c964ed861b13a9) (w 0x2c9e1c283891231 0x16a24f5c9eb0ee1 0x1c345034b298976 0x2db610e85f4940f)) (q (w 0x8ec5bccb790d6d 0x12e6162807b0972 0x1b5c40a81990b8d 0x1c4430c899d0622) (w 0x13a25d5c65b03ce 0xe144b74c238822 0x2eaa4b7c1b50586 0xdcc4cec99d0db6))) (q (q (w 0x309607c84fa9757 0x105a637c50b1469 0x17143de81e91076 0x14dc25a84af0b8e) (w 0x1d9435b86d70e8a 0x221454688b10266 0x18641f98831106a 0x12be161865b0e1a)) (q (w 0x22145468c430b8d 0x6d4257483b8e1a 0x1dd413a8b0a895f 0x8345b94b0b8eee) (w 0xb4c12f4c43840e 0x3f43d242dd85ba 0x1a2c10585e29923 0x78c4024c998b6e))))) (q (q (q (q (w 0x2cc62b38b309937 0x31a264ec6f909f5 0x40454c4c9f8416 0xb0c1f94a9987a2) (w 0x7440e782349943 0x161426b854c9947 0x43c06c454d8e9e 0x3a409e830109b2)) (q (w 0x23dc0e0891a81b3 0x1ff4450866c8383 0x3f417c832c8cdb 0x188c30c8a5e994b) (w 0x32a623f8096994f 0x13e43a085650f05 0x32b610585e49957 0x15b43c24caf8b6e))) (q (q (w 0x3d41ff4cb187a2 0xf0c4f44cb381da 0x32de07984e4996b 0x139265cc71f0abe) (w 0x16144b54cbb81ea 0x16dc4314cbd8b0e 0x33062868c6e997f 0x5400d801f10dd)) (q (w 0x331636d832a9987 0x2ea663c6590d59 0x192c3564cc98122 0x171c4be4ccb8c92) (w 0x3242666c1cf03aa 0x4041964c91820a 0x334655387ca999f 0x334e47687e502f9)))) (q (q (q (w 0x288c66ac65b0b89 0x335e2008407141a 0x1924327875d14e9 0x336e3a1813299b3) (w 0x13921c9c8270725 0xedc1fe482781b6 0x11fc021842099bb 0x3cc0b784e919bf)) (q (w 0x1c9465b4ce18e4a 0x1d1c3af4ce389a2 0x2e2a673c37f19cb 0x13d2674c70d0cb6) (w 0x4545104ceb8e5a 0x4646204ced821e 0xa2414587809883 0xc9417e835899df))) (q (q (w 0x33ce08b84fa99e3 0xb3616687a31015 0x210620b87ad1081 0x8da67ac64d0b8d) (w 0x311267bc1d1039e 0x1792233c66508ce 0xa1c634405380a6 0x6644654c458516)) (q (w 0x14e028805299f3 0x8da67dc5b70b89 0x13442744cfd8102 0x33d63248cf499ff) (w 0x340633382630eb9 0x1d72681c3bd07d9 0x1242044bb99772 0xde41dd83ec9a0b)))))) (q (q (q (q (q (w 0x342601782369a0f 0x342e0f480770475 0xe5e1d18993072d 0xcf2682c1d71a09) (w 0x159427b4d0d822e 0x330e4fc8cc29a1f 0x3e4687c4231a1d 0x192432685c49a23)) (q (w 0x344e3a587808c9b 0x30268ac101065d 0x12a268bc0a9097e 0x2a425f869b085a) (w 0x22843344d198b0e 0x22a434c4d1b8ffa 0x340e1bc8d029a3b 0x347e15782b91009))) (q (q (w 0x348634e82230be9 0x7c00a801b10fd 0x2d8411c4d239482 0x8141df8d2587e2) (w 0x1cc462084f89a4f 0x34a641b83ec9883 0x1e0a565cacb07d9 0x1ea468f4d2b91da)) (q (w 0x34b663c8c9e9a3f 0x32f66768cbd09ed 0x1dec5538bc30659 0xfc4697c82f1787) (w 0x34ce44782389a63 0x179269ac20b046d 0x16dc3038c9f0922 0x211c4024d378416)))) (q (q (q (w 0x2a2e40f8a8a9a73 0x11ec2104d3b8f42 0x3b469ec4e509ce 0x6dc05e4d3f8022) (w 0x116c05484bf0ac6 0x2d765ae8a9c9a83 0x542a58c8b17a9 0x16343ab870d1a82)) (q (w 0x1dca6a0c5311462 0x97c5bb8d438ea2 0x2fc17082d70d7e 0x2f9c64b80a9097e) (w 0x10c6a08a370f0e 0x3d427284e708f6 0x1a469f811b10be 0x1c6426884f909ea))) (q (q (w 0x28c44b98a2b0e52 0x329468f4d4193aa 0x20dc4128d0307e2 0x347e1e18a8311da) (w 0x10ac15c83771a71 0x20bc2f283f107da 0x1a5c410877b112a 0x82c69683310d2a)) (q (w 0x17fc3188a2d0b6e 0x1e1c65c8c971766 0x15941e18d1f146e 0x13441a189d51a82) (w 0x25c45178a010252 0x1c46238a2b13da 0x8bc036808100ee 0x1a408d4bb39982))))) (q (q (q (q (w 0x34fc696c4f909ea 0x34e6394871909a2 0x11ec6a2c0150841 0x225a6a3c4e509ce) (w 0x352e1958d49904a 0x2e5e29c8389172d 0x349a6a6cba307d9 0x159c42b4d27855e)) (q (w 0x2d142fd45678ad6 0x1eec3f94d4f8d36 0x33dc5e085c88f77 0x2f2a6a8c1cf03aa) (w 0x2e5a5e5c77b154e 0x28dc491870d0e86 0x351c3c380f3172f 0x18c42c28587192e))) (q (q (w 0x1c645188a2d128a 0x34cc2f24d5389a2 0x355630385b70416 0x351c5f3854b172d) (w 0x3554516842d0786 0xf46a088ff0582 0x217c07a84e7160a 0x13d469c81150846)) (q (w 0x34fc515872909f2 0xd0c4ea871909a2 0x1f440974b979462 0x2dca6abc8231a83) (w 0xddc02580fd03d2 0x217c1f6812f046e 0x20bc3e587f31246 0x36c07980f50572)))) (q (q (q (w 0x351c6938d251796 0x16142c386070416 0x25c451589451aa6 0x134469f8a01145e) (w 0x1c645cb83c30aca 0xdde518834313aa 0x32e40be81511245 0x28dc3f183ed025e)) (q (w 0x34ec411882f0f96 0x4041e187a11796 0x1384011842082a3 0x28dc22a851d1a3e) (w 0x325c6a787870b12 0x82c1048a2d0c62 0xddc0b881510406 0xd0c4ea8b970aca))) (q (q (w 0x25c45178a0109a2 0x16345d9850b13da 0x54666087290e32 0x2c1a1bbc6251775) (w 0xcc419682330daa 0x20bc418877b110a 0x139c20883c3173e 0x13d408a840b01ea)) (q (w 0x25cc39484f91a72 0x28ac519861913da 0x275438c84d11a7e 0x2e7a119c22f0686) (w 0x8cc2b283c31a5e 0xd0c4ea89ed0252 0x12ba119c50b045e 0x2f9c2a58a371916))))))) (q (q (q (q (q (q (w 0x28b4582842d1a8e 0x108c2058d5501ea 0x13e469c84f5022a 0x25cc5178a2b0e52) (w 0x34fc1618a011462 0x12be4ea871909a2 0x326a5cbc7cf025d 0x342c11d87a90e96)) (q (w 0x2a9c3fb8ca515c6 0x20bc41982090ef6 0x15941e18b9f1a4a 0x27541198d27095e) (w 0x28041a182c30c32 0x27b45198971145e 0x8bc0a8850b1456 0xb5412f41519982))) (q (q (w 0x159c3bf423385be 0x33041a6815085bf 0x12be28589ec82a3 0x3d40104b9f836a) (w 0xd345cf402181e6 0x3020a8c1511982 0x1dec1964b9f85ae 0x3b42054bb3905e)) (q (w 0x198c5de83f29777 0x2b041f94bbd870e 0x8607680209797 0x102c0ed8b8f08c5) (w 0xf0c5e14be7881e 0x17cc15382289787 0x19542de4c9b8bf2 0x349e1e18d309a3f)))) (q (q (q (w 0x2c6263fc2c118fd 0x304a697c3c90ada 0x3b42734d318416 0x354e1058d249a73) (w 0x2d0a6acc20b115d 0x14843aa4b438e86 0x31a411886ae9ab7 0x10326aec8b10b8e)) (q (w 0x29c0604d5f89b2 0x142c5134d6185ae 0x2c620a8c1511ac7 0xb0c6ac4d658792) (w 0x359e08089469ab3 0x17126b4c4990d45 0x104e38684130cca 0x35ae40087f10429))) (q (q (w 0x35b608083c10659 0x10aa6b7c47d0841 0xf040c04d7180aa 0x8441974d738202) (w 0x201440087a91922 0x30c01b80c09aeb 0x2f660808bd8806f 0x10da6bbc3850eb9)) (q (w 0x102a2f5c5eb093e 0x153c2a180cb002a 0x35e603484e109ce 0x2aaa6bdc36b0ea9) (w 0x23926bec68b0e86 0x1d0c1d04d7f9012 0x2a3409943a18d16 0x4245034d8191ca))))) (q (q (q (q (w 0x120c0b38096940f 0x2f40618273007e 0x59e38b84e6807f 0x9ce32d87431675) (w 0x1dc2241c599163d 0x15442714b1f8f1a 0x360e33787709677 0x1ad26c2c5cd13d5)) (q (w 0x1746314d879162 0x362644a8cbe98c7 0x362e2db86590b89 0x13ec27c849d086d) (w 0x363e39484d91b1b 0x109634684250bc1 0x36464cf860f134d 0x364e33981f90ba5))) (q (q (w 0x17d26cac65b18c9 0x174a6cbc5f30506 0x16ec3d34d998b76 0x134427d4d9b8c5a) (w 0x3d4076885a9b3b 0x36861138c349b3f 0x365a6d1cad30bc5 0x3696393862d0b76)) (q (w 0x33562db870d19a9 0x30ac18bc3170d59 0x10442704da78d16 0x36ae26884e09b53) (w 0x1e026d6c5510eed 0x4646ce4daf95a6 0x16dc30085c69b63 0x20143eb81389b67)))) (q (q (q (w 0x36d63bd88c28faf 0x1c546dbc5bb0e05 0x36ee1e1832c9b73 0x20226dec3851339) (w 0x1e5c2d64dbf8e86 0x138402384e49b83 0x13926e2c7171b87 0x32d2659c7191966)) (q (w 0xf041f84cb59b82 0x15d43d984f09b8f 0x139406683fe8f67 0x148c29587171b8a) (w 0x14ae2808a008a47 0xfac5d4cba90f01 0x22dc41888e511a6 0x101417883851012))) (q (q (w 0x37261e18743080e 0x424642857518d5 0x2312635c4050806 0x143c5004dbf9b7e) (w 0x148c6e6ca1f1b97 0x13e437284e48a47 0x37461c1891e9b9f 0x17120d7c1af0bdd)) (q (w 0x16ba67cc73519f2 0x2d626e9c78d098e 0x6543a183c3116e 0xbc420384050b56) (w 0x2bc0c84b59870a 0x375e20f8d449bab 0xbc41c288b71725 0x1cd25c9c407080a)))))) (q (q (q (q (q (w 0x15fc60b4dbf9b7e 0x101420187b2982f 0x541ff47b38212 0x376e25d8dd9803e) (w 0x2f4639a8bd11189 0x6426eec5511445 0x12f42d8449b8936 0x37863a188b69bbf)) (q (w 0x1cd26f1c72d09f5 0xe9c3bb4de5918a 0x101c2018cac9bcf 0x37ae1d387749bd3) (w 0x37526edc4c11bb5 0x157c3bc4dd58b06 0x3c41ff4ded8e3a 0x274c4334def819a))) (q (q (w 0x37c638e88c893a7 0x375a6f9c50b1401 0x16cc59d858308f2 0x5240dd8def0b5a) (w 0x1dd43b883650296 0x1e242a88dc50df2 0x375e1ff8713142e 0x375c6f7cdf31411)) (q (w 0x101c2008b869baf 0x287c2918dd6970f 0x1ee44464dd79b96 0x13ea6fac3151be7) (w 0x13e26fbc4f9093a 0x15445044df98e52 0x285c6fb801e9bf7 0x37f639480d101ae)))) (q (q (q (w 0x156c38980cd1609 0x160c6ef4dfd9bfa 0xc4c3ee81589bff 0x13942958dfa8fbb) (w 0x281438980cd01ae 0x1c4c46440d79bfa 0x37ee60e85c48a57 0x333a6fec55b1609)) (q (w 0x157c5824e0185e2 0x1c9c39f4e038e26 0x381e3fa823a9c0b 0x375a6fec7131bf9) (w 0x372c50f852301ae 0xe3c07287dc81af 0x139a3eec2f10e1e 0x2e4a6ebc4e508f6))) (q (q (w 0x2a72704c70f0e86 0x184c6f44e0b91be 0x383e17888b69c1b 0x376a708cbb307d9) (w 0x14c45ac8ddb942e 0x1c3c6e48b931436 0x182c5004b598e86 0x1d0c6bf8ae49727)) (q (w 0xbc420384050aca 0x2b4c2f04d7f8e1e 0x100c3458a911c27 0x1c3466b4e15880e) (w 0x383c4414e17941a 0x1c6438a8cd7136e 0x383e20384050e0a 0x100c3458e131855))))) (q (q (q (q (w 0x2022709c743080e 0xd344db82f10e1e 0x22544748ae513d2 0x1d0c20384051122) (w 0x26dc6bf89e89c33 0x37a44cd834f06a2 0x266a70dc5651c32 0x27a44418351170e)) (q (w 0x28341788d7f116e 0x1c1438c8715136e 0x284439386310e7e 0x1d0c20384051c36) (w 0x141c5024e1b8f26 0x1c9c318873e9c3b 0x2fac1058a111c3f 0xd344cd89e90712))) (q (q (w 0x1f744db8719069e 0x6540af8531123e 0x1e4c09885b10b52 0x1f766ed8e1b02bf) (w 0x3812710c553123d 0x335c5088e238c5a 0x22dc44888831bd2 0x26dc178870f1012)) (q (w 0xd443cb834d1336 0x1d0c7078407080a 0x6541f048b79446 0x20dc42783f1088a) (w 0x20466b888d1116 0x18b45068a010e1a 0x288c20084030e7e 0x16aa1f0c2c30e4e)))) (q (q (q (w 0x1d6c0ca84ab0a62 0x22b446d83f10d6e 0x22344428199106e 0x2834386865b19ae) (w 0x7f45f4484f9446 0x247c4a0813d07fe 0xfac1f88389033e 0x4721ffc3c3106e)) (q (w 0x21cc0c8857909da 0x247c3da8941027a 0xe1c1bc8195033e 0x11241f583f10712) (w 0x288c2268a1512d2 0x21ce6f7858d01ae 0x20cc3fb8c291401 0x8a415282a310e6))) (q (q (w 0x1a2434985f50406 0xffc4768ae30f02 0xf8439e884f0b76 0xd3c393899b0586) (w 0x2d6470a89b71422 0x383c45b89e90786 0x148c6f787dd1436 0x287c06b8a230e86)) (q (w 0x13c2439c9d11b96 0x160450284f1820e 0xb0c1f8819f1282 0xd3c41b88611336) (w 0x2b944db88ed11ce 0x22dc4f483c31afe 0x159451184050806 0x1f7450d88731117))))))))) (q (q (q (q (q (q (q (q (w 0x37bc6e58a1f0a46 0x1f7606b8a2313a2 0x284450685bb07fd 0x266c161860d0c32) (w 0x2b944db88ed069e 0xffe2b285ff1afe 0x284450687271729 0x266c439c60d0c32)) (q (w 0xffc4f483510f2e 0x100c27843ff8bfe 0xf4470044f1880a 0x28142c089411c1f) (w 0x2034432882509e2 0x1014178870f10a6 0x214e2b28743080e 0x13c439f87291409))) (q (q (w 0x2b941a689e89c4b 0x1c64712886511d6 0x286c3c98853136e 0xffe2ff856507fe) (w 0x138a432cddb02bd 0x189450048eb8a9e 0xd3c432899b1436 0x35c51187dd07fe)) (q (w 0x287c4e88def0a46 0x21cc50d4e259b96 0x1e5c1a888651336 0x38944db8b5913d2) (w 0x27443ee85ff07fe 0x288c6e58a1f0a46 0x2c1206bcdef01ae 0x39448f87170aa6)))) (q (q (q (w 0x79c6fa43ff81b6 0x6f42d84523970e 0x2f6426389410fbb 0x225c160882511f6) (w 0x37a41058d550c7e 0x8bc2ff84030bba 0x1a427c4865941a 0x1b0c1fe487389ea)) (q (w 0x22dc0e28a1b0b62 0x12ec00d4b598bfe 0x57e50b815f0982 0x27a470a83e11421) (w 0xf441b2836916b2 0x17fc4a0814b028a 0x28421b4ca230e86 0x13dc1e18e150866))) (q (q (w 0xda445b811513d2 0x1bac26b815f1436 0x17fc394801710e6 0x286a0afca230e86) (w 0x17fc0af8e1b1116 0x18b4508415f9446 0x35c39e815e86d3 0x220a0afcdef13a2)) (q (w 0x286c3868cd71682 0x18d431e8a0d1422 0x100c0af899b0c76 0x28220afca230bfe) (w 0x30240a585810a16 0x21cc29480170b7a 0x1c4c2688a010e52 0xf8650b80d702be))))) (q (q (q (q (w 0x28242c087a11281 0x82c44b88250a16 0xf8431d899b1bd2 0x21cc2ff89d11422) (w 0x35c2688a010e52 0x16f623e868287c3 0xdbc2af8ded09c2 0x52c0a2825106ca)) (q (w 0x18c431684fb030a 0x21cc29483e10866 0x1ca406b801709a2 0x13da0a2c15f0e26) (w 0x1cfa0a5c115085e 0x1344439415f8e52 0x37244f4436f8e52 0x22de3068e1487c3))) (q (q (w 0x28025acc7e31045 0x37d62b28e191c1a 0x35fc70cc34f136d 0x37d61b78df51336) (w 0x1e5450d860d1c25 0xd444cd87170e7e 0x15946fa89e90e52 0x31e42f04df586de)) (q (w 0x286c4f4868b0786 0x100c39f87870f16 0x384e3898729080e 0x1cfc3c38b931435) (w 0x159470987130e52 0xf0c70a4b9393a2 0x37d45c98a229c27 0x51406b89d106de)))) (q (q (q (w 0x89425186a29727 0x28026fac5f90be6 0x37d42dd8a0d0c2e 0x385650d84330e52) (w 0x386e39486fd10e5 0x386c2fc806709ed 0x1ca43c38e159c2a 0x1ca4389873f0866)) (q (w 0x10cc3948e149c37 0x97c2688c089c2b 0x2e344db85d303f2 0x1ae43c088ed104a) (w 0xf0c3a18da50d12 0x1e543c989e91412 0x16ec3948a1712da 0x283438a873f0e2a))) (q (q (w 0x87c4cd8a010c3e 0x288c3948203044a 0x13fa70dce151c36 0x1e4c39f4e25822a) (w 0x6142c44e278e52 0x1ca41b784fb0a52 0x1ba437e869b1c4e 0x385470d85f90bf6)) (q (w 0x16220c2c4330e52 0x19c29485fb0946 0x1ca427d8873022a 0x222a294c6fd0866) (w 0x1cfc4398a1b0f12 0x1ba437e85291c4e 0x389c6fa45298e52 0x19c27d84f70dd6)))))) (q (q (q (q (q (w 0x1ba639484330bf2 0x174a70ac7291b39 0x19c70a4e1b8cde 0x10cc0c285290bf2) (w 0x27440a28b931422 0x13ea06bc72901ae 0x19fc0ff414580ce 0x14a63878dc8830b)) (q (w 0x283430c888b109d 0xb0c1e18a230e86 0x222e2838a008cff 0x28125c9c631158d) (w 0x335a06bc0d71116 0x182c7094e158332 0x288c50d89e90e86 0x384e3c487930f2e))) (q (q (w 0x1bcc3ba831f1191 0x1544389873f0dde 0xc7618e85d29193 0x1cfa714c107065d) (w 0x2a7c59d86f30b9a 0x19bc33a84209c57 0x225c4128b569c5b 0x22dc2f486db1c5f)) (q (w 0x82c20384030d16 0x15442d44e318786 0xbc438783129c67 0x38de1c183129c6b) (w 0x360a71cc0990321 0x1be44394d838e36 0x2d641964e3b8dde 0x1b4439a4b5982fa)))) (q (q (q (w 0xfb271ec3c31522 0x39061c48e3f8352 0x1392721c2f10625 0x35c6e64e458aa6) (w 0x37360cf83ec81af 0x6c6ed4e478782 0x392626a84e49bb7 0x350a6ecc01b1bb1)) (q (w 0x285c6ed4d438cde 0x285c6ec4ddb8976 0x392e1c48bd49bb3 0x2cda726c2810d09) (w 0x1c6c62e4e4f8af6 0x15ec2bf8dd898bb 0x394e1e183ea9ca3 0x39562c1857d1bb1))) (q (q (w 0x36fa72bc8730815 0x33aa6dfc407080a 0x33ae21684d10afe 0x282e0848b631415) (w 0x13845b1c6f90ee1 0x396638e847508f2 0x39646ec84d3166d 0x286c29489e8966f)) (q (w 0x1e243c987971446 0x286c6c488209cb7 0x18f47008a11141a 0x25042ff86350c76) (w 0x100c39485810e7e 0x274a6c4c3c31cb6 0x274e17884f1020e 0x274c5028d8906a5))))) (q (q (q (q (w 0x287c18583e50786 0x274e2b289d11b96 0x266c700807b1aad 0x3941e8810106a2) (w 0x71447d8941123e 0x274c4f481c7037e 0x15542d485b3032a 0x372c50f8e5b0e26)) (q (w 0x214c4e84d8993a2 0x36242a785a91446 0x27446e58a1f1cb6 0x4bc6688ae490a7) (w 0x28043bb80811446 0x36c18f84e108fa 0x266c38c8b0509a2 0x4040cf854f069e))) (q (q (w 0x222c50285811282 0x33462b2834d13d2 0xe241c3828f0fad 0x341c5ec8d7302fa) (w 0x2504080819f1c8e 0x21842788a050b02 0x239c41b88250fca 0x27a41e18ae511da)) (q (w 0x33443c487971446 0x2c50a89690aca 0x24c0b6428f889a 0x247c47d85570386) (w 0xfc41b98389058e 0x1e2451180d71c8e 0x27441e187931436 0x287c3cb89e9033e)))) (q (q (q (w 0xb0c6b547d79b96 0x2450a8969057e 0x4bc040851090c3 0x4e41c48b5d02a6) (w 0x1f5410a809f02f6 0x92c3f888450f7e 0x25a422488010f6a 0x11340058009142a)) (q (w 0xe1c5d34153833e 0x36c2988b0482f7 0x1aa40f8823a8893 0x4bc224875b0cb6) (w 0x1fa43f8821500f6 0x21840bd880102a6 0x1e0436a82f70522 0x1f3c6b68bd91522))) (q (q (w 0x1dec5538a8d0fee 0x20bc41888330fc2 0x67c6358a050fae 0x1450a89690202) (w 0x26dc38c858d0012 0x1d0c1e187931436 0x1e5c4f487891446 0x164e88dcb143e)) (q (w 0x262ab81bb0b55 0x14c41b784d11965 0x54c0838a0482a7 0x17d41018beb0662) (w 0x283439385bb0c5a 0x1e040998a110d12 0x2a9c3bd8a8d1522 0x6a41f6882f1062))))))) (q (q (q (q (q (q (w 0x2504004891f0712 0x27a41e18743000a 0x1e4c3cb8a231436 0x214c4db828f0f12) (w 0x164e88dcb143e 0xa3c002854f0b51 0x287c4e88853136e 0xda450640059b96)) (q (w 0x2a3454e870d1bd2 0x2cb41c483f31062 0x14c46ee82c30bfe 0xd344f481a90b52) (w 0x281472885a91c42 0xd4a0a9ca010a0e 0x154c2d9428f838a 0x39448f4369851e))) (q (q (w 0xbc4388852306d2 0x18b45068153136e 0x27441178de91422 0x2cb40028dcb143e) (w 0x32fc50641538bfe 0x266c31a863b1422 0x372c50f840302a6 0x36ea0a9c5ff165a)) (q (w 0x1126083836985e2 0xd3c1a889b713d2 0x1a2c2f4820b1336 0x1ca43938a051422) (w 0x32fa226c4070806 0xbc46f045118c02 0x1c6438989b71446 0x54c226873f0e0a)))) (q (q (q (w 0x101c202877b165a 0x54e6e58a1f13a2 0x18644cd835107c1 0x26dc5118cd7141a) (w 0x1c1438c87130e2a 0x287c4e887270e7e 0x180450643e19b96 0x1c14389871519ae)) (q (w 0x2094448844c8a47 0x1c3c3a1880d1012 0x11361788407080a 0xd444f489d31c65) (w 0x100c2f0860d1336 0xf845088523080e 0x372c50f81531106 0x27a40838dba8bd3))) (q (q (w 0x82c71447bf86a2 0x225c41287bf1336 0xbc42268a230bd2 0x1cfc3948a0513a2) (w 0x1a2c6e58a1f0a46 0x54c44183e11422 0x266c71889e8889b 0x17a64db834f069a)) (q (w 0x28446e58a1f089a 0x27440a9888307c2 0xc4c2ac8dd087c3 0x1c441ff85a919ae) (w 0x27a45068a0513a6 0x203c1a8863b0f7e 0x287c0a988830a46 0x178444b88251b96))))) (q (q (q (q (w 0x100c1f085ff0d16 0xffe4e882f1080e 0x41c0df8c551409 0x2e0c19783d11282) (w 0x266c718820b13d2 0x225c41282f107fe 0xf842ff868b0bc2 0x17a420389d10806)) (q (w 0xffe4e88dcb143e 0x113616384b70d69 0x34fc0de811b1bf1 0x12dc47d836f09a2) (w 0x394404085b1088a 0x26dc38c8507140a 0x2804506899b1722 0xffc508862d0c6a))) (q (q (w 0x212444183e10bfe 0x101c200840302a6 0x54e0028dcb143e 0x25021f0c7271725) (w 0x100c2be83ff9416 0xffa291c565080a 0x100c2918dd90b06 0x39445028565080a)) (q (w 0x219c4128b4887ff 0x27a4105810709e2 0x26dc1a7834d1336 0x15947288a0507fe) (w 0x21940408a0087ff 0x6ec48f44f18c6e 0x31ac5f589410712 0x389c50288c91446)))) (q (q (q (w 0x266c4f4820b09e2 0x65438c834f069a 0x34540808d5689e3 0x23ec4a080e500f6) (w 0x82c0e381bf123e 0x6544cd8353051e 0xa3e4e889b705e2 0x14c42a88e091445)) (q (w 0x287c147835113d2 0x13c44e889b71b96 0xffc2d485b10a62 0x54c50d83e11422) (w 0x27446e58a1f000a 0x31ac72a894082a7 0x1a12147ce51140a 0xd3c4cd43ff84fe))) (q (q (w 0x288c3a18a1b116e 0x266c161884e89e3 0x148e2ff862d0c6a 0x10b46ec896d1179) (w 0x19fc2dd86e91936 0x148c38c834f1336 0x28443938a1b0e86 0x396c4db83c309e2)) (q (w 0xa3c4458a050f26 0x1e24511879713d2 0x146e58a1f02a6 0x150c29745e993a2) (w 0x376426b85e90f7f 0x28143748c9b085a 0x266c33f85bb1116 0x28443938523069e)))))) (q (q (q (q (q (w 0x1d0c1e1828f09e2 0x288c50d89e9136e 0x1e243c987971cb6 0x35c4e8800502a6) (w 0x14ba002cdcb143e 0x141c50284d7117a 0x54e2a180d712da 0x3874147c4d710e5)) (q (w 0x28420a9ca0102a6 0x8e470682030bfa 0x214442487fb165a 0x1894162807f088a) (w 0x125450d8a0111f6 0x37646ed84bd0932 0x2744200840302a6 0x385a0a9c0050956))) (q (q (w 0x38341018a11186a 0x1fec4428b2d0472 0x1114428884b1092 0x23ec31282c500fe) (w 0x12f424a8a1b1402 0x10042018dd91bb6 0x1efa278c7570956 0x35c0a986f70dfa)) (q (w 0x372c50f800509e2 0x1bcc3df415393a2 0x54a291c0d70dde 0x274427885230e2e) (w 0x54e0028dcb143e 0x30d42fe86f713d5 0x8e470682031422 0x214442487fb165a)))) (q (q (q (w 0x23ec162807f088a 0x126424a8a1b1402 0x100c6ec8ddb097a 0x1e2438984ab0802) (w 0x13c422d8b3689e3 0x274439f85ff0aa2 0x1e24389800501ae 0x372c50f81531446)) (q (w 0x383457a86b089e3 0x23ec31282c50d16 0x376c25e8a1b1402 0x1dc429786591bb2) (w 0x1c4c25580d713a2 0x35e6e58a1f0f12 0xb14706807f1a65 0x286c50088fb0c4a))) (q (q (w 0x15146ec8ddb097a 0x1c9c508820b01ae 0x288c27886ef0de6 0x372c50f89d102a6) (w 0xf443d940d7800a 0x28146ec857d1282 0x274406b8e51092e 0x18f456340d7800a)) (q (w 0x54e6e58a1f0f26 0x3724511854513d5 0x13c650687111436 0x1d043a78e150dc5) (w 0x18ec506871109e2 0xbc438b873f0bfe 0xd3c1a889b713d2 0x54c50d8407080a))))) (q (q (q (q (w 0x266c4e88dcb143e 0x396c70c415381ae 0x287c4e88153080b 0x54e06b899b1b96) (w 0x1f42228b411091 0x28342ff84010806 0x13c631a8a110c76 0x23ec2028523958e)) (q (w 0x376c25e8a1b1402 0x287c4e881531bb2 0x266c00284ab1b96 0x1ca470e40d781ae) (w 0x287c06b8a0102a7 0x1c4c51140d79b96 0x26dc4f48d7f13a6 0x287c4e8834f06a2))) (q (q (w 0x11dc72c44059b96 0x19fe70b8a228bd3 0x38345088d9b0bd2 0x212c4248885165a) (w 0x266c312807f088a 0x27442008403080a 0x11d42558dcb143e 0x130450d8a0108f2)) (q (w 0x1406b84c311f6 0x11144268832880b 0x266c161807f07e6 0xfe42ff84f113d2) (w 0x1ddc37783730e7e 0x100420187130ee2 0x2842278c5ad032a 0x2cb433f8e0d1b36)))) (q (q (q (w 0x11144258849110a 0x1006200840300fe 0x54e50d81530a45 0x54c4cd86250801) (w 0x287c4e8840509e2 0x11d423b84ab1b96 0x130450d8a0108f2 0x1406b84c311f6)) (q (w 0x283430b884e82a7 0xb1c7098a111b36 0x288c4f48cb50e86 0x1e243cb85a70b36) (w 0x280450d88fb02a6 0x11d426084790986 0x274400280d708ee 0x2e1a002cdcb143e))) (q (q (w 0x140c0a840d78e22 0x100616186b482a7 0x37ba202c3850621 0x1a7c3634005800a) (w 0x13c61178640888b 0x2c12291c43709e9 0xedc19e45a78e3a 0x19fe26b84f88c83)) (q (w 0x2bea34fc76f0ac5 0x1cc419e46b18f1a 0x1ece1c18a1c8dc7 0x1efe2a8871d09c1) (w 0x218a3ebc4550b11 0x85a201c4070806 0x100c50d48458fe2 0x13e42198d5e9093)))))))) (q (q (q (q (q (q (q (w 0x1a8a425c72d09ee 0x145422742a18542 0xf3c3ef484d88e2 0x1240ff484f8796) (w 0x174c3d3827710a3 0x19bc57d87710dee 0xa4410948538f0e 0x1092430c5e10bca)) (q (w 0x1b5419644258c16 0x135407687ae90c7 0x151426b8e4e90cb 0x183c3108a6690cf) (w 0x33c18d83089117 0x22f648a8312916f 0x10160e781d30809 0x101248ac50112e1))) (q (q (w 0x257438783851732 0x25063948c06923f 0x3082202c70f0809 0x25a6368882f154e) (w 0x178a4e8c50712e1 0x58c05f488f911e 0x109c2f241638186 0x33324e9c1d503a2)) (q (w 0x1c3432d8ca31782 0x18b44ac897d0586 0x33f2505c5ff0c6a 0x25c2508c1cf03a2) (w 0x288e4c68a158a1e 0x288a59bc2231899 0x274c4b84b418686 0x2d263c48a2293a7)))) (q (q (q (w 0x184c4c08727158d 0x17fc1a7895912e2 0x2d2650a898d1692 0x1fcc3bd81d316ad) (w 0x2e1e4b88081046e 0x25840e781d11692 0xd344b24b499682 0x2d2650a898d1692)) (q (w 0x26345a4834f12b1 0x142c4bc4a15942a 0x245648a89789693 0x8dc5c9c08112e1) (w 0x25c25ccc8210ff2 0x28545d3c9790a16 0x2a443458da2942b 0x178a5e0c1d503a2))) (q (q (w 0x282c4c44c2198f2 0x1fe46144a0b8c62 0xb0c5ab882112e2 0x7445058e271312) (w 0x26445a0896103a6 0xd3c4ac8719142a 0x2f02505c34d12ca 0x26243a183c30c1a)) (q (w 0x26445a089610f26 0x25941a78959142a 0x17fc5c34bc1869a 0x282c4c08bc10e7e) (w 0x2d044b081cf03a2 0xd3c4ac87290e32 0x2d5a505c34d12ca 0x73c0e981d11732))))) (q (q (q (q (w 0xd3c4ac834d12ca 0x25c25c3cb4112c2 0x25645c38b998c26 0x207c3c04b87869e) (w 0x2d5c626c3c31783 0x25840e981d10e86 0x1a2450a89911682 0x5445c389811b4a)) (q (w 0x25644b28a0b12f2 0x282e276834f069a 0x204345888f19ed 0x18ec31689591302) (w 0x28562ff81d503a2 0x26241618c2912e1 0x25941a789590f26 0xcbc41087f9069a))) (q (q (w 0x25845058975020e 0x2e1e0e981d11682 0x1c9c4c08b9913a5 0x22541a78959158e) (w 0x25d4083832f1042 0x7445a089611416 0x33da4e9cb8703a6 0x274c2ff8b879726)) (q (w 0x41c19788210ff2 0x74c0e8834f12b2 0x282c4ba8b4112c2 0x24565058975122a) (w 0x274e0ea81d118c1 0x282e3a185690efd 0x2a125a0cc25065d 0x143c4c64b93954e)))) (q (q (q (w 0x10d248ac971122a 0x2e662fa898d893e 0x25f4666865b1311 0x1c3c2ff863b0c7a) (w 0x2572612c91512ba 0x2c4c635c915080a 0x32ce311873498f3 0x2c824e9c9d31301)) (q (w 0xa043414b2186e6 0x1be42744683890a 0x305606d8c14996b 0x2dc458986d10629) (w 0x7445ab83c3103a 0x24544ae81cf03a6 0x32fe5898de496e3 0x2cda666c4970b65))) (q (q (w 0x245448f4b378e5e 0x26043098a10923f 0x7346d8843312e2 0x14c45828dc301d6) (w 0x258446f8913153a 0x164c3dc87f516d2 0xe142028c790e86 0x1e4c4c889790e1e)) (q (w 0x73c0e981d10f0e 0x25d426887170e52 0x164e48a895d13a2 0x8dc2e4843b0bc9) (w 0x205459687f90332 0x7540e781d1101e 0x284648a895d0e22 0xe0c06d8bfd1225)))))) (q (q (q (q (q (w 0x101418883151322 0x25c44c087111422 0x17fc31b863112fa 0x73c0e98593192e) (w 0x134438b891512ba 0x247a202c9d112ea 0x25e41e18991036a 0x325c71389610f0e)) (q (w 0x10144ac863d0692 0x10164e889750e2e 0x164e202835112c9 0xc5420880db02cd) (w 0x2043888a111aa2 0x18c44be89711302 0x134464b85ff0c6e 0x25943ca859312b2))) (q (q (w 0x25740e781d3080a 0x10164e88975122a 0x13944898553174d 0x24544ae80db01ca) (w 0x27444ba871709a2 0x25f450a89708b27 0x325c2c983150e22 0x27444ba81cf03a6)) (q (w 0x24544ae84051312 0x247c3cb8ba6923f 0x28463c48b48923f 0x1c444be862d13a5) (w 0x74c64b8593062a 0x2cb44e88975039e 0x24544ae8ca30fe6 0x164e20289890586)))) (q (q (q (w 0x26442c98a1112e1 0x164e48f896518d6 0x164c48fc62512e1 0x2e1a2c9c4051312) (w 0x247c2c988150ff2 0x26422c9c4051312 0x2e3440e8c791422 0xd444b0896512e2)) (q (w 0x7442ff8c970692 0x27444ba891512ba 0xdba48fc59312b2 0x3ac5b881cd0aca) (w 0x157c5828dc301b6 0x6d45ad83831226 0x31e44c8878912f2 0x74c0e88b8d103a))) (q (q (w 0x325c268891512ba 0x259438b834912c2 0x25644e8897506a2 0x1efc5a441cd8b26) (w 0x30942e489910822 0x1a2c2f18891110a 0x25f44b889810e22 0x247c0e6863b0c6a)) (q (w 0x73c0e8859312b2 0x262448a895d03aa 0x27444ba84d1080a 0x1b3c24c86a4839b) (w 0x131c62a41cf8d8e 0x19d426086ce83a3 0x7562af85a683a7 0x10163dc83730621))))) (q (q (q (q (w 0x337a2c9c4d11be1 0x13940b784e30e42 0x7360e68a228b4f 0x30aa489c3730b4d) (w 0x101c401491595a6 0x101e20385b89007 0x2c12242c4851c99 0x180c63445b98e2e)) (q (w 0x25663938d96923f 0x350a4aec72915b9 0x1c9c6dc49618e36 0x25c63988db092cb) (w 0x21324bac7251975 0x152445d484d8c92 0x25e63068c989177 0x2892468c71111a1))) (q (q (w 0x1c9469f497d8c2e 0x26263868d009303 0x363a4c8c19f1ae5 0x1e2446449d1802e) (w 0x19b6324866c9193 0x38f24e9c1a51a5d 0x1c544294a118c12 0x28563858a1890a7)) (q (w 0x2ee2460c7111181 0x1c342334a198e1a 0x288e15f8bbc88cf 0x17de2fb86f10bf5) (w 0x26022fdc607193d 0x1c2c507498189aa 0x28963838dbe941f 0x119a429c63710a5)))) (q (q (q (w 0x32c61e446788d2 0x79c38885c895bb 0x13ac5844b058b6e 0x13ae38e855f01e6) (w 0x5ba584cbf51b21 0x14c5b946838d06 0xc44144835d018e 0x2e0c1978235062a)) (q (w 0xbc441287fb0f72 0xc425a4c1cd0416 0x1ee45a4823504c6 0x2d2610582f10ff6) (w 0x311414a87bb0469 0x1eee2fd820b0c0e 0xc402980c70f51 0x1dec18a85c9065e))) (q (q (w 0x1fd43f98b13110a 0xc9c00282f10e22 0x82c30381e70b6e 0x2b6c5a44031839a) (w 0xc9c00282f10f72 0x10ec237841695b7 0x22342e485c70052 0x20fc018823715b6)) (q (w 0x181c2f28711100a 0xbc43dd85b70416 0x7342fd864b03ce 0x1d34266880c9693) (w 0x215c41c8416899b 0x1334420474d88de 0x11bc1328b490e9a 0x22342e485c70876))))))) (q (q (q (q (q (q (w 0xc9c002871115b6 0x8d42fd864b1a6e 0x181c2f28237009e 0x13e0e685b70416) (w 0x8da21dc1ed0629 0x2b12266c20d00e2 0x11f43bb474d8f0e 0x3d418f84211073)) (q (w 0x27c429587bf0aa2 0x141c4f784d102a2 0x18f431b899913da 0x140c4f748418f0e) (w 0x21044648c9713e2 0x37cc2e448418f0e 0xcaa42bc711062a 0x178a195c35d06be))) (q (q (w 0xa2c14488c995e2 0x19dc1d587768513 0x2b6e07a8bba958b 0x9840f84af189ca) (w 0x297430d8a3283e3 0x2e040994b699606 0x5400f88b896e3 0x16b25b9c9090036)) (q (w 0x155c2d74b81999a 0x22144604b878982 0x146628c84ce974f 0xf0c1788bb307d5) (w 0x19c03584f69767 0x16c02f84f69773 0x2af655e87349777 0x442c0810f1095)))) (q (q (q (w 0x30b43c24bbd803a 0x11bc32f87de97fb 0x11be0e685c90b8e 0x4261e881090661) (w 0x30963a4856f0efd 0x1f7a0c5c1bd0315 0x30b60e6856f0ae6 0x30f646f883707d5)) (q (w 0x311626184bd0029 0x272635c7290e99 0x734625409d839a 0x24860e689209897) (w 0x1e7a621c1cd1885 0x734006479f839a 0x1eb60e687ac801b 0x1ea23d2c1cd0f49))) (q (q (w 0x73440247a9839a 0x201e0e68806900b 0x1e8a400c1cd1001 0x7343da47a3839a) (w 0x92e0e6824a8f6b 0xb323efc1cd0fbd 0x73464842cd839a 0x32460e68d7498f3)) (q (w 0x22f2427c1cd109d 0xf246e641cd839a 0x3266285899e917b 0x2e6a64fc0eb10b5) (w 0x1e0c3688b33034a 0x2912651c3c90ada 0x24cc2818b0f09a2 0x2a0c072850d14fa))))) (q (q (q (q (w 0x328c06d83c90ada 0x33362dc8a269977 0x3332668c3491235 0x326451b8cd10abe) (w 0xa5c3ea824b03c2 0x38040be81810272 0x394281850b0246 0x6942b683c901be)) (q (w 0x201209cc0db0c96 0xd244eb41818f52 0x4e23eac9a1052f 0xfb441787e10ef6) (w 0x2cc45418785034a 0xf242b687830e96 0x6946018cbb1946 0x15b43c186d11666))) (q (q (w 0x10a42f241398792 0x27e04f817e8e97 0x5fe51d81e71341 0x4e4598cd2911d9) (w 0x1faa09cc1a50792 0x84a3f5c1ef0f52 0x1ad2109c8010fe2 0x6c4534ca3896a)) (q (w 0x32ee527801f002a 0x178a666c7ad089d 0x2f045c14cd18dbe 0x335e1078697079e) (w 0x1364398811109f1 0x20e623d883899bf 0x2cfa67bc1e70629 0x7645db4b3f8df6)))) (q (q (q (w 0x1ef4435853c976f 0x13da28bc5170f7b 0x1faa435c84b086e 0xbe1888313005e) (w 0x1dfc3f5c48d0d59 0x22c44618aa70d22 0x95c1d84cfd9196 0x10cc2fc4d01849a)) (q (w 0x1a62694c72d043e 0x2bb453f4d2f8516 0x34ce1e0832d14ff 0x8d469bc7f711cd) (w 0x1a2c306820b0f02 0x41c1964d3f8e86 0x8a42fe4d4385e2 0x29bc17289aa9aa3))) (q (q (w 0x195c38d87729abf 0x17c21a4d6b8ca2 0x2db63978b6c9ae7 0x17ca6bac1e70475) (w 0x194c6bfc5f500d6 0x143c5184d898caa 0x38926c8ca731b1f 0x14145184d978866)) (q (w 0x1c4c3b94da394e6 0x36e61058b829b63 0x357e30486111abd 0x2a425e3c20b178d) (w 0x37265538dbf8e86 0x9ca6e5c50d1975 0x195c6d84dcd8d16 0x15c46254db18ca2)))))) (q (q (q (q (q (w 0x28c26e8c7811506 0xd344284dd99852 0x1c5431b87a70ba6 0x376e32a865104a6) (w 0x29dc4e383a30ee5 0x194432b87070e16 0x376e6ed8d908ee7 0xdbc291c4d10a45)) (q (w 0x12ac6184ddd8e52 0x174a618c6b50efe 0x1c8432a86510c86 0x12cc3d282de8c87) (w 0x1ad410680e10db6 0x22c411a830f0622 0x232c3fd87b9154e 0x32ec39a88cd1186))) (q (q (w 0x271c0ff85510046 0xe8c3b88373125e 0x195c1298d6b074e 0x191c230845d08ae) (w 0x26ac3068a170ca2 0x1a2c0ef87210ee6 0x1dfc2c886b481c3 0x230c4658aa71162)) (q (w 0xb7e3a1868b0c1a 0x232c55388b11861 0x1dcc0e387351186 0x1d0c5398a6f0e42) (w 0xb7c39a4c3194ee 0x38453b8c311976 0x1c843b986430d16 0x117422b82ad14e6)))) (q (q (q (w 0x94c17685dd08c2 0x376c537860d04b2 0x3861fd89ab14b6 0x1dfa16fc6630fbd) (w 0x2a9c19785e71a22 0x37643f9877b165a 0x27844e3820b05e2 0x1a2c3068347069a)) (q (w 0xcbc40d8dd885db 0x271c083820b05e2 0x29041a3834d13c2 0x26ac156874305da) (w 0x296c6ed8a6f01c2 0x29dc1fb8d6a81c3 0x38652d83fb01c2 0x28c2176c20b0471))) (q (q (w 0x271a321c9ab0102 0x8ec4f081e7067e 0x1cd446687fb05da 0x26ac30382ad0c86) (w 0x2012176c0e10e12 0xc43dd826b06fa 0x221459683110b8e 0x8d43fa87f31626)) (q (w 0xbc453b871103ce 0x27846d889c70416 0xfec1a383f7069a 0x181c2db8647055a) (w 0x2d22018c9ab01c2 0x36e418883cb04d6 0x2cb43bd8b1305e2 0x1fd444285c70fe6))))) (q (q (w 0x38630385b703ce 0xc6176803114e5 0x96453b83971b61 0xe5e070823485db) (w 0x22c456684b71461 0x1c2c34587351196 0xd444e38a731abe 0xb8c5b982ad0696)) (w 0x29bc22b846108ba 0x18c03105ca 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,8302034746649542385821),(6,1769950938648330244),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,99515802632220),(23,419247151880939454853230208444748456411142),(24,129205569724519),(26,128450877253388956818538501),(27,7674638256168252850309),(29,92370050818182),(31,66800826099900788803485832),(39,59488956659663841706005026728650768388),(41,13208337187768711176199),(43,129659876868988179732037639),(78,389300641935207681905832873525591345864708),(79,389327891109150983242244042177918917541894),(88,113260906021007),(100,126033542186047456325828627),(106,100067639189659),(107,13134550210372281212969),(108,968373436358566035),(112,89767022214937607485693993),(132,1396163716931960863),(153,14020088513050473963580),(156,436884902009806879),(161,837758051981418645),(162,9076766473646993891463),(165,999917328669073543),(168,1026920227353051177),(169,125356473065513),(174,544759509646406076895413289100),(175,1153058410180968663),(177,62870636581021727692275848),(179,136903292125332),(189,114852565098911132782436397),(191,8412679160296561352741),(192,262463237744553761983627837444),(194,71637304344289428509073540),(197,68010268423848631332905102),(204,3481957),(215,11806353092076122857501),(224,7121262956098378498064),(230,419247152002633912475140212974032112369668),(231,77380144848956866029813934),(232,77380144799407919582142609),(233,77380587593332632860598448),(234,139102650605716),(247,10773348923201055662084),(248,10773348927599706152964),(255,810742502202318980),(256,1026915284316102788),(265,262460819745340580137078677510),(266,10847144907794660253702),(267,10847144912193109417990),(276,819750800968704134),(277,1035927981531660455),(278,1035923583082487942),(281,8892384591956164354210),(293,1806001728584532012),(313,37783101322570960462135344),(321,1121523314164293729),(324,886458763716739078921877053478),(327,1108007568822427783),(329,1396146124410445839),(331,1121513966301528118),(332,128452426897000134244352014),(336,131957436039345),(358,277330607695589446404865884176),(366,8633945523490613641361),(367,20771479616327491572077834781940203566),(374,9445854491252075438204),(381,14646976032994075500562),(388,837769598330101906),(391,1387141674136010772),(395,14130714927699797540944),(398,73753182904656193364926645),(405,1396149423549374502),(409,15643230826159879274527),(433,864796144500588702),(436,1396151622304178198),(438,131957435981998),(439,136904097587335),(440,75564874335441879278280861),(443,1080989261941514281),(457,117268165960611931365933084),(459,19275915564526235429943464183411818532),(460,9335106449725394895010),(461,8633927506343123763357),(464,37783101313563761341874224),(471,9335106447525364908189),(474,9298023808193663434908),(495,549703412597448901392638066830),(496,140754200436967),(503,14130498728526183006240),(511,1135039063399170237),(512,111225344864159681416273961),(513,1612350795985772611),(514,15975731611937276313636),(515,216060880781411),(516,887298196832829572),(517,896305396087570564),(518,950348591616016516),(519,124804368744580),(521,107599010100150317097787465),(523,1459208065542299652),(528,125358017388676),(530,13208377720165357969481),(533,12027664488512367419398),(538,117661570228358),(539,126457663250566),(541,93091568209844249846513669),(546,77380144848956864486310063),(548,1396163717603188789),(550,111225344864159680946511889),(551,15053020595190753755202),(553,923326993851793540),(556,932334193106534532),(559,986377388634980484),(561,119860593524899),(563,114861087508177387602452557),(567,32519705027659348935003224510071125509804759826468),(577,76473782561664169179316385),(578,138554573168781),(589,67103094659984316997820566),(599,12885696576),(604,34156139369260885760835601),(614,10920940922624901677063),(615,1801489334743490578),(625,14765555860),(629,140754468380829),(632,1117020816129425449),(635,122060220711062),(638,3121521),(648,1612350795918647366),(651,262472305979617089645590052891),(652,1801492083522560018),(657,9076834034239615385734),(660,4612194962023282827317),(661,1139547610023608468),(678,1139531116677685405),(691,14610298741271156064322),(713,139103322169492),(723,8117513251718782230676),(732,136903963369620),(734,1080994217999245484),(746,1062977070777794724),(749,3456759802112509794809503356636015011421011972),(756,140754468610253),(757,131407277514886),(759,1441187618913443872),(763,1071984270166769830),(765,13208364209366676987945),(800,9076622340864584368191),(806,13134604256868827963460),(820,13429734148748914294828),(821,13429788193594314162220),(822,307042076661112988414421516332),(831,1108007568822427798),(833,594282856124500891624589729940),(834,1135039063399170220),(835,1135037413527748780),(844,13503521126143398363182),(847,77682228675858689999601820),(849,131957436039342),(850,131407076245678),(856,9335137994716412084412),(880,13171484235866900856880),(881,7932955736241568268438),(884,75264192600716641195188359),(933,108202698242201285311119367),(934,1139547611433148648),(938,138555311210682),(944,1711436585126035516),(949,35061247115800046077214740),(955,1153060608667254972),(957,3383607),(975,1751936540138848260),(976,170427993604127),(977,1751958533056086060),(978,1787965337157812228),(979,9187541525778134745284),(980,1823994134176776196),(981,3318039),(982,1842008532686258180),(983,7748447747163028619411),(984,126035128903311657187844116),(985,299616552193046381218226233373),(986,1769972931565568044),(987,3514653),(988,3547445),(990,262472305979671133941301526556),(991,139103322128580),(992,3318031),(993,3481873),(994,3547409),(995,14499618272979467206722),(996,1153060609606779068),(999,3449113),(1000,3514649),(1001,3547417),(1002,1121513960731230248),(1003,1008928925903593630),(1004,3350811),(1005,3416349),(1006,9445746397715199418513),(1007,262470492037476332793191841836),(1008,3383583),(1009,3514655),(1010,3547423),(1012,3252517),(1013,111225344864161882050388047),(1014,3186983),(1016,3252519),(1019,3449129),(1020,3481897),(1021,3547433),(1022,14942340130748496445506),(1023,1787978535861379090),(1024,1783483730447679532),(1025,224307217989731),(1026,1819512527466643500),(1027,1842030525603495980),(1028,15385134060406556999730),(1030,15938536382617843548210),(1032,72845455256526777146785932),(1033,3121461),(1036,115154169283443240294711316),(1037,2548009),(1039,3137847),(1042,3547447),(1043,134155184259093),(1046,80273342496875),(1051,3547457),(1052,1153060606586691772),(1053,126035128867289459990429732),(1054,3252551),(1055,3318085),(1056,9335174030108285902912),(1058,14647174191377277050886),(1059,3318087),(1060,1612420614974136387),(1061,8523395679379461947524),(1062,15053034108739421585474),(1063,262470492037476332793527459884),(1064,887308094182588581),(1065,76473745654667421699965096),(1066,3285353),(1067,257522057164172478927826354196),(1068,3318109),(1069,756685010740740136),(1070,1026900988382969956),(1071,80273342496840),(1072,7261830578286269596025549368918022),(1073,1396180210076278806),(1074,99516138307731),(1075,1139534415481462938),(1076,729663412976517192),(1077,67103316016394208050987140),(1079,864771401797632064),(1081,1108007568553951367),(1083,1134987379439861884),(1085,3514721),(1086,1080944183911415920),(1087,963850593599782998),(1088,819735405523927094),(1090,3416421),(1091,3449189),(1092,13154549853),(1093,1080990362527146057),(1095,10957861432924002074662),(1097,3449191),(1098,3481959),(1102,1035908187637710950),(1106,13540387581146570522690),(1107,1008886589873487968),(1111,4612194981816907989030),(1112,3481969),(1113,810728206269186100),(1115,102266796662933),(1116,657604719426961424),(1117,140754468872411),(1118,175926223011871),(1119,38884340957047103400135936313234882695),(1120,881506399244266231986032812052),(1123,3121529),(1124,886458763938104537795170590758),(1127,36574286156377732552196128),(1128,107598382910851808959569961),(1130,125908846542981),(1131,126034354072493372836585513),(1134,15790975927630359339028),(1136,3137845),(1137,36574286156377731746758687),(1141,123708817047700),(1144,1134992872366907445),(1150,125352446599209),(1161,8117513236325418041405),(1162,1616859344019447902),(1167,13208413752811003355174),(1168,419247152002633912475140212974033521770502),(1184,136904097587350),(1185,711649014467035166),(1196,9187550532977523703905),(1198,9187491976835109216406),(1200,9445872508951535780027),(1202,9224493560170953719986),(1204,1445719807655157791),(1205,1117012568181407864),(1207,37783101282034713109110825),(1208,118210789040263),(1210,120960373399685),(1212,13208377720165559099433),(1214,111225787599526599590420497),(1216,15302303891),(1220,14020088513049668231213),(1222,131406002446470),(1224,10551960984264655495182),(1230,4612194980714644938793),(1244,8560329705973257527462),(1256,1121522765482082451),(1257,495449289687171103),(1269,633901773896676373164203933900),(1281,9445872508401713160340),(1283,309519165702383328294594666525),(1285,1720443784515035223),(1287,4464580473187998277652),(1288,115466288269738199998799927),(1289,36574286156377732686512160),(1290,36573843258872980180303901),(1292,940942028867007175288410374204),(1294,36574286156377732552065055),(1296,1116972980930379896),(1297,37783212016539602115731488),(1298,563016480854663218),(1343,11474167580812160262173),(1344,626473226892776309469433274421),(1345,210015110283326),(1346,1720443783440949279),(1347,210013029818430),(1348,13577312604388730921008),(1349,1400688210098970655),(1350,3416445),(1351,1071984270166614182),(1352,1720442135448969278),(1353,1080990366486618164),(1354,299616552525263421529548652561),(1355,1396183508611162134),(1356,1720545488266518559),(1357,579423947990079194407487381654),(1358,1711436585662906428),(1359,1153060608667254932),(1360,1396149973036736534),(1361,8855464076159304409142),(1362,1711436585663037500),(1363,3383679),(1364,3137917),(1365,2535603292889062664220725840937040),(1366,11363716799950764785693),(1367,134702322122872),(1368,1157564209166024768),(1369,1157562001754161216),(1370,9445872512251077689564),(1371,9297884160865784561694),(1372,8633945526239057166495),(1373,13208364209916567396422),(1374,210564597842024),(1375,9150310206077084893214),(1376,3121473),(1377,12950091770787864870978),(1378,9445872508950931742893),(1379,140754200477928),(1380,227057339187262),(1381,4501428928088392564768),(1383,2548021),(1384,8597047495454515265576),(1385,3137895),(1386,2629941),(1387,14130642861308592652320),(1388,210015110414430),(1389,896315842521899142),(1390,1108003719121903763),(1391,210015110414398),(1392,1873533183140954144),(1393,1720442134173589559),(1394,1720443783441031223),(1395,3137857),(1396,4612077867332318527519),(1397,309521886228302928163606331430),(1398,2629943),(1399,1441187618577842208),(1400,73752592509750147162587270),(1401,11363739315200122454036),(1402,3023207),(1403,136905640345652),(1404,210014103388211),(1405,9445872508951536042172),(1406,138555311251631),(1407,9445872513898734166197),(1408,1108020212937572502),(1409,125352446664809),(1410,107598235332395619655786537),(1411,107598678058756988312379428),(1412,126455112474729),(1413,5192923329947815094563755007525026),(1414,1720437186975481918),(1415,139102315061396),(1416,563003283292438557),(1417,3416373),(1418,9445872508950931939516),(1419,9445872508949925167261),(1420,4058707070319363227680),(1421,279804976653788186213557207060),(1422,1108003719122149526),(1423,76473782561672966145056988),(1424,1153060607592603709),(1425,3449209),(1426,1026920778719633462),(1427,810733703222796349),(1428,9445818456959444811983),(1429,1013428126947205270),(1430,3383655),(1431,2941285),(1432,1724914395572043808),(1433,210013029646387),(1434,13171443699621292458022),(1435,8781695141208258961583),(1436,9445872500154973159629),(1437,139103322013844),(1438,77379886544987041975279776),(1439,1153060608667254963),(1440,767597181227887886603898994726),(1441,37783101291024319976439840),(1442,1040445326731427912),(1443,41543425797410182436457304481902772358),(1444,886396201694690895436865437737),(1445,563003283426680861),(1446,1400655222401368096),(1447,66497856896837421320347796),(1448,11400650854583918886972),(1449,309521886338902304169849552916),(1450,309520072064607569498224345126),(1451,1396151622304153638),(1452,232751467765222564116929134614),(1453,2398346975799809458208),(1454,37783211921949166332772384),(1455,2531625),(1456,2629929),(1457,9445872510601273245907),(1458,74357940935341591244529842),(1459,11474437830878757224508),(1460,131956697145449),(1461,4612122896731656716317),(1462,8781695141208057634985),(1463,2271904730338006202848682145497134),(1464,63145550647122476797166260155119534116),(1466,5111771407403575510474127448834244),(1467,9335106447525834768546),(1468,10957874945921974403120),(1469,623994323983129723818510745733),(1470,11363716799950899028004),(1471,15385147574505182167100),(1472,1153045214430617760),(1473,1396149973036736550),(1474,62871706505693199774892168),(1475,77380144799411770892746909),(1476,89464680070542517336350758),(1477,1711436585663037532),(1478,1396151622304178214),(1479,76473634987712128990462130),(1480,107598124629397786098835497),(1481,1860055371889434655),(1482,1153058410315186405),(1483,1896033036785582088),(1484,609136625549358436973200851078),(1485,287221736446443471758726266900),(1486,5192920853161189796119410466488524),(1487,72845455265533976401526924),(1488,100067437764742),(1489,11843372712352948256828),(1490,37783433354935644281241632),(1491,1032535084037082625523725967380),(1492,7748821340808228381947603509018673),(1493,6973432271944817221673),(1494,67102393593621030745907350),(1495,1080989263283986504),(1496,114852565098911131373248581),(1497,2398346975800010866710),(1498,1950092727203282982),(1499,8634116660276118233255),(1500,122060220457095),(1501,122060220211335),(1502,1040455223410417811),(1503,75566055071195379098968221),(1504,170982246301758),(1505,1860038327513047062),(1506,9335097462319832473764),(1507,11437445230550092947487),(1508,105563586043937),(1509,1715907196182986784),(1510,1121531005711491109),(1511,11806479192865823260701),(1512,4612231017760954220604),(1513,1445724207648047164),(1514,37783211921949166198513696),(1515,8302025743298779676831),(1516,1396151622304055327),(1517,1121513960731312182),(1518,819741999438938135),(1519,8744621485983115149468),(1520,1396146124611698710),(1521,134154512662621),(1522,134154512211989),(1523,42041825443638678169279933591151755396),(1524,1044961022799282309),(1525,37782326356633689086279712),(1526,9187541525778134745252),(1527,89464237222577360865640456),(1528,66497856775239681491239059),(1529,14020088509750529458227),(1530,126451958226985),(1531,10920927395334150496294),(1532,9224480056518695641235),(1533,37782326356630939166310429),(1534,34156213156235533949059120),(1535,66499000599473590939918484),(1536,1396198901304148006),(1537,287221736446443471758726299680),(1538,114852565098911132782731356),(1539,135254830145686),(1540,9076897086833086128283),(1541,114852565098911132782338093),(1542,11806208974137992675345),(1543,7084252354570109820981),(1544,11474397264393022095380),(1545,19647332212727234408218646),(1546,14764515349),(1547,8302025743298712887456),(1548,134154848600212),(1549,1441220604597764125),(1550,3137893),(1551,1441240395807178812),(1552,33249297426094277888819238),(1553,1098999269451530309),(1554,210014103625815),(1555,10920940906132697063462),(1556,10920981438529343397926),(1557,1720442135448969310),(1558,262472003526792244406432153644),(1559,37783101322570959992520752),(1561,105565935476894),(1562,1121523316177813670),(1563,13171538285660035973180),(1564,9076811512392852299974),(1565,1108009218089869510),(1566,1715907196317302832),(1567,118210789040275),(1568,74961592138865116760277112),(1569,2150190453584585897409895756611588),(1570,8634089656273022886021),(1571,9664012297),(1572,77380587570812985120686244),(1573,33551491928950896100589612),(1574,1400686561704026167),(1575,1720443782971187231),(1576,13208422760010325221446),(1577,9445818456959444705440),(1578,9445746393866908729503),(1579,9445818456958974943392),(1580,9445746390018416705693),(1581,9445746396066401747101),(1582,9445872513900143747260),(1583,77380476926381189179605116),(1584,13208377720715449483302),(1585,9076843046387410083975),(1586,309520072839564499569741529136),(1587,67102393539577835217404049),(1588,13208364209916567396390),(1589,1139547611097530583),(1590,1080943079768596521),(1591,16643981409),(1592,66497856797758229383905413),(1593,9335151509363249086587),(1594,9298239956233342033961),(1595,16643981399),(1596,1787965339640979460),(1597,1153045214430232671),(1598,9076870068535266418886),(1599,1080969466973855761),(1600,8855301925678172479529),(1601,633901773896676369315980345541),(1602,1720443782971269151),(1603,9297978754048064987190),(1604,9298194926832661831741),(1605,1134992872836702269),(1606,131949516365865),(1607,9261364533069014925476),(1608,421967749342159459622661963987299036446724),(1609,1720443782971244575),(1610,125355601207437),(1611,140754200363223),(1612,11275083816),(1613,609136625549358428175966994566),(1614,1130538760830238870),(1615,6198813155830516449320),(1616,11806425149670160670752),(1617,111225344864159682557190192),(1618,170428463505427),(1619,1117018059497611305),(1620,887303695062114436),(1621,115461677146725808306569278),(1622,108202698242201285109932073),(1623,108202698242202934377373737),(1624,1720435537305067551),(1625,1693419988130340905),(1626,1130537661654139028),(1627,1098999269451800733),(1628,139102315258013),(1629,1008926177124515936),(1630,74961333834901890245099640),(1631,169882667614312),(1632,2031713),(1633,981897982156210240),(1634,1396183508611162150),(1635,13577871053491706593360),(1636,53199119357155448965939336),(1637,1657386792460812368),(1638,262470492037476332790507159556),(1639,1396149973036711967),(1640,13208364209916566986790),(1641,115758115495227372037423126),(1642,107599010140684363347304516),(1643,549495783079452719),(1644,1711506404651393084),(1645,1711436585461653564),(1646,9445602263833278414911),(1647,122060220588179),(1648,68916889231285583149793437),(1649,120960708944029),(1650,14020088509750529458235),(1651,14020088509750529450013),(1652,1711436585461653596),(1653,127008694264015),(1654,9150553421901131186296),(1655,210014908588079),(1656,614092011044941609281114112148),(1657,9076766473646994022559),(1658,13134604256868827963428),(1659,93091568209844249846685716),(1660,36574286174413574290292804),(1661,107598678076773038438522948),(1662,13909394532861196697679),(1663,1098999269787467924),(1664,864795044384989340),(1665,1441220604597854240),(1666,108312969494662),(1667,11806479192865621934111),(1668,89464347758918367367462917),(1669,10920940921525859852293),(1670,74356870862035935812698271),(1671,118207567093831),(1673,210014103388219),(1674,1396146124410372127),(1675,72845418376549429549342860),(1676,8892371093253319286929),(1677,2271899778577775274351287710793772),(1678,15053047628335000698926),(1679,15436906723),(1680,74357830281905344559374511),(1681,981902380337037398),(1682,257511175503540295367743766536),(1683,3468280650072966037526),(1684,8560329705974398263431),(1685,237502699651134),(1686,74357129229057802106028178),(1687,13503521126143398363185),(1688,255035295425001063863829135382),(1689,19647258425752038611853334),(1690,89464348038150891455676424),(1691,3137833),(1692,1098993770954137747),(1693,563003283426557983),(1694,1099003667498041476),(1695,309519165776057714599822434340),(1696,1932061833804546056),(1697,1396163717401862197),(1698,8634103167071704154309),(1699,73753109099659451629682836),(1700,2941239),(1701,1616826354777866278),(1702,309521886338974364513270726688),(1703,609139345669368572183893950536),(1704,4990062091780815668180820811907206),(1705,2109625634075198725154377962881032),(1706,31133566412661804285370376),(1707,1400637077774827528),(1708,37783101291044111387123753),(1709,138555311235258),(1710,4739395698190187053206497946864706519367958569),(1712,72845455265533977341075596),(1713,14362091606),(1714,4058707070318423572511),(1715,963857187447693335),(1716,131957436063918),(1718,1396151622304153631),(1719,130307430326404),(1720,12027664488512367419431),(1721,117661570228361),(1722,89464348029142593159110664),(1723,114852565098911132446892085),(1724,4949487367239219055096568992776343),(1725,138555311210687),(1726,309520072839564499570479824976),(1727,9076870068535266394247),(1728,14130768977492731273276),(1729,9445872513900143747292),(1730,42540427933790804778730351012907417797),(1731,15680241429891131244592),(1732,1108014716520554631),(1733,107603142224867673168977988),(1734,9076834030390988685446),(1735,1925241),(1736,2031851),(1737,73753367372096930460377261),(1738,309520072839546483521964605488),(1739,74357461301979076927676551),(1740,9003074085041173471396),(1741,1121526065091354820),(1742,135254360244374),(1743,815243901531111464),(1744,9187519006128649724039),(1745,16644923479),(1746,1121527164602982497),(1747,36876406948852789460844624),(1748,134155184259141),(1749,134155184300228),(1750,1153060608667295932),(1751,197370525368382),(1752,1153060609539793084),(1753,107598678099293235598630948),(1754,3088695),(1755,75566940623003906559590578),(1756,11437445230550093045801),(1757,1396151622304153622),(1758,4612194980714980483113),(1759,1720443784716410942),(1760,9187491980684071280800),(1761,134155184259205),(1762,136903963328645),(1763,11806208971389683367967),(1764,1860055373164896318),(1765,1008926177124515961),(1766,37783101295548812942098480),(1767,8191345278856656502932),(1768,63473172402018691619650015179443634207),(1769,76473450434700800018350225),(1770,68009715161149554038136982),(1771,134154513129620),(1774,1121522765952377038),(1775,9445746397715132317841),(1777,1040449725517054102),(1778,228706539700328),(1779,9445872506202152771741),(1781,77380587633871626241056925),(1782,1139548160517439645),(1784,139103322128532),(1785,2924853),(1786,609139043437913678975786860679),(1787,1108003719927685270),(1789,115758927359171785233547332),(1790,1139547609352478868),(1791,9445746389465640984721),(1792,1396149973036736543),(1793,1139547609352085652),(1794,1153058410180968679),(1795,15348159470078624301064),(1797,1945623766286172220),(1799,170427993727007),(1800,19647332235249081641074710),(1805,76473561187228334476247204),(1807,1153058410181042407),(1809,1153058410180960485),(1811,9187577559523157352663),(1813,5192923331459341344516256164372628),(1814,1139543212782297220),(1815,1616828004045307942),(1818,11363757332347545362452),(1819,93091568047714663261249556),(1820,8191210140627843072015),(1821,138003609215111),(1823,1441187619047702557),(1824,1441220604597878813),(1825,11363716799950899027988),(1826,1099002018230673556),(1828,134155183751315),(1829,37783211921949165862780957),(1833,1441187618913443888),(1835,609133602644441524198700105860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695528,get4 s2695528 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695528 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0a171c551149d 0x195432b84d10e62 0x28c2321c2fd07f7 0x1e5c65d87738a16) (w 0x3644230845d08ae 0x59c00884208f77 0xd3431688b70612 0x13445638703068e)) (q (w 0x28c42838d230e2e 0x1eec6c78a730e4e 0x117422b825d0cae 0xc4532865508c2) (w 0x115e0e385b28063 0x24ba230c151138d 0x1dc23ddca771bda 0x2b3632886570e26))) (q (q (w 0x21462e988510ba1 0x2dce32a865104a6 0x17d2618c6f31c89 0x1c1c55e4d11847e) (w 0x18d46884d5f9506 0x364439386550ca6 0x1e4c26386c49a23 0xbac3188959149e)) (q (w 0x94c6c88d1105d2 0x195432882590ca6 0x41c6934d118062 0x2b22693c569036a) (w 0x238a564c82f0da2 0xe1453b4d6b833e 0x19543298b6c9bb3 0x376e26887be96db)))) (q (q (q (w 0x154438e84d11b85 0xf240cf83f09bc3 0xe0c1c287ba9bd3 0x1eee328865706e6) (w 0x37be133826b0b8d 0xfaa671c55319c5 0x18046e64ad595aa 0x363c1a78a729b9b)) (q (w 0x41c3dd8bb29bf3 0x382601889f9055a 0x2c6441a85911b0d 0x1e2452781b507e2) (w 0x382452087290e7e 0x3444532868b055a 0x278401889f90e26 0x37343008a770692))) (q (q (w 0x29cc6888a65055a 0x16466fc89c71b1e 0x48c6358dd90625 0xbc4704832d1482) (w 0x27826c3c03113f2 0x2c4c6c38dd98692 0xfc441788310ef6 0x29bc17389090362)) (q (w 0x29cc4fc82ad0b22 0x271c38880311b1e 0xf0c6ec45919bf2 0x1c5412285d29b0f) (w 0x29cc6c3859114b6 0x27e432a86511b1e 0x131c52742458062 0x1cdc52086c50a06))))) (q (q (q (q (w 0x164632886530e52 0x349c6c7c4d11481 0x1cfc3818793149e 0x174c5b983190b22) (w 0x195432886570e2a 0x94c17582e9055a 0x376601889f904b2 0x1e4c5278d2702a1)) (q (w 0xab41a987190e7e 0xc9c12c825305d6 0x37e64d5803113f2 0x82c0f38711072d) (w 0x16446fc43978c0e 0x96412982eb05d2 0x310a2c8c0311bb2 0x8d46ecc2f305ea))) (q (q (w 0x2c4c3fb83111a16 0x2e9441888330cce 0x1c3c30381e707e6 0x296c0da8743070a) (w 0x1e1c5b98a4f14ee 0x285c32387390f26 0x344453289f9055a 0xc412982eb1356)) (q (w 0xd0c56389c704b2 0x9142c889e10e56 0x6d40408d24848b 0x37e639085d28b23) (w 0x1cd2122c2451b21 0x141c5184e098e12 0x20d43dd83f29c1b 0x2040f3823b0ff2)))) (q (q (q (w 0xab41a189c7036a 0x26ac2ff803113f2 0xbac31b8a5b1462 0xc4122825904a6) (w 0x82c1e185909c27 0x29941568e1313c2 0x28c44d585ff1a22 0x164601889f9048a)) (q (w 0x1eec1fd82ef0621 0x8ec3fa8b130e2e 0xe5c38881e713c2 0x17fc6888a65055a) (w 0x3834520863714b6 0x28c44d5808113f2 0x964018825305d6 0x3e459543fb848a))) (q (q (w 0x1dec5e3833112a2 0x355411c84230fe6 0xd0c4f0820b0786 0x293c04083fb138e) (w 0x296c7068a410b22 0x26ac17586371462 0x27e4156825904a6 0x17fc6888a650062)) (q (w 0xfee1228247048a 0x16463c485511599 0x914193824706b1 0x8ea3ddc03107f6) (w 0x6d45274acd8102 0xbac36186c118aa 0x654122825904a6 0xc44fc82ad07e2)))))) (q (q (q (q (q (w 0x2542129c8cd106e 0xab41f88253033e 0xc4466883713f2 0xdcc1c28c5e84a7) (w 0xd6a360c6510cae 0x254408b833d05fa 0xfec12983b70792 0x2784398803113f2)) (q (w 0xc612282470f76 0x1c143858643138d 0x17fc0188734848f 0x1eec4f08247048a) (w 0x368a018c3fb14e6 0xc60188a4107f6 0x28c428289711481 0x964116822b00d6))) (q (q (w 0xc411f80311a22 0x174120822c8063 0x51603581448457 0x1f7a116c06b086d) (w 0x41c5d9423f8d1e 0xc41fd8a728483 0x19543288bec8063 0x1c4c6de8a76848b)) (q (w 0xc43638a6f0e7e 0xd1c4fc86510ca6 0xd244d58343138e 0x1c545b942478e56) (w 0xd241238a5b04a7 0x362411442478686 0x29941adc7270bea 0xc3c4078b2d12f2)))) (q (q (q (w 0x24bc52d80e503ce 0xe9c4e38b731356 0x195412c82ed06a2 0x194c01886c714de) (w 0x1c4c12389e10ca2 0xbb653b8db106e6 0x15a40afc15f1481 0x2564532868b0f0a)) (q (w 0xc43638a6f0caa 0x2a9c17186510ca6 0x36c41b983ed105e 0x1c4c32b86510ee2) (w 0x278417689f90786 0x24ba171ca77048e 0x6d40d48a4f0ab2 0x1dc417689f905c6))) (q (q (w 0x194432b8a770e26 0x36cc5978b4885c7 0x194c1ad42ed83ce 0xbb21adc65504b2) (w 0x196c4ce838d06fa 0x94c52d82ed8e1e 0x271c4d5835b14ca 0x94e4f0834d06a2)) (q (w 0x29021fdcb4d1a85 0x6d41fdc3fb192e 0x271c1c289e10786 0xb8c12989f9069e) (w 0xc43638a6f048e 0xfea2b4c6510ca6 0x271c1c289e10786 0xb8c12989f9069e))))) (q (q (q (q (w 0xc43638a6f048e 0x2b1a1fdc6510ca6 0xbc418980db1862 0x271c1c2870f13c2) (w 0x24bc2b48a4f069e 0x94c4fc83fb0352 0x1b1c537824705c6 0xfee32886530062)) (q (w 0x203c3bd8d4302bd 0xf0c1a789c707f6 0x29bc171825313f2 0x194432980310d8e) (w 0x9120afc24713c2 0x22bc69f8a5b03be 0xd6c1618a650416 0x27e41e1815f1356))) (q (q (w 0x1b1c53782e304a6 0x278432886530062 0x94a0afc717048e 0x29dc3ca8a6f068e) (w 0x293a123c15f0f16 0x94e0af87890ee6 0xc4c19680c7005d 0x4cc10882f11b72)) (q (w 0x1c3c1c28b8d02f6 0x23b43dc88250e86 0xf0c6df88e5151a 0x27841018b8c818f) (w 0x19543298b6d0bea 0xd3c0a989aa85c7 0x22dc5f18bd487f7 0x312a2b4c25d13c2)))) (q (q (q (w 0xfcc4c486650a66 0x237c2f085c70b2a 0x2cb40cc887b1062 0x205c58987b9077a) (w 0xc44601880f102a 0x181c0f385650846 0x45c4d5894109f6 0x1c0c17785690692)) (q (w 0x25442818a4109a2 0xfec4e383850272 0x195c2df870d0b6e 0x1d0c39c8737142e) (w 0x29944fc81b514ee 0x1b24255865512b2 0x57c129858d0f3a 0x19443298031048e))) (q (q (w 0x1c0c2818d8e87f7 0x1ce439b86570632 0x296c122865502be 0xbc4601456987f6) (w 0xe141a489e11b0e 0x15a44e38b730e1e 0xfec52d824503be 0x29dc12389f9036a)) (q (w 0xfee0af873904a6 0xf0c53282c31b99 0xd3c4f0835b1356 0x29dc12389f90686) (w 0x293c3c98a6f04a6 0x29922b4c15f07f6 0x27841718595818e 0x26ac46f8349104a))))))) (q (q (q (q (q (q (w 0x271c1c2899d0266 0x91c4fc8a170ad2 0x94c53b87430e6e 0xfec527879314de) (w 0xb0c69f42e382be 0xd6c4d583c314ca 0x27e41a1834f13c2 0x29bc1298a77048e)) (q (w 0x57c1fd8a4f0f26 0xb8c52d824503be 0x27842fa859486b7 0x271c5b98349047a) (w 0xb8c52d824506b6 0xfec527879314de 0x94c53b87370e72 0x194c0af824713f2))) (q (q (w 0xc3a0afca170caa 0x221c6ae424583be 0x234c46c88db165a 0x109c28842478b6e) (w 0xb8e1628c2e84a7 0x4cc35783e71521 0x225454688ab11d2 0x1a2c32d8891165a)) (q (w 0x1d143ef435b8e86 0x296c4b7846087cf 0x197c32e87de87f7 0x15a625886b688c3) (w 0x20ec06d84111111 0x79c32d831511a2 0x16564428b130e1e 0x190e0f387110621)))) (q (q (q (w 0x1c4410580e117dd 0xd341a389c713c2 0x195e1e18d528cab 0x79c1f98b610475) (w 0x27841a189c70d82 0x242416081b10cae 0x27e43b98a4f098e 0x299452d80810caa)) (q (w 0x18c431b86cb1356 0x194c5378a310c7a 0x1cf42ff80310ca2 0x36c2328c15f0e76) (w 0x25e453b8897080a 0xbc40af873d05da 0x26ac0f3834713c2 0xd344e3871106a2))) (q (q (w 0x17fc2ca881c880b 0xbc41a889ab02be 0xd344e3834713c2 0x1ea4011884a8b2b) (w 0x3e452088050b02 0x32946a18209040a 0xf8c2ca8b83065a 0x24bc0e283fd076e)) (q (w 0xdcc1be838d071e 0x293c2c88a77133a 0x261c2028a650ee6 0x285c323825d04b2) (w 0x19440af873d0062 0x278417883511356 0xc61a689c7068e 0x36e412cc81f1b7d))))) (q (q (q (q (w 0xf8e6a485e684bb 0x10160838427065e 0x101452085811bb9 0x29dc12e83d112a2) (w 0x82c3b98a4f0b22 0x18b45328a310d16 0x2784178803114b6 0xd441a389c71356)) (q (w 0x57c2ff845d069a 0x164452740318ca2 0x31c4e3425d8ee6 0xd241a78a6513c2) (w 0x19440af8a170c6a 0x97453b803113f2 0xb0c69383fa880b 0x109e61e813287f7))) (q (q (w 0x1fdc6528d0b0f49 0x20bc41982090ef6 0x31922c8c3f11a4a 0x160425585ad0a62) (w 0x6540cf895118aa 0xde41c388010b22 0x293c7068a41084e 0xf0c139869307f6)) (q (w 0x2044e3834313c2 0x28c46de870d0cb6 0x285c323862d14b6 0x1d0c0af873d0bfe) (w 0x26ac161825d14ee 0x194401889f9080a 0x36fc69b8c2887f7 0x164616183c30416)))) (q (q (q (w 0x16566df8ae707d5 0x2a7435a84ad1099 0x2a9c54688b11856 0x20bc4188835100e) (w 0x191c5d283f30cc6 0x1a2c3a185ff142e 0x16541e383bd0e1e 0x27841a189c70d82)) (q (w 0x1cf439d8a310b22 0xb0c1fd8a6502be 0x97453b84051356 0x191e01889f90ca2) (w 0x644329c065086d 0x29042c0811709ee 0x254432381951c1a 0x293c2ca83b70792))) (q (q (w 0xd0c4e386c10a16 0x2994518859113c2 0x10144d582c307f6 0xc44fc825d14ee) (w 0x1cec39e845d0ca2 0x31e4400403182be 0x97602281fe82bf 0xc42018c0311b21)) (q (w 0x1a543bf43fb85e6 0x154c5eb44058ad6 0x15ae3d1889e88bb 0x16460f182b90475) (w 0x1ad2323c3bd1a25 0x1e92246c48d0d22 0xfaa328c8010412 0x14543ad46558586)))))) (q (q (q (q (q (w 0xdf43ae46c18e8a 0x98c3ef46c38e8e 0x1dce3a18c2a8e73 0xfaa3ddc0f10b4d) (w 0x1fba43dc387057e 0x11a435648898f6a 0x231454686610eb6 0x85244fc8cb1162)) (q (w 0xef440248899112 0x31445484909878e 0x23524a8c68b125f 0x1cb460348d581e2) (w 0x261e36b85e292df 0xc424d5c68b1856 0x1ee41f58b830462 0x36e24e3c837104a))) (q (q (w 0x6c454a49e18786 0x123c2488ad893f3 0x285e333875c8923 0x8dc11d8287042d) (w 0x290603d823a9463 0x293e3bc87410efd 0x25223a3c7470eb9 0x8e252dc1b9038a)) (q (w 0xf0c3c04a658586 0x8dc0f8823894df 0x29de09f818894e7 0x2a560f38383061d) (w 0xe561ca824b1051 0x20a61c081eb061d 0x31a250bc387142d 0x89c2fc4b2b8462)))) (q (q (q (w 0x2d360128d08965f 0x20025b0c7ef1461 0xe0418742b18562 0x1a4c3c24b6d83c2) (w 0xbc40f085da96e7 0xe9c4e745db83ce 0xacc4004be39236 0xaec1584bed857a)) (q (w 0xfee1be83fa8563 0xeee1dd83c51001 0x2bec1b982451891 0xe2c18742458cde) (w 0xbd43d6438b83c2 0x30c610585e69807 0x174261ec2690475 0x18ac2e84c498dee))) (q (q (w 0xc412f4c5f8b76 0x22fe01888be84bf 0x2ae259ec0311679 0xc45bd4ab98062) (w 0xebe01883ae96f7 0x2dd21cdc0310735 0xc454d4b758062 0x2e760188b9c9537)) (q (w 0x2dda1ccc0310731 0xc400a4b778062 0x2c2e0188b0a802b 0x6a16ec03105b9) (w 0xc400f401b8062 0x34260188d46803f 0x8ca688c0311a89 0xc46bc42338062))))) (q (q (q (q (w 0x31160188c449a4f 0x22ca018c031176d 0xb0c35b4bb7802a 0xe4e3d183929a6f) (w 0x34fe00a801f1101 0x22726a2c01f10ed 0x351e00a801f0036 0x296c49381bf1221)) (q (w 0x2ede00d8bb694b7 0x19cc2e94d5d803e 0x216a6bcc63903e6 0x171a6c3c015003e) (w 0xe143b24d898b6e 0x363e36d83108ecb 0x351600a801b1a89 0xc44017826107d5))) (q (q (w 0xdd41c08804805f 0x368e1c489169b23 0x172a6d8cd8f0ebd 0xb6c12f45cb8cb6) (w 0xf6c12f42d185a2 0x9dc3bb42db87ba 0x361e00d8d8687b7 0x97a69fc01b1a7d)) (q (w 0x8525a7c3af169e 0x19642e34215851a 0x384e06588b29c1b 0x38560868113114d) (w 0xfaa70bc6930f01 0x97a697c7811a5e 0x1aba5d6c2db175a 0x1c6c6244e198d26)))) (q (q (q (w 0x31266c186390cde 0x3876089810d1441 0x17d25cccb990bf1 0x7cc5e24e2186da) (w 0x38a627e81329c4b 0x25aa718c69d0be9 0x130c4b54e338a8e 0x131c2d94e3d897a)) (q (w 0x25aa726c78d1c8f 0x1e346c14e4f8b06 0x31463458c509ca3 0x395633786390ba5) (w 0x64272cc67d04bd 0x11f4342429d853a 0x20dc45a4e5b8ba6 0x397e0d888fe9cbb))) (q (q (w 0xcb2730ccef1c31 0x22843354e63903a 0x98435748a18f52 0x1a3c10785e29ccb) (w 0xb7e33082de9ccf 0x39a62a38557003d 0x38ca735c2910f01 0x39a45db4e338aae)) (q (w 0x4c40be4bb78a8e 0x97c0188e309cdb 0x39be37b87510063 0x288270cc2b71c31) (w 0x1ee40174e71827a 0x36bc634402f906e 0xbe01788ec98d3 0x16ca2b5c56b0cd1)))))))) (q (q (q (q (q (q (q (w 0x5040b446698982 0x18f431a8a669ce7 0x39de5698b0c9ceb 0xc4c18a838103dd) (w 0xb64167825e9cf3 0xad615a8b1885b3 0x39ee2a2855512d5 0x97a73ec3c91619)) (q (w 0xcf437f83031c62 0xe5273fc72f05b6 0x20941b4439584ce 0x75c72a898a9d03) (w 0x3a0e596804e9cab 0xf7a2edc1e50bb5 0x3a1635084a3094e 0x223444187fb1d05))) (q (q (w 0xbc42db81e70b8e 0x26364c68c9a9d07 0x28c411d87f117d9 0x3a1e1c589209463) (w 0xd34744c3471365 0x3a363dc830e9d17 0x23061878b211181 0x26d2590c1bf1271)) (q (w 0x185c53c48419082 0x19c2fc4e8f94be 0x386e38d8e1a9d23 0x26aa749c8ed1355) (w 0x17e24d5cb2d154e 0x6c42f4e959c42 0x8ca74bc01f002a 0x19dc12f423392c2)))) (q (q (q (w 0x36263038d8892c3 0x2b9c5994e998332 0xf0c5ad83ed1d37 0x3a7e0d489269d3b) (w 0x1e0c3bf83bd1895 0x36663158d989897 0x1aba746c3731d19 0x1b846d94ea1915a)) (q (w 0x36ce2c185a88dc3 0x31405e829f05d5 0x3a8e3d48d90853f 0x1dc272cc7511cb1) (w 0x24f22b0c67b0ac2 0x207c5864ea58792 0x11ac3364ea79b72 0x11e623c89ea8cdb))) (q (q (w 0xebc3ba8e590eed 0x11e623c87709cb3 0x2f12336c66d0801 0x17621edc67d07b6) (w 0xadc6c8427784ee 0x2f162ac8e588cfb 0xf041e288450775 0x8fe346823e8777)) (q (w 0x2c6a1e2c1e10621 0x3a6c5cd468d8352 0xf0c56a8312908b 0x10c6544ad585e2) (w 0x8ae14d822a9953 0x2c126c8c7151c45 0x1e340e94b058c0e 0x2e2e3838b8a83a7))))) (q (q (q (q (w 0x395222ec1bb08b9 0x1c2c7214e2383ba 0x34863978d209c87 0x32ca2b0c71b0ac1) (w 0x1c4421d4cb38e0e 0x39563048a888877 0x302a1adc60106b5 0x1c342e54c0b8e1e)) (q (w 0x35de3878d768b97 0x30123b2c70f0ec9 0x1c6c72c4c058e1a 0x2f1638d8bc49cb3) (w 0x118216fc64905bd 0x192c11f44618c92 0xa261078288847f 0x1b82741c6071d05))) (q (q (w 0x79c02746e18c02 0x91e3068246809f 0x388a237ccf508dd 0x1c440704e238e36) (w 0x3a0e3888e8281c3 0x2ed263dc19518f5 0x2c3461088ed0dbe 0x184c5334bb58d16)) (q (w 0x1d444b04c218c4a 0xebc4b0c7750eee 0x3a6674c8814875f 0x3a6e59687f9009d) (w 0x1bee37786fb0679 0x1aba727c57d1c9d 0x319c5d6426b84d6 0x79418a4bad85b6)))) (q (q (q (w 0x211642283ec98cf 0x2c62754c4bd0b5d 0xa741ef4eab8d26 0x3ab64c38a90853b) (w 0x267a757c7871c3d 0x186c4d24eb191fa 0x16b2758c8fd1d62 0x3ad62a28eb38afa)) (q (w 0x3ade30d86031459 0x3adc515860f14ad 0x7c00a840e8c1f 0x3e41b44eb78036) (w 0x28cc3048a2c9d73 0x265430f89c09d77 0x3afe5638a349d7b 0x79c58988851181))) (q (q (w 0x242475588049183 0x3b061ba83811d57 0x20a418781ed0399 0x19f47604ec38e22) (w 0x2e9e5898ba69d83 0xfc422788310cba 0x3b04484856f0ae6 0x293450487a90f5a)) (q (w 0x2c6c1c086190586 0x18645d38ea09d8b 0x3b1e3c48ac69d43 0x3afa764ca7914a2) (w 0x30b275fca290f12 0xbcc1f487831c2e 0xc54187865d0db6 0x2c4c5d38aa716da)))))) (q (q (q (q (q (w 0x197611d87f50fe6 0x3b2e52f8ec71491 0x1ed43f7804d042d 0xfc41ba8381051a) (w 0x27aa10bc2c31636 0x3abc51a49eb8e9e 0x85c5c44ecd8e3a 0x205458987f91062)) (q (w 0x1dc76282f5062a 0x29340f3871100e2 0x172437c8da880e3 0xc5432c86df0ef2) (w 0x1fd45898885174e 0x249c2af80710476 0xb0c58d83730706 0x1c630c81e70e22))) (q (q (w 0x2824038812d0cb9 0x79c30c8789149a 0x3b2c70282c30e22 0x3b3438e85dd1d92) (w 0x85a038c5030a0e 0x1fd45c4823b025a 0xb0c0f388c11062 0x28ac51787890aa2)) (q (w 0x1c42ff8a291466 0x140c2838ecd0bba 0x141c3978a3500e3 0x27943938070825b) (w 0x141c4cf89bb025a 0x140c2838ebe80e3 0x31dc03887270c5a 0x15242ad8d8680e3)))) (q (q (q (w 0x3ac26a8b0e825b 0x197628389ec842f 0xd1c5c4c50713a9 0x1c60388da98cba) (w 0x138a6f3c55f1bcd 0x107c5f48ec5808a 0xff41698b0a9d93 0x1c60388c7685a7)) (q (w 0x19f61f6867d07e1 0x2c2e04680f102dd 0x3b2e2c180a90321 0x294a038c50900e1) (w 0x3b3603885030692 0x3b36766850313b1 0x35a66b484950bf9 0xf2445e89691089))) (q (q (w 0x3b3e1a48c7692d3 0x279439386351d8d 0x1c60388ecd1d9e 0x3b362dd81f717d1) (w 0x7b421d8415160d 0x2c1e23a842083db 0x2112038c50900e1 0xbcc1894ecf8792)) (q (w 0x2fc60758bf09da3 0xfca710ce211869 0x3b4e1c0830f04c2 0x31da695c8251a55) (w 0x18d475f4ed58a12 0x140c2848ed50e4e 0x1c4467b4ed78a0e 0x3b662838a2899ef))))) (q (q (q (q (w 0xc9c1a94edb8a06 0x3a5a76eced700e2 0x3ad42d98b810bd2 0x350c1e88945037e) (w 0x28ac2a888c1103a 0x38146c8899f0bfe 0x3b5c38e80710a0e 0x3b6c76e8ed50f16)) (q (w 0x3ad628389ba80e3 0x70c6e9407180e2 0x3b5e160823a9ba7 0x118c00d801f0811) (w 0x3b7e20f84191dbb 0x344400f840d09d1 0x3b86231801b002a 0x2c3a006c00d16c1))) (q (q (w 0xe9c2af87750df2 0x1e246c88a02961f 0x28cc30c8a2a96c3 0x2d8476d4ee386ee) (w 0x3b5406d87131d5e 0x3abc5b0407180e2 0xbc46b64b618e26 0x2f760838bdc9adb)) (q (w 0x3b96021803d0179 0x8145c14ee78842 0xb1c4794ee9879e 0x31b44d64eeb8586) (w 0xc0c5ef4eed9dd6 0x1bec19e87750ee2 0x3bbe2ba893e97bf 0x2f2778c2c50471)))) (q (q (q (w 0x36c6114ef38142 0x308e38e88c111ae 0x3bd646b8c15061d 0x1efa68ec8071a39) (w 0x2d7c1874ef78842 0xcf277cc23b16bf 0x1c6c6cc4efb860a 0x2d265968b489dfb)) (q (w 0x152477fc4d309c1 0xac0f74f018e3a 0x243403e8a348057 0x19dc13886ca9e07) (w 0x103407b84e89e0b 0x118c00f80150036 0x3c1e38e867b1dbe 0x1dc46e28d6f09c1))) (q (q (w 0x2d3467b4f098e3a 0x362444687fb0f72 0x1c4430381e71d06 0x37aa741c20b05e2) (w 0x3c226f5c71d0abe 0x3b7a784c6ef0de6 0x31266c18c490e9e 0x3da785c71d1d5d)) (q (w 0x10444684f0d803e 0x1be432c84e91e1f 0x1b7c7068b1e9e23 0x1c7461186430df2) (w 0x308e0f388850aa2 0xdcc6d68f110ee9 0x1c7446080db1846 0x3c32611c8850aa2))))))) (q (q (q (q (q (q (w 0x22ec2608ee1002a 0xe9c1fc85b31702 0x1382706c5510e3a 0x37cc1874f0d8df2) (w 0x176412e84e89e23 0x1c445898c2284bb 0x3c4e0b28a9e9847 0x2be05785830325)) (q (w 0x187c0f484150b91 0x17261cc89608327 0x25862a4855b1975 0x3894168844504bd) (w 0x18e433786f70ea2 0x11160728e4285a3 0x1c7454f86751dc1 0x370c77b4f159176))) (q (q (w 0x312277bc5510e3a 0x10c42fe42d185a2 0x3aea624c6a1044a 0x32c07b488b9116) (w 0x30466088d429d77 0x2bec42986f70639 0xc7631b866f1b06 0x19d478bc6f91ded)) (q (w 0x1c747068dad0eea 0xfe42d94e0d8aa2 0x3c6e3ba84791e33 0x13842f48f191071) (w 0x383478d86f91dee 0x1efa706c5510e3a 0x1dd46b78f198df2 0x3c6e18f80f51b5a)))) (q (q (q (w 0x205420881991609 0x141c4cf4f1d89c2 0x23ec4838c429e3f 0x8dc17982f50582) (w 0x311c18885910476 0x129444680bf0f72 0x8c01e804306e6 0x35bc3ba85a91b12)) (q (w 0x1be425d86590d7e 0x14ac78a8a9f1676 0x1c742a88f090e7e 0x308c3fa81e70e22) (w 0x1be4746848291f7 0x3bdc2d485b3111a 0x196433a86bd1b12 0x79c38885510e3a))) (q (q (w 0x1be478e830e8907 0x120c6d68b1f06e6 0x3c7c0f388fb01b6 0x1c742a88f090e7e) (w 0x23ee2838a2c8907 0x120e38e8eaf0906 0x241e6368c470475 0x2fa611c4bb1b65)) (q (w 0x16a40e4803d094a 0x308c35f8d6f1952 0x2a7c59d84bb1702 0x3c6a6d9c5511e2a) (w 0x3abe2a88e8d8e3a 0x3c5a6d9cac51b65 0x154438e84790bd2 0x3c563778ec688f3))))) (q (q (q (q (w 0x154438e8e2b0a55 0x1d3c6418f009c57 0x173478c4c838e3a 0x154438e8dad0eea) (w 0x3c1c5b187be9e33 0x2d8e2a8871d1dbe 0x6c78dc4630819 0x85c46a86f90ac2)) (q (w 0x154476f8b630f7e 0x1dd478c8f1496c7 0x28b278ac5510e3a 0x30866108a330c1a) (w 0x26b44cf860b134d 0x182c4fa4f1d9842 0x381a790c9fb13da 0x722703c2c500f6))) (q (q (w 0x16c2791c4a5017e 0x12a2792c4bb0b06 0xabc1f84f27815a 0x1fe03f8ed69e53) (w 0x1c246c48231123d 0x247e1e38f288463 0x1bdc1d283a310a1 0x2bee3378d8315f6)) (q (w 0xcf26c4c2d704bd 0xedc1e189d91c2a 0x395434582309c2b 0x230c59688c5110a) (w 0xbaa118c8cb1162 0x3c343ba4ed784e2 0xab466e4f0d8e3a 0x157c3418dec99bb)))) (q (q (q (w 0x1dfc14a86988d07 0x309234cc6d9150e 0xcc2e246d98d16 0x97613b825c8067) (w 0x33da13bcb211331 0xb44728477f81b6 0x1e343538e230aa2 0x1bd437f8c9a85a3)) (q (w 0x29061628a40950f 0x1762590c5cf0649 0x28a26f6c1fd083e 0x1e8c4054e238a06) (w 0x3c2439f42cb8596 0x27b4241863e9e53 0x181c7848e0d1d8e 0x28b4515899f0f12))) (q (q (w 0x15442848507146a 0x3b1a241ceb51db6 0x3abc7848a031b66 0x120c2758ed5069a) (w 0x31ca241cedb0aa2 0x24241f5878106e6 0x12b432c865f0ffa 0x10043578c250962)) (q (w 0x225441b88ab11d2 0x1a2c1298897165a 0x27f478e8a790586 0x28d452f89af14d2) (w 0x1e443c68a1f14e2 0x3b6c2a884830f12 0x265a129c5090e3a 0x235c57044838786)))))) (q (q (q (q (q (w 0x2d847578070895b 0x94e76d82530f12 0x3b52258ceaf1405 0xe146a6425384a6) (w 0x66446d8d7691af 0x193c32481e719ea 0x231c39a48db8e1a 0x5400f882c918f)) (q (w 0x134427a4ae18036 0x3940ea892c96c3 0x143c53841d581b6 0x16a424a8b6098e7) (w 0x31cc39887890aa2 0x31ce4ef8a3f145e 0x31f267ac50f145d 0xd0c4e24c7d8d36))) (q (q (w 0x3abe5468d771b67 0x26a416186af115a 0xd24325864f0c92 0x2392795c60b14ea) (w 0x253c1e487811d5e 0x298c21684f7022e 0x192c32786491e56 0x29d467a8a71145e)) (q (w 0x3cae37584f49d5f 0x253c796c117180d 0x234c55387810792 0x1e4c2d485310eb6) (w 0x19247578a6d0976 0x29d4398864b0c9e 0x33d4538834713ee 0x1d6c3878db28eb7)))) (q (q (q (w 0x31cc53a8cf514e2 0x34423adc9df147e 0x371420d841f0a86 0x2d841b78d27105a) (w 0x26142688717180e 0x31ce0e28dc0905b 0x20b63988cdf1059 0x20b46d9ccf514e1)) (q (w 0x1d6e3ad89df147e 0x20b62a2855515c1 0x29b4460885314b1 0x7543c282c311ca) (w 0x27140cf83c91632 0xd0c4fb85ff1352 0x1c4c1a3873f0692 0x29c43c487310c96))) (q (q (w 0x29620eac82d19ea 0x27144d489f711b6 0xd241a38edf0bfe 0x1c5c2708c970686) (w 0xf2446b482d89a2 0x20b453a48d7833e 0xd244d441d583aa 0x67c1e48b190586)) (q (w 0x1e4c3cb8a6d13ee 0x153c0ea482d8c96 0x253c6d98ae1105a 0x15942c0857f0af6) (w 0x7564ef8a3f0eb6 0x754526850b145d 0xbdc16f875c83ab 0x81610286508eb7))))) (q (q (q (q (w 0x194652a879314f5 0x237c3c086ab1aed 0x2b5440787b9154e 0x1d0c38782f10626) (w 0x160c24d85aa905b 0x13ec2c384368937 0x186435748db89f2 0x31e419749a98cb6)) (q (w 0xbc406f80e7040a 0xf3c1078c6894eb 0x17cc035822895ab 0x1bd41b84ae18bea) (w 0x22ec26543718dde 0x6f42d4845508b6 0x10da634c5450b5a 0xce42fa4cf590e6))) (q (q (w 0x3abe28489ee9b67 0x37c429783650285 0x1dd42a2874f09a6 0x15142d6874f0e3a) (w 0x774381414398d2 0x67c477436583b6 0x67447c48ef8362 0xcf2477c8ef127e)) (q (w 0xe943bb4c6980d6 0x3cbe2bd8142874b 0xd1c76a4f318f22 0x3cd628489769e67) (w 0x291479bc50f144d 0x3ccc79883471e73 0x378407b8df09e63 0x2e042314f3b89a2)))) (q (q (q (w 0x15441d381c51072 0x744bb8ddb1e76 0x1e447064f3d8f22 0x2fbc143823a9e7f) (w 0x3cfa7a0c1e70102 0x15fc5b14f43867e 0x29142688de11882 0x2d8466f8e569e8b)) (q (w 0x13446f08b630afe 0x3cdc7a24e578e62 0x1e447988e57068e 0x3cc419f8f3d1e86) (w 0x221467d4f319e66 0x3d0e62182389e67 0x10da7a2c3d31c2d 0x376a7a3c4950036))) (q (q (w 0x7c2318f498812 0x3d2e2618c450036 0x2ad26efc57f1bbd 0x1b947954ab58dca) (w 0x3d362c0811a9e57 0x1dc264ec6ef1939 0x2c0664e8ab51602 0x10227a7c00f0235)) (q (w 0x11127a8c1190222 0x2bb44314445871e 0x3d4e1e18b5d07da 0x3d561c383791859) (w 0x1c9c2dd862d0be5 0x224c59585c69eaf 0xe8447288e7110a 0x1c342db87730d16))))))))) (q (q (q (q (q (q (q (q (w 0x153c2704b2b8cb6 0x3a5c7adcedf1eb3 0xe341e24f5d8e42 0x1bbc37c8caa878b) (w 0x39be3198e6e9957 0x3d7e37687011bad 0x1f7a578c72315e1 0x1adc11a846904ce)) (q (w 0x14ec16183929ec3 0x3d867b082bd0fbe 0x3d8e37a870109e9 0x3d96205840d09e9) (w 0x3d9e1e18743084d 0x4e2564cac907d9 0xe3c4ce4f698706 0x3db631685d69ed7))) (q (q (w 0xfaa09cc3850271 0x8fc3564f6f870a 0x3dce16185949ee3 0x2b62606c1b11819) (w 0xbc46084f758aca 0x3dde0a889a09823 0x389a7bcc7931c3d 0x1d1c1f34f7b8e2e)) (q (w 0x38863168e2087cf 0x2277ec66f1df9 0xf0c4404f7d8986 0x1d0c55e87809eff) (w 0x645cc4f818e0e 0x1ef25ccc1dd03b2 0x2b0c2bc4f8388e2 0x3e161618f669587)))) (q (q (q (w 0x37e60ee81d71bf1 0x1762231c4d708c5 0x7740eb871b0cde 0x3e2634a8ac29f0f) (w 0x3e2e10884290bcd 0x2caa7c6c495086d 0x118c5f34f8f8c0e 0x4c00e85fd085a)) (q (w 0x118e0ee81d90032 0x24da5f3cdc9105d 0xf0c1e488811a1a 0x6400981db003a) (w 0xc9249bc3b703b2 0x116c3aa4d0d8042 0x96c3948ddd06ca 0xf2c6894dc989a2))) (q (q (w 0x3e4e55088b29f23 0x25ca4e9c68b13a5 0x35c42f04f958a16 0x2a345c54d718bc6) (w 0x3a6c40a4f97918a 0x1dca74dc2f1101e 0x37c0c04f998aca 0xf14104837d01ce)) (q (w 0x3d045f78b7d19ee 0x26144b687fb0f72 0xbc4040871103ce 0x59c2a980f68303) (w 0x141c43f84d109c2 0x60444688d10822 0x1cec70689930cb6 0x185c7ca897b0f2e))))) (q (q (q (q (w 0xd4442d83471102 0x217442f834d1166 0x2b1c00c801d0026 0x6067ca897b0f2e) (w 0x1c9c4c982ed1139 0x216c44081811c1a 0xd341a883471166 0x64009801d10ba)) (q (w 0x6067ca897b0f2e 0x96c6e4857b0ea9 0x82639484d106ca 0xd341048f2f1e79) (w 0x1e5c6c8850710fe 0x217c38a8f9512f6 0x7400c80130302 0xbb60df8c548303))) (q (q (w 0x13e427a811b1f1a 0x26161e88ea686cb 0x38826e4c50712ed 0x1a9c74a4e218e4e) (w 0x1c9c12a81dd03b2 0x264c6de88b29d4f 0x60443787130e32 0x3cf600c8013003a)) (q (w 0x34327a0c4770b59 0x75c0ed83730712 0x64009801d10de 0x257c49b8743084e) (w 0x60443782c31b7a 0x3cf400c8013003a 0x20e40b285b283b7 0x12c423c80f7084f)))) (q (q (q (w 0x118c2aa8dfd1bb6 0x17ac0ed89930f12 0x18d442d8f3d0e4e 0x25ec710885d1d4e) (w 0x7640ee82551f2a 0x64009801d0d4e 0x1a8c2bf8b6083b7 0x77439385fd04aa)) (q (w 0x25ec35381db03b2 0x141c42f41d99f2a 0x7640eec97703b7 0x76600c8013003a) (w 0xd0c42d8d591101 0x21bc0ec889d069e 0x64009801d0302 0x38a435742559326))) (q (q (w 0x196c300868b0e86 0x31c1a4888088c7 0x256c0ec889d12da 0x740c0886f1b7a) (w 0x95445980190026 0x64009801d1326 0x25b607c812e84ab 0x1c5442f82091b91)) (q (w 0x3e544bd825512fe 0x64009801d03b2 0xec40b28b8084ab 0x3c646418e2b16c6) (w 0x1cac1a18ec70c7e 0x3c524bfc5510f12 0x1e242588e2b063e 0x18ec64b8dc88963)))))) (q (q (q (q (q (w 0x3e544bd82550f12 0x36b46b78f0c9a1b 0x11e407b85b302ca 0xd4a6acc5511406) (w 0x12c46ac8d0d12fe 0x4c00e824f0d4e 0x1e240ec818104b6 0x25cc7ca897b04aa)) (q (w 0x766287885e8303 0x6060c0824f9442 0x15ec12ac5430b59 0x12c62bd852284b7) (w 0x7400c80130301 0xb1c0d883f28303 0x25fe1e88cce8a47 0x1d0c1e18ba91ca5))) (q (q (w 0x1ca427a4ba98e0e 0x37262fe889c9a1b 0x22726fec1811e91 0x1a2c7c04e298e5a) (w 0x1cb444e8ea78c12 0x102c6868a2109ea 0x37f443b8181081a 0x16040cf89429bfb)) (q (w 0x6d465d4dfd9bfa 0x114c22c845f1bfa 0x1cc47bf4dfd8302 0x220467989429e33) (w 0x103420583c30792 0x37f66fe8f190302 0x3c6627d83490235 0x3cf617883851c21)))) (q (q (q (w 0x2c64344868b1b91 0x3c6419c885b0586 0x250c1e48dfd081e 0x34342b2872909f6) (w 0x37260c0840b081a 0x37226fec4390b89 0x604206840b19e6 0x15947b24dc98e52)) (q (w 0x13d42c08cba9e33 0x1ca427d811b0a16 0x102c22f8dc91d2e 0x604206845308b2) (w 0x13ec7a68cba9b93 0x32ea7a4c50d09ea 0x93a7a6c8770f7e 0x6044344dc99b92))) (q (q (w 0x3dfe3df887690d3 0x1cd428687071e99 0x288428788689e9b 0x1c842734f958e52) (w 0x3e762878a209f37 0x1a8a7cfc62d049d 0xa9e2fc85f3054e 0x3e862c08d0d0c89)) (q (w 0x1fd40b38b130efd 0x216c42f808117de 0x28823bfc88105e2 0x22cc3bf8fa39e92) (w 0x250c7d08cbb02a2 0x86c440885b07a2 0x114c204845f0446 0x3e7c42e84ed081a))))) (q (q (q (q (w 0x102c22c8f95054e 0x80c353840f0302 0x8a431a8fa28eff 0xa9c229845f081a) (w 0x60420584591f2a 0x1dfe3bf86a7081e 0x3e541538f9f0c89 0x103c0c0840b08b2)) (q (w 0xd1c3bf821d0d4e 0x117c6e48cc30efe 0x8760c0845908a6 0x117c6e483471985) (w 0x1dfe0c0845908a6 0x45c56c8f7f0b11 0x2a9c27a84fb0aca 0x1dfc51087351186))) (q (q (w 0x17fc22f840d0812 0x1c4410e85fd0d12 0x3e541538f9f10ba 0x103c0c0840b08b2) (w 0x10347d1421d8d4e 0x11647ca845308be 0x217610e81810816 0x3e8442f850b1975)) (q (w 0xf444a1885d0c6a 0x114c22f821d1102 0x102c1538f9f081a 0x60422c840f1f2a) (w 0x1434510421d8d4e 0x10341a08f4890bb 0x874459834d1442 0x37246618f950816)))) (q (q (q (w 0x60422f845908a6 0x874459834d0c8a 0x103c35382a71f3e 0x11646e48cc30816) (w 0x3e540c0845308be 0x13d45538f74843b 0x3d343df88c310ee 0x10241a68a210c8b)) (q (w 0x3724661840d0816 0x604229845f08b2 0x216c306868b1f2a 0x19127a4c21d113a) (w 0x1164206840b0812 0x3e540c0845308be 0xd2c7a446458d16 0x117c22c8dc91986))) (q (q (w 0x330a7a4c18108a6 0x114c22c8dc9069a 0x32ec42e818108be 0x117c22984591e92) (w 0x20f46b84f498302 0x227430486449e9b 0x116422f8dcb043a 0x330a322c18108a6)) (q (w 0x19144b58dc906a2 0x604229845f08b2 0x209444a8e929eeb 0xbc45a04e939042) (w 0x3d942b28e929683 0x216c306820b1682 0x103420588811eea 0x22cc10e889d1f2a))))))) (q (q (q (q (q (q (w 0x25ac3bf81811e92 0x117c22984590c8a 0x1c4c5a3421d8302 0x1a2443b87410bfa) (w 0x1e145418783113a 0x1034205840f161a 0xd347c946458302 0x3e432288ed104a)) (q (w 0x330c206840b09f6 0x2204394821d1b92 0x117c22984590efe 0x6043948f190302) (w 0x1dfe39284e08c8b 0x17fc30482a71139 0x1164205840f0d4e 0x28843048e290302))) (q (q (w 0x1efc6e54b418c8a 0x10242b28d5f10ee 0x114c22f8459081a 0x8743228a211682) (w 0x102c7ca84f50302 0x138210ec181081a 0x1cd2322c7170aa6 0x7ac6c74b419f2e)) (q (w 0x2d1e3888c0b071a 0x874691850710d1 0x60422f845308b2 0xe4473087de90d3) (w 0xdfe29d853506fe 0x21ca6c7c57f10e5 0x67c5744dc98af6 0x1c0c296801e95d3)))) (q (q (q (w 0x30226e5c5bb085a 0x115a714c86509aa 0x1d7222bc799098e 0xaee1c882bb187a) (w 0x196c60284fd0d65 0x33f41bf81328723 0x2a3432d87431716 0x22c44618aa7118a)) (q (w 0x2a343b0437f9196 0x2b0465044fd9062 0xe240d487610d67 0x2a345f986429717) (w 0x2a346d846439626 0x38ac5014bf39626 0x11f46c2873e9407 0x138c54f86f30df2))) (q (q (w 0x31f261ec71d09ca 0x9ec0e74d85885a 0x2f82137c24d04de 0x39860838db18416) (w 0x1742749c0491d89 0x3c6631b8ec58ce2 0x3dba7a4c5850cfd 0x13440b34f6f8586)) (q (w 0x12402281669eeb 0x153c7a3404589a2 0x3dfe2d685b10a86 0x13ec28e849d1dbd) (w 0x3e4e39684d11096 0x1cb42f984a309e9 0x127c25184f69f2b 0x34d60408d349f2f))))) (q (q (q (q (w 0x52748ce911935 0x30e27cfc55d0a96 0x373a61cc72d085a 0x373e268857b0a86) (w 0x60e05f81830189 0x34e27d0c5b710ad 0x153c3344d398e4a 0x3941c7830e9f47)) (q (w 0x34e626a8d389f4b 0x6b61c481ad07e5 0x38327d0c1e71f41 0x7147978b8116c6) (w 0x378475d85510f22 0x35627d3c4d11be2 0x325c31e863513a2 0x37841aa83530f12))) (q (q (w 0xcf4121808686ab 0x30cc00b80b3017e 0x3cec68081c904e2 0x2cf43a881650762) (w 0x1c743b88777167e 0x37846b78df10aa2 0x3bdc23f847508a2 0x13e42c084fb1bb6)) (q (w 0x134479f83550e62 0x9c62bd867e8167 0xd5625d87930b51 0xec638a85bb1ed9) (w 0x139259ec5851dbd 0x82c59a4c338a96 0x2cd630385b7160a 0x1c9426a80ed09c9)))) (q (q (q (w 0x334377852e9edb 0x13446e782710af6 0x98c130830e819b 0x6a40728b9a9b9f) (w 0x1c3c1e18fa985e2 0x33407b4fab8712 0x150c2728dc31d76 0x158a066c4d70e42)) (q (w 0x1a7a7d6c45108b6 0x3ac2cb851d0902 0x1c5c7ba84e11b36 0x149c76f469f89a2) (w 0x32c0678df712ca 0x3e527d7c4d10e4e 0x14747c98d5d09e6 0x1a7c20c8faf09ca))) (q (q (w 0x134464b8d291166 0x3b342dd871712be 0x147628389bc89e7 0x27044ca89c309e6) (w 0x17fc30b86250c16 0x106447544f39376 0x23ae1e185948d3f 0x35727d7c5431ab9)) (q (w 0x4227d8c4c3097a 0x33445ab4109903e 0x3ece345820b0c1a 0x3d827dac60b1375) (w 0x23b46028ae50a2a 0x209454687f91162 0x1d0c198881d1042 0x1a4c7b383790cb6)))))) (q (q (q (q (q (w 0xf0c16182730d22 0x36bc2fd42738c32 0x8e410589c29b5f 0x3ede1e48b5c9ec3) (w 0x1d0c5428aa91809 0x3eee59384629f73 0x3eda7dec72916c1 0x153c6ae4fbf8712)) (q (w 0x2b945938d809f83 0x1c5c77f4d818e86 0x3f0e1ad85109dff 0x30aa7e2ce5d0d5d) (w 0x20f43e385670e92 0x2c7419e45679086 0x178c2f082030846 0x2c767a688008f8f))) (q (q (w 0x20941058cc51b5d 0x2ed22fdc5fb112e 0x331630683c30416 0x26ea6d7c63d18d5) (w 0x43c7b24f4d8a16 0x3da7e3c84b022a 0x10dc6848fc9801e 0x1ca427d8df713a2)) (q (w 0x3aec69e4fcb89a2 0x370c6b78de69f9b 0x1e2c268855f09c2 0x209444988c89f9f) (w 0x3f4608b83529193 0x3f4e25d84c11ab9 0xd4c08c81111165 0x26f470680b31bc2)))) (q (q (q (w 0x26fc3c4822f04a6 0x22ce2df89cd1e9a 0x280c6ac80eb1d75 0x2ce3c48de10166) (w 0x2ca706c1bd18a9 0x3d344df89cd1b5e 0x147445989950b7e 0x14744dd48b39376)) (q (w 0x37dc7d383528a3b 0x3cbc2688e5716c6 0x1ca439f863b1caf 0x257c45989c10a3a) (w 0x26fc4e6878915ee 0x70c2d948b39e9a 0x16cc2bd8fb095ef 0x155c6ae4fa78b5a))) (q (q (w 0x3e9c2a38ddf1fab 0x2e8c60d4fd78386 0x21a25d1c919164e 0x3d4407584fb0866) (w 0x154c32285b91b86 0xd4c3a184d11746 0x257c11782c30c7e 0x1c344da86a70e52)) (q (w 0x1cec45989c10cb6 0x246420886448e77 0x20dc4428c1b19f6 0xb1c45a88ad09a2) (w 0x22cc32d870d12fa 0x104c1f381329fb3 0x2cb44428a8d084a 0x196c386882f1062))))) (q (q (q (q (w 0xafc15b85ef0b6e 0x246459381a91f76 0x270c7ec88f51fae 0x26541a486351366) (w 0x22cc4e289b70e76 0xf9e64b89c1136a 0x160425587dd11e9 0x22c449d8401089a)) (q (w 0x306c2ca88350792 0x104e1618919164e 0x2e47e881bb1c71 0xf242b287c51276) (w 0x2d0c61788b5076e 0x23d40d884b7089a 0xb0c54984131fae 0x270c31d89950102))) (q (q (w 0xf9c38a8d910e7e 0x26d439488b30d4e 0x2e1c5db85ac87cf 0x16040dd841398ae) (w 0x16a47c68d0c8bdf 0x1ca42a384d71b92 0x3f4c2a985a88e77 0x2a9c54185650e76)) (q (w 0x22cc1e483f1105e 0x24ec7eb88f50362 0x325a2f7c3e10bde 0x17bc16089950c7a) (w 0xf9c4e48fd711ea 0x15ec7e945ef936a 0x270239dc5ad0b66 0x1c14386873f0c6e)))) (q (q (q (w 0x3aec4e847059166 0x16e46e18f7901ee 0x1f16298871709a2 0xb047e98e0d11e9) (w 0x45c60d899504e2 0x26cc41b893b0692 0x2d745ea88df0792 0x6a438287c5153a)) (q (w 0x27242f78919164e 0x1ca445989b507ce 0x11ec6fb8d5c87cf 0x36c7ba84d10b72) (w 0x24ec0cb8101025e 0x1ca41388fd305da 0x363c00883648bdf 0x150c6ae84210afe))) (q (q (w 0x16e423d8f790c6e 0x3dd438b84d1192e 0xd96394812f01b6 0x69c49d81d111e9) (w 0x3e41b28195032e 0x15ec7ea41d18bde 0x71462b84130e76 0x1cec62b8fc086cb)) (q (w 0x2f1a209c73b0a86 0x24ec1f089c307a2 0x1f2c3bd8413037e 0x2041b2891903a2) (w 0x3a2c1a38351132a 0x1f4c09741d187ce 0x2a140cb810111da 0x13e44ae85651276)))))))) (q (q (q (q (q (q (q (w 0x16e46e180db1d76 0x22cc48c871709a2 0x5f21b2c5310e52 0x23b434887e50a2e) (w 0x2a140ce8101185e 0xb1449d846507a2 0x15942c084ab0996 0x31cc5c085b311ea)) (q (w 0xd940a681c51fae 0x22cc4e289b70a62 0x5f64e480810b1a 0x27043fd8d911ec1) (w 0x1d0c35a8391116a 0x150c7d843659166 0x23d40e38fa70b62 0x1e5c1b28391858a))) (q (q (w 0x23d21b2c6250102 0x12ac25b85b1038e 0x196c1c88c648827 0x2a4c6c889c10e1a) (w 0x189474588b306ca 0x1e5c2098351132a 0x1cf42e943659392 0x10bc16d8f6503f6)) (q (w 0x13dc54d8d5d0dfa 0x16c413881fb89f2 0x24ec0dd81170012 0x20dc60d89191bd2) (w 0x23b42558cdf0e2a 0x30bc4d989c10cb2 0x331459583a10ee6 0x2a4c39488b312be)))) (q (q (q (w 0xb0c4e1860d0d4e 0x144c0fd4391932a 0x45c00485b10e2a 0x12ac4e08ac319be) (w 0x12344d986590cc2 0x3ecc35786b51352 0x239c47488931162 0x16344e289b712be)) (q (w 0x2a4c39484ed1166 0xb0c4e1860d0d4e 0x24ec0dd8391132a 0x1284116833c8013) (w 0x13e427b81910e02 0xedc1e189b3022e 0x209400441fb8376 0x22cc0fd8dbf11da))) (q (q (w 0x2649d89c30e52 0x198456185351539 0x1f1c357848d0da6 0x2cb454688b1022e) (w 0x20c441a89b3076e 0x306c4758595105e 0x24ec0048919164e 0x22cc2c689c5136e)) (q (w 0x1a9c549872909da 0x265416189c30c1a 0xf245a140098722 0x22cc1618009033e) (w 0x3a22004c9951386 0xd444ca41fb978e 0x36fc476882503f6 0x3a220fdc9c31166))))) (q (q (q (q (w 0x26520fdc1fb07a2 0x1e5c1a8836502fa 0x270430b83471366 0x1a9c0fd89bb1b22) (w 0x5f47dc41fb8f2e 0x185c1a889951d16 0x1a9c4dd8d911382 0x24ec2b288b30f2e)) (q (w 0xf4449d422d8b02 0xd942b28581176a 0x26ec4d9817d0416 0x18343538797068e) (w 0x26ea0bec9951386 0x17fc0be89c903a2 0x1ca43cb873f06a2 0x3cb20bec51d0e2e))) (q (q (w 0x143c4dd43918e62 0x1b1416a86a48743 0x221c6fe8aba8827 0x16dc46988d9165a) (w 0x145e5538c2a885f 0x8122cac43312e1 0x36c09745ef85ee 0xf2c1e783928d8b)) (q (w 0x1cee31b873e8e0b 0x104c36747c58f2a 0x1f1e2118c308827 0x1e0447688c911cd) (w 0x23262088f748fbb 0x2a9c2b3c5671ae1 0x5040c748f5965a 0x189415e86b69233)))) (q (q (q (w 0x17d40358ba09353 0x3af40e849b78be6 0x1e5c6c883511376 0x272c7a689bf02fa) (w 0x3704298836483a3 0x8b40fd893b037e 0x5f40e889c91376 0x14744e58f4d137e)) (q (w 0xb541cc823282fb 0x7ee1f78a8283a3 0x8b63908f5b1ab9 0x33c27c85270e05) (w 0x34c38142338196 0x139427385211f26 0x1cb439084d10466 0x1cb46c240d38b76))) (q (q (w 0x3b7c3388c5e8467 0x13946e18e1286cb 0x8b42a182711b92 0x1cb439084d11872) (w 0x147600880d287df 0x1c1254dcf4709ed 0x196c69b47058786 0x116c2bd8ddc9577)) (q (w 0x2cb4553892e964f 0x1c1c5e8492f8d16 0x7463c781d09657 0x29ba5c3c4230bc1) (w 0x11443eb4a97952e 0x8ce31582328faf 0x2e862dd862f1a51 0x378a2bac5751f71)))))) (q (q (q (q (q (w 0xf446af4bb58866 0x2f4679988ac976f 0x2c7a57acaf50d59 0xf9c4dd4c2f9ade) (w 0x325c2ff873302fa 0x26fe7a689be87cf 0x12c04f43e787ce 0x87409887c112fa)) (q (w 0x5b475587e11162 0x20d407586910d26 0xdcc1c38379105e 0x35346f48ba31632) (w 0x1d0c4e289950586 0x270432d870d1376 0x67c1e488b307de 0x27e399817d136a))) (q (q (w 0x23b40b687e51cd9 0x2b946c0810106e6 0x27c1a489b31a9a 0x13841e4819f08fe) (w 0x3574684893b1b8a 0x15ec2c085970b3e 0x26d43a187170aca 0x196c38684d11872)) (q (w 0x5f43ce83ef1382 0x27243ab83e70e66 0x32c229409f9166 0x13446e285b90842) (w 0x4c423d8fae8263 0x34341b789411a4e 0x257c1f78c39013e 0x5f43ce871709a2)))) (q (q (q (w 0x22cc3ab83e70e66 0x1b7c7da85e0813f 0x239c4128893065a 0x26cc1e18a6f11da) (w 0x2421180f90692 0x1d0c2688d0d1282 0x5f43ce89c9136a 0x22cc3ab83e70e66)) (q (w 0x2604f89c31526 0x2704208888519a9 0x8b427088e509e6 0x15ec2bf85970ee6) (w 0x27c4e180090aca 0x1c5c26889c90f3a 0x22cc3ab873302fa 0x1e4c4df400987ce))) (q (q (w 0x102a004c3e70012 0x3ef41b789410196 0x4c63eb8420813f 0x2600483a11395) (w 0x2efa0bec7991f45 0x5c7e4422d8a96 0xf9e2a58e728743 0x33fa1f7c7071549)) (q (w 0x16e2279c721083e 0x1f062688dc5013e 0x28623f2c1c30b55 0x1a8a49dc885151a) (w 0x2f44357495f8552 0x38924cac68b0c02 0x14424d9c5bb0c5e 0x1ff24dace7d15a6))))) (q (q (q (q (w 0x1d7c2b9890908e2 0x309456c87810eba 0x203c3dc8aa711be 0xf5c53b45738e86) (w 0x249216ec1b705ba 0x23c24343d781ca 0x3fc3d2408f8836 0x111c29f47fd81f6)) (q (w 0xce43d744478a82 0x2cdc154833c8a7f 0x10d2154c72f0446 0xcf424f85418222) (w 0xdac00b89b90bea 0x16ec17e84d50e06 0x14fa3d7c7230e5e 0x135460487af01da))) (q (q (w 0x14fe39185bb0e5e 0x174c13f80ed0649 0x16ec111825f03f2 0x14fc00e872305fa) (w 0x174c339895e8447 0xaa419e825f0646 0x7439182fd0196 0x17d44dc849f0a7e)) (q (w 0x32e39785bb0446 0x7e42e9827f0649 0x1504154427f8e46 0x127c065827f04be) (w 0x14fc11189b90bea 0x16ec3978017003a 0x1c8c6c940cb85fa 0x3b7c762801a8447)))) (q (q (q (w 0xcf41b5870309a6 0xbf42f8843500d2 0x3484111825f0e46 0x1a6c3978b990b76) (w 0x175c5f484088a7f 0xd0c2828a208a83 0x15040fe887f10be 0x32c29f85f9044e)) (q (w 0x1cbc5cc85bb0e46 0x102c0fe85408a7f 0x16ec2fa85f3044e 0x1cbc5cc80cb0e46) (w 0x17e6434887c8be3 0x1ebe391854103fa 0x26e403482a906d9 0xbf42dd87af044e))) (q (q (w 0x17c43978b990196 0x3e72154c5f10a7e 0x15040fe885f0686 0x32e39185bb0196) (w 0x25cc1a1850f131d 0x10cc59740cb8196 0xaa4065853f8e5e 0x6044c540cb8b76)) (q (w 0xdac33d87548303 0x135c5c742a988aa 0x28d42858a5286d7 0x267c65089ec8a83) (w 0x262e63b8a448be3 0x62e0a0857d0315 0xcf4034810d0815 0xbf40fe81f905b6))))))) (q (q (q (q (w 0x32c3168ed49373 0x26ee065862d1e72 0x37b429084810029 0x51a290c72309e6) (w 0x13a42ec855d1372 0x372c29684190552 0x4444328e290dc6 0x2b6c38185210816)) (q (w 0x26ec219842d09a2 0xbf42dd872f0bda 0x32c31581810e46 0x21f2154cc3f028f) (w 0x12041ff421d843a 0x7f46f683250eda 0x257a0fec72309e6 0x13fc2fe86e30946))) (q (q (w 0xffe3978119044e 0x8720fec0f503f9 0x1c0c1ff81fd0552 0xbf42dd872f09a2) (w 0x51c065862b0e46 0x7e41d583248197 0x142479b41478e46 0x27ec606890a83fb)) (q (w 0x3b5479c421d935a 0x1d5422d86a28553 0x13fe2ad877887ff 0x290a065c0cb1375) (w 0x2442290c9a114ca 0x3bc2fc452d833e 0x31b464045d981d2 0x2fa2f6cc470472)))) (q (q (q (w 0x17423b6c0a9097a 0xe82432c7211dbe 0x1c047af84e10aba 0x13842a583a090fb) (w 0xec2485c4d309ce 0x16ec76f8865030a 0x153c6c341858c5a 0x119c7aa495f8a86)) (q (w 0x1d0c55d81330d26 0x26e616081ac88cf 0xe924ddc1c71bbd 0x1e4c6c843a58d02) (w 0x1cd46da83308d03 0x22924dfc70707a2 0x2cac3ae8d2f08e2 0x1d7c28a87430e0e))) (w 0x2a3446688370e86 0x1cd44618aa7118a 0x3e046af84930e0e 0x114b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(4,14429880372),(6,402911604467305548626650698080924291088388),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,99515802632220),(21,10773348923201055662093),(23,4270750613153554394347372147727047945900670982),(24,4990069519723467428909853051265186),(25,881448370804924729788666781701),(26,128450877253388956818538501),(27,7674638256168252850309),(29,92370050818182),(31,66800826099900788803485832),(34,136903627415685),(39,7261835529744121302002566739337220),(41,13208337187768711176199),(43,129659876868988179732037639),(56,139103724535895),(63,89464347903048400192700433),(71,8707854109071897665669),(78,389300641935207681905832873525591345864708),(79,9187478466033005797508),(87,68009715161149553970987158),(88,113260906021007),(89,76473745650163272652611764),(99,37783101291024869933637685),(100,126033542186047456325828627),(101,127008962437301),(102,8449622216086086123676),(105,69823915677937120580886660),(106,100067639189659),(107,13134550210372281212969),(108,968373436358566035),(112,10957829906074121445417),(132,1724926489730007071),(150,1139532215585407016),(152,8412724226536854765700),(153,14020088513050473963580),(156,563003284097769503),(161,1153060607929073883),(162,1108003719927357575),(163,9335083925129450070164),(165,999917328669073543),(168,1026920227353051177),(169,125356473065513),(174,544759509646406076895413289100),(175,262463237744594295481530769412),(177,62870636581021727692275848),(179,136903292125332),(189,114852565098911132782436397),(190,1085491219013312672),(191,8412679160296561352741),(192,1966243),(193,67405289081771194986889352),(194,5050891988826462662457761843183748),(197,68010157743385838343037070),(201,107598678045244540498288645),(204,3481957),(214,11806479192864883712017),(215,11806353092076122857501),(224,7121262956098378498064),(230,419247152002633912475140212974032112369668),(231,77380144848956866029813934),(232,9335137994714264248482),(233,9335137996365679403184),(234,7181353014),(236,80273342496889),(237,80273342496855),(238,963859940253941892),(246,7221300425026880611669835067326469),(247,10773348923201055662084),(248,10773348927599706152964),(253,37782400143611083771740192),(254,1753209),(255,810742502202318980),(256,1026915284316102788),(258,2150098843603716459575852614696964),(260,76171514213275113380044963),(265,262460819745340580137078677510),(266,10847144917140509089798),(267,16979828883),(270,96722920871109211657732156),(273,8892375604550803300525),(276,819750800968704134),(277,126455716831369),(278,9224371956382669463709),(280,113945723119710775861354537),(281,1085494519158989007),(287,279808000370424893023302664236),(288,3210026235790281318448),(290,6247616059698279057990599152410644),(291,943345372953688209717109497897),(293,1806001728584532012),(295,136349240836228),(297,139103523110999),(298,1153045214564933792),(300,1400688211173105726),(301,1153045214363574432),(302,40546241087151246336811815460798890152),(303,102266259734690),(309,111225344864159680141066285),(311,9445818460808271995045),(312,1108009218089869462),(313,170159960956095195493079129842082008842262),(315,8301791526421677801502),(319,70126147164347284642439316),(321,1121523314164293729),(324,108210298305266000844955695),(327,1108007568822427783),(329,1396146124410445839),(331,1121513966301528118),(332,128452426897000134244352014),(334,549703412597462412191520178318),(335,4868293345967529398097962876371080),(336,131957436039345),(339,74357793388417197140459718),(340,2031830),(344,14610298719827592028177),(346,33248928320056223494045713),(349,517278381691273799240357174214102670778376),(357,277330607474187983474303238160),(358,277330607695589446404865884176),(360,1139543212245655721),(361,42540427918928269018182463084981125265),(364,837766848812695697),(365,860288145685758111),(366,477898356109135971996419629198),(367,309519165997544756919495245870),(369,309519166034501304258729943057),(374,9445746393866908999839),(381,14646976032994075500562),(388,837769598330101906),(391,1387141674136010772),(395,14130714927699797540944),(398,633901773859782885566607753384),(405,1396149423549374502),(409,15643230826159879274527),(426,9187564039927511089359),(429,13245325257006199382081),(433,864796144500588702),(434,73753367367593330296340685),(436,1396151622304178198),(437,76473634987712128990503090),(438,131957435981998),(439,136904097587335),(440,9113547359708362563741),(443,1080989261941514281),(447,7646777942160676579838771293863965),(453,11363433064927097757716),(456,122060220588191),(457,262462633392378466706752110620),(458,307041168638452088749129244700),(459,3800484172986658979881),(460,1139516821281816738),(461,851279847053607069),(464,98966516703367),(466,9445872497405053116589),(471,633901773675301922482066571421),(472,1121523316177797284),(474,9298023808193663434908),(477,262474118335261271873208705030),(482,93091900318791571029205033),(491,963856087936049173),(493,77380587552798587014054061),(495,549703412597448901392638066830),(496,140754200436967),(497,11474370266987869290534),(499,8080394567646874599564),(503,1711436585998581820),(509,11363757363134139375652),(511,9298289548613519884462),(512,111225344864159681416273961),(513,1612350795985772611),(514,1720442134777831503),(515,216060880781411),(516,887298196832829572),(517,896305396087570564),(518,950348591616016516),(519,124804368744580),(521,633898146602654646518383493313),(523,1459208065542299652),(528,125358017388676),(530,13208377720165357969481),(531,5192923324204900888526354222653589),(533,12027664488512367419398),(535,7727885294329845644300895778381897),(538,117661570228358),(539,126457663250566),(541,11363649242107861958661),(546,11363757365882650009629),(547,1567320846489067548),(548,1396163717603188789),(550,111225344864159680946511889),(551,15053020595190753755202),(553,923326993851793540),(555,1085491220019945617),(556,932334193106534532),(558,1013428127618293917),(559,986377388634980484),(560,279807395833728110513388732462),(561,4612194981816908087344),(563,284383377066461887832336044632188205312958749804601385),(567,3969690555134157295794631275832246199942234148),(572,9445872508401713160401),(577,819747495520755752),(578,138554573168781),(582,13577312602189103489072),(584,210015110160455),(589,68010194853064910488985750),(598,2109620683221846651329439890481184),(599,12885696576),(600,74357424422003927749869702),(604,34156139369260885760835601),(614,10920940922624901677063),(615,1801489334743490578),(625,14765555860),(629,140754468380829),(632,1117020816129425449),(633,1031445275376517253),(635,122060220711062),(638,1445724207111176252),(639,9335178535360133701820),(648,1612350795918647366),(651,1860053723897454686),(652,1801492083522560018),(654,8523427206779433664659),(656,6004187518583481351833409825325064),(657,1441214007528095761),(660,4612194962023282827317),(661,1139547610023608468),(662,711654507393851420),(671,8560329705974398378119),(672,16644833400),(678,1139531116677685405),(688,9445872513899338244253),(691,285879038595004440879550291984990936304984975586426946),(692,111225344855152481960271920),(693,277331515939669825596911108140),(697,51343966925628170535061760270892761132),(698,37783101282031965806452767),(712,89464348029149190027550728),(713,139103322169492),(714,127008022913159),(723,8117513251718782230676),(732,136903963369620),(734,1080994217999245484),(740,633901773675301922483341738146),(741,107599010140684363212816420),(746,1062977070777794724),(748,1080963426908545158),(749,51509734935509093791522631834990166022),(756,140754468610253),(757,131407277514886),(758,89469365953408239785025574),(759,2150098842696874520912291057254404),(760,96721149875561503081857056),(763,1071984270166769830),(764,131951194325124),(765,4058747622507218919465),(775,126459139006569),(800,9076622340864584368191),(801,1032479775975969645672121409577),(802,1121520016367845533),(803,210014103412795),(806,13134604256868827963460),(808,9482761497890326970464),(809,126457663250575),(810,11806425149670295044137),(811,257522660409538627833044402184),(814,12885614656),(820,9445818456959310471328),(821,13429788193594314162220),(822,33615920458638984961565922998374854480223581601833),(830,1000352269977598010409617891360),(831,1108007568822427798),(832,1121528813870424289),(833,626473226597592412882832957588),(834,1135039063399170220),(835,1135037413527748780),(838,279804976653788186213557182484),(844,115465919294318281243648078),(847,125909182554260),(849,131957436039342),(850,131407076245678),(856,9335137994716412084412),(857,14056927926662725967904),(864,14020088509751603486811),(865,14020088509751603191861),(866,1261089811427672072),(876,1720437186975457367),(880,287236245327382478658266857508),(881,7932955736241568268438),(884,75264192600716641195188359),(893,1130507972356915350),(898,32038858784290777862602780),(924,2150158270771006118243477641109550),(925,9445854497302812434661),(931,14020088509751603200059),(933,108202698242201285311119367),(934,1139547611433148648),(938,138555311210682),(941,4237311749177358841159161402085757467436146734),(944,1711436585126035516),(946,14020088505352482988085),(949,35061247115800046077214740),(950,68009715098090362155139208),(953,1720443784716410974),(955,1153060608667254972),(957,3383607),(959,120960373522613),(975,1751936540138848260),(976,170427993604127),(977,1751958533056086060),(978,1787965337157812228),(979,9187541525778134745284),(980,1823994134176776196),(981,3318039),(982,1842008532686258180),(983,594281345004146879235148103814),(984,126035128903311657187844116),(985,299616552193046381218226233373),(986,1769972931565568044),(987,3514653),(988,3547445),(989,8117513251718782230661),(990,262472305979671133941301526556),(991,139103322128580),(992,1121518367771648162),(993,3481873),(994,9187586568372283547841),(995,108206203155103788065808425),(996,1153060609606779068),(999,3449113),(1000,3514649),(1001,3547417),(1002,1121513960731230248),(1003,123160269267102),(1004,3350811),(1005,3416349),(1006,36876296250373396186456102),(1007,262470492037476332793191841836),(1008,3383583),(1009,3514655),(1010,8302034753246813462673),(1012,3252517),(1013,111225344864161882050388047),(1014,3186983),(1016,3252519),(1019,3449129),(1020,3481897),(1021,3547433),(1022,1787965338030366724),(1023,1787978535861379090),(1024,1783483730447679532),(1025,224307217989731),(1026,1819512527466643500),(1027,1842030525603495980),(1028,15385134060406556999730),(1030,15938536382617843548210),(1032,72845455256526777146785932),(1033,3121461),(1036,115154169283443240294711316),(1037,2548009),(1039,3137847),(1042,3547447),(1043,134155184259093),(1044,11363649248705133256724),(1046,309519164374105167747145441300),(1051,3547457),(1052,1153060606586691772),(1053,126035128867289459990429732),(1054,3252551),(1055,3318085),(1056,9335174030108284944436),(1058,287230501269325153310246961172),(1059,3318087),(1060,1612420614974136387),(1061,8523395679379461947524),(1062,15053034108739421585474),(1063,262470492037476332793527459884),(1064,604186074354943536044875022504),(1065,76473745654667421699965096),(1066,3285353),(1067,257522057164172478927826354196),(1068,3318109),(1069,756685010740740136),(1070,1116972980930379873),(1071,80273342496840),(1072,7261830578286269596025549368918022),(1073,1396180210076278806),(1074,8707908163813708087502),(1075,1139534415481462938),(1076,80273342496881),(1077,67103316016394208050987140),(1079,864771401797632064),(1081,1108007568553951367),(1083,1134987379439861884),(1085,11806479219254303899693),(1086,9002934453658092724359),(1087,963850593599782998),(1088,819735405523927094),(1090,3416421),(1091,3449189),(1092,262474118076930293647676858374),(1093,131956831363177),(1095,10957861432924002074662),(1097,3449191),(1098,3481959),(1102,1035908187637710950),(1103,933444573054567718107344601165),(1104,2515296122367639844610651296153604),(1106,20771641883031961537770422966644359228),(1107,1008886589873487968),(1111,4612194981816907989030),(1112,3481969),(1113,136901278269492),(1115,102266796662933),(1116,657604719426961424),(1117,140754468872411),(1118,175926223011871),(1119,4422080338314117699579800034803847),(1120,8458398706495535807934369781587988),(1123,209465086214248),(1124,136903627276357),(1127,36574286156377732552196128),(1128,107598382910851808959569961),(1130,125908846616709),(1131,37783433390988081605550111),(1133,74357424376962979915284614),(1134,15790975927630359339028),(1136,3137845),(1137,36574286156377731746758687),(1141,37783101291024319842279472),(1143,105563720646689),(1144,1134992872366907445),(1146,37726271155449504382122829621900411479132369125442),(1149,15435874391),(1150,125352446599209),(1155,89469365737213464821440548),(1156,1819512527936544812),(1157,1098998718756454535),(1161,8117513236325418041405),(1162,1616859344019447902),(1164,67103463518288104782012558),(1167,1441187618040913952),(1168,419247152002633912475140212974033521770502),(1175,15237519568823499931710),(1179,1108003716772405311),(1181,126035128867289459990233148),(1184,136904097587350),(1185,711649014467035166),(1192,115465624150917801633693758),(1196,9187550532977523703905),(1198,9187491976835109216406),(1199,1013431426019033128),(1200,1139533865859792992),(1202,9224493560170953719986),(1204,232759023920575084564675026964),(1205,1117012568181407864),(1206,1261090910939283464),(1207,127008492937366),(1208,118210789040263),(1210,120960373399685),(1212,13208377720165559099433),(1214,111225787599526599590420497),(1215,170427993702431),(1216,15302303891),(1218,34155954856761063452778527),(1219,13208422760010325221414),(1220,14020088513049668231213),(1221,16644751480),(1222,4990064567963310287404147288637574),(1224,10551960984264655495182),(1226,35063018219430295808540720),(1230,4612194980714644938793),(1236,111225344855139287552073769),(1237,15237519568823500128294),(1241,1139537714687090857),(1242,34155954888307702462160927),(1243,74357719601440902302056625),(1244,11806479192864413949969),(1245,9445746393866841890961),(1247,37783396443427599787745302),(1251,8782570580117619737042018246213673),(1256,1121522765482082451),(1257,4169428084750654242847),(1264,11437445232199360487465),(1269,633901773675297423283573186764),(1276,36574286196931570010931217),(1281,9445872513350320791700),(1283,309519165702383328294594666525),(1285,1720443784515035223),(1287,4464580473187998277652),(1288,115466288269738199998799927),(1289,36574286156377732686512160),(1290,36573843258872980180303901),(1291,114852565098911131977130029),(1292,940942028867007175288410374204),(1294,36574286156377732552065055),(1296,1116972980930379896),(1297,37783212016539602115731488),(1298,563016480854663218),(1304,402913099930024543022337191212044221743110),(1312,10920981455571303825425),(1319,945862663575195233759448121438),(1325,869283245211238428),(1335,1720442135247331383),(1337,6004316231099598000573751083728900),(1338,65969227100266819955277148344132378645),(1343,11474167580812160262173),(1344,626473226892776309469433274421),(1345,210015110283326),(1346,1720443783440949279),(1347,70126220825223339737153670),(1348,13577312604388730921008),(1349,1400688210098970655),(1350,3416445),(1351,1071984270166614182),(1352,1720442135448969278),(1354,93091014645392451370721300),(1355,115463853249954483406299158),(1356,1720545488266518559),(1357,69521425964112834880700566),(1358,1711436585662906428),(1359,1153060608667254932),(1360,1396149973036736534),(1361,8855464076159304409142),(1363,3383679),(1364,3137917),(1365,2535603292889062664220725840937040),(1366,11363716799950764785693),(1367,134702322122872),(1368,1157564209166024768),(1369,1157562001754161216),(1370,1153060609405583580),(1371,9297884160865784561694),(1372,869299742987010207),(1374,210564597842024),(1375,9150310206077084893214),(1376,3121473),(1377,2150173131189928875084353894891550),(1378,9445872508950931742893),(1379,140754200477928),(1380,4316961487351297048608),(1381,4501428928088392564768),(1382,10920940906132697063460),(1383,2548021),(1384,8597047495454515265576),(1385,3137895),(1386,36876296250373398803701807),(1387,14130642861308592652320),(1388,210015110414430),(1389,896315842521899142),(1390,1108003719121903763),(1391,210015110414398),(1392,609138438975003871658447847592),(1393,1720442134173589559),(1394,1720443783441031223),(1395,3137857),(1396,562997786539589663),(1397,309521886228302928163606331430),(1398,2629943),(1399,1441187618577842208),(1400,69219120686195287757439110),(1401,11363739315200122454036),(1402,13245271212161739063376),(1403,9445746396615687774353),(1404,210014103388211),(1405,5192923329948073403046525343899816),(1406,138555311251631),(1407,9445872513898734166197),(1408,77380587570808036982833302),(1409,125352446664809),(1410,13134545706772720951337),(1411,125358352932996),(1412,126455112474729),(1413,8117414157133615865989),(1414,1720437186975481918),(1415,9445872510598387048596),(1416,563003283292438557),(1417,3416373),(1418,9445872508950931939516),(1419,9445872508949925167261),(1420,4058707070319363227680),(1421,279804976653788186213557207060),(1422,3991983132392807325053002493891056829720805420),(1423,76473782561672966145056988),(1424,604186376475573839181181763732),(1425,3449209),(1426,1026920778719633462),(1427,1121522766153736407),(1428,9445818456959444811983),(1429,563016480854868028),(1430,3383655),(1432,1724914395572043808),(1433,210013029646387),(1434,31133566412668951580811305),(1436,9445872500154973159629),(1437,139103322013844),(1438,8449613206687204286623),(1439,1153060608667254963),(1440,4612231017761222754396),(1441,37783101291024319976439840),(1442,1040445326731427912),(1443,114859316620751259287593005),(1444,1022569606016082725675769102377),(1445,563003283426680861),(1446,10920940888539839766533),(1447,5131994375935777747448446611333268),(1448,11400650854583918886972),(1449,309521886338902304169849552916),(1450,309520072064607569498224345126),(1451,1396151622304153638),(1452,232751467765222564116929134614),(1453,2398346975799809458208),(1454,37783211921949166332772384),(1455,1337602078234935316),(1456,135254830145734),(1457,77380587539285588571701428),(1458,74357940935341591244529842),(1459,11474437830878757224508),(1460,131956697145449),(1461,4612122896731656716317),(1462,11363487112520941248532),(1463,2271904730338006202848682145497134),(1464,63145550647122476797166260155119534116),(1465,1720437186371239983),(1466,623995533130310267332200071364),(1467,1139514621721690274),(1468,10957874945921974403120),(1469,76171182117838041390874757),(1470,11363716799950899028004),(1471,15385147574505182167100),(1472,1153045214430617760),(1473,1396149973036736550),(1474,62871706505693199774892168),(1475,13208765033582005379170),(1476,12214526006),(1477,37783101313557161721536541),(1478,1396151622304178214),(1480,107598124629397786098835497),(1481,1860055371889434655),(1482,1153058410315186405),(1483,1896033036785582088),(1484,1108013067185864867),(1485,287221736446443471758726266900),(1486,633901471333153050184327495884),(1487,72845455265533976401526924),(1488,1040457422433755271),(1490,37783433354935644281241632),(1491,126034501659974902867107860),(1492,7748821399743472791143216371433527),(1493,6973432271944817221673),(1494,4503148070054836992469201363058833),(1495,1080989263283986504),(1496,114852565098911131373248581),(1497,2398346975800010866710),(1498,1040449725516660871),(1499,4612231011163213062175),(1500,122060220457095),(1501,122060220211335),(1502,1040455223410417811),(1504,170982246301758),(1505,1860038327513047062),(1506,77380587539285585618550941),(1507,11437445230550092947487),(1508,105563586043937),(1509,1715907196182986784),(1510,1121531005711491109),(1511,11806479192865823260701),(1513,1445724207648047164),(1514,37783211921949166198513696),(1515,8302025743298779676831),(1516,1396151622304055327),(1517,1121513960731312182),(1518,100066162040855),(1519,2854839792045954074922703708873050319756689558),(1520,1396146124611698710),(1521,9334903781686459678748),(1522,134154512211989),(1523,1445724207446810686),(1524,1044961022799282309),(1525,37782326356633689086279712),(1526,14610330271413866733609),(1527,89464237222577360865640456),(1528,8117414157133750182035),(1529,126035128903311657187844132),(1530,126451958226985),(1531,10920927395334150496294),(1532,9224480056518695641235),(1533,37782326356630939166310429),(1534,34156213156235533949059120),(1535,66499000599473590939918484),(1536,1396198901304148006),(1537,15089733919010300411908),(1538,14020088513050473963612),(1539,135254830145686),(1541,14020088513050473570349),(1542,1441187618913329169),(1543,7084252354570109820981),(1544,35062058781549237465686036),(1545,19647332212727234408218646),(1546,14764515349),(1547,8302025743298712887456),(1548,134154848600212),(1549,1441220604597764125),(1550,3137893),(1551,1441240395807178812),(1552,131956831232041),(1553,9445818456959310487711),(1555,10920940906132697063462),(1556,10920981438529343397926),(1557,1720442135448969310),(1558,262472003526792244406432153644),(1559,5132068673496882661476436662591620),(1560,108202919607636518030991401),(1561,1098998719695790228),(1562,1121523316177813670),(1563,13171538285660035973180),(1564,1040455223410835663),(1565,1108009218089869510),(1566,9445872513350320750740),(1567,118210789040275),(1568,74961592138865116760277112),(1569,2150190453584585897409895756611588),(1570,1013429776952729733),(1571,9664012297),(1572,9076838540037728886919),(1573,7748182557097831983063236356874284),(1574,1400686561704026167),(1575,1720443782971187231),(1576,13208422761659592663110),(1577,9445818456959444705440),(1578,9445746393866908729503),(1579,9445818456958974943392),(1580,9445746390018416705693),(1581,9445746396066401747101),(1582,9445872513900143747260),(1583,9003096605238333579460),(1584,13208377720715449483302),(1585,9076843046387410083975),(1586,309520072839564499569741529136),(1587,93091567993669817861308421),(1588,74356280566225577106915463),(1589,1139547611097530583),(1590,1080943079768596521),(1591,16643981409),(1592,66497856797758229383905413),(1593,9187491980684071280797),(1594,9298239956233342033961),(1595,16643981399),(1596,1787965339640979460),(1597,1153045214429700129),(1598,74357830281905344760897734),(1599,1080969466973855761),(1601,9445872504553489531099),(1602,1720443782971269151),(1603,9297978754048064987190),(1604,9298194926832661831741),(1605,1134992872836702269),(1606,131949516365865),(1607,9261364533069014925476),(1608,421967749342159459622661963987299036446724),(1609,1720443782971244575),(1610,125355601207437),(1611,140754200363223),(1612,11275083816),(1613,609136625549358428175966994566),(1614,138003139313814),(1615,6198813155830516449320),(1616,11806425149670160670752),(1617,111225344864159682557190192),(1618,170428463505427),(1619,1117018059497611305),(1620,108313439338637),(1621,1720513060794449982),(1622,108202698242201285109932073),(1623,108202698242202934377373737),(1624,1720435537305067551),(1625,1693422187489140777),(1626,1130537661654139028),(1627,1098999269451800733),(1628,139102315258013),(1629,1008926177124515936),(1630,74961333834901890245099640),(1631,169882667614312),(1632,2031713),(1633,981897982156210240),(1635,13577871053491706593360),(1636,53199119357155448965939336),(1637,1657386792460812368),(1638,262470492037476332790507159556),(1639,1396149973036711967),(1640,13208364209916566986790),(1641,115758115495227372037423126),(1642,107599010140684363347304516),(1643,549495783079452719),(1644,1711506404651393084),(1645,1711436585461653564),(1646,9445602263832203878449),(1647,122060220588179),(1648,68916889231285583149793437),(1649,123709488013469),(1650,14020088509750529458235),(1651,14020088509750529450013),(1652,1711436585461653596),(1653,127008694264015),(1654,9150553421901131186296),(1655,210014908588079),(1656,614092011044941609281114112148),(1657,9076766473646994022559),(1658,74357424408490929508958407),(1659,11363649242107862130708),(1660,36574286174413574290292804),(1661,107598678076773038438522948),(1662,13909394532861196697679),(1664,864795044384989340),(1665,1441220604597854240),(1666,108312969494662),(1667,11806479192865621934111),(1668,9003038048546163638420),(1669,10920940921525859852293),(1671,118207567093831),(1672,1026940575633998021),(1673,210014103388219),(1674,1396146124410372127),(1675,72845418376549429549342860),(1676,8892371093253319286929),(1677,2271899778577775274351287710793772),(1678,277332120402588641210264829996),(1679,15436906723),(1680,8892375605650314944687),(1681,981902380337037398),(1682,257511175503540295367743766536),(1683,604182748997179258937661472919),(1684,8560329705974398263431),(1685,170982246170686),(1686,74357129229057802106028178),(1688,255035295425001063863829135382),(1689,19647258425752038611853334),(1690,89464348038160787999891492),(1692,13154820243),(1693,563003283426557983),(1694,1099003667498041476),(1695,981897982156128310),(1696,1932061833804546056),(1697,1396163717401862197),(1698,1135026966690889852),(1699,1035947774888738918),(1700,2941239),(1701,1616826354777866278),(1702,309521886338974364513270726688),(1703,609139345669368572183893950536),(1704,4990062091780815668180820811907206),(1705,2109625634075198725154377962881032),(1706,31133566412661804285370376),(1707,1400637077774827528),(1708,633901773527669425846415933572),(1709,138555311235258),(1711,563016480854884414),(1712,72845455265533977341075596),(1713,14362091606),(1714,4058707070318423572511),(1715,963857187447693335),(1716,609139043400997663483308130470),(1717,4464634540573453582367),(1718,1396151622304178207),(1719,130307430326404),(1720,7261909808262209505806627541467208),(1721,117661570228361),(1722,89464348029142593159110664),(1723,14020088513050138124341),(1724,9003096601389706879145),(1725,138555311210687),(1726,309520072839564499570479824976),(1727,9076870068535266394247),(1729,9445872513900143747292),(1731,981897982156013608),(1732,8892168410377017901201),(1733,107603142224867673168977988),(1734,9076834030390988685446),(1735,9076811512392852299911),(1736,140754200355045),(1738,309520072839546483521964605488),(1739,74357461301979076927676551),(1740,9003096605238333579428),(1741,1121526065091354820),(1742,135254360244374),(1743,815243901531111464),(1744,9187519006128649724039),(1745,6198808639032118452264),(1746,1121527164602982497),(1747,36876406948852789460844624),(1748,136895036653622),(1749,134155184300228),(1750,1153060608667295932),(1751,1139547611097391273),(1752,11437445226701668032534),(1753,74357719601440902302064791),(1755,75566940623003906559590578),(1756,11437445230550093045801),(1757,1396151622304153622),(1758,4612194980714980483113),(1759,1720443784716410942),(1761,134155184259205),(1762,136903963328645),(1763,11806208971389683367967),(1764,9076811514592211124359),(1766,4612194981816908103728),(1767,1387137825576951828),(1768,63473172402018691619650015179443634207),(1769,76473450434700800018325649),(1770,68009715161149554038136982),(1771,134154513129620),(1772,2150190453584401461496005454520324),(1773,139103322169540),(1774,1121522765952377038),(1775,9445746393866841620625),(1776,139103322169477),(1778,228706539700328),(1779,1153060608667033757),(1780,175926222913567),(1781,1153060609606557853),(1783,107598678058756990325727277),(1784,139103322128532),(1785,2924853),(1786,609139043437913678975786860679),(1787,1108003719927685270),(1788,129757943210147),(1789,115758927359171785233547332),(1791,9445746389465640984721),(1792,1396149973036736543),(1793,1139547609352085652),(1794,1153058410180968679),(1795,15348200033261596213265),(1796,206716307046501),(1797,1945623766286172220),(1799,170427993727007),(1800,19647332235249081641074710),(1802,4990027413439234782682563431899199),(1803,1720442135448633391),(1804,13577312604388730609711),(1805,9335137996365948010660),(1806,9150409306713055330424),(1807,1153058410181042407),(1808,75264487748623469882228902),(1809,15033098312),(1810,9335097462319832473769),(1811,9187577559523157352663),(1813,9445872513349582594196),(1814,1139543212782297220),(1815,1616828004045307942),(1816,74357830281905344559308966),(1817,9150598491985956544632),(1818,11363757332347545362452),(1819,93091568047714663261249556),(1821,138003609215111),(1822,9150598490336890331256),(1823,1441187619047702557),(1824,1441220604597878813),(1825,11363739317949035880468),(1826,1099002018230673556),(1827,9445818456959310102673),(1828,134155183751315),(1829,37783211921949165862780957),(1830,9335137992517052792977),(1831,9150598493085333971064),(1832,9335178533710396661980),(1833,1441187618913443888),(1834,13577348635934797389872),(1835,5192923330552093559463174244466850),(1836,77380587539282836839481501),(1837,5111771407403501709985382514655396),(1838,3023169),(1839,79169669570593),(1840,11437445244293988393001),(1841,1873531533537984534),(1842,111225344864161882049978405),(1843,108203030288100962167349295),(1844,1013431426018943123),(1845,1720442132025958439),(1847,626473529050466815860102471842),(1848,74959267587872811111186552),(1850,1121524411662205030),(1851,1616854395545960510),(1852,51181200588555842052574401777100816388),(1853,9335169517714511872120),(1854,14093821435703147896863),(1855,4888635188480499354405059534512278),(1856,1950094376470749206),(1857,3984960646211910934569),(1858,591805161882311353947127013526),(1859,419247152002633912475140212972383449022470),(1862,77380587534781989078343829),(1863,9150666049822886010953),(1864,609136625549358428175966994583),(1865,14765301893),(1866,74357793388417197140197542),(1867,119860593524808),(1868,93393799696300595745202212),(1869,93393320049403090404974596),(1870,3468280652822214918176),(1871,1008892084880941089),(1872,279807698323486957053413761044),(1873,2150098845719558045365482201071620),(1874,819741997962616886),(1875,563016481458937918),(1876,77379554490089513927573649),(1878,945894393044345653132953894950),(1879,117660630065216),(1880,125355600846953),(1881,9445746396616425996447),(1882,12080308276),(1883,124809201172684),(1884,1396198901975277621),(1885,810733704968315012),(1887,76473745677187062392684616),(1888,1000289707808124493122297569312),(1889,51177428023221085793878941840464576518),(1891,1139547611433074913),(1892,1044961022799741061),(1893,68009715161141307633746065),(1894,1044962122512277637),(1895,287230501269316142261292228628),(1896,11363716799951167463444),(1897,96725429056282854917668884),(1898,2031703),(1899,8855301950424768430248),(1900,15033172055),(1901,1835095),(1902,981897982156251268),(1903,125908712800453),(1904,73752887702701769827647636),(1905,131956697014313),(1906,7674732831760427630725),(1907,68916446482411162749247630),(1908,1396146124611772457),(1909,756683909819277361),(1910,1080956279209861169),(1911,864777996249784384),(1912,89464680084040121072099336),(1913,62870046294216368882516103),(1914,8458527442281703817503829112725540),(1915,1139536065151516876),(1916,257509664014224383754369138696),(1917,9076653868810755031187),(1918,1139543212379906212),(1919,136903963402436),(1920,16980336836),(1921,136349106503689),(1922,77380587593335930254500013),(1923,626469297182814283415147675804),(1924,9445872513350790578396),(1925,139104932995303),(1926,1153060607593316540),(1927,107601666449312979251273769),(1928,1607818055877165076),(1929,77380587570808035237699741),(1930,9445872513349582594236),(1931,1139548709736685772),(1932,75264635367612055832600772),(1933,65894242622850078675615876),(1934,131956831748201),(1935,11275001896),(1936,1080990367291875392),(1937,37056449636267300702109819199862964360),(1938,9445818456958437687455),(1939,71939277558301698171330695),(1940,77380587629368027419279580),(1941,134705074331846),(1943,1153060607929049303),(1944,139103321989303),(1946,14362632313),(1947,14362288214),(1948,16644751446),(1949,9335065929422772338834),(1950,37781330218940160975044630),(1951,1139536065151377588),(1952,9445746397715266904224),(1953,3300654586388159899674493626128887333768986628),(1954,1720442135448510495),(1955,1035947775090065607),(1956,1108005919286091926),(1957,76472860107361394892587153),(1959,819742003734659205),(1960,7932987261437885997188),(1961,37782326356633689086230550),(1962,2535563672459985595237813312790574),(1963,1121527164602982598),(1964,1099002018231066820),(1965,73752924618707915652055245),(1966,8449622215535994978376),(1969,122060220711091),(1970,74357129229031411410845828),(1971,37783101282017120587538480),(1972,436884901539864605),(1973,4612194980714175078429),(1974,14765432979),(1975,96718677764131257546350633),(1976,500914421643819640010504582637496452988972),(1977,37783101291024319976538153),(1978,136903627669652),(1979,8412679167448890220630),(1980,1121530463808970977),(1981,1121528813937500375),(1982,8302034744997187920017),(1983,9445768917363543564448),(1984,563016481257619518),(1985,269902968640626434001976442908),(1986,37783101282017120587538473),(1987,1139543212245418147),(1988,18445188631978360631351094354817597470),(1989,108202919607636518232317959),(1990,126457864577158),(1991,4612194981816908365865),(1992,210014103363639),(1994,70126220951342273326080198),(1995,131406069620886),(1996,1720497661591560295),(1997,125908175847572),(1998,1116972980930379849),(1999,121509860581509),(2000,257522661737762750684671057940),(2001,1153054010859167904),(2002,1387177408263913501),(2004,35061247124809994245414941),(2005,562985691240636445),(2006,1135030266232430748),(2009,108210298345798398162427945),(2011,37783211921949166198325279),(2012,37783101282033065653624863),(2014,136904097587398),(2015,37783211921949164319268893),(2017,4612194981816908169281),(2018,11843318662559813140528),(2019,74357461301979073706451076),(2021,5050924175570084526178733791608982),(2022,73752887657644879477137540),(2023,76473745668177670490824861),(2024,7932964741790884421783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695528 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfb24e0c7211b6d 0x85419749c5823e 0x153c4b549c9865a 0x2f4c1f549cb8a86) (w 0x8a2532c3c30712 0x12a43978063054a 0x63a031c5f30bee 0x3e1c0c0413f827e)) (q (w 0x1cbe2a88960854b 0xe424b0c62f1d99 0x6f476543918b02 0x2a4e2ac8dd294ef) (w 0x3c52552c7891c55 0x1c3c3614abb8f12 0x2cbe3158c7c8d87 0x1f1259bc4d71b91))) (q (q (w 0x1c5478c47c58e2a 0x280e3c48a02971f 0x8b25d1c4d11f35 0x1c7427f422d89a6) (w 0x31e29480c689ff 0x320a294c78f0b91 0x1c5418e45c98a92 0x2efe25e8f4a863b)) (q (w 0x39ba1e2c70f0789 0x10b47ca4bd18dde 0x30263968fc697a7 0x13a612c64b1a39) (w 0x6dc5d6404f85e2 0x1cde39b8f08975b 0x2bea63ec7331d7d 0x16ec7104afb8f1e)))) (q (q (q (w 0x2fce3878bf29903 0x3e82641c6131a69 0x1c5c7e74cc58c0e 0x7b638881ec99ff) (w 0x190a104c7170411 0x181421746438e1a 0x976390825c885f 0xdfa46bc70f11ad)) (q (w 0xa6c570437f8c2a 0x17e214dc6c90bea 0x50409e86c9802a 0x2da41728eb09a1b) (w 0xed612683b49a3b 0x34be3a285150ebd 0x32166428ae71179 0x5ba69ac7931c8d))) (q (q (w 0x2ab269bc559075a 0xcb2556c70f071e 0x31721afc35f06ba 0x1c6c3c7866f191e) (w 0x323e76c8a388f1f 0x357620f80f51eea 0x2e3c00d8431165d 0x3a5a597c7270b76)) (q (w 0x215a5c7c4bd0986 0x8dc74d8029004a 0xbc410580e116fa 0x3a5a012c1e70b6e) (w 0x36b2014c5430a9e 0x2cc453748578f1a 0x3922598c1a90786 0x18dc7134d8181d6))))) (q (q (q (q (w 0x16047a08c549b0b 0x273c7e189da98ab 0x131c5cf4d9393ce 0x36d62618d46973f) (w 0x35626dbc5c916c5 0x1cac5638db71c9a 0x36040788b8106a6 0x70c2ac87890e26)) (q (w 0x16cc62d8bbe9ab3 0x28b26dbc1c30ab2 0x12f46da4dc18a1e 0x37266e08a689b6b) (w 0x9226dbcdb70f12 0x173c16c80830432 0x37ac3b8839f1ab2 0x117c55d8bc50b92))) (q (q (w 0x11e4078874f1e02 0x39346c08c3d1b6a 0x29a43c485b309d6 0x1c746db8a3d0a12) (w 0xb662ac89830386 0xdcc0d180db12d1 0x1dd44a6852b13ea 0x1d3c2be85251bd6)) (q (w 0x2e042d68d470aca 0x1c7416c89050ab2 0x29a43c484eb1386 0x2aea0d1ca3d0a12) (w 0x12ec23c8a0302ca 0x68c2ce81431a8e 0x142453487890bd2 0x20e421041a3947a)))) (q (q (q (w 0x3c40b28f0d1576 0x15643c481a30b66 0x68e51e850914d2 0x1a9c1298e75158d) (w 0x13945018aa50de6 0x29a438e87890346 0x68e2ac8a3d0a12 0x15fc6a385e9084d)) (q (w 0x260c6ed87c10b72 0x68c3c48f2f0ab2 0xdcc58b41a39b92 0xe7e08c86e285b3) (w 0xa3614682950bcd 0x1f0212ac57d04a9 0x16044ab44278b02 0x14962248e0f148e))) (q (q (w 0x2f24b4c507146d 0xc4c48788f10386 0x4bc388806d00fa 0x11d406d8a3714c2) (w 0x1384272841908fe 0x264268854f0e2e 0x2c4c3e887e31322 0x2074411819f0202)) (q (w 0x15fc29289571a8a 0xbc42b285810af6 0x2666a0881680fb 0x31d4535820b1851) (w 0x29846c28d9114f6 0x16c2292c1e7179a 0x3caa23bc5ad08ee 0x25744ab47e399ea)))))) (q (q (q (q (q (w 0x20944748a969307 0x26461e18897112a 0x38424e1c507148d 0x154c49a88f10352) (w 0x264c4a087c101f2 0xd3c4e6807d05e2 0x279c1a889ff0786 0x389a03ec9b10692)) (q (w 0xb1c57748f18c7a 0x25a45234b178362 0x35d203ec07d19eb 0x1a245374d418c3e) (w 0x153c6a24d598bea 0x3e408089829aeb 0x1f042a18d749307 0x30e44c18bc30aca))) (q (q (w 0x1dec5968fb314d6 0x24d40d483f1105e 0x25a452384d119c6 0xf941a989930586) (w 0xf0c03e822f064e 0x315c5938d4487e3 0x194453d8e1f1f46 0x33d46bac7170b1a)) (q (w 0x16943e04cf587e2 0x16642724db58b3e 0x4bc21180db1f7a 0x208c44a87d10bca) (w 0x82c2db83311042 0x387c31b8a6b14c2 0x325c1f885ff14f6 0x291c26889831b6a)))) (q (q (q (w 0x1c5c4c983c30a0e 0x1f40408cf5032a 0x17963448b9c87e3 0x17ea1f8c3f1146d) (w 0x1a2c3ee49838d16 0x2a6a67ac20b173b 0x2adc2c082ed18aa 0x3e4080827112ae)) (q (w 0x351254dc9ff0b1a 0x134455bcedf1eb2 0x149453089bb164e 0x1fe46418bef179a) (w 0xbc454d832f1042 0x291c394834d139a 0x2acc4ff80810a0e 0x82c2ee858d07e2))) (q (q (w 0x39c027452580fa 0x1fe440e8b1319ee 0x22ca027c821112a 0x149451b4a9b869a) (w 0x11d42698ee08a4b 0x16cc5c084e509c6 0x39449a81c50aa6 0x9546224bcd81b6)) (q (w 0x255c2c08c0905da 0x71c2838a471c1e 0x1dec3fc823b18ea 0x2f3467b880f102a) (w 0x187c0f387171ef2 0x364454d8a6105e2 0xfc455989ff1326 0x2042928a6b0b1a))))) (q (q (q (q (w 0x270a11dc07d146e 0x39449a85530b72 0x8ec4f38343139a 0x27fa176c0db146e) (w 0x3e404c43f1868e 0x20449a8fcb152a 0x273438b8a61146e 0x22343fd8d408a4b)) (q (w 0x10444878b910582 0x16dc29286450386 0xd0c5358b27139a 0x29ec1768d751ef2) (w 0x1344530807d0102 0x291c1c88957033e 0x1c5c1f88a370a0e 0x22ca176c23b13ce))) (q (q (w 0x20cc3fb8d410686 0x255c17682c31bd2 0xfc42838a470722 0x20411d89e714c2) (w 0x279a176c07d146e 0x3512292c23b0686 0x1f0420c857f0af6 0x13444c985530c8a)) (q (w 0x3e46fb8ab69167 0x24d406680e5025e 0x37a441987cf1166 0x13441c88957033e) (w 0x14944e68969148e 0xb0c51b80810e56 0x279c176871507e2 0xa9a03ec07d0476)))) (q (q (q (w 0x194439d40cd886a 0xbb438a807d14f6 0x8ec4f3872b0b1a 0x8ee3068a8880fb) (w 0x28da176c41f1745 0x151c29743f18a1e 0x18b464d45258282 0x284a39dc6fd0de6)) (q (w 0x16dc67c48b386e6 0xfca487c7090c06 0xae41c3866709fa 0x2600489bc87e7) (w 0x22143338def07dd 0xb1c0d644fd951a 0x1a3c10385e2835b 0xde417b8e108d1f))) (q (q (w 0x106e20d84e2926b 0x31624b4c2e11b11 0x3ad400449bd8376 0x270e38a8d848013) (w 0x34f2375c6eb0fc5 0x285a3f1c4d1013e 0x1c341c382b91796 0x2a263ce8d90939b)) (q (w 0x26a2408c0911021 0x35e401849a98cc6 0x2a6e2dd86e70ea6 0x194a3f2c5530fc9) (w 0x6744a346538942 0x1c7465a8dea956f 0x2f2e24785e09747 0x2ec21d1c3a30011))))))) (q (q (q (q (q (q (w 0x363c00d446d88da 0x18ac1114bb1966e 0x142c51b42238b76 0x63c0b08d60979b) (w 0x2ce20c7c0a7036e 0x141c5154b398f1a 0x2ffe2a58bfe98b3 0x346a62ccc591475)) (q (w 0x1e0424987df1c2e 0xadc68d4c759506 0x11cc5614cb58fbe 0x3d4c0ad8761020e) (w 0x2b944188a8d0fb6 0xe241f6882f154e 0x24d409d44738786 0x113c56187d9020e))) (q (q (w 0x2b9428d84730a76 0x20bc3bd8aa7194a 0x4ee1e1838907da 0x289a239c4d11ded) (w 0x2ed42fc451b8a12 0x31466288c2a8fb3 0x17ba67cc54f0835 0xd3400442f985f2)) (q (w 0xb3603d82cc8bdf 0x351607880eb0bf1 0xb326bac4111609 0x19241328ee90656) (w 0x3840278025046e 0x79c3038e83072e 0x36e2012c20b05e2 0x73a166c2f1009e)))) (q (q (q (w 0xfd455c83d90ce6 0x1b3c24c8e96839f 0x19bc2a4855b0d8e 0x94c31b8afb03a2) (w 0x920e8c9730f2a 0x28b4515832b8e22 0x267c1cbc6310c6e 0x325c1a3863d13aa)) (q (w 0x1e542f783e5144e 0x325c4d043d99466 0x1b1e28183d887eb 0x4bc2be819d1289) (w 0x23fc6238f5d01b6 0x31cc22b8b8109ca 0x1f4455689230aa6 0x20744118a2b1626))) (q (q (w 0x82c387832f004a 0x7443798a2d146e 0x41c38b8ac71ef2 0x267c1cb82f10f2a) (w 0x28cc3638a2906a2 0x6761ec83e50bde 0xf664cf81e71f49 0x674363c34713a9)) (q (w 0x267c1f28396833b 0x1b3e1a389d506a2 0x2a2e4a28a8b1c1d 0xbc45b589230372) (w 0x36165678e0e96d7 0x6fc491894507b2 0x79c5b58a29038a 0x2dae1a8899f1456))))) (q (q (q (q (w 0x39455681010131 0x71c4918945188e 0xbc40ca81c5037e 0xbc46c28aac9b13) (w 0x1cfc3948a269b0b 0x1c546c48a290a06 0xd1c4ea86cf16d6 0x6741a8899f0f2a)) (q (w 0xf941cb8c6a833b 0x1c4c0e88a27133e 0x1b1c1a8819d146e 0x196474c8fa4833b) (w 0x6760ce85ee83a3 0x15f429243979466 0x83c14482988a4b 0xa261e782930d2e))) (q (q (w 0xa4e0e285530b59 0xa66707881f1509 0x14c43ac8f0f09c5 0xcfe19f80088d9f) (w 0x2dae08c81110bf1 0xfba6dac5531261 0x12043434db7918e 0x1c2c1c78db68d0f)) (q (w 0x3e8c12d8e969b93 0x32fc1ec4dcb98ae 0x2451583451d62 0x217c6e189750e42) (w 0xa474b857b19be 0x248c7988a370e0e 0x32fe26887311762 0x339c15680dd1e85)))) (q (q (q (w 0x2a34365812f0576 0x231432c87d30ff6 0x311c39a8b41119a 0x28bc500899f1612) (w 0x1d0c51688ff0e0e 0x17fc32c8dc88577 0xd0436686cb0012 0x14c401182bb05ca)) (q (w 0x16a407c885f093e 0x37dc61c8cdf16c2 0x2ec465f84bb0afe 0x13443988f31146e) (w 0x71449181c7032a 0xcfa15dc7991b96 0x1cd446687b907b2 0x3d7451583451d62))) (q (q (w 0x248c15d845108aa 0x146c2688dcb038a 0x28dc3838a330f32 0x9a418742bb9e62) (w 0xfbe1c683ef07b3 0xf361e683d30fbd 0x28ea366c5091479 0x20ac1ea4b098a12)) (q (w 0x1e5435143d58f6a 0x16843e084349057 0x1db406282a70b36 0x20dc29188f7037a) (w 0x24f410f824311be 0x1d0c46b8c811aee 0x36444b187270f3a 0x35e424289e3049a)))))) (q (q (q (q (q (w 0x7cc2e982750cb2 0x38944f383850e2a 0xd3c004862d0b76 0xec20f9c351139e) (w 0x18b42dd87151cb6 0x5ec2b989d68487 0x1ee457e88df0f82 0x36c45b830f1382)) (q (w 0x1c542a184d309ca 0x278c4ef8963000a 0xdb412b868903be 0x16ec393862d0bea) (w 0x36443ce823d186a 0xd3c00483850e1e 0x279c3a18351139e 0x35dc409830e82f7))) (q (q (w 0x219434f865901b6 0xe143a1817b1a7e 0x246c889e70f3a 0x77c1a889cf069e) (w 0x8f42fa8c35093e 0x5ee2dd87270c5a 0x34fc43284811e0d 0x34a443480d3042e)) (q (w 0x127c0bd807113ae 0x1c9c11e8c350bea 0xd3c4b1862d0b76 0x1c0a0bdc96113c6) (w 0x13442dc8869019e 0x1dbc03889d71a52 0x5ec2e982430ece 0x16ec38a872712c2)))) (q (q (q (w 0x7cc1a78d910c5a 0x282c4eb40cf93c6 0x22044078433154e 0x1c0c17783070622) (w 0x8f454d84d3186a 0x174c432896103be 0x256434486b90d36 0x279c4ec870f070a)) (q (w 0x33c3c387930062 0xd4400489cf03e6 0x16ec38a8727069e 0xc66c889630c5a) (w 0xd4a067c1ff0485 0x2e244eb417b8f2e 0x10cc7488bb483e7 0x3b7c69c8184847b))) (q (q (w 0x258c44080d31a7e 0xc4268823d17a6 0xc639385bb0c5a 0x16ec018804517d1) (w 0x1d52018c1f30c5a 0x259427c81858a4e 0x3d44682830509b2 0x9442818d630a7e)) (q (w 0x174c42881d70092 0xd246c886b90f4e 0x256406587150e4e 0x366a0ebc62d0b76) (w 0x3b245bd841f0902 0x17e40f9c62d0b76 0x16ec38a872717f2 0xf942c68a8884eb))))) (q (q (q (q (w 0x1a1442841d783ae 0x12063a18ba48623 0x1dbc5fc8ec90bf1 0x1a8c12688510ece) (w 0x325c29f84d117a6 0x18b406583490e2a 0x358a242c7270b76 0x32c0eb852780e2)) (q (w 0x18b42dd8959090a 0x75c785803103ae 0x13644b241d78062 0x16ec29f8d05060a) (w 0xce427d44858c5a 0x75e0eb84ae8a7f 0x7fc228800f0199 0x366c1d88b7504f6))) (q (q (w 0x18b42dd87150e4e 0xc41a381d6819b 0x9ec02281fe83af 0x1161d880cb1b36) (w 0xc4213dc7891e5d 0x541b5836d049a 0xcdc19c8c35085a 0x18b42dd87150e4e)) (q (w 0x10746d98b6b0196 0x18b42dd872716d6 0x9c43ce4337808a 0x364419a8edf06d6) (w 0xcdc02283470e2a 0x1c9c2f9842d0bea 0x327219ac5bb0c5a 0x2144242824d06da)))) (q (q (q (w 0x18b42dd87150ba6 0x67c6b243398196 0x3d242b2841d9292 0x27c41618cbb0cfe) (w 0xdb22b9c9a314a2 0x1e2418882a7049a 0x3e5c19c847d0ae6 0xcdc19a86891b22)) (q (w 0x16ec38a8727008a 0x75c1a380cb0c5a 0x368413a40458062 0x934128836d07fe) (w 0x1c543c48311066b 0x3644065862d0b76 0x28e4038879c866f 0xcde23e83368673))) (q (q (w 0x1e2419b833510a1 0x36442dd87150672 0xcd606583470c5a 0x28e2066c0cb0199) (w 0x9d219bc0710f12 0x116c18882510eaa 0x16ec38a843508a2 0x17cc113862d0196)) (q (w 0xcdc06683350bea 0x18b42dd87271b22 0x9443aa40cd8196 0x1f452a422792ca) (w 0x75c02280cc84eb 0x1d0c46b40458062 0x1d4c28f8964819b 0x3d440c2884a8623)))))))) (q (q (q (q (q (q (q (w 0x1e9c2e98049090a 0x18b438a82510ce6 0x2d9465d41858b76 0x214412f86710606) (w 0x32c3938233030a 0x3c2c2dd862d1a42 0x323c38a8f7912f6 0xc402287151ef2)) (q (w 0xc6018834903ae 0xd24022c50b13b1 0x275a0c2c34913aa 0x75e4ea850709a2) (w 0x75a128c50713ad 0x391448d41d78692 0xc0e1898aad01b6 0x150c4eb8c391a7d))) (q (q (w 0x104427085070a9e 0x221c18186df0b8a 0x35dc46f88d90f72 0x279c3a1865b070a) (w 0x1c4438b8e050f12 0x275430b834f0012 0xd444e7818503ae 0x18d41a489db13c6)) (q (w 0x134c62241858062 0x36042d988691b8a 0x142c4ec87970aa6 0x70448d8a310096) (w 0x29047d283fb11ee 0x171c44687fb0f72 0x277c004835303ce 0x1c3432d87170c32)))) (q (q (q (w 0x35320e0c9970102 0x321c1e4819f0e86 0x275c2138ce3127a 0x1c3432d87570a0e) (w 0x2e2c48d41d793b6 0x265c0eb85310aa6 0x142c4ec89db0cb6 0x276c0e0834d139e)) (q (w 0x75e67182508383 0x246c0998ac11835 0x142c4ec81d7190e 0x276c1a689cf0586) (w 0x75e3ab89970062 0x9461628b791481 0x34fc210890b1101 0x94447b84c31616))) (q (q (w 0x3604255899d06e6 0x7142a98b810b66 0x18643cb8f6b1236 0x240f3865b0e2e) (w 0x36c367425193b6 0x79c442883b174e 0xd4c1288044858b 0x17740e086d703ae)) (q (w 0x278c0c289970302 0x20e20e0c9d50062 0x280c2398ddb063e 0x275c0a889d90f12) (w 0xd4c79f804483af 0x265c4ea825303ae 0x7044f38031030a 0x70626185b2808b))))) (q (q (q (q (w 0x30120ebc5590eed 0x2ed2128c7431032 0xd0c0224303822a 0xe4445e8938866b) (w 0x26846de8f1e8673 0xe1446f88370672 0xdb61c28cdb1b7a 0xe441ffc5071475)) (q (w 0x40c5da8a3a88e7 0x20cc3e7812f01f2 0x11cc4a5819f1942 0x370c272886901b6) (w 0x20438b85531b02 0xffa081c3851456 0x2694515810309a2 0xd1c4f9410386da))) (q (q (w 0x2044f6436d8206 0x2c2c434804b1462 0xb143fa8a4111f2 0x17744ce837306fa) (w 0xdb40f386190cb6 0x1c5c2a98d8113ee 0xc40c280450206 0x2e9c60a88d087ff)) (q (w 0x23e452087f5110a 0x40c2a983ff0386 0xdb40f386190cb6 0xd1c0188185008a) (w 0xd1c4cc436d808a 0x614018810306da 0xd0c0044103808a 0x40e022810306db)))) (q (q (q (w 0x20dc28383391341 0x237c66d4339871e 0x267c1c7833907ff 0x269448b83471332) (w 0xe3c4ce8a2a8673 0x2472239c9230012 0x385a242c9291b7a 0x1444a589210776)) (q (w 0x30a409783910db6 0x1f3c51d8b6d0626 0x141c5538b130fee 0x306c41788311066) (w 0xb0c0d48a0d14b2 0x394040870f1b7a 0x26744f943bb871e 0xd1c242838f0776))) (q (q (w 0xc42ee833908e6 0x240818185008a 0xd0c0594103866a 0xb0c3fa8acc866b) (w 0x28ec0bf8a271182 0x2419a89a117b6 0x94c1a185ff01b6 0x1e247638a030aa2)) (q (w 0xc4393810300fa 0x290a081c185008a 0x3e9219ac071066a 0x2a7449888df0f72) (w 0xce61c285310aa6 0x13441ddc5071485 0x79c5898ef488e7 0x12142988642890b)))))) (q (q (q (q (q (w 0x31405080868a3f 0x6f423a847f0182 0x13846e289530842 0x1c5c3888339117a) (w 0xab44838831070a 0x29740f387f5159a 0x27ec4d68ee31466 0x1f45198473068e)) (q (w 0x36d219cc009066a 0xce458984851f4a 0xd1c4fd83851dc6 0x240f3833500fa) (w 0x40c1a189ad14ba 0x40e02281850062 0x371419acb6b0fb1 0x28ca19cc55f042e))) (q (q (w 0x40c52884738a16 0x28ac2808a3a8ae7 0x140c523459b9b7a 0x149e00485270b36) (w 0x149c4f6850117b5 0x1141a183470ae6 0x14044d045278062 0x14060c28527133e)) (q (w 0xce2293c0db1191 0x142c515433989a2 0x241c18b1b0b37 0x142c4914643836a) (w 0x15cc01886430cff 0x19fa321c0450686 0xd0c004864301ca 0x3bec42d4643808a)))) (q (q (q (w 0x4b44228dc5076e 0x37dc5da85650506 0x24e47e8894109f6 0x1c441c180e51ed2) (w 0x1c9c32189a5122e 0xd0c00481850062 0x140419c8bc909a2 0xd1c2578045068e)) (q (w 0x36f451b4501808a 0xc4257850b1456 0x14041a180090ae6 0x61464c8045068e) (w 0x190e0a880088a03 0x2512342cf691245 0x140c513469f8a16 0x2a345b846cf8a16))) (q (q (w 0x1db632d870d110a 0x1a361c180e50d19 0x186458d85270959 0x249a256c2c30012) (w 0x27c40d483398672 0xd0c0388a39068e 0x1c42568a388a4f 0x12b60048dbd14aa)) (q (w 0x149c25683830671 0x36f452a80711472 0xd0c1a3800913e2 0x15cc2808a491346) (w 0xc40c280450206 0x60c01c8086808b 0x32ec6848095098a 0x346473f8941176a))))) (q (q (q (q (w 0xab410181171e92 0x2b3411b89031292 0x20c43fa8c0d117a 0x1c9c30f80810a3e) (w 0x134411781e712f6 0x325c32883850e2e 0xc45248c6b0d4e 0x28a4022863113b2)) (q (w 0xd1c4f84095991e 0x268a04ac9d9012a 0x2564ec80950692 0xdb2081c1631205) (w 0x3b3a04ac9d9012a 0x1e4c5634163833e 0x18c43938095030b 0xce62858095808a))) (q (q (w 0xa0c29f44ad93aa 0x140625680950e4e 0x149e51b8071144d 0x370a1f0c3e10089) (w 0x3ac69e453f9f3e 0x27b22b9c53f10de 0x1141f087950672 0x217c35d808e8ca3)) (q (w 0xc1454788ff0a62 0x237c3718c0d153a 0x2c4c3dc83b71062 0x19e406d830f108a) (w 0x250474b8d090aca 0x251408b8e7f1e92 0x353c09c838503ce 0x14042ca8009133e)))) (q (q (q (w 0x134438b83430692 0x289c4b981b50e1a 0x18c401887271456 0xf842568095008a) (w 0x2545e683390ca2 0xc602283e10f0e 0xc601885030129 0x11638987891c09)) (q (w 0x387a047c55915ed 0x37cc2e540958f2a 0x3422182c1e719ee 0x36aa19cc5431872) (w 0x3e7c20d43438e2e 0xee449a43e1802a 0x15943688ae28837 0x80c5538d58895b))) (q (q (w 0x1d0c54e8b5511a6 0xffe3dc83fe8a03 0x20b21e0c3c11c21 0x207c1b445cb8786) (w 0x13ec2b280f90f0a 0x2592328c3c309ea 0xd4a183c751060e 0x15445018d911d1a)) (q (w 0x3de401883270f12 0xbe419846bb8e2e 0xbe61938005065a 0x6b60d68e5d12f9) (w 0x16ca3ecc2f1138d 0xfaa40cc55108f2 0x18c40c2483b9dd6 0x10b42c38fbc90a3))))))) (q (q (q (q (q (q (w 0x22de12680ce911b 0x1e72460c4d31865 0xf0c01848c98d72 0x235e1298a3a91a3) (w 0x812483c05d0bed 0x385c3ad42059a16 0x2a9c5468863065a 0xfac41788310ef6)) (q (w 0xf0c3a18327000a 0x1a8c15580c087d7 0x41c6b342ab8542 0x290c1398a3a8eb7) (w 0x144f789a1147e 0x3bb46094273864e 0xe2432a49218786 0x2a3467489a51252))) (q (q (w 0x24d647688e5106e 0x17dc25480ab0451 0x25661c48b308bef 0xf0c53789351262) (w 0x15d44f949358e86 0x15d649f89fb13de 0x16942a98e85126a 0x25f634483270a62)) (q (w 0x21fa4e3c0151e35 0x2e2a505c8a70a06 0x6a47254a0d8cb6 0x27c452489270e1a) (w 0x368c4d84a3184ea 0x1ae46fc81509537 0x387c5cc85f509da 0x17e420582830c62)))) (q (q (q (w 0x1c9c453885b081e 0x3dda141c34f0e32 0x2bde6478acd8a06 0x3d426884e3083e) (w 0x3db41a7828312ea 0x29447c282748507 0x2b344f889a31492 0xd34318873d187a)) (q (w 0x1cec1928c9b06e6 0x3a4c38086fd09a2 0xc9c393897501ea 0xa0c1a787190062) (w 0x17e43188c9a8e77 0x1c9c141873b081e 0x3db41a78031064e 0x103e1a78af68507))) (q (q (w 0x54c64c473b8c5a 0xc0c0988342959b 0x3c57ec4d11f7a 0x142c623899e96ab) (w 0xd3c5664b71825e 0xa0c5aa873a959b 0x2bf4207473b8c5a 0x232257ec283001e)) (q (w 0xc8c4b285d30ece 0xd3470284e50636 0x2cba3b3c5bb0e32 0x2c82464c69b1dbe) (w 0xec2590c70109ba 0x1de21d8c4e30646 0x97c3ce839d1642 0x23241d884dd04fe))))) (q (q (q (q (w 0x1d9c37c870109a6 0x16ec7ab8c35044a 0x1cec702834d15fa 0x89614180190e32) (w 0x134c57b8edf0761 0x89414184330862 0x10cc207439d869e 0x17d2207c283044a)) (q (w 0x103c2dd862d0ece 0xa0c112806b073a 0xc8c12142258e4e 0x3204269824d09ca) (w 0x1ebc218806b1dbe 0x3de40c08f6d0b76 0x18b402283b10e32 0xc6c11382428507))) (q (q (w 0x89e38c84e50646 0x1d0c492895913dd 0xe76490865c8487 0x103e45f8243020e) (w 0x248439dc65d13dd 0x103c0dd81c30eb6 0x1c0426e827f05d6 0x80c2d58195044e)) (q (w 0x116c62484990d12 0xa9c7ab8c351bea 0x1141a682750506 0xec420c86e918c6) (w 0x1c9c2dd862d0f5e 0xd3c2c68f6d0062 0x1c641128f790302 0x20dc41d821c808b)))) (q (q (q (w 0x1cec53783c311da 0x2fc100832506e6 0x3a5434482a1049a 0xa9c032806b0bea) (w 0xc4393873d18c6 0x196007834d0e32 0x1942d489bd0b15 0x1084228847508fe)) (q (w 0x138c46087010dfa 0x3de40798ce31a7a 0x9d43a180450e32 0x16341a7834d0d76) (w 0x17c2032c00f044a 0x141c41b8a331916 0x1ae32e8ae511da 0x27bc0d6c1ad1201))) (q (q (w 0x289c51d8a43124a 0x15942c581bd00d6 0x87622a8451032a 0x89e5728ae715dd) (w 0x1c3432d8dfb1509 0x89c4f989fb127e 0xab415085fd0b6a 0x72402d8061017e)) (q (w 0x10cc18184fb028a 0x1594228821d09a2 0x89c32e4061832a 0x17405f8273055a) (w 0x17f43ad81c90406 0x127425284a30b06 0xd0c77f86fd0036 0x654030842109c2)))))) (q (q (q (q (q (w 0x16a42d985ff0aca 0x3de401887271c0a 0x1aec13a80450e32 0x24112858d069e) (w 0x35cc4834061801e 0x109c03589ee843b 0x1aec13a81810062 0x1f4c36242278b1a)) (q (w 0x2a144f788ed0b72 0x89c49f8101140e 0x163435d82750062 0x20448e89fb0aca) (w 0x872113c99913da 0x109c2c18ef30556 0x65c0d3893f11f2 0x6044f9891d044e))) (q (q (w 0x309c1bc8204834f 0xddc43d8cdb0586 0x24b449889171252 0xf0c19380051246) (w 0x1fec5468ca51c82 0x23b44728837104a 0x87657282058786 0x9d42b2859f034e)) (q (w 0x69e018858d0d76 0x24ec09983bb175d 0x3b8c4d64227951a 0x2a3462c8133044e) (w 0x1d0c1c483ed1062 0x141c49242278786 0xa8611382839246 0x1f8c2d581950e76)))) (q (q (q (w 0xc4030873d034e 0x11438c8f790302 0xd3c1a686bb04ea 0x19400782250b1a) (w 0x11fc5d840618012 0x1cea0d3c4d10686 0x1c9c11281a7069a 0x28cc64586548557)) (q (w 0x2f0c283882f133e 0xa821bbc1070786 0xa8601885ab032a 0x20dc1d8c2c31835) (w 0x23b44d08a43124a 0xa842b28ae506ee 0x1c9c03081a70556 0x11438c8f790062))) (q (q (w 0xd3c1a686bb04ea 0x2403282250b1a 0x16a439e8d7e80c3 0x2b9453785650d12) (w 0xd0c37e873b040a 0x1c9c030841109c2 0x11438c8f790062 0xd3435d82750e86)) (q (w 0x194112858d069e 0xb466640618012 0x32940ac81570a6a 0x20bc418877b0fb6) (w 0x141c4813b07da 0x5c414183c3064e 0x163423284c30392 0x6b4492402d832a))))) (q (q (q (q (w 0x41c5138a3b1486 0x35a425e82031242 0x654016801b1892 0x36c6bf873d0b5a) (w 0x138477f84e30dfa 0x1a2402587270822 0x1d0c53784930c96 0x81457285650fc6)) (q (w 0xc42c686bb04ea 0xb67bc8181001e 0x15943f181a9044d 0x1aec13a820515ca) (w 0x60400780310b1a 0x1f8c141802d1ef2 0x9d41028ae50aca 0x3c018858d0d76))) (q (q (w 0xd0c39d8f790302 0x3c0328061160e 0xd3c1a680450e32 0x9ca016c009044a) (w 0x6540dd875b073a 0x80c11485ad076a 0x12642f985fd0e7a 0x1c9c6228495092e)) (q (w 0x1c647bc834f064e 0x163413a8009069a 0xb7c5b740618062 0x35346978a6f08e2) (w 0x2a9c5e18a8d19b2 0x384441788310daa 0x141f68f530836 0x1961e18743064e)))) (q (q (q (w 0x6542d5858302b9 0xdcc1cd828500ca 0x15941bb40658912 0x177408380650542) (w 0x3de40c0834f0062 0x1962c682750e32 0x4ee51d8f851485 0xd3c01880651342)) (q (w 0x163413a87191ef2 0x271c030873b06e6 0x33e419284110086 0x1bf426984d109c6) (w 0x25d407a8e930e02 0x3de47b6802d0bf2 0xd3435d80450e32 0xb60048225069e))) (q (q (w 0x1c3432d81a91a99 0x269424189ad122e 0x4ec4f740459332 0x1962838a3280c3) (w 0x249209dca9b1331 0x1120abc9ef0712 0x3c9c48840458276 0x19742838c8a82bb)) (q (w 0x154c2a884d102ae 0x313c344815c834f 0x19741028389126a 0x17e40ab801b0862) (w 0x60401880f5013e 0xcbc40d85ec82bb 0x128410180bb035b 0x1bfc5438a8f136e))))))))) (q (q (q (q (q (q (q (q (w 0x474192897d05de 0x12401e8043020e 0x59c6848157001e 0x69c0ae83391a7a) (w 0x150c29887270e7a 0x165c2d285a10a9e 0x1d0c0228ee31302 0x15442a9858d04ea)) (q (w 0x3de40188327069e 0x6b2021c3730e32 0xc941778a8f0406 0xc46828ee70e7a) (w 0x24fa05dcee30e32 0x1fe447783331242 0xa8c0a485ed015e 0x17d405f82570406))) (q (q (w 0x325401d8ae1136e 0x1c0437e83250e7a 0x108c25080bb09ce 0x3b8c1a783270e4e) (w 0x3de44c085f9002a 0xee01881070e32 0x18e37e873d00c5 0x1972057c4d10671)) (q (w 0x154c2988689126a 0x23bc7a9873a8177 0x2ec25480a5015a 0xdbc2188061020e) (w 0x153c2a185310036 0x1d0c02285970b42 0x15442a9858d04ea 0x3de40188327069e)))) (q (q (q (w 0x24c2056c0430e32 0x3d4c2b781a907d6 0x41c32e837718da 0x128439e85f68177) (w 0x3b941a78031064e 0xd3c01881670176 0x12244c085f901ea 0xec1da8ed68177)) (q (w 0x1d0c02284a9006e 0xc9c1a7858d04ea 0x17e400a80f50062 0x52638c8f791302) (w 0x52425080ab1aa1 0xd3c01883270e4e 0x3de44c085f9002a 0x3bbc03540ab8e32))) (q (q (w 0xed41ef88ef1ea6 0x2ac03184a10076 0x41c4be80bb0dfa 0x540578061023a) (w 0x10c05685f901ea 0xc41938981008a 0x1c647bc834f0a62 0x16842a9854f0a86)) (q (w 0x9d43a185970b4a 0x356a01dc58d0aa2 0xc04570896504ae 0xc9c39385f9131a) (w 0x10e31685bb0062 0x25c14f88ef081d 0x1a24631803105d6 0x1c9c31685bb1afe))))) (q (q (q (q (w 0x23b4627893e80c3 0xcbc47788251242 0xa0405e82430eb6 0x7e413f85d305de) (w 0x3a441018e8500c2 0x10c46408689094e 0x10c6248d7f18c6 0x136c26f8edf1872)) (q (w 0x16ec31681f316ea 0x1c9c2d085a50076 0x3de41a78031064e 0x154c2a785430e32) (w 0xee2c6855104ea 0x1c3432d8c7f18c9 0x10e4f989fb11f2 0x1c345328d951261))) (q (q (w 0x12f40218c6d18b2 0x8742ba40618956 0x23e425b804280c7 0x2492021c9ed13f6) (w 0x2a34458893108ce 0x20c441a8a65110a 0x31643258aef0e1a 0x10c49a821d18da)) (q (w 0x2442021c327000a 0x3d4c0ab8389189e 0x6f42ba875b040a 0x1842d881950086) (w 0xc41938743008a 0x163413a8f79069e 0x1c6470285ff1b22 0x15942c180628087)))) (q (q (q (w 0xd3c29880310086 0x154413a85531ef2 0x1c6401d8d910b1a 0x11600d86c88087) (w 0x26040228ceb0085 0x1c647bc803b1b22 0xee1a6854f0a86 0x268a021cf771471)) (q (w 0x283413a40619932 0x2944524892713e2 0x1f2a031c06102a6 0x311c4f8812f1786) (w 0x36c477806102a2 0x3c02d8d3d007e 0x12942c381cb0236 0x3ef407c8565092e))) (q (q (w 0x114268842d1bee 0x94c2a4855b0086 0x1c64393898100c6 0xd3c1a6803b0a62) (w 0x2702021c031064e 0x366c2e984db0632 0x1c6439387690ede 0x36443ce862d0b76)) (q (w 0x10e1a6803b0086 0x219412f83190621 0x1a7435c8df91b32 0x88c2dd86310e32) (w 0x1ae0d48bfa80c7 0x249c4f882750406 0x16ec0318da50bea 0x18c429880310e4e)))))) (q (q (q (q (q (w 0x1c345ea40979f5a 0x2b651880308157 0x26944d8813b0155 0x2f2428181511332) (w 0x3c2c70f8097015a 0xec29887190086 0x241a7802d069a 0xdc50540438062)) (q (w 0x139c37e89b71afe 0x12fc68c80a91dce 0x67c0d889491206 0x1a6c4f88327032a) (w 0x934343829a812f 0x1a6c2f98ae1092a 0x34f402481668157 0x2ac37f86fd064a))) (q (q (w 0x1c3404b8bd506e6 0x29244f882751976 0xec2988981159a 0xc4193834f069a) (w 0x25e38c87270c62 0xc0426a8d5b12c9 0x35fc57088a704ae 0x1c9c6ae8cbb0d36)) (q (w 0x16ec3188031064e 0x369434d80628157 0x1c6470f80970156 0x3d3a031c03b069e) (w 0x37dc7de8d3d0b0e 0x11457b84d1085a 0x15740318a891302 0x10c2af80f30a96)))) (q (q (q (w 0x1c9c016803b069a 0xd3c38c8031064e 0x151c022402d8012 0x11201dc5571cd2) (w 0x70c0e04043803e 0x316c6ef8042808b 0x2bba031c1c3008a 0x23426540979f8a)) (q (w 0x2ae0078d0d02d2 0x3e5a056c7491585 0x271a057c42d1d22 0x1a4416f40bb8036) (w 0x5261c18fa8823b 0x546269874f1381 0x544432867b1a45 0x135418341518612))) (q (q (w 0x1024181813082a7 0x13443e083431b86 0x4c678581810e26 0xb418580711ac6) (w 0x157c10b858d0b7e 0x381431a835282bb 0xb41858031064e 0x3c46b741698e26)) (q (w 0xe9c61e8de71e1a 0x69e2af8f0b0f16 0x19fa0d6c3751735 0xca45b841c18356) (w 0x205c55387d10f06 0x1d0418980c5101e 0x1dc41b983f907ee 0x16f46548839010e))))) (q (q (q (q (w 0xe9406d83431b86 0x10c684855b0bd2 0x3c2c17885650b0a 0x70401687110b7e) (w 0xc0c389878b06a2 0x706446803109a2 0x72e2a4855b0085 0x4a44cf8ef111fd)) (q (w 0x17fc0e0832f0a16 0x3140c087c11c0a 0xc0c0438b0707ee 0xfe4210847f06a2) (w 0x20543fc880f0ef6 0x35bc3bb83730626 0x1c4c2688dc30686 0xbc4388878b0b7e))) (q (q (w 0x72c2dc80db0062 0x4a60168f0b111a 0x4a6094850b072d 0x3947078acf19ed) (w 0x142c4918945133e 0xc401682f10252 0xc2c0388d6306a2 0x19fa094c15d005a)) (q (w 0x1c440ae83c30292 0x4a42578031005a 0x21c23f81828253 0xd0c6e18b070842) (w 0x223418181cb0f82 0x29044a482ad1206 0x1dec3fc8e0f1a82 0x39467b880f102a)))) (q (q (q (w 0x249c268808103ce 0x28e45148a511346 0x69c7028f3f0bfe 0xc417883510f16) (w 0xb418580710e26 0x5762df8f0b0302 0x60e47688251c1d 0x249c10b855f0261)) (q (w 0x2acc19b83c30292 0x4a40ae81690f12 0xc2c01885bf0e22 0x3b7a094c757005a) (w 0xd0c453813181a6 0xd4c0e58ba112c2 0x13442dd862d17a6 0x5a43c483371492))) (q (q (w 0xb41858031064e 0x29220aecf0b0302 0x5743c58d911e7e 0x166a0aec02d0616) (w 0x5a60ae878b1b22 0x69e515850b02b9 0x10d412b801702a1 0x5462dd82a70d46)) (q (w 0x97c10f815310fd 0x1c9c0a886a11d2a 0xc2c0388031064e 0x16ec7858181005a) (w 0x5464b089b30c5a 0x72c2fc81310685 0x5442688bd31742 0x18b46d2835312c2))))))) (q (q (q (q (q (q (w 0x5740b481a70b76 0xb41858031064e 0x4a60948f0b0302 0xc12098c0db1181) (w 0x31341b441518c32 0xf0c70841538e86 0x5a614c893e82bb 0x34420d3c39713d9)) (q (w 0x349c2a1854f1dbe 0x1c9c5b08c070f82 0x30e438b8f790302 0x336c4a541c189a2) (w 0x383c27089530832 0x16042bd80430a9e 0xc42688c390382 0x7e638b8f79005a))) (q (q (w 0x36443cb8fab13dd 0x7e45218cdb1476 0x203c3bd87b911be 0xe3c01882f1155a) (w 0x7e638b8f79005a 0x286420885310685 0xe3c32d86170ec2 0x1ee446f88150332)) (q (w 0xbc40948275155a 0x8165148031005a 0x1964604858510c9 0x1d742dd862d03e6) (w 0x1c3c35382051492 0x25ec3dc88df071e 0x383c4a4888d0e86 0x9d4556880f0ef6)))) (q (q (q (w 0xb401882f10252 0x2547d589f0840b 0x7e451c820514a2 0x9d438b802d0062) (w 0x2d2c01641f98252 0x7e40948bcd0062 0x37dc446811a83f3 0x1c9c008800f0a7e)) (q (w 0x134438b8031064e 0x8760948bcc840b 0x1594437830302d1 0xb469e87e301d6) (w 0x134438b89670062 0x15746614169840a 0x2e8443780d31b02 0x16ec3168bd306a6))) (q (q (w 0x1c5c268820502d2 0xc4193891d12ce 0x5a610e802d0616 0x34c6c0855d003d) (w 0x16e42988bd481a7 0xe144688b9b01b6 0xc41788169036a 0xb40fc821d0e1e)) (q (w 0x2bc45b882a82d3 0x18b46d28d9103e6 0xc419387270b76 0x254094802d0616) (w 0x1a7a057c71706a2 0x134456e85f90606 0x102c075867e83e7 0xa640f9421f8866))))) (q (q (q (q (w 0x1f8c69e8565043e 0x1344018802d0e4e 0x2bc38b80950302 0x81433f4095843a) (w 0x2560fc8169012a 0x229a057c7971b21 0xd4411e8bd301a6 0x25ec49384d1040a)) (q (w 0x1c542dd862d015e 0x2be01883270e4e 0xc0c3bd8e0f1291 0x3ac67b88a7101e) (w 0xd4469e89a301b6 0x292438b84d1040a 0xc401682f1124e 0x2c1c2d940d3815e))) (q (q (w 0x13442a98645040a 0x24420b4c797038a 0x7042b285810532 0x2bc069816903e7) (w 0x4a413a802d0062 0xb40f98030815f 0x237c08f8e8081a7 0xe142e541699a9a)) (q (w 0x36c14c893f12a6 0x3de42dc85650b02 0x34c38b85530382 0x4a413a8031005a) (w 0x238471a41c1815e 0x34f42b280db15c6 0x1c5c26882050fc6 0x1d0c01683850062)))) (q (q (q (w 0x4a413a89f112f6 0x70605781c1124e 0x36041a98ba10811 0x140429882050686) (w 0x25ec49389f1070a 0xbc418583270e4e 0x4a413a870f0062 0x16ec38a80af005a)) (q (w 0x17e20f9c1c10c5a 0x34c102c9611b02 0x140429886e90d02 0x18b42dd870f070a) (w 0xc401682f10e2a 0x154c10240d38e4e 0x1ba41a980d3123a 0x16ec31681f30d02))) (q (q (w 0x9d405781c10e2a 0xc2c0188327012a 0x2560fc8129005a 0x36c4808ba71c0d) (w 0x242c00d84e3008a 0x3604185887f160e 0xf82057ca3b0aa6 0x2bc6e280f109a6)) (q (w 0x5fc5218a3b0cb6 0x16cc5c085ff1342 0x2b1c1a88f791b22 0xb439387170aa6) (w 0x24940e28129148e 0x2be3cb81f9012a 0xf0c66d81691059 0x1c3c018865b0e86)))))) (q (q (q (q (q (w 0x3de4521802d070a 0x27bc0948a470e2e 0xba069c095015e 0x1a24416878101be) (w 0x35fc11787430786 0x235443f83530096 0x34c51d85bb0c5a 0x154c6c08f791486)) (q (w 0x2bc4f783850e2e 0xc2c19380050e4e 0x7e4492803105e2 0x4a404a8a470e1e) (w 0x358c51c402f805a 0xbe04a802f015f 0x38d204ac50b1471 0x34e387875d1026))) (q (q (w 0xf3c34983171c2d 0x706283802e82d3 0xd444f6838502b9 0xbc083802d05e2) (w 0x7ce0e0815d8062 0x22b435b8cdd1a85 0x16cc16284ab103a 0x28a46c485530f2e)) (q (w 0xdcc1c789230a06 0x36f430c899d13da 0x196c0e081f3133e 0x7ce0178031005a) (w 0xc9c393817b158d 0x18b4016830b0062 0x33c1268e9482f7 0xb41858129001e)))) (q (q (q (w 0xbc276862d131a 0xc419387270b76 0x8bc0bd8e2283f3 0x7ce0f98a2b005e) (w 0x5760f9815d133d 0x5720f9c5531239 0x2d9a0aec02f0a0e 0x2ecc22481530d56)) (q (w 0x1d0c3878107070a 0x54e0178031005a 0x34e072838f01a5 0x16cc77f8b8f11fd) (w 0x1e5c2a984111482 0xb1451483050fea 0xe3c49185030256 0x18640f3899d13da))) (q (q (w 0x654178865b1b7a 0xc4016802f02ba 0xb7466442058382 0x318c0508067019e) (w 0x23fc4c681f9001e 0x369449189ed128a 0x6ac0da81a10366 0x16ec316817b1452)) (q (w 0x1c9c11782051456 0xc4016830b064e 0x60401784ed0252 0x7040ae81950d4e) (w 0xbe281802e805b 0x267c0a9835113d9 0x9d2016c1c1005a 0xb4018ca370a16))))) (q (q (q (q (w 0x29d4400402d8252 0xc9c00283c51c6a 0x2144514406785e2 0x1c9c01781c11466) (w 0xd3c004402d805a 0x33e5548cda805f 0x160451d41298ee6 0x11a411f41539296)) (q (w 0x289a0aec6af0d6e 0x383c22489450b02 0xf0c3c288ed104a 0xd444ea800913da) (w 0x28cc3458349069e 0x5ee2b2802d145a 0x9d42a882d10e6d 0xda441288ed15ca))) (q (q (w 0x27541a781070012 0x2b1c64b8349144e 0x1e4c31e85650b1a 0x5ec353839713da) (w 0x1bcc4138c1082f7 0x248c39f8a270aa6 0x52431e879311e2 0x31c1c2870f1466)) (q (w 0x2438b802d145a 0xd444f683c3069e 0x2c5a0d0c34913aa 0x12ec3bd8a33105e) (w 0x289c74b88ff0892 0x16a43e085e9171e 0x9d43c485510286 0x275400489ed0342)))) (q (q (q (w 0x16341a4834f06a2 0x50a0bdc97302f6 0x154c6c041438f12 0xf245f388bc8343) (w 0x136408784f88357 0x383c1e882588367 0x278c29188f68383 0x43c08a886e83f3)) (q (w 0x234c25988f4840b 0x196c3008c051556 0x8763a185b70d16 0x14dc2c78af50acd) (w 0x16dc3b98405043a 0x1a2c32d87430c02 0x197c0f586e0843b 0x70c69a421f857e))) (q (q (w 0x3b5c01d816e844b 0x3b9406280a70152 0x2340db8047007a 0x6de4b48036808f) (w 0x89e476889712a1 0x216a114c3670ea9 0x142c0ce423d9b8a 0x9664d182438d4e)) (q (w 0x1e542a8831d1e7d 0x9fe12c8273869a 0x9540be8f251b0d 0x9de1f2893904ee) (w 0x316c62b817d1b0d 0x141c48b89a1038a 0x383c40e8b13155a 0xbc413f89b104ee)))))))) (q (q (q (q (q (q (w 0xd1c1a689970012 0x964353819d0f2a 0x96676f84e0833b 0x3dfc7de427792be) (w 0x26842c0827f805a 0x267c0df87970a0e 0xa6e22a89ea8503 0x2472b81c11361)) (q (w 0xfd4394834d0c7e 0x269c4ad85071342 0x1e5c0ce89ad005a 0xd1c4cb82811272) (w 0x15741a1419d933e 0xa7e3008cd48503 0x1c3410e8aa919d1 0x6760ce8060843b))) (q (q (w 0xd0a0c1c1831961 0xa8e0e582a19dbe 0xa9e7008acf0889 0xaae32f8e650b8d) (w 0x2a5a16ec0f1193d 0x23344618825154e 0x338c00442df8786 0x3ce079800885d7)) (q (w 0x26643ab813b070a 0x1a2c01689a68603 0x19a2182c9ad0f36 0xc1e62b8d870aaa) (w 0x2ce2184c57f06a9 0x1c3c3d843118982 0xa76050829c8633 0x2692194c5871b0d)))) (q (q (q (w 0x1c3c5ea43338c6e 0x2846864337870a 0x29dc0c681911efa 0xd3639083648673) (w 0x3b4a1a7c2691ca9 0x18a1aac1a901ca 0xea400443658f36 0xc96192800886cf)) (q (w 0x2207bc30b01ed 0x3a400440ef81de 0x3b6076800881d3 0x2218fc31f0011) (w 0xc8c00440f581ea 0xdde38c80088647 0x221cec71f0011 0x1c8c00443a98e4a))) (q (q (w 0xc861908008876b 0x221a5c34b0011 0xbf400443418682 0xc6e18d800885fb) (w 0x2217fc2ff0011 0xc2c1ab41f583ea 0xd4e185835286af 0xeca0ffc30b03fd)) (q (w 0xeb400443b38616 0xeae1d58008875b 0x221ddcaaf0011 0xc2c06a439b8736) (w 0xf7e5bb800881ab 0x221f5ccb90011 0x33c400440d981b2 0xfde670800887eb))))) (q (q (q (q (w 0x22202c9810011 0x84004440f9b3e 0x109e57f80088043 0x214a216c9750011) (w 0x2b1400444318616 0x10d627580088867 0x3402233cadb0011 0xc2c5ef44698616)) (q (w 0x125e1858f3e8907 0x2d8a12ec30b04b9 0x2bc400444998616 0x1c618580708943) (w 0x3cea251c30b1d75 0x3db400444a78616 0x12ce3bf80088953 0x2ca26cc30b1f99))) (q (q (w 0xc2c43e40b38616 0x51e0a3800889b7 0xe8226ec5d90011 0x32c00443a18616) (w 0x13ae69b80088197 0x22185c30b0a4d 0x32dc00442238446 0x15dc2b883cc8013)) (q (w 0x14062498ac2879b 0x149e3a187811506 0x21fa29fc1e1061d 0x2402086c113021a) (w 0x1144d084ab05c6 0x1a2c3cb83510b66 0x10a171c02d147a 0x2ba2a3c54b0aba)))) (q (q (q (w 0x3ba40af45498aa2 0x3222adc2f1065e 0x31e43d2812f029e 0x2046148f8b17da) (w 0x1a2c2f186dd144e 0x7943c78a430c1a 0xbc45028a3f03be 0x26841f28bdb0416)) (q (w 0xdec0168a3d06a2 0x22543fc881d0bde 0x32641187d11042 0xe5c369860d18c1) (w 0x82c0648c83062a 0x33dc51d802d147a 0x17bc1f28bdb05e2 0x22543fc83511342))) (q (q (w 0x223c11b40c99042 0x7fa0a7c60d0d16 0x290c3c7863704de 0x1dc18a86d3029e) (w 0x28f4105802303ca 0x33dc51d878b005a 0x17bc1f28bdb05e2 0x1e9a011c3511342)) (q (w 0x18dc62e866f0dee 0xdec064855a829f 0x28f41058a05147e 0xf945ed838b005a) (w 0x8c1a889a10bde 0xc547c883948047 0x23b42f186d30626 0x28fc4108825112a)))))) (q (w 0x5343ab820b05e2 0x18344bb8e59050a 0x28ec0a78a430d16 0x17bc3bb86591d06) (w 0xf945ed83511342 0xe9c0168a3d0f16 0x193 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1491011),(4,1098999269451604020),(6,402911604467305548626650698080924291088388),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,81922609283100),(17,419269917932812773841924628628036684849172),(18,287235942837641611328084156457),(20,123709890871368),(21,10773348923201055662093),(22,2040039),(23,16711491636),(24,16913473660),(25,881448370804924729788666781701),(26,128450877253388956818538501),(27,7674638256168252850309),(29,1080987620459790493),(31,66800826099900788803485832),(33,131956026753228),(34,9445746396615486447761),(35,39881403930750900836600231248417398917),(39,93997782959210404992401449),(41,13208337187768711176199),(43,129659876868988179732037639),(48,15033761832),(49,77380107905922524633079953),(50,16107044951),(51,51513832128340463358948483600830808105),(53,4612100385330925191197),(56,139103723774005),(62,138555177050236),(63,89464347903048400192700433),(71,9445872500154033217681),(74,123159664312393),(75,279807698323500474449835458592),(76,1391629878520086536),(78,389300641935207681905832873525591345864708),(79,9187478466033005797508),(85,39881302521181483182598833949612605573),(86,2494998853555208902241349538431006),(87,15034138710),(88,113260906021007),(89,76473745650163272652611637),(93,981900731069595794),(99,4612194981814492127285),(100,423362444859551358171797712932287457968148),(101,127008962437172),(102,563009331411722271),(103,1724947384343765052),(105,4612235516959246426141),(106,100067571884085),(107,13134550210372281212969),(108,968361341596360756),(112,10957829906074121445417),(116,86321663205428),(118,10000425012),(119,86321663090740),(121,10537312308),(122,10000310324),(123,702643465285042229),(129,4543774787472845904955789741391888),(132,1724926489730007071),(134,7896030709700805820502),(142,309519166071417308204323258414),(148,4612194981816908365884),(150,1139532215585407016),(152,134155116716053),(153,14020088513050473963580),(156,563003284097769503),(157,9298023796647515365416),(159,67102393593621030745907342),(161,1139547610023706843),(162,1108003719927357575),(163,9335083923479846879284),(164,4279937393164946939933),(165,999917328669073543),(167,77380587629366377950249148),(168,309519165702297758803371040788),(169,8412728730129971986462),(171,7896071240446439505981),(174,500914421643819640010615308132436888911916),(175,262463237744594295481530769412),(177,35062317049477068147122196),(179,136903292125332),(180,36876406948852787917021231),(189,136904298537032),(190,1085491219013312672),(191,8412679160296561352741),(192,1966243),(193,495449289016123423),(194,1121531563320606945),(197,68010157743385838343037070),(199,4888610422728648514998616997470353),(201,107598678045244540498288645),(204,3481957),(206,136902151045160),(208,134155519369363),(209,1139537164662710374),(211,136896714440768),(213,4612194981814492168223),(214,287221736446438968159098896404),(215,11806353092076122857501),(217,1108007568553533587),(219,596749969941091719748711989381),(224,4612194981813821022239),(229,139104328851662),(230,419247152002633912475140212974032112369668),(231,5192893615759947253175826592841887),(232,4807240596137916488540355744268317),(233,9335137996365679403184),(234,7181353014),(235,9445872506202488275101),(236,80273342496889),(237,80273342496855),(238,963859940253941892),(246,881506399096678753204311326725),(247,10773348923201055662084),(248,10773348927599706152964),(249,1013431425078657052),(250,125905424130100),(252,96722920826060015942467638),(253,37782400143611083771740192),(254,1753209),(255,774711505958502453),(256,1026915284316102788),(258,7932964730244871258176),(260,9298280535915767718051),(265,262460819745340580137078677510),(266,10847144917140509089798),(267,16979828883),(270,20771479608898945047914788972629917762),(271,287236245327359959558202499117),(273,1085494519158644788),(274,9187564039927376355473),(275,15938495843624462893118),(276,138555311210685),(277,126455716831369),(278,1126021967331451037),(280,113945723119710775861354537),(281,1085494519158989007),(285,13577312604388663361577),(286,75263749784251388851699752),(287,279808000370424893023302664236),(288,3210026235790281318448),(289,136905372475489),(290,6247616059698279057990599152410644),(291,943345372953688209717109497897),(293,1806001728584532012),(295,136349240836228),(296,2535581007550171806211996372992020),(297,139103523110999),(298,1153045214363123871),(300,9003042553245839540430),(301,1153045214363574432),(302,4787215711312213245700122248282165),(303,102266259734690),(309,111225344864159680141066285),(312,1108009218089869462),(313,9335174030110500593832),(314,138555176222816),(315,604183958476455245021636263976),(317,1139547610023682263),(319,9445854485756463734944),(320,1121514518474162333),(321,14362574876),(324,1052357243690878499665100554287),(326,13208337187766832455727),(327,1108007568822427783),(329,1153045214564720797),(331,1121513966301528118),(332,563001634159239199),(333,77380587606847829990670555),(334,4503170355998412080672933300805767),(335,13134644792563942072388),(336,9187509993982935097550),(337,76473745650163821938663630),(338,139103590449315),(339,37783396254276416444817437),(340,2031830),(341,7464808182514804135206361469042733),(344,14610298719827592028177),(346,33248928320056223494045713),(349,8301904128510815764552),(354,1032479775680835256239520129065),(357,277330607474187983474303238160),(358,3800484176835083935785),(360,1139543212245655721),(361,42540427918928269018182463084981125265),(364,9445872508949924913213),(365,860288145685758111),(366,756691059061342248),(367,1697917537020731414),(369,22747128364281055257333224291404877744575569707094),(373,123709487816756),(374,125908510998661),(380,767554863178799545422083964932),(381,14646976032994075500562),(382,12282388532),(383,12550823988),(384,7084306410963871440936),(385,1040449725516734599),(386,77682782150222549049270312),(387,5192923329040788679467099902705704),(388,9187564039927376830671),(389,1040449169988845621),(391,1387141674136010772),(392,1139543211977195725),(395,14130714927699797540944),(396,15385147558008749203476),(397,12013707316),(398,77380587629366377950445736),(399,12684795956),(400,16443220020),(401,11074183220),(402,9002857882567748780084),(404,67405658192317795200655400),(405,33853723433387551487336489),(409,9187564044321932738600),(410,72544072541029185182908548),(411,4612100385330925314080),(412,4868335444996472794894335831359633),(415,12953509940),(416,12282306612),(417,136903963369668),(421,12953395252),(422,8892371100950639263949),(423,111225640025575107747749925),(425,105565331456053),(426,11807303351597028188189),(427,136351657033781),(429,13245325257006199382081),(431,1396149423549374486),(433,864796144500588702),(434,5111781310923557698072105477972113),(435,103915459944500),(436,1396151622304178198),(437,76473634987712128990503090),(438,16711606324),(439,136904097587335),(440,9113547359708362563741),(443,16712114228),(447,933444573017660715312148398109),(456,123709488029855),(457,262462633392378466706752110620),(459,136902150586440),(460,1139516821281816738),(461,851275997957562420),(462,16980549684),(463,7932955736241568268423),(464,85771907293237),(465,139101174472756),(466,9445872497405053116589),(468,2007092),(469,139100905906228),(470,139100905775156),(471,633901773675301922482066571421),(472,11806479219254303727645),(473,9298023808194401632309),(474,16443547700),(477,134698496884788),(480,19647258425752038678978582),(482,11363757328498919055401),(486,32040039443471537736613919),(490,262462633466165444101101944862),(491,963856087936049173),(492,11363685274753373151252),(493,77380587552798587014054061),(495,1139514621251829812),(496,981897979001733253),(497,11474370266987869290534),(499,8080394567646874599564),(501,139102315061300),(503,114859316620755654112813076),(504,16912449657),(505,37782658519626953905217568),(506,614092011044941602134019964980),(507,68916889231285581740482612),(509,11363757363134139375652),(511,1391681011918348348),(512,111225344864159681416273961),(513,1612350795985772611),(514,15302025268),(515,216060880781411),(516,887298196832829572),(517,896305396087570564),(518,950348591616016516),(519,756686660007526440),(521,633898146602654646518383493313),(523,1459208065542299652),(525,4611978784842451255318),(526,67705675564995267879510064),(528,125358017388676),(530,13208377720165357969481),(531,9445872513898734166068),(533,12027664488512367419398),(534,120960373006388),(535,943345372842998735326683996233),(536,76473745654667421699866677),(537,9445872508950931677236),(538,140754468184116),(539,126457663250566),(541,11363649242107861958661),(546,11363757365882650009629),(547,1567320846489067548),(548,1396163717603188789),(550,111225344864159680946511889),(551,15053020595190753755202),(553,923326993851793540),(555,1085491220019945617),(556,932334193106534532),(558,1013428127618293917),(559,986377388634980484),(560,279807395833728110513388732462),(561,4612194981816908087344),(563,896305396288897076),(564,864795044049289269),(566,14020088513050675093573),(567,3969690555134157295794631275832246199942234148),(569,16107044961),(571,1153045214564819104),(572,9445872508401713160401),(576,4612172442924828983328),(577,2854839792045954074922703708873042622504157237),(578,126038633730647414276530217),(582,13577312602189103489072),(584,210015110160455),(587,1139536065151377461),(588,77380587539285588571701301),(589,68010194853064910488985750),(592,69219120686195286482141236),(593,702644564997996597),(595,9335065929421161644085),(596,14765154356),(598,1720497661054296119),(599,12885696576),(600,74357424422003927749869702),(601,120960373522484),(604,34156139369260885760835601),(614,10920940922624901677063),(615,1801489334743490578),(620,73752887657631685001904181),(621,9002934453658025254965),(622,1080950232232017972),(625,14765555860),(629,76472859846120726573711412),(632,1117020816129425449),(633,1031445275376517253),(635,122060220711062),(638,1032479776160504647003449081901),(639,1139548160517578940),(640,2251609938311388875172779078991902),(648,1612350795918647366),(651,1860053723897454686),(652,1801492083522560018),(653,14362288200),(654,8523427206779433664659),(655,126035128849273409461723177),(656,6004187518583481351833409825325064),(657,1441214007528095761),(658,9224385467181551575197),(659,63473172362402495258932434535149191198),(660,76473561187221734990135458),(661,1139547610023608468),(662,711654507393851420),(671,11363464594522804396052),(672,16644833400),(675,131956228079773),(676,139103053725782),(678,1139531116677685405),(685,51509734935509093791522633484526206980),(688,9445872513899338244253),(692,111225344855152481960271920),(693,277331515939669825596911108140),(697,604183655691543966058634330176),(712,89464348029149190027550728),(713,139103322169492),(714,127008022913159),(717,15301640289),(723,8117513251718782230676),(732,136903963369620),(740,1153060608466002139),(746,1062977070777794724),(749,51509734935509093791522631834990166022),(754,633901471333126026386197807215),(756,140754468610253),(757,131407277514886),(759,16711688244),(764,131951194325124),(765,4058747622507218919465),(775,126459139006569),(800,9076622340864584368191),(801,1026874047126208553),(802,1121520016367845533),(803,210014103412795),(806,13134604256868827963460),(808,609131486839735665730242666549),(809,15436669071),(811,257522660409538627833044402184),(814,12885614656),(821,13429788193594314162220),(822,33615920458638984961565922998374854480223581601833),(830,1000352269977598010409617891360),(833,626473226597592412882832957588),(834,5755821039748016152607),(838,4169419059958408093725),(839,108203030288100962167283753),(844,115465919294318281243648078),(847,10603995166),(850,131407076245678),(856,9335137994716412084412),(857,14056927926662725967904),(864,14020088509751603486811),(865,1711436585125765173),(867,136902150258742),(870,126458199482470),(871,1753185),(876,1720437186975457367),(880,287236245327382478658266857508),(881,7932955736241568268438),(885,9076901592632542290126),(893,1130507972356915350),(898,32038858784290777862602780),(919,139103053660256),(923,1139547611500151004),(924,2150158270771006118243477641109550),(925,14362869824),(931,14020088509751603200059),(933,108202698242201285311119367),(934,1139547611433148648),(938,138555311210682),(941,117658347823127),(944,1711436585126035516),(946,14020088505352482988085),(949,35061247115800046077214740),(950,126035128889807458127020068),(953,1720443784716410974),(955,1153060608667254972),(957,3383607),(975,1751936540138848260),(976,170427993604127),(977,1751958533056086060),(978,1787965337157812228),(980,1823994134176776196),(981,3318039),(982,1842008532686258180),(985,299616552193046381218226233373),(986,1769972931565568044),(987,3514653),(988,3547445),(989,8117513251718782230661),(990,262472305979671133941301526556),(991,139103322128580),(992,1121518367771648162),(993,3481873),(994,1121531563320582337),(995,108206203155103788065808425),(996,1153060609606779068),(999,3449113),(1000,3514649),(1001,3547417),(1002,1121513960731230248),(1003,123160269267102),(1004,1072091135268264128056886992937),(1005,3416349),(1006,36876296250373396186456102),(1007,262470492037476332793191841836),(1008,3383583),(1010,1013431975908974737),(1012,3252517),(1013,111225344864161882050388047),(1014,3186983),(1016,3252519),(1019,3449129),(1020,3481897),(1021,3547433),(1022,1787965338030366724),(1023,1787978535861379090),(1024,1783483730447679532),(1025,224307217989731),(1026,1819512527466643500),(1027,1842030525603495980),(1028,15385134060406556999730),(1030,15938536382617843548210),(1032,72845455256526777952116878),(1036,9445872508401713160352),(1039,3137847),(1042,3547447),(1044,11363649248705133256724),(1051,3547457),(1052,1153060606586691772),(1054,3252551),(1055,3318085),(1056,9335174030108284944436),(1058,287230501269325153310246961172),(1059,3318087),(1060,1612420614974136387),(1061,8523395679379461947524),(1062,15053034108739421585474),(1063,262470492037476332793527459884),(1066,3285353),(1067,1139543212715417788),(1068,3318109),(1069,756685010740740136),(1070,1116972980930379873),(1071,80273342496840),(1072,7261830578286269596025549368918022),(1073,1396180210076278806),(1075,1139534415481462938),(1076,80273342496881),(1077,67103316016394208050987140),(1079,864771401797632064),(1081,1108007568553951367),(1083,1134987379439861884),(1087,963850593599782998),(1088,819735405523927094),(1090,3416421),(1091,3449189),(1092,262474118076930293647676858374),(1093,131956831363177),(1097,3449191),(1098,3481959),(1102,1035908187637710950),(1103,933444573054567718107344601165),(1104,2515296122367639844610651296153604),(1106,20771641883031961537770422966644359228),(1107,1008886589873487968),(1111,4612194981816907989030),(1112,3481969),(1113,57126209611331801958563872),(1116,657604719426961424),(1117,140754468872411),(1118,175926223011871),(1120,134155116716180),(1123,209465086214248),(1127,36574286156377732552196128),(1130,125908846616709),(1131,1139536064412975204),(1133,74357424376962979915284614),(1134,15790975927630359339028),(1137,36574286156377731746758687),(1141,37783101291024319842279472),(1144,9187577559522687508649),(1149,15435874391),(1150,125352446599209),(1156,1819512527936544812),(1159,544994935452770372),(1161,8117513236325418041405),(1162,1616859344019447902),(1164,67103463518288104782012558),(1167,1441187618040913952),(1175,15237519568823499931710),(1179,1108003716772405311),(1181,126035128867289459990233148),(1184,136904097587350),(1185,711649014467035166),(1198,9187491976835109216406),(1204,1085469776657268881),(1205,1117012568181407864),(1206,1261090910939283464),(1207,127008492937366),(1208,118210789040263),(1212,13208377720165559099433),(1215,170427993702431),(1217,4169428086949476229161),(1218,34155954856761063452778527),(1219,13208422760010325221414),(1220,14020088513049668231213),(1221,16644751480),(1224,1616852743728062486),(1226,35063018219430295808540720),(1230,4612194980714644938793),(1236,111225787599515054718165033),(1237,15237519568823500128294),(1242,34155954888307702462160927),(1244,11806479192864413949969),(1245,9445746393866841890961),(1247,37783396443427599787745302),(1249,1121528813736173783),(1250,11806208975238779297813),(1252,767611684168060962188527058950),(1253,1117016417478754424),(1254,37783433323410446352719904),(1256,1121522765482082451),(1257,4169428084750654242847),(1264,11437445232199360487465),(1276,36574286196931570010931217),(1281,1139547611030364308),(1287,4464580473187998277652),(1288,115466288269738199998799927),(1289,36574286156377732686512160),(1290,36573843258872980180303901),(1291,114852565098911131977130029),(1294,36574286156377732552065055),(1296,1116972980930379896),(1297,37783212016539602115731488),(1298,563016480854663218),(1319,945862663575195233759448121438),(1325,869283245211238428),(1335,1720442135247331383),(1337,6004316231099598000573751083728900),(1339,8301967182756440096913),(1343,11474167580812160262173),(1344,626473226892776309469433274421),(1345,210015110283326),(1346,1720443783440949279),(1349,5829734130576785858613),(1350,3416445),(1352,1720442135448969278),(1353,9335137992517186986129),(1354,93091014645392451370721300),(1356,1720545488266518559),(1358,1711436585662906428),(1359,1153060608667254932),(1360,1396149973036736534),(1361,8855464076159304409142),(1362,1139547610292166804),(1363,3383679),(1366,1387177408264028189),(1368,1157564209166024768),(1369,1157562001754161216),(1370,1153060609405583580),(1371,963857187447513105),(1372,869299742987010207),(1373,1139547610292166844),(1374,210564597842024),(1375,9150310206077084893214),(1376,3121473),(1377,2150173131189928875084353894891550),(1379,140754200477928),(1380,4316961487351297048608),(1381,4501428928088392564768),(1384,8597047495454515265576),(1385,3137895),(1386,36876296250373398803701807),(1387,14130642861308592652320),(1388,210015110414430),(1391,210015110414398),(1393,1720442134173589559),(1394,1720443783441031223),(1396,562997786539589663),(1397,309521886228302928163606331430),(1398,2629943),(1399,1441187618577842208),(1401,11363739315200122454036),(1404,210014103388211),(1405,626471413245774516029014679720),(1408,77380587570808036982833302),(1409,125352446664809),(1410,13134545706772720951337),(1411,125358352932996),(1412,125358687854692),(1413,8117414157133615865989),(1414,1720437186975481918),(1415,9445872510598387048596),(1416,563003283292438557),(1417,3416373),(1418,9445872508950931939516),(1419,1441214007528054801),(1420,4058707070319363227680),(1421,279804976653788186213557207060),(1422,3991983132392807325053002493891056829720805420),(1423,76473782561672966145056988),(1425,3449209),(1426,1026920778719633462),(1427,1121522766153736407),(1428,9445818456959444811983),(1429,563016480854868028),(1430,3383655),(1432,4501500985682296234013),(1433,210013029646387),(1434,31133566412668951580811305),(1435,1108009218089869447),(1437,139103322013844),(1438,8449613206687204286623),(1439,1153060608667254963),(1440,4612231017761222754396),(1441,37783101291024319976439840),(1442,1040445326731427912),(1443,114859316620751259287593005),(1444,1022569606016082725675769102377),(1446,10920940888539839766533),(1447,5131994375935777747448446611333268),(1448,11400650854583918886972),(1449,309521886338902304169849552916),(1451,1396151622304153638),(1452,232751467765222564116929134614),(1453,2398346975799809458208),(1454,37783211921949166332772384),(1455,1337602078234935316),(1456,135254830145734),(1458,74357940935341591244529842),(1460,131956697145449),(1461,1080982120351064196),(1462,11363487112520941248532),(1465,1720437186371239983),(1470,11363716799950899028004),(1471,15385147574505182167100),(1472,1153045214430617760),(1473,1396149973036736550),(1474,62871706505693199774892168),(1475,13208765033582005379170),(1476,12214526006),(1477,37783101313557161721536541),(1478,1396151622304178214),(1480,107598124629397786098835497),(1481,1860055371889434655),(1482,1153058410315186405),(1483,1896033036785582088),(1485,287221736446443471758726266900),(1486,36876406930837838443765798),(1487,72846082454832482526281868),(1489,77380587498737247328641172),(1490,37783433354935644281241632),(1492,7748821399743472791143216371433527),(1493,6973432271944817221673),(1494,549700692145365843257385468049),(1495,1080989263283986504),(1496,9076811512392852275335),(1498,1040449725516660871),(1499,4612231011163213062175),(1500,122060220457095),(1501,122060220211335),(1502,1040455223410417811),(1503,9335065931074389024913),(1504,170982246301758),(1506,77380587539285585618550941),(1507,11437445230550092947487),(1508,105563586043937),(1509,108202919607636519910367311),(1510,16912449633),(1511,11806479192865823260701),(1512,76473819441644812828483746),(1514,37783211921949166198513696),(1515,8302025743298779676831),(1516,1396151622304055327),(1517,1121513960731312182),(1518,100066162040855),(1520,1396146124611698710),(1521,9334903781686459678748),(1522,134154512211989),(1524,1044961022799282309),(1525,37782326356633689086279712),(1527,89464237222577360865640456),(1528,8117414157133750182035),(1529,15385147558008749203492),(1530,126451958226985),(1531,10920927395334150496294),(1534,34156213156235533949059120),(1535,8080520668986331078804),(1536,1396198901304148006),(1537,15089733919010300411908),(1539,135254830145686),(1540,8523395679379462021252),(1541,14020088513050473570349),(1542,1441187618913329169),(1543,7084252354570109820981),(1547,8302025743298712887456),(1548,134154848600212),(1549,1441220604597764125),(1550,3137893),(1551,1441240395807178812),(1552,131956831232041),(1553,9445818456959310487711),(1554,33854018585804027250196524),(1555,10920940906132697063462),(1557,1720442135448969310),(1558,262472003526792244406432153644),(1559,5132068673496882661476436662591620),(1560,108202919607636518030991401),(1563,13171538285660035973180),(1564,1040455223410835663),(1565,1108009218089869510),(1567,118210789040275),(1568,74961592138865116760277112),(1569,2150190453584585897409895756611588),(1570,1013429776952729733),(1571,9664012297),(1573,7748182557097831983063236356874284),(1576,115465624150917801633890374),(1577,9445818456959444705440),(1578,9445746393866707402911),(1579,9445818456958974943392),(1581,9445746396066401747101),(1583,9003096605238333579460),(1584,13208377720715449483302),(1587,93091567993669817861308421),(1588,74356280566225577106915463),(1589,1139547611097530583),(1591,16643981409),(1592,66497856797758229383905413),(1593,9187491980684071280797),(1594,4259612494375747470105333765986047986839797804),(1595,16643981399),(1596,1787965339640979460),(1597,1153045214429700129),(1598,9335174032859748630600),(1601,10920936402533539455012),(1602,562997786539687967),(1603,9297978754048064987190),(1604,9298194926832661831741),(1605,1134992872836702269),(1606,131949516365865),(1607,15034138720),(1608,421967749342159459622661963987299036446724),(1609,1720443782971244575),(1611,140754200363223),(1612,11275083816),(1616,11806425149670160670752),(1617,111225344864159682557190192),(1618,170428463505427),(1619,1117018059497611305),(1620,108313439338637),(1621,1720513060794449982),(1622,108202698242201285109932073),(1623,108202698242202934377373737),(1625,1693422187489140777),(1626,148380726276937133354443399985792811409452),(1629,1008926177124515936),(1630,74961333834901890245099640),(1632,2031713),(1634,31133566403653505653219348),(1635,13577871053491706593360),(1637,1657386792460812368),(1639,1396149973036711967),(1640,13208364209916566986790),(1641,115758115495227372037423126),(1643,549495783079452719),(1645,1711436585461653564),(1647,122060220588179),(1650,14020088509750529458235),(1652,1711436585461653596),(1654,9150553421901131186296),(1655,210014908588079),(1657,9076766473646994022559),(1658,36876406930837838443765801),(1660,123708816654469),(1661,107598678076773038438522948),(1662,13909394532861196697679),(1663,9335174022963003924637),(1665,1441220604597854240),(1667,11806479192865621934111),(1668,9003038048546163638420),(1669,10920940921525859852293),(1671,118207567093831),(1672,1026940575633998021),(1673,210014103388219),(1674,1396146124410372127),(1675,72845418376549429549342860),(1677,2271899778577775274351287710793772),(1678,1026926829791813737),(1679,15436906723),(1681,981902380337037398),(1682,257511175503540295367743766536),(1685,170982246170686),(1686,74357129229057802106028178),(1687,14020088509750731038780),(1688,255035295425001063863829135382),(1689,19647258425752038611853334),(1690,9187564039927376380049),(1693,563003283426557983),(1694,1099003667498041476),(1696,89464237222577361335427080),(1698,131951932645510),(1699,1035947774888738918),(1700,2941239),(1701,1616826354777866278),(1702,309521886338974364513270726688),(1705,2109625634075198725154377962881032),(1706,31133566412661804285370376),(1707,1400637077774827528),(1711,563016480854884414),(1712,72845455265533977341075596),(1713,14362091606),(1717,4464634540573453582367),(1718,1396151622304178207),(1719,130307430326404),(1720,7261909808262209505806627541467208),(1722,13134969046239419998249),(1725,138555311210687),(1726,309520072839564499570479824976),(1727,9076870068535266394247),(1728,134155183825043),(1729,9445872513900143747292),(1730,562980193548099613),(1731,981897982156013608),(1732,557131354289632110836292427817),(1733,107603142224867673168977988),(1734,9076834030390988685446),(1735,9076811512392852299911),(1737,623990695655919133978085867574),(1739,74357461301979076927676551),(1742,135254360244374),(1747,36876406948852789460844624),(1748,136895036653622),(1749,134155184300228),(1750,1153060608667295932),(1751,1139547611097391273),(1752,11437445226701668032534),(1755,4612231017761222754364),(1756,11437445230550093045801),(1757,1396151622304153622),(1758,4612194980714980483113),(1759,1720443784716410942),(1760,15436030054),(1761,134155184259205),(1762,136903963328645),(1763,11806208971389683367967),(1764,4612231013362907389981),(1766,4612194981816908103728),(1767,1387137825576951828),(1768,63473172402018691619650015179443634207),(1770,68009715161149554038136982),(1771,134154513129620),(1772,2150190453584401461496005454520324),(1773,139103322169540),(1774,1121522765952377038),(1776,139103322169477),(1778,228706539700328),(1779,1153060608667033757),(1780,175926222913567),(1784,139103322128532),(1787,1108003719927685270),(1791,9445746389465640984721),(1793,1139547609352085652),(1796,206716307046501),(1797,1945623766286172220),(1799,170427993727007),(1800,19647332235249081641074710),(1802,4990027413439234782682563431899199),(1803,1720442135448633391),(1804,13577312604388730609711),(1805,9335137996365948010660),(1806,9150409306713055330424),(1809,15033098312),(1811,9187577559523157352663),(1814,1139543212782297220),(1815,1616828004045307942),(1816,74357830281905344559308966),(1817,9150598491985956544632),(1818,11363757332347545362452),(1819,93091568047714663261249556),(1821,138003609215111),(1822,9150598490336890331256),(1823,1441187619047702557),(1825,11363739317949035880468),(1831,9150598493085333971064),(1832,9335178533710396661980),(1833,1441187618913443888),(1836,77380587539282836839481501),(1838,3023169),(1839,79169669570593),(1840,11437445244293988393001),(1841,1873531533537984534),(1843,108203030288100962167349295),(1845,1720442132025958439),(1848,74959267587872811111186552),(1851,1616854395545960510),(1852,51181200588555842052574401777100816388),(1853,9335169517714511872120),(1854,14093821435703147896863),(1857,3984960646211910934569),(1859,419247152002633912475140212972383449022470),(1863,9150666049822886010953),(1867,119860593524808),(1870,3468280652822214918176),(1871,1008892084880941089),(1872,279807698323486957053413761044),(1873,2150098845719558045365482201071620),(1874,819741997962616886),(1875,563016481458937918),(1876,77379554490089513927573649),(1878,945894393044345653132953894950),(1879,117660630065216),(1881,9445746396616425996447),(1883,124809201172684),(1884,1396198901975277621),(1888,1000289707808124493122297569312),(1889,51177428023221085793878941840464576518),(1891,1139547611433074913),(1896,11363716799951167463444),(1898,2031703),(1901,1835095),(1902,981897982156251268),(1903,125908712800453),(1908,1396146124611772457),(1913,62870046294216368882516103),(1915,1139536065151516876),(1916,257509664014224383754369138696),(1918,1139543212379906212),(1921,136349106503689),(1922,77380587593335930254500013),(1926,1153060607593316540),(1928,1607818055877165076),(1929,77380587570808035237699741),(1931,1139548709736685772),(1934,131956831748201),(1935,11275001896),(1936,1080990367291875392),(1937,37056449636267300702109819199862964360),(1940,77380587629368027419279580),(1941,134705074331846),(1943,1153060607929049303),(1944,139103321989303),(1946,14362632313),(1947,14362288214),(1948,16644751446),(1950,37781330218940160975044630),(1954,1720442135448510495),(1955,1035947775090065607),(1956,1108005919286091926),(1959,819742003734659205),(1960,7932987261437885997188),(1961,37782326356633689086230550),(1962,2535563672459985595237813312790574),(1965,73752924618707915652055245),(1966,8449622215535994978376),(1969,122060220711091),(1970,74357129229031411410845828),(1971,37783101282017120587538480),(1972,436884901539864605),(1975,96718677764131257546350633),(1976,500914421643819640010504582637496452988972),(1977,37783101291024319976538153),(1978,136903627669652),(1981,1121528813937500375),(1984,563016481257619518),(1985,269902968640626434001976442908),(1988,18445188631978360631351094354817597470),(1990,126457864577158),(1991,4612194981816908365865),(1992,210014103363639),(1996,1720497661591560295),(1998,1116972980930379849),(2001,1153054010859167904),(2002,1387177408263913501),(2005,562985691240636445),(2011,37783211921949166198325279),(2012,37783101282033065653624863),(2014,136904097587398),(2015,37783211921949164319268893),(2017,4612194981816908169281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695528 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x375448084b91471 0x4140dc85db05a6 0xf2c4a380f901fa 0x2e0c68a832f076e) (w 0xbc45028977147e 0x9be1d387770cb2 0x9bc06480db1745 0x19ec5218d230c1a)) (q (w 0x3a0c51d814f1cb2 0x1ddc3ba86590e9e 0x82c2f789770abe 0xd444d083e517b6) (w 0x1c743c5802d147a 0x2c3c1eb40c9874e 0x1c743c585ef01b6 0x1734377873e829f))) (q (q (w 0x1c74137c7770eea 0x331451d85490f16 0x2f6c2f782f1029e 0x10441a889a107ca) (w 0x3182169c02d147a 0xb4c1b983130da6 0x15242188a430c1a 0x20744108b13112a)) (q (w 0x53c6628a3b0416 0xf945ed85ef05e2 0x28f420883511342 0x1dc2ad42d3805a) (w 0xe2e11a8237057a 0x176c18788150ff2 0x281451f83730796 0xcbc08280fd1706)))) (q (q (q (w 0x290c306820b05a6 0x53c6628a3b0862 0xf945ed85ef05e2 0x26840168a3d0822) (w 0x1c743c5826f06a2 0x10440a78cc51476 0xd444d085ef05e2 0xf945ed802d147a)) (q (w 0xf2c2ed414f8a92 0x8e1b9802284df 0x1a2c2f186d30626 0x15241228a430c1a) (w 0x28ec064892507ae 0x20840278b13112a 0x82c2f782f1103a 0xd444d083e517b6))) (q (q (w 0x53c3c5802d147a 0xf5c011830e809f 0x176c0a780c9124a 0x28fc07e8b830796) (w 0x13c1978105140a 0x268410585ef05e2 0x2f6c0168a3d06a2 0x18341c5402387ca)) (q (w 0x20543fc8c83072e 0x3f408285db0046 0x13c5c1832f0796 0x17bc1788a05147e) (w 0x26841f28bdb0416 0x8e0168a3d06a2 0xacc03b83cb1921 0x183411a8237057a))))) (q (q (q (q (w 0x281451f8c83072e 0x3f45c188150ff2 0xbc4407877b065e 0xd444d0820b0bde) (w 0xf945ed802d147a 0xcbc07e810504de 0x28fc407877b1706 0x82c2f782f1140a)) (q (w 0xd444d083e517b6 0x290a027c02d147a 0x39c64840c98f8a 0x3ba413783cb062a) (w 0x3f410582f11706 0x2f943b1414f820a 0x19641b982358626 0x77c15685d307fa))) (q (q (w 0x2a343fc8c830472 0x1d0c0a7881d1042 0x32437886f3039e 0x25dc51f87150c6e) (w 0xf14387820b140a 0x28f43098a430f2a 0x26841cb8081005a 0x24943ad81b906a2)) (q (w 0x8c523804f155a 0xf945ed85ef05e2 0xfec5a487f28193 0x82c51d817f17ee) (w 0x268417883c50e1e 0x8d63878234839f 0x34d455c8ab71201 0x65451c83fd0aa6)))) (q (q (q (w 0xdcc186812f0a16 0x1d0c32c8673046a 0x25dc37886f30ba6 0x1c543ca8aad124a) (w 0x20745468a430c6e 0x8e41568c8303be 0x184c04088210ff2 0xbc419788230fa2)) (q (w 0x13c0e780c90416 0xf945ed8023148e 0xe5c2f7802d147a 0x73c3e283511342) (w 0xb451e8a43072e 0x291c1f28bdb009e 0x3262f783510046 0x28e42a98f9918e5))) (q (q (w 0x13c55689250a16 0x23b40648023148e 0x17bc178832f104a 0x26841f28bdb0416) (w 0x289c0168a3d06a2 0x24942a98094839f 0x8c523804f155a 0xf945ed85ef05e2)) (q (w 0x1594171801a812b 0x1e5c639857d1702 0x235443f850b1472 0x6e451380951b02) (w 0x2ab449281cf0eb6 0xbc40118a47009e 0x18341f28bdb0bde 0x26840168a3d0192)))))) (q (q (q (q (q (w 0x319a04ac71506a2 0x1dec0a741b981ce 0x28fc09082370fe6 0x18341e2820b140a) (w 0x26840168a3d0192 0x291c387831506a2 0x17bc178804f0046 0x8e0e783e517b6)) (q (w 0xd44011809502fd 0x1c4c79440238bde 0x2567c88c90809f 0x32616384b717f9) (w 0x23c2d489010aca 0x142c2af8a3908f2 0x16fc3888149124a 0xf0c345860b0d4e))) (q (q (w 0x2c32090c0c7148e 0x16cc2b284ab062e 0x2cc20a4c68b0b5a 0x5943b589250da2) (w 0x2ad432c8149032a 0xdcc1a9863b158e 0xc9c5528abb01b6 0x291c2a883c30d16)) (q (w 0x182c15489ef018e 0x28e44f781211476 0x291c51c82a90f12 0x1ce20a4c9ef018e) (w 0x1abc360835d19de 0x23145468db719fa 0x2b647c088cb1162 0x1cd444f88c3154e)))) (q (q (q (w 0x1eca0a7c7430e0e 0xc64418417f8e16 0x1c8412c41cf9942 0x15fc4e5423589a2) (w 0x9161058bea846f 0x2552137c65b029d 0x6fc5eb42b382c6 0x1cd418c88c485a7)) (q (w 0x3742171c0e5071e 0x2b0a186c2f70e86 0x3e221aec53b0a2a 0x3e046af838b8a6a) (w 0x14ec59543959656 0x17e21cac389072a 0x82c4df43c5827a 0x37847168dda87fb))) (q (q (w 0xe444f3443190ae 0x11e652a8957148e 0x3cc449f83911d5d 0x2e0441c8edc896f) (w 0x6fc1cc87911e5e 0x273c6ed85511bc2 0x12dc4eb893d12c6 0x293c3108abc896f)) (q (w 0x14a4270847d14a2 0x13e43978cbb0aca 0x1cc41cc8df71e92 0xcfc385871d09a2) (w 0x27644bd8a29022e 0x12dc51c89f11292 0xf3c14a850908f2 0xa1614283c707a6))))) (q (q (q (q (w 0x376c6fb82711dbd 0x143c4f6429589a2 0x12de01689fd0733 0x309225cc0fd1391) (w 0x1be41fb45498aee 0xeb4079855f0d06 0xbc41c18e1087ef 0x384436d8b308ab7)) (q (w 0xf0c4c145678786 0x15d601189ee8adf 0xe1449281d7148d 0x36fa0ebc3730706) (w 0x8c52240cf819e 0x1b6c71789868b17 0x261a2c7c3c30fba 0x165e41087dd112a))) (q (q (w 0x16d61e18b8d0d16 0x16f610583c30fb9 0x36e22e5c5ef13dd 0x1d722cbc20b0b2e) (w 0x1a3c0e645d98db6 0xc4c0f081e50dbe 0x5dc09741cd861e 0x2f743ad89d68bb7)) (q (w 0x135426980ba8bdb 0x134e02d833c8177 0x73a26ac06918d1 0x81c74341cf870a) (w 0x237c2f387b9041a 0x1d0c18c875f1122 0x81e1c7870f0d16 0x83662b8fa31b0d)))) (q (q (q (w 0x17c62b885770f79 0x267a2fac6e50dd5 0x161419445f78a1e 0x17f63858e368653) (w 0x454087812d0479 0x13447de84fb0b0e 0x8f62fb89af0e52 0x328c47982ad017d)) (q (w 0x144459688ab089a 0x18140ce89990d16 0x2282226c02d134e 0x20a40f685c505ea) (w 0x1c4440788830626 0x265c1db84d483db 0x7b45538ae30f06 0x1dc41b9831f0e82))) (q (q (w 0x26b43c38b3f0eee 0x269430285b7089a 0x11fc76f847508fa 0x12c02f80db0822) (w 0x10dc2328dd709c2 0x161c19489a3025a 0x266c2b285810b0a 0x6744cc89a70e2e)) (q (w 0x267c3ab872909a2 0xb411e86530846 0x182096c5f7135e 0x256c09687c10aa2) (w 0x46a030c5f7135e 0x37dc0088f6906da 0x380c6848d3d122e 0x13440ce89990e2e))))))) (q (q (q (q (q (q (w 0x18dc03089390e52 0x26bc3c388bb18d6 0x3da448b412d8bee 0x6744cc82dd081e) (w 0x39f20f6c5f7135e 0x14c44d684b515ae 0x15b40f685b9025a 0x266401689a7034a)) (q (w 0x24e42fb89af033a 0x2742030c99f00c2 0xb74207885b0946 0x1344016852b1bc2) (w 0x268a096c5f7135e 0x9da030c12d00c2 0x32644d1827b1b1e 0x26bc39484d10e2e))) (q (q (w 0x268a096c0610bee 0x4b431f8ec70a16 0x17dc4d78729005a 0x594253412d933e) (w 0x10c418381a5863e 0x22ec69e8c991346 0x4b43c38c6b0c6e 0x17dc4d784d10e2e)) (q (w 0x186030800f002e 0x2d744d6870d0665 0xe4449c83c90356 0x269c0d48f53132e) (w 0x3e44d88999005a 0x14c439484d109f2 0x1f042a9813b122e 0x67464c89a312b6)))) (q (q (q (w 0x4b603085f7135e 0x1e4c41b8c1f0419 0x2a0c31f830111da 0xf242bd82771a12) (w 0x15942c0857f1272 0x6744cc8717025a 0x32644d189b109a2 0x17dc4d7802d00c2)) (q (w 0x269418080ce825b 0x24e413b8d090792 0x269c2c0857f0af6 0x13440ce8999005a) (w 0x4b471389ad1362 0x1c5c0308c991346 0x265a0f6c5f7135e 0x6ac59889390722))) (q (q (w 0x1f042a989170276 0x2b1c4d6830503da 0x268c3a1812d1c4e 0x1ca40308c991362) (w 0xb44d3871712b6 0x17dc4d7819d1332 0x18478f89a080c3 0x15602a821280c3)) (q (w 0xc72096c3751da1 0xf1c5b9413b8f0e 0x234077816e833b 0x8361308b7c83db) (w 0x346c2b584930c8d 0x1b5c4218d70847b 0x98668987810f6a 0x9de6778287130d))))) (q (q (q (q (w 0x2a82143c02d164d 0x1dda028cb8300a2 0x2c5216ec78d075a 0x447a743018aaa) (w 0xfe455d82a88023 0x15445c0857f060b 0x128c27b43078f22 0x16a424a83051bc2)) (q (w 0x15445c081c5060e 0xfe43ba43058f22 0xc1477b83078df2 0x15445c0871d08a2) (w 0xc1c27243058f22 0x154438e8b81060a 0x160c75443058f22 0x2da468e81d2860f))) (q (q (w 0x3cbc7ae8e97063b 0x1e442848a2709a2 0x9cc78e43298bfe 0xca451a802d02f6) (w 0x3541b54329860a 0xb4452140d590ce 0x3442199c5091612 0x376c7978499063a)) (q (w 0x186c31080610666 0x17fc18287910c4e 0x2f44030431d8652 0x187c3b88a7914d2) (w 0x35bc1d286170c0a 0x263c24c896b14be 0x376c6f08c971e5e 0x17fc3c885510e3a)))) (q (q (q (w 0x25ac0168d468667 0xca418e833286d7 0xd4478e4333860a 0x1c45344375805a) (w 0xdd453c8a450c16 0xdd618e83330652 0x184c2aa854506d5 0xb442ff806115f6)) (q (w 0x22ec4b543a58e3a 0x1e4417281d306a2 0xc1418e83750bfe 0x18430f88d685cb) (w 0xccc1ba83a505ca 0xb961828329063a 0x1be43a78edf04b9 0x19bc3588e510dee))) (q (q (w 0xc142c5855104a6 0xaa4283817a84bb 0x25aa12ec58b04ba 0x17ac580431d8af6) (w 0x17a433a81d30d96 0xb544b583a10946 0x14a47978df1074e 0x1c746f084d10862)) (q (w 0xc143c8898f1cf6 0x23c413942d584ba 0x97612e82d50e26 0x5f41d3801f01ed) (w 0x1344218825b1be2 0x10c41fc87911bc2 0xc1412e85091e6e 0x20e41b98a0e82fb)))))) (q (q (q (q (q (w 0x37c479780db0086 0xc143c88ddb09a2 0x142479b817d05ca 0x154441c8f0c84bb) (w 0x126440c42738f22 0x1154139879107f2 0x162a139c17d060a 0x251216ac25d18ee)) (q (w 0x141c1cb8a2d130a 0xfe412a856500c2 0x1dd416a814306a2 0x1c413980430e9e) (w 0x5f418287910b16 0x1c612e871d0aa2 0x1c47978499092d 0x3bda038c3050f22))) (q (q (w 0xe8c6d686750d62 0x1c42a884270df2 0x1c41a541438f22 0x9760fe858a82fb) (w 0x14241298abb18ed 0x1c41d1817d04ba 0x12a45d8840882fb 0x5f46ed8de11072)) (q (w 0x1bbc37c81430302 0xe8c3c88551084e 0x484521414380e2 0x20e478b41218c7a) (w 0x1c742a88f0d0eea 0x13c0908a3c82fb 0x29140168789005e 0x50c2a88a3b13de)))) (q (q (q (w 0x3c8a090c5070a1e 0xf42d985a91846 0x35bc35f86bd1a46 0x2cec54f8ca908fa) (w 0x10d41d5831f1176 0x13c0be83530c7e 0x94c522802d0f12 0x4840a183270aa2)) (q (w 0x9cc2828f3704e7 0x32634580c885ab 0x2e0a172c9150a21 0xf3c3bd8aa71cd6) (w 0x8841ee86e2860b 0x2a9c75643298232 0x3062199c68b165a 0x2f943af40398072))) (q (q (w 0x734621874a86eb 0x1b7c17982f503ca 0x7363098313061e 0x17f21d2c5150af1) (w 0x147a1d3c2f101ca 0x4944c843ab8c3e 0x1fcc4c38aef0a42 0x1a2c19985bd105e)) (q (w 0x28f4521860d0586 0x49611783c3005a 0xfe63998273144d 0x8bc1fc85510275) (w 0x5ec16881208277 0x1d32090c13b00c2 0x4ee09089d70e56 0x4bc07c83630905))))) (q (q (q (q (w 0x11a41eb8195037a 0x2404263808f1a6a 0x2fbc6a082030582 0xdcc24287cd0fea) (w 0x2042a8836d02fa 0x17fc31b8a3b144e 0x3cc403089ef0276 0x4844eb83490e56)) (q (w 0x23e05787870e26 0x2be0a18f3113ad 0xdcc11d8e5d1941 0xb0c0168a3d1576) (w 0x8c4f7808f1486 0x4866b18a3900c2 0x48451d868b1d41 0x290c161802d147a))) (q (q (w 0x36c030802313de 0x358c51c808f1406 0x80c251833c8243 0x1e046138165076e) (w 0x2a9c3fb8a271702 0x28ec3458dc50932 0x1d043a7882f1066 0x2cfc6508b1b0df2)) (q (w 0x19640eb8dad0ee2 0x280c2a880db0242 0xb451e860d0e26 0x27bc0478a430586) (w 0x1e2439580610046 0x4861b68d631472 0x2eb448c8c450219 0x29c12689770b5e)))) (q (q (q (w 0x134c043413b87ba 0x2f406080470456 0x24c2618b3f090e 0x4ec2be80430cf6) (w 0x25dc5e280a707ba 0xc1c395808f005a 0x251c0d489250ab2 0x27bc0d88901033e)) (q (w 0x1e2409081950046 0x10a023cd631472 0x11c14d8045808a 0x24944a38559060e) (w 0x6c40d4819f1202 0x28e43c48121032a 0x8c4f787131ac6 0x82c0924047811e))) (q (q (w 0x8c4f7804713ae 0x23c0168a3d00c2 0x1e02043c02f008f 0x52414b40bd862e) (w 0x21c0118a271ac6 0x28f40478a43008e 0x334c3c14047805a 0x23e16a8a26810f)) (q (w 0x182090c0471e71 0x2edc48d413b83ea 0x352465641499222 0x100419988aa83af) (w 0x7d634583c30416 0x20c436a86db16fd 0x30c2115c3ed1c22 0x1a2c306877315a6)))))))) (q (q (q (q (q (q (q (w 0x2a341ba8e34852f 0xdaa14dc70f1626 0x2d7c6a042d19eb6 0x382451542d583ce) (w 0xc5e3dc8af2860f 0xd8e2c385851975 0x6440c680a11ce1 0xdd62498c2486d7)) (q (w 0xf5e36d8b3314de 0x2b2142c2851c2d 0x34ac55040ad88d6 0x103e0168a3c87f3) (w 0x109e305862114d1 0x2522226c1a90a59 0x45c22ac1b5033e 0x120e0da8e9e88d7))) (q (q (w 0x121e1758509128d 0x240a02ec05d1de5 0xec0554495836a 0xdc5cf84bd0986) (w 0xde05380ef011a 0x3bca046c19f12a9 0x6a449944d38126 0x148628489248a0b)) (q (w 0x6a429083910905 0xb72290c36d0a0a 0xfda16ec5590cee 0xbf416e80f3028e) (w 0x13fa0a3c521032a 0x88402186fb0cf6 0x3cc5ff8b4f1baa 0xb6c0898559075a)))) (q (q (q (w 0x1041e2422187ee 0x137427583f502d6 0x8842ac83ad073a 0x1043c684348083) (w 0xd040ca83e5028e 0x2a4a020c52106da 0x142445c89770b02 0x4c00c8181131e)) (q (w 0x14841b68041003a 0xbac29040418362 0x2eb41b381ec828f 0x174510418186d6) (w 0x24c6b0839b03da 0x29dc71981811c9e 0x17626382fd067a 0x345c0c38e3302d9))) (q (q (w 0xe6c04882e11022 0x5b626383dd05b6 0xdc40498d6104bd 0x28402e8e4f1022) (w 0x7b45108e1d06d6 0x393a02ec16d098e 0x63c0538b9f0126 0x6da0c0c4c70736)) (q (w 0x29dc0548e1d027e 0x131c2ab8e331c9e 0x4f4074816a8153 0x604054805d01d3) (w 0x5aa02ec90d02da 0x29dc00d40a981e6 0xea4274413d8226 0x24c09e8409081a))))) (q (q (q (q (w 0x2a40a080f302de 0x5ba054c0e903da 0x2a416d809101e6 0x103419d87028123) (w 0x3adc1148189003e 0x15f40b080930036 0x29c5cf80370b06 0xe6c16d82d7031e)) (q (w 0x131c17e832106ce 0xdc2a98090806f 0xde0ca85210082 0x17401b85091201) (w 0x6c4290836d032a 0x3cd44c74037828e 0xde1b68147006e 0x37fc01d8eb30089))) (q (q (w 0xdc3cd8521032a 0xde1b683e50082 0xdc486850f11fd 0x28a201bc36d0362) (w 0xdb401dca530a1e 0x115201bc1b5006e 0x2340cf844d090e 0x251201bc36d006e)) (q (w 0xdb44aa80418a1e 0x3d946f08a28808b 0xc0202ec4d110e6 0xb410440918f1a) (w 0x17e44e1824e814f 0x1d5c0538f9c8153 0x3e8a053c85f0812 0x1e340be8593034a)))) (q (q (q (w 0x2a421080a71326 0x774053c4090bf2 0x142c45340a98812 0x2a642f80a901d3) (w 0x3a209ec7310c81 0x3a64b980a91bb6 0x2a4152825310fd 0x263a074c87701d2)) (q (w 0x21dc2fc81d91b5e 0x9cc0bd413f81d2 0xd244408503114e 0x4fc43f8f35131e) (w 0x21dc05482a501d2 0x4fe321806081d3 0x2a425985030e5d 0x3a422c8877081a))) (q (q (w 0x13842af80f6828f 0x51c0b0c71d02ce 0x1034054850912d6 0x3a4229845f08b2) (w 0x58409f414790ee 0x1e1c64b86370c7a 0x17e4074840d10ba 0x21dc0548ddb114e)) (q (w 0x52a074c14710fe 0x45c086413f8b0e 0x51e2c08362821b 0x27420a5c1b10929) (w 0xb46ee4167805a 0x5b607883e082d7 0xd320bdc70f07f5 0xea4004418188a2)))))) (q (q (q (q (q (w 0x61e3868a168013 0x15aa0c4c60d0d1d 0x67c6e3418f8c92 0x6de34b8ad4834b) (w 0x13f20eec6ed09b5 0x192468d41ed8e12 0x87e388821e8413 0x9da0bfc19b02fd)) (q (w 0x1a4c08e419b8516 0x88639082d0823b 0x147a114c2651969 0x18f4030424f858a) (w 0x99631d806084a7 0x182139c63900c1 0x18cc03042778c5e 0xa961a480608517))) (q (q (w 0x182162c35100c1 0xd2c03042d1868a 0xb76173806085b7 0x182167c2cf00c1) (w 0x20c0304085810a 0xb861a080608107 0x18210cc21900c1 0x7dc030421b8436)) (q (w 0xbe017806083ef 0x802030c24900c1 0x8bc0ff4201845e 0x92611782e883ff) (w 0x18fa173c22f06b1 0x8bc1ab42e9845e 0x8be11783528603 0x81a190c64918e9)))) (q (q (q (w 0x4ec2eb42078c1a 0x3da19dc273076a 0x143c5108f750c8a 0x3de26880a910be) (w 0x250c440840b19e5 0x2d747db8bd5126e 0x14c40da838501d2 0xe5c394834310de)) (q (w 0x229c286850b1442 0x1c3c054886901ee 0xe5a07bc4d101d2 0x76c43f43418a0e) (w 0x2884017834581ee 0x28841a2836c8693 0x84298806a8697 0x2a40748f750686))) (q (q (w 0x21bc016889d0416 0xd241a588810bde 0xd1451081db10fe 0x1ae67782ca8043) (w 0xf5a054c1d90041 0xcb419882f70522 0x1d0c1e18a6f030e 0x7661d4832481d3)) (q (w 0x76e538802d14c5 0xaca165c3851c69 0xc72159ca7d070a 0x54010431d8afe) (w 0x315c143801f0036 0xd163c9873308ee 0xd2633884190ba9 0x16606280590181))))) (q (q (q (q (w 0x14f416486610ad1 0x201c3d188711016 0x3c407580a88183 0x3ae32d824e818b) (w 0x27d2127cb8709ed 0x5e43c142c9896e 0xc4c0ac86db02ee 0x941e182cc82ef)) (q (w 0x37c17a8314804b 0xe1428f8de482f3 0x32ca166c61d0e12 0xd2e30e80eb118a) (w 0x252422a81011a61 0xd46078809e869b 0x182c04082c31aa5 0x16ec0fb8be886a7))) (q (q (w 0xe8421b41f784ee 0x2f621abc4511bae 0xd6610581011aae 0x5721b1cdc30945) (w 0x2e2c3a3874503c6 0x1c3432d81330eda 0x20c454682c30c1a 0x6a465088351162)) (q (w 0x108c14b415d8712 0xdbc08a856509f6 0x27c20f1c4d10e52 0x43c45342978bde) (w 0x2a9c57c8cce86cf 0xf4446688c3104a 0x1b445e0886286d7 0xf44080836b0e6a)))) (q (q (q (w 0xa5e14b803a86d7 0xd1c4ec80e11905 0x294c0168a4b03ce 0xb145248a290a1e) (w 0x386514850f14a6 0x276408781c11291 0x139c20f8b6b0042 0x114422d856306a2)) (q (w 0x5ac1b787c11282 0x28e4268871712f6 0x294c0168a4b0a0e 0x1d5c5288a290a1e) (w 0x51c20c828086e3 0x7045568949124e 0xa060168a4b05e2 0x1ee4140834713b1))) (q (q (w 0xdc42b28c2b11da 0x3843e28a510e86 0x292c2838a390e52 0x28a42878a53005a) (w 0xcbc21183e28503 0x37dc2c380f91f7a 0xbc41e882a31292 0x27642e4820b0b2e)) (q (w 0x2acc1a3873f058a 0x134438b828114aa 0x1f14528868b0c16 0x1ca44f8829701c2) (w 0xb452585071472 0x386514850f14a6 0xa0627b86530321 0x2a9c5868d0f125d))))))) (q (q (q (q (q (q (w 0xdc60ca88b2852f 0x20945468aa701d1 0x3a646688c51186 0x8e21cdc29b1039) (w 0xccc22182398fe6 0xb0c1e1820b03ea 0xbdc0f4815e83eb 0x1fec5ab83311906)) (q (w 0xabc15c8897104a 0xf0c2db8d55195a 0x57e10586130102 0x57c52486370691) (w 0x51c08a8d9d0846 0x8424183591292 0x3d4076809f01e6 0x25ec50480db0646))) (q (q (w 0x28e439480e1149a 0x2040168a4b0a0e 0x7a62878a53005e 0x249c24183890489) (w 0x1f9c0f842af81c2 0x106c15c8b4d0f46 0x252422a834d06b2 0xcc441087f9149a)) (q (w 0x4fc01041f18416 0x1fe464181f1021e 0x37dc07c83311042 0x1a5c15788c11976) (w 0x31ac52a87430b7a 0x1ca45248637083e 0x184c04080e10786 0x30640168a4b0416)))) (q (q (q (w 0x14c426883771bae 0x294c2838a390b72 0x51c00841f18a1e 0x34f42118d9d09ea) (w 0x375c0f885bf02be 0xdb44ec802f03d2 0xddc0708a4d1412 0x141c51c84d10e52)) (q (w 0x143c529802d1496 0x39dc288415f9452 0x36744a084230aca 0x7d401741e98e52) (w 0x57c528860b01c2 0x143c529802d1496 0xdb44ec415f9452 0x143c529815f03e3))) (q (q (w 0xb0c698415f9452 0x25042568b9a83eb 0x20bc07c8123154e 0x3841e183ed1c22) (w 0x2522091c15f05e2 0x45c4a442af82c6 0x2a9c1b98a4e8647 0xd363fa87f3090a)) (q (w 0xd66635822f04a5 0x48c40e812706d1 0x29543a183850536 0x57c1f2832706b2) (w 0x141c51c84d101c2 0x28a42878a530e2e 0x51c26284d2824f 0x120c23588db1282))))) (q (q (q (q (w 0x3840ca84550296 0x143c5298729005a 0x28a42838a3909a2 0x3eda0a5c12713b2) (w 0x370c1e2c9490a62 0x30fc6ce8021022e 0x141c51c84d10e52 0x28a42878a530e2e)) (q (w 0xe140a5812713b2 0xf5e0af870f01c2 0x37dc3e081170789 0x25ec1eb8437093a) (w 0x143c5298729005a 0x28a42838a3909a2 0xe140a5812713b2 0xf160af870f01c2))) (q (q (w 0xd5c0728147055d 0xb40af80e1124e 0x1c5c2838a3909a2 0x1594514850f14a6) (w 0x16240988162855f 0x1c5c0af80e11292 0x1594514850f14a6 0xf5e66282a48263)) (q (w 0x106470a8a4905de 0x36c1a188450822 0x4c40a38dd70aba 0x5146fb8565055e) (w 0x3c08c836f12e2 0x57c1c2870f078a 0x28e4268872901c2 0xb452587170a0e)))) (q (q (q (w 0x2764514850f14a6 0xca21e2c14b024e 0xe842c483af167e 0x37dc210847b08fa) (w 0x4641b781611a7a 0x13443948017001e 0x22ec63586370e2e 0x3c401043298f0e)) (q (w 0x1cba1eece03042e 0x104407c83431bee 0x6643e88b91025e 0x39454a8815102e) (w 0x16dc19483dd124e 0x18dc1298a490102 0x52c1e28a5518d6 0x57c4bd812713b2))) (q (q (w 0x28e4268872901c2 0x294c0168a4b0a0e 0x3632093ca290a1e 0x10fc097414b89a2) (w 0x20bc419892f0f9e 0x45c4a483c9117a 0x3941c1812313b2 0x28e40af89270906)) (q (w 0x294430580e10a0e 0x294c0168a4b024e 0x48e07c8a290a1e 0x31c0d5832313b1) (w 0x48c1ee8a55070a 0x1ca4070815f0296 0xb452585071472 0x2944514850f14a6)))))) (q (q (q (q (q (w 0x19444ec4123824e 0x57c08c806980d2 0x141c51c84d10e52 0x49c528868b01c2) (w 0x143c529802d1496 0x25220ccc1231452 0x20941518d6d1e92 0x7a41138a551492)) (q (w 0x3840af83c3018e 0x292c0938a510c16 0x108c2688df7005a 0x294c39481991b3a) (w 0x28a42838a390a1e 0x32415681028647 0x1f5c1e48b190992 0x182c070894908aa))) (q (q (w 0x292c0938a510d16 0x13446fb836f0aca 0x1ca40cc8d9d0ca6 0x294c01685071472) (w 0x48c1d08a290a1e 0x1b6c1eb40c982be 0x3d241518a4905ca 0x10442dc80db0192)) (q (w 0x292c0af81610396 0x5c0938a51005a 0x48c1b78565001e 0x367421184d11bee) (w 0x143c52987290332 0x276451485071472 0x3d2415040178646 0xabc0988a490a8e)))) (q (q (q (w 0x29541c2870f0252 0x6646ce8df7002e 0x2944091836f0aca 0x1ca42688a4b024e) (w 0x141c5298a39005a 0x3840af8a290a1e 0x17e02f8d9c802f 0x1ca401684d111b6)) (q (w 0x32408a83668193 0x40e1e1855a8193 0x17a01cc03d0071 0xe4064405b80b6) (w 0x295202fc0170e2e 0x156c79e892707ba 0x3e44a483c90e66 0x4444ec80e108aa))) (q (q (w 0x16c453805f02ce 0x5c38b80390e52 0x8e200bc03b02be 0x323a01dc60d1356) (w 0x2ea4452405f802e 0xdf476840c98786 0x1dc0f28ef88247 0x183410585b480ef)) (q (w 0x199c0f585c6824f 0xe343338c370e1e 0x86c71841318e1e 0x7c054415f8516) (w 0x151400ac0150036 0x15fc594401b8aaa 0x3c1412486ca803f 0x3cc44ea41618d4a))))) (q (q (q (q (w 0x7fa0ccc14302cf 0x7961ed80498092 0x1b2a0f5c4bb0029 0x12c20ffc4c10cf2) (w 0x3e8c00a421b966e 0x95462b80148473 0x8e2124c1bf18aa 0x52145cc5704b6)) (q (w 0x19f2150c2550b06 0xc9c0028ca50f52 0x24c0528042855f 0x3dc2049c0590186) (w 0x29629985370eb2 0x30e0778c710649 0x3392077c2ff16c9 0xe1403342ff86fa))) (q (q (w 0xefc1dc87b9104a 0xc8e1c287d880cf 0x20e04180850bf1 0x21609d827300c1) (w 0x2a21b3c10f0151 0x4e00e80130032 0x2f8200bc50d002d 0x3c4279401998f2)) (q (w 0x4600884d8803b 0x732033c0670645 0x48c25a89a9014a 0xee61c28c0e814b) (w 0x5e2021c54d0085 0x29bc0ea43bf83de 0x2cca1e2c64f0c96 0x3a8a09ec2ef027a)))) (q (q (q (w 0x1c2c1e187d900a2 0x6b21ebc8251dd2 0x14c08541ad85e6 0xf6e1298c6a80a7) (w 0x33021f0c56507f1 0xa944ea43e387b6 0x28ac0f483c307eb 0x1f5c08a850b145a)) (q (w 0xfde016858d0832 0x19444a2849d0085 0x28b44ea868b0306 0xb41fb82a50a16) (w 0xf7423984d10e52 0x33041f187c10686 0x34ca021c0130a62 0xf8e1c182f10202))) (q (q (w 0x28d21fbcc4113c9 0x1b443b543f9884e 0x52a1fdc3831662 0x16e46e284a30742) (w 0x1026016872909a2 0x10e29880431982 0xbc41e0c1010781 0x1dac28589d48817)) (q (w 0x103615280db036a 0x2b8c20fc29b11c9 0xe1420685b8886f 0x2f3466085310e1e) (w 0x6044b540438086 0x3c4458241818466 0x4e434f440d83ce 0x4c44728c4a887f))))))))) (q (q (q (q (q (q (q (q (w 0x1d0c30385b70a3e 0x142c5008a2d1456 0x15942c385851dbe 0xb41c287c10686) (w 0x14cc660843f0026 0x4c629880430a6e 0x29e221fc5871679 0x187c3128a5f0302)) (q (w 0xb42858a2c8303 0x36c2dc44439982 0xb92228ccc10a62 0x108c2cd8cc50db6) (w 0xb961f2822f12e2 0x1594172843f0d3d 0xb9616189d30822 0xd0c2dc8d4508e6))) (q (q (w 0x114e00985310f82 0x114c22dc5310811 0x110c660804308a2 0x386c02485d08087) (w 0x4f2024cd830dee 0xd6209ec883154e 0xf72221c3dd0652 0x4c22144518652)) (q (w 0x114600984508887 0x10c2c684431799 0x10e1f281311982 0x1022098c63718d5) (w 0x10e66085310086 0x1c4c31b866f0091 0x59421840498f0e 0x110e52485930516)))) (q (q (q (w 0x108406d82d90819 0xd0c2dc8dc50822 0xebc126804909a2 0x110c00987130f0e) (w 0x1c4c1d7824d0092 0x292a024c0130f0e 0x94c64b41a38346 0x68c3c38049049b)) (q (w 0x12744b84049805a 0xba42e4822f0546 0x1072151c02d192e 0x294421f82c30d16) (w 0xa8c2b287891492 0x1f041a185b91a8a 0x4c01681a307ca 0xb0c1a68d408547))) (q (q (w 0x28a4528868b0102 0x371405985651ade 0x1c4c26887c10686 0xb40d186070b7e) (w 0x2922151c2a30026 0x102c4ec42d98166 0x293452882a51d82 0x10fc76384551292)) (q (w 0xd362b2872904ca 0x24240f48b6b00d1 0x2934528868b043e 0x35141a680b305b2) (w 0x1f041a185b91b8a 0xb40d1872909a2 0x216402482a30026 0x10c2988757088e))))) (q (q (q (q (w 0x10fc4a44049829a 0x1c3c1c28a4902c6 0x58c0a940698aca 0x13b403489c302a7) (w 0x68e2b2870f070a 0x17fc0e1807f1209 0x1e4c14587f9145a 0xc3c52588151c4e)) (q (w 0x36c0d181e7081a 0xd0c2dc87170822 0x4c1c2802d0f82 0x27643a1843680ff) (w 0x1c5c2b28e27054a 0x94c1c284d10f82 0x1a203fc07f0026 0xb45258a510252))) (q (q (w 0x1a62b28275070a 0x1594387838502a5 0x68e0b1895282a7 0x68c09481631299) (w 0x1594387838502a6 0x15fc2bd85811dbe 0xd0c2dc80db00d2 0x9d401684ed0f82)) (q (w 0x12413a807f0026 0xa5a024c0430a62 0x1a61e1877b1d72 0x1fe25e84c30029) (w 0xb0c7b988eb1d49 0xa940d5893c8253 0x1a944b481fe82a7 0x11a40b0875104be)))) (q (q (q (w 0x19d42608091163e 0x1c4c0168309002a 0x586009827b0f12 0xa2a024c04908b5) (w 0x164c218878d02ca 0x2b2c23885f08347 0x255404683c9019a 0x1d0c1c28a1f14e2)) (q (w 0xf0c7608e1083ff 0x23407c856505e2 0xc0c5da887313ca 0x2a453c833510b2) (w 0x378410b81a3088e 0x13440a68a710eae 0x1cb4021804914a6 0x108c4da8a5e843f))) (q (q (w 0x25c44aa82950aca 0x1cc41c88b6b1882 0x9ee53c8de109a2 0x2345eb854d177d) (w 0x243433e82a3832a 0x1a41e1882f162e 0x109c534827b13ca 0x29c53c8859043e)) (q (w 0x376c10b81a3088e 0x29c429887571bc2 0x10c5298a35029a 0x1bbc11640a78092) (w 0x130425d896b0436 0x17740ff858108ba 0x29f40218a53029a 0x8b210dc049014e)))))) (q (q (q (q (q (w 0x30246e1816d0dce 0x29a461c81ff0b02 0x13440a685310436 0x29c53e804314a6) (w 0x2ec20ffc0130092 0x8420c89e50e62 0x23546c08dab0536 0x20c432d8a5f0e42)) (q (w 0x6c416385230902 0x29e43cd8063121a 0xf94298874303fe 0xe140218a5309a2) (w 0x8602480a714fa 0x135c13886ef0a49 0x29f438782b280c7 0xf245648162814f))) (q (q (w 0xe0c2b2858112aa 0x7fe49980e50a0a 0x3eac10dc39113c9 0x84499804314a6) (w 0x7c00a421f8092 0xace3c683111e5e 0x13e441980f9172d 0x27944aa8731117a)) (q (w 0x14141c18fab043e 0x10c52981ff01ca 0x124010893309a2 0x2e6c601844e858f) (w 0x255405383c90aee 0xb1c10f807900e6 0x1c3c29a853b146a 0x29c4159807994fa)))) (q (q (q (w 0x3942828383143e 0x294c01081ff1266 0x29e29880490086 0xf8c4f28cdf094d) (w 0xd8c272421f92aa 0x29a434583fa858f 0x129c1c88bbd13ca 0xb6649980e50a0a)) (q (w 0x840ff8933043e 0x29c53c804314a6 0x287c53880790092 0x24cc07285050706) (w 0x27c2010c0490042 0x1261a38043895e 0x292c5248b3513b1 0x4546ce84230a16))) (q (q (w 0x325c21082530fae 0x10c3e283970f2a 0x360420880f70092 0xd0c6e287170812) (w 0x1ca4016853109a2 0x14c43e080210d4e 0x173467f40498026 0x10c3c58de7192e)) (q (w 0x8429883430812 0x29e34580bc80f3 0x2f65898b2d0399 0xa7c56880a513d9) (w 0x1ee444288931162 0x23b447288e711d2 0x104406d85ff1856 0xd0c2dc8c970aca))))) (q (q (q (q (w 0x1e7438787430f82 0x27a44ff89fb13ea 0x8429889f113ee 0x2752052c013005a) (w 0x142c07bca371516 0x3e3c4ed421f887e 0x1c3c012430393ce 0x29ec5338a5d13c6)) (q (w 0x29840f1894a8623 0xc0c1788183198a 0xbc40a843038d16 0xc0c5358a5713ba) (w 0xb41a3821f0622 0xd0c20887c10aca 0x10242dc8d4501b6 0x1e405280130a62))) (q (q (w 0xb1401080e10092 0x1260248079014a 0x2a203cc38d0a7d 0xc4a052cd4509e6) (w 0x20745ac8b1302aa 0xbc4707810107a2 0x1242a040e181ca 0x365c0fb80a88093)) (q (w 0x365a0a8c4d10e5a 0x3cc44f2421f8e5a 0x70455f43038286 0x27944358a69182e) (w 0x31041d0884b09ee 0x14c46e184e5058e 0xc0c53e84d10b1a 0x4c024802113fa)))) (q (q (q (w 0x15ec2bf82348623 0xd3616889e4846b 0x16044aa819701c2 0xc0c53e870f0aca) (w 0x4ba1b1c02113fa 0x1b7c0cb85c50882 0x221c1c88aad12aa 0x23644f287d30f72)) (q (w 0x196c09980d311be 0x1c846038a5f01f2 0x1c3c1b183110dca 0x28d41c780e50e86) (w 0x27f41818a7d1266 0x1392099c0490042 0x1c8411a8c070946 0xfe4747872d03ee))) (q (q (w 0x14c42688a350266 0x3d1a099ca790092 0x7044aa8cbd0a4a 0x21cc71d872d14d2) (w 0x31046a2841913ca 0x1c8400e84e51b56 0x92a0fbc4d114f2 0x1ee45468b470d86)) (q (w 0x21b435688b5115a 0x196c3de853d0d22 0x30e40b68c0886c7 0x144c28a8da714d2) (w 0x3caa0b6c01309a2 0x3c46e180ab182e 0x3d1a055c5ab09a2 0x30246768cbd00c6))))))) (q (q (q (q (q (q (w 0x5b41b184650156 0x16341c889e502d2 0x5343a18a1f14e2 0x71429885ab0956) (w 0x27f41818a7d0cb6 0x18e0098a790042 0x2d1c36180b50181 0x2a3445884650996)) (q (w 0x20841b18c391626 0x383c28a8a69103a 0x27940b482990382 0x196c031895505a2) (w 0x12ac0fb8a5f1d1e 0x29c42c685310b56 0x29f453c8743143e 0x27f40e2814d0606))) (q (q (w 0x2d651a84d10042 0x16044aa82990699 0x29f405a80c18aca 0x4cc01089fd0606) (w 0x8d418840b58092 0x4ce02485310e42 0x4cc1c7899d14bd 0x29f453c80b51266)) (q (w 0x12401089fd0606 0x134400e8c408267 0x5a62bb87de803b 0x14c40b6c1f70b55) (w 0x4cc0e2830314fa 0x8d4024802113fa 0xfda0fbc0490a62 0x255440e80f11c1e)))) (q (q (q (w 0x134403180eb0b4e 0x26741b981c50a62 0x27f41818a7d14f2 0x35142d340638042) (w 0x71429884d10b2a 0xc0c53e829913ca 0x2554534802113fa 0x18c2b285811f1e)) (q (w 0x297c653899d06e6 0xc0c53e813303ee 0x29e4024802113fa 0xe844354063816a) (w 0x13446e184e5058e 0xb4408d40b58026 0x301c439852f01a2 0x25ac05a86e50dce))) (q (q (w 0x9242d4801f0982 0x1243cc853109a2 0x346031802113fa 0x344075c1c50515) (w 0x844fe80490f32 0xc0c53e80c100c6 0x306024802113fa 0x104a068c5f50169)) (q (w 0x297c27881e703a2 0x29a406882350b3a 0x24cc1818a7d0e1e 0x3463cc801f0516) (w 0x4bc30f84850f99 0x301c39080f914be 0x39451a8081016a 0x105401a40b59266))))) (q (q (q (q (w 0x3ec07f800d0112 0x1f343fa8815025e 0x297c0f384851f4a 0x15ec11a80e10302) (w 0x177439680b50aca 0x25540ca890d01a2 0x9241458457003e 0x14c449980e5071e)) (q (w 0xc0c53e870f143e 0x28d406080810f32 0x12401089fd00c6 0x27f4031879901d6) (w 0xb14006c0490042 0x3b1c13280b280c7 0x1ca42c68275016b 0x1f02060c049001a))) (q (q (w 0x273a068c0130a62 0x160449f81c1054a 0x27d44fd80c101a2 0x34016802100c6) (w 0x116c00640638092 0x5423a83428183 0x7145c085b318b6 0x14c400687970182)) (q (w 0x4c3e040c18092 0xb4174823501c3 0x163413a87291d8e 0x8d47c789f281e3) (w 0xb44fa87c10aca 0x3044fd80f10026 0x124006802100c6 0x3c4c0b040638a62)))) (q (q (q (w 0x16cc1ed80910cea 0xc2414380150982 0x4f45c840918f26 0x3d444f68145198a) (w 0x1c5c2b9841101b6 0x13441a185b91b8a 0x27cc2db85310e52 0x273c009802d13ea)) (q (w 0x1c4422d824d004a 0x159406089f513e6 0xa1c00a84c10b52 0x1a9c4e183090f26) (w 0x124006802d00c6 0x2c72006c0210a62 0x2d4471a40219cce 0x152c00a40258e1e))) (q (q (w 0xe3440040498aba 0x414157406386fa 0x2e2060c3c306d2 0x4bc3fe81750562) (w 0x1ee09a807b0112 0x343a180250699 0xc0c53e838f01ca 0x16ca05cc9330a82)) (q (w 0x26ec12d89cb1c7a 0x26471a40f1838e 0x5b204cc38f01ca 0x12c10a40fb846a) (w 0x3514550832f1afa 0x169c3f88c790956 0x25541b9806317ae 0x383c01283050876)))))) (q (q (q (q (q (w 0x1c3c50f8a7105e2 0x28d4747874309a2 0x1ee441288d30cb6 0x3ec52f8ce911be) (w 0x3453c85410aa6 0x2c1c23a80aa8097 0x36c2c08bd709c6 0x2794707804b12aa)) (q (w 0x33a446f882505a2 0x29f400680fb14be 0x154c0e28a790606 0x12e4fe80b90a82) (w 0x25540cb8177025d 0x239446f83910f72 0x1d7c4f287d10f6e 0xe3c01288dd0632))) (q (q (w 0x1d0c3878541001a 0x79c32d825080c7 0x7142a980fb14be 0x29f400680631266) (w 0x18e53c85410606 0x3ec2d38bab14bd 0x39449981c50aa6 0xc0c53e806301b6)) (q (w 0x28d453c86250102 0x27f4025854109a2 0x18e009825e8097 0x1162055c01307bd) (w 0x4c42540b98026 0x3fe009846681f7 0x2f1208dc01310d5 0x4c72c41338026)))) (q (q (q (w 0x4f600984a0826b 0x30220b6c0131ea1 0x4c28e41758026 0x27e009809e82ef) (w 0xd4202ec01300b9 0x4c19441818026 0x71e08080988027 0xe3c0e8c7430049)) (q (w 0x29f4006893301ca 0x3ac2a089fd0606 0x27f402585410f32 0x24ca0fbc9fd069a) (w 0x25540ca81c5038e 0xc0c53e82490516 0x15044fe804b0f32 0x8560fb808113ca))) (q (q (w 0x8241e985770139 0x4dc044808b031e 0x56c03c81230ec6 0x2c4c54687e102b2) (w 0x4bc3e687cb0fb6 0x1d0c1c780e50e1e 0x301c11b823480f3 0x342df807901f2)) (q (w 0xc0c53e8a1f14e2 0x1cc40fb80810d4e 0x6541248955042a 0x71449980f1121a) (w 0x27f402587990516 0x2dc03d40798a82 0x1f443db815902b6 0x3e9440a88170f86))))) (q (q (q (q (w 0x39404081e705aa 0x1e452f407b871e 0x714486893300f6 0xa2c0788955032a) (w 0x287c538800d0492 0x12c3cc830314fa 0x28d40fb854113fa 0xf0416c89548097)) (q (w 0x24cc1c185050a82 0xa5203cc2f10096 0x1cc42c98de10946 0x29e42a0807913ca) (w 0xac3a18b5280f7 0xadc1b088010fd2 0x5640ad8c1b07da 0xc6451187b71062))) (q (q (w 0x1ec53e870f11ba 0x29e4538800d0b7e 0x24cc1c180e50a0a 0x7fc27c402b8096) (w 0x1c742688de109b2 0x1cc403dc04b0a82 0x176a03cc07913ca 0xe44761895500e6)) (q (w 0xadc0ac89e50f72 0x1edc0128d4d11be 0x1d0c3b28ba50fa2 0x1e453e865b11ba) (w 0xe0c0158a5f0e22 0x34499850501ca 0x12c2a08a1f14e2 0x2a02015ca79146a)))) (q (q (q (w 0x1f941f684ab198e 0x22ac58b890d0546 0x109c3458069105e 0x279439683c314d2) (w 0x351400e88731c76 0x12c2688593046a 0x1ce2a0855914f2 0x38ea03cca350056)) (q (w 0x404540874107c2 0x15042c980db0ed6 0x29a2044c04b0792 0x2244f2833504f6) (w 0x2c1c22e8955011a 0x376c10b8d451ade 0x150426885931bc2 0x2260258a5f0e22))) (q (q (w 0x279203cc0790056 0x139400e80db03a2 0xe140068721046a 0x15042a984d10096) (w 0x148c1b2890c803b 0x196c3b288df106e 0xe142a9801d14be 0x29e4015807914fa)) (q (w 0x12c1f28541001a 0x154411a82b28057 0x22e015854100f3 0x279404ec39112a9) (w 0x15040068fab1f6e 0x12c49983830a0a 0x22c05bca7d0e1e 0x15443778c2e8117)))))))) (q (q (q (q (q (w 0x1c7403d8de11bb6 0xac04580b70a82 0x68c00e8a7c80f7 0x7603d802b0a82) (w 0xcda045c1a30a81 0x27941658369023e 0x1ee445e89550722 0x2a7446f8837104a)) (q (w 0x12c1c28541001a 0x1c440458a7d026f 0xac03d801d14be 0x29e409389e4803b) (w 0x3ec1598c4114d2 0x37842a884a303fe 0x1504268804b0b26 0x28d200ec01d016e))) (q (q (w 0x74044801d00e6 0x7600e85410346 0x7453e870f026d 0x3d240e58258803b) (w 0x6ba015c4d11bee 0x12e1c18069105e 0xf2454e8ac11edd 0x4540154069870a)) (q (w 0x9945ca407387ba 0x1c4c394807280f7 0x182c30b8a5680e7 0x22e09f80b88113) (w 0x2de1a1855d06ad 0xb14491804b13d9 0x740168a2d00e6 0x4540f440b99466)))) (q (q (q (w 0x248c05c83dd1456 0x60c1e1804b128a 0x28cc0168a2d0d16 0x12e00e82c513da) (w 0x248a05cc6851289 0xac03980f90ab6 0x12c4a286011456 0xa944ea81830786)) (q (w 0x1ca416289ed036a 0x28cc0168a2d0d16 0x12e285801d0e26 0x28ac03d82c50f39) (w 0x13b40258a37043a 0x28042c68729001a 0x740168a2d145e 0x3ef2025c50b1466))) (q (q (w 0x20842c388950f8e 0x3e42048db10396 0x60c4a2802b00e6 0x1c4c0258c210e52) (w 0x740168a2d0d16 0xaa039c50b1466 0xb0c4e98945022e 0x1cc4ea834713da)) (q (w 0x28cc0168a2d0e52 0x74389850b0096 0x36c17284e080e7 0x380c1ee855f0302) (w 0x1e2c4f6868d1246 0x1cc1748a2b0e7e 0xb4516872909a2 0x28cc00e87130096))))) (q (q (q (w 0xbb442f40738a16 0x248c0a58d45021e 0xbc407b8b1103c6 0xb45168729064e) (w 0x3de3638a371466 0x6d41c286b31539 0x3dc4f640fb8e1e 0x13b410e8a2b01f6)) (q (w 0xb45168a2f1402 0x12c0398a371466 0x12e00e800d0a16 0x35b407c802b1291) (w 0x108c113882506d2 0xf0c305868b0ca2 0x3b1c55889d91496 0xb4132807b054a))) (q (w 0x1ce26887130e52 0x1ce03980b300bd 0x2942059c7290169 0x7402580b300e6) (w 0xe7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1491011),(4,120960373202996),(6,118205553811509),(8,604183655691435860975812796469),(9,626472924403012997819399200821),(10,14631420108),(11,15034146937),(12,119997324875345461044887556),(13,139103322218702),(14,136353871233077),(15,9445818456959310553295),(16,32702359277124525600797663009032324197346728927276),(17,136903560536150),(18,37783433282875301598502932),(20,123709890871368),(21,626472017819400816582542483606),(22,2040039),(23,16710533160),(24,16913473660),(25,881448370804924729788666781701),(26,128450877253388956818538501),(27,100609676443681),(28,134154848116869),(29,34155954856757214356750344),(31,66800826099900788803485832),(32,10604191774),(33,15033958464),(34,100615917568030),(35,139104932773974),(36,14832746653),(37,1080982116122763317),(39,9445872513349783945436),(40,1396149973036736519),(41,59488591578767462103986574867522838546),(42,262464748901864310168371920935),(43,129659876868988179732037639),(44,7674638256168252833927),(45,135254359744647),(46,76473634888626884974477384),(47,1835104),(48,8560081975006121230376),(49,12483674284),(50,16107044951),(51,1072093857233124317623287717929),(52,309520072839492420532609294367),(53,7748182559818357654923888069771280),(56,1139534413735321653),(57,76473413496120571366645800),(59,31434285157986374969884677),(60,1139543212245655767),(61,1153058410315161640),(62,138555177050236),(63,123709689569425),(65,1080944184649654312),(66,72846230033291969760231464),(67,36875705765372818387845142),(68,1035953266204942409),(69,968387730009636996),(70,1116979577060073505),(71,9335079445721493717047),(72,626472924403017504169953591349),(73,4868318109604165922084120947654791),(74,4259864301333366116224194502260369319457341444),(75,279807698323500474449835458592),(76,37780961243513644143263752),(78,9150598488685877854238),(79,1121518367435563140),(82,72543998776573635515793542),(83,36876406948852789460729918),(84,9798992004),(85,139100905914420),(86,20439091480312185631412341289232384030),(87,1139534415145738326),(88,113260906021007),(89,76473745650161622712754216),(91,5050924175569604874798524041560117),(92,5829873742165234425909),(93,14161658060),(94,38094991684729949626308627762703313914368245440532),(96,6491138630148956878054674384814084),(97,604181237028121879175312220212),(98,10537312390),(99,4612194981814492127285),(100,4259959615288724278708407773098394133490794551),(101,127008962437172),(102,563009331411722271),(103,4612194981816908103740),(104,136904097587293),(105,4612235516959246426141),(106,5132058769976014962597928430387253),(107,13134550210372281212969),(108,968361341596360756),(112,136904097628375),(116,933444572685569779638280314902),(117,9445818456958974828701),(118,10000425012),(119,74357940935341591244529716),(120,77380403053824953730343032),(121,10537312308),(122,10000310324),(127,109411407282228),(129,2398324456700952944662),(132,1724926489730007071),(134,824246153117728854),(141,8191322755906690662532),(142,37783101327077308130410554),(144,16980295766),(145,11363757363134139375636),(146,616566683008890063503707414566),(147,4169428067157797150761),(148,450657931481948179730174279721),(150,11363716802699946532884),(152,1139547611097506007),(153,9445872502354197463197),(154,9445872502353861918877),(156,563003284097769503),(157,125905154768936),(158,8449599693139072827444),(161,139103321989175),(162,1108003719927357575),(163,1004420928095117408),(164,450657932625700365393917100060),(165,1108011966599970950),(167,309521583996848027255427629122),(168,69823915691447919261663272),(169,5050711218144781406754053535744040),(171,7896071240446439505981),(174,309519165776233361033744687133),(175,9076883578784056729640),(176,42041886283444382876960848455064264745),(177,35062317049477068147122196),(179,1139534413735460918),(180,2150170653798176430888464083681311),(181,136904097587406),(182,968382234062151812),(186,1040453574142976132),(187,1040457422702567571),(188,1387172460461588499),(189,1387177408666705956),(190,1153060608130425020),(191,4464580475936642949149),(194,1121531563320606945),(195,14020088513049668362285),(196,13208377720165357707305),(197,68010157743385838343037070),(201,107598678045244540498288645),(204,139103321989192),(205,14094924818162213330991),(206,1720437186371264559),(208,134155519369363),(209,1139543211977138333),(210,1441187618577842207),(211,136896714440768),(213,4612194981814492168223),(214,35061247124809444355211284),(217,1108007568553533587),(219,4501473984978004402223),(220,11363716796102272688133),(224,4612194981813821022239),(227,37780961243513644277538824),(230,32704533607949322257717609316852706240407930216468),(231,309519165370242854677112946708),(233,9335137996365679403184),(234,7181353014),(235,93997819861729392307134505),(236,846774597487591476),(237,8053940326),(238,923345687764066357),(241,5050852353585941162674566208086057),(242,42540427889220429376047691204699529257),(245,1085491219885859020),(246,126035128925836255146295341),(247,10773348923201055662084),(248,1121519458960457780),(249,1013431425078657052),(250,279805581116707001826910928918),(252,96722920826060015942467638),(253,37782400143611083771740192),(254,1753209),(256,1026915284114505769),(258,7932964730244871258176),(259,170159960956100155111438615839153993261076),(262,93091568025197764837515309),(265,262460819745340580137078677510),(267,16979828883),(268,96218475716648),(269,9150598488684267241526),(271,8523395679382683246727),(272,69219305189670870863249510),(273,1085494519158644788),(274,9187564039927376355473),(276,18112881625602677411431079099828224049),(277,309517653216830649460676886550),(278,1126021967331451037),(279,105565330513961),(280,113945723119710775861354537),(281,1085494519158989007),(282,1031448024693047511),(284,9445818456959176261792),(285,13577312604388663361577),(286,4259594797532611226069142793327421635126738988),(287,279808000370424893023302664236),(288,3210026235790281318448),(289,136905372475489),(290,309516143055693821953406476320),(291,943345372953688209717109497897),(292,9445818456958974828703),(293,1806001728584532012),(295,886432171444096440866301599842),(297,136905372803112),(298,1153045214363123871),(302,14362878038),(304,4259929635547814938896243256411439743036145708),(306,136904835899432),(309,111225344864159680141066285),(311,309521583996848026155781759042),(312,1108009218089869462),(313,132506789388328),(314,138555176222816),(315,128108608659496),(319,9445854485756463734944),(320,69521425950588288814538902),(321,14362574876),(322,115456991115233048730009647),(323,136904298946775),(324,1052357243690878499665100554287),(325,1153054010859249824),(326,13208337187766832455727),(327,1108007568822427783),(329,1153045214564720797),(330,9335160512714548895894),(331,124829523650764230888316990),(332,563001634159239199),(333,1032515744987199169631195947061),(334,4503170355998412080672933300805767),(335,13134644792563942072388),(336,9445746398264686805151),(338,16711606312),(339,37783396254276416444817437),(340,2031830),(341,7464808182514804135206361469042733),(345,9335137992517187502295),(346,33248928320056223494045713),(349,8301904128510815764552),(354,16711688232),(355,9003002015347473834037),(356,12885737536),(358,4612231009511999447081),(359,97318524297256),(360,12953509928),(361,8302025743298779947167),(365,12952436776),(366,132503030603816),(367,1697917537020731414),(368,12281348136),(369,37783396497497736975130653),(371,136352328237097),(372,1080992019110461481),(373,123709487816756),(374,125908510998661),(380,767554863178799545422083964932),(381,14646976032994075500562),(382,12282388532),(383,14020088509750529450037),(384,136351656091689),(385,1139547060267655288),(386,1860053720004730927),(387,1693478812337897544),(389,1040449169988845621),(390,63473172354968809508570266264886673439),(391,1387141674136010772),(395,15975425333627510358036),(396,15385147558008749203476),(397,12013707316),(398,9150598493086072537208),(399,12684795956),(400,519972228317351984283084773371408185507884),(401,1072093857232939668389298085929),(402,9002857882567748780084),(405,33853723433387551487336489),(409,15237519568823499866150),(410,72544072541029185182908548),(411,4612100385330925314080),(412,4868335444996472794894335831359633),(413,8892362092100639424552),(415,12953509940),(416,136902150586455),(418,9187564039927511048352),(420,1085495068914720932),(421,4612231016111485132841),(423,111225640025575107747749925),(425,279805581411868421654376161312),(426,11807303351597028188189),(428,76473745654659723239538741),(429,13245325257006199382081),(430,20771337607270500553677534112361201693),(431,1396149423549374486),(435,968361341193601156),(436,1396151622304178198),(437,544996035031130143),(438,16711606324),(439,136904097587335),(440,57127685373382296546582590),(442,33854018585813373099032620),(443,16712114228),(447,933444573017660715312148398109),(453,1393947677893437113076274530885941702139559965),(456,123709488029855),(457,262462633392378466706752110620),(458,1393961289188134250355879240646395353937199133),(460,12885893184),(461,770072456658698551352581611573),(462,16980549684),(463,7932955736241568268423),(465,139101174472756),(466,105784551419035302683590686),(467,11363739320697814949917),(468,2007092),(469,126035128835747217416822825),(470,139100905775156),(472,11806479219254303727645),(473,9298023808194401632309),(474,16443547700),(476,864776898751209525),(477,134698496884788),(479,6247705149970195509010254652399620),(482,210013902258241),(486,32040039443471537736613919),(490,262462633466165444101101944862),(491,71946919705883851475888571116633079812),(492,11363685274753373151252),(493,1139547611097391144),(499,8080394567646874599564),(501,139102315061300),(503,114859316620755654112813076),(504,16912449657),(505,37782658519626953905217568),(506,136894029938728),(510,309521583664775079589843296278),(511,1391681011918348348),(512,111225344864159681416273961),(513,1612350795985772611),(514,15302025268),(515,216060880781411),(516,1121517267923992629),(519,136903559790678),(523,1459208065542299652),(525,4611978784842451255318),(527,948335822315793310938055499829),(528,125358017388676),(530,13208377720165357969481),(531,1117019159009239113),(533,12027664488512367419398),(534,120960373006388),(535,943345372842998735326683996233),(536,1139543211977138364),(537,9445872508950931677236),(538,140754468184116),(541,11363649242107861958661),(543,1031446924644360351),(546,11363757365882650009629),(548,1396163717603188789),(550,86871888109601),(552,5132066196709482478136519730069557),(558,1013428127618293917),(560,279807395833728110513388732462),(561,4612194981816908087344),(566,14020088513050675093573),(567,3969690555134157295794631275832246199942234148),(572,9297717512285737893918),(576,4612172442924828983328),(577,123155771826209),(578,126038633730647414276530217),(582,13577312602189103489072),(584,210015110160455),(587,1139536065151377461),(588,77380587539285588571701301),(589,68010194853064910488985750),(595,9335065929421161644085),(596,14765154356),(599,12885696576),(604,767611684168060962188527034374),(614,10920940922624901677063),(615,1801489334743490578),(618,9076694405056833142919),(625,14765555860),(632,1117020816129425449),(635,122060220711062),(640,2251609938311388875172779078991902),(642,1116978477548445729),(648,1612350795918647366),(651,1860053723897454686),(652,1801492083522560018),(653,14362288200),(655,126035128849273409461723177),(657,1441214007528095761),(658,9224385467181551575197),(659,63473172362402495258932434535149191198),(661,1139547610023608468),(672,16644833400),(676,277332120254983152427275223071),(678,1139531116677685405),(688,9445872513899338244253),(691,33247858386378100905844758),(695,4169428086949677555753),(697,604183655691543966058634330176),(698,136903559659584),(711,4058752127206559244326),(712,89464348029149190027550728),(713,139103322169492),(714,127008022913159),(732,136903963369620),(734,36876296250373396387782697),(740,1153060608466002139),(741,1121513960731312180),(748,14020088509751603200051),(754,633901471333126026386197807215),(758,117659959279639),(759,16711688244),(762,1103508367442895054),(765,4058747622507218919465),(766,93091752515155400356765716),(775,126459139006569),(801,1026874047126208553),(802,1121520016367845533),(803,210014103412795),(806,13134604256868827963460),(809,15436669071),(811,257522660409538627833044402184),(814,12885614656),(821,13429788193594314162220),(822,33615920458638984961565922998374854480223581601833),(838,4169419059958408093725),(844,115465919294318281243648078),(850,131407076245678),(864,14020088509751603486811),(865,1711436585125765173),(870,126458199482470),(871,1753185),(876,1720437186975457367),(880,287236245327382478658266857508),(898,32038858784290777862602780),(923,1139547611500151004),(925,14362869824),(938,138555311210682),(944,1711436585126035516),(949,35061247115800046077214740),(953,1720443784716410974),(957,3383607),(975,1751936540138848260),(976,170427993604127),(977,1751958533056086060),(978,1787965337157812228),(980,1823994134176776196),(981,3318039),(982,1842008532686258180),(986,1769972931565568044),(988,3547445),(989,8117513251718782230661),(991,139103322128580),(994,1121531563320582337),(996,1153060609606779068),(1000,3514649),(1001,3547417),(1002,1121513960731230248),(1006,36876296250373396186456102),(1007,262470492037476332793191841836),(1012,3252517),(1013,111225344864161882050388047),(1014,3186983),(1019,3449129),(1020,3481897),(1021,3547433),(1023,1787978535861379090),(1024,1783483730447679532),(1025,224307217989731),(1026,1819512527466643500),(1027,1842030525603495980),(1028,15385134060406556999730),(1030,15938536382617843548210),(1036,9445872508401713160352),(1039,3137847),(1042,3547447),(1044,11363649248705133256724),(1051,3547457),(1054,3252551),(1055,3318085),(1056,9335174030108284944436),(1059,3318087),(1060,1612420614974136387),(1062,15053034108739421585474),(1063,262470492037476332793527459884),(1066,3285353),(1072,7261830578286269596025549368918022),(1076,80273342496881),(1081,1108007568553951367),(1090,3416421),(1091,3449189),(1092,262474118076930293647676858374),(1093,131956831363177),(1097,3449191),(1103,933444573054567718107344601165),(1106,20771641883031961537770422966644359228),(1111,4612194981816907989030),(1112,3481969),(1117,140754468872411),(1118,175926223011871),(1123,209465086214248),(1127,36574286156377732552196128),(1130,125908846616709),(1133,74357424376962979915284614),(1137,36574286156377731746758687),(1149,15435874391),(1150,125352446599209),(1156,1819512527936544812),(1159,544994935452770372),(1161,8117513236325418041405),(1167,1441187618040913952),(1181,126035128867289459990233148),(1184,136904097587350),(1198,9187491976835109216406),(1206,1261090910939283464),(1207,127008492937366),(1212,13208377720165559099433),(1215,170427993702431),(1219,13208422760010325221414),(1220,14020088513049668231213),(1221,16644751480),(1226,35063018219430295808540720),(1244,11806479192864413949969),(1249,1121528813736173783),(1250,11806208975238779297813),(1253,1117016417478754424),(1254,37783433323410446352719904),(1257,4169428084750654242847),(1264,11437445232199360487465),(1276,36574286196931570010931217),(1281,1139547611030364308),(1287,4464580473187998277652),(1288,115466288269738199998799927),(1289,36574286156377732686512160),(1290,36573843258872980180303901),(1294,36574286156377732552065055),(1296,1116972980930379896),(1298,563016480854663218),(1325,869283245211238428),(1335,1720442135247331383),(1337,6004316231099598000573751083728900),(1343,11474167580812160262173),(1345,210015110283326),(1346,1720443783440949279),(1350,3416445),(1352,1720442135448969278),(1356,1720545488266518559),(1358,1711436585662906428),(1359,1153060608667254932),(1361,8855464076159304409142),(1362,1139547610292166804),(1363,3383679),(1366,1387177408264028189),(1368,1157564209166024768),(1370,1153060609405583580),(1373,1139547610292166844),(1375,9150310206077084893214),(1377,2150173131189928875084353894891550),(1379,140754200477928),(1381,4501428928088392564768),(1388,210015110414430),(1391,210015110414398),(1394,1720443783441031223),(1396,562997786539589663),(1397,309521886228302928163606331430),(1398,2629943),(1399,1441187618577842208),(1409,125352446664809),(1411,125358352932996),(1412,125358687854692),(1413,8117414157133615865989),(1417,3416373),(1419,1441214007528054801),(1420,4058707070319363227680),(1425,3449209),(1426,1026920778719633462),(1430,3383655),(1432,4501500985682296234013),(1435,1108009218089869447),(1440,4612231017761222754396),(1441,37783101291024319976439840),(1442,1040445326731427912),(1449,309521886338902304169849552916),(1453,2398346975799809458208),(1454,37783211921949166332772384),(1456,135254830145734),(1460,131956697145449),(1461,1080982120351064196),(1462,11363487112520941248532),(1472,1153045214430617760),(1474,62871706505693199774892168),(1476,12214526006),(1478,1396151622304178214),(1481,1860055371889434655),(1486,36876406930837838443765798),(1490,37783433354935644281241632),(1495,1080989263283986504),(1496,9076811512392852275335),(1499,4612231011163213062175),(1500,122060220457095),(1501,122060220211335),(1502,1040455223410417811),(1507,11437445230550092947487),(1508,105563586043937),(1509,108202919607636519910367311),(1511,11806479192865823260701),(1514,37783211921949166198513696),(1516,1396151622304055327),(1517,1121513960731312182),(1520,1396146124611698710),(1521,9334903781686459678748),(1528,8117414157133750182035),(1529,15385147558008749203492),(1530,126451958226985),(1531,10920927395334150496294),(1535,8080520668986331078804),(1536,1396198901304148006),(1539,135254830145686),(1541,14020088513050473570349),(1542,1441187618913329169),(1550,3137893),(1552,131956831232041),(1553,9445818456959310487711),(1554,33854018585804027250196524),(1557,1720442135448969310),(1558,262472003526792244406432153644),(1564,1040455223410835663),(1565,1108009218089869510),(1568,74961592138865116760277112),(1569,2150190453584585897409895756611588),(1571,9664012297),(1573,7748182557097831983063236356874284),(1576,115465624150917801633890374),(1577,9445818456959444705440),(1583,9003096605238333579460),(1589,1139547611097530583),(1591,16643981409),(1593,9187491980684071280797),(1596,1787965339640979460),(1597,1153045214429700129),(1598,9335174032859748630600),(1602,562997786539687967),(1603,9297978754048064987190),(1604,9298194926832661831741),(1605,1134992872836702269),(1606,131949516365865),(1608,421967749342159459622661963987299036446724),(1609,1720443782971244575),(1611,140754200363223),(1616,11806425149670160670752),(1618,170428463505427),(1619,1117018059497611305),(1620,108313439338637),(1621,1720513060794449982),(1623,108202698242202934377373737),(1625,1693422187489140777),(1632,2031713),(1634,31133566403653505653219348),(1637,1657386792460812368),(1640,13208364209916566986790),(1643,549495783079452719),(1645,1711436585461653564),(1647,122060220588179),(1652,1711436585461653596),(1654,9150553421901131186296),(1655,210014908588079),(1658,36876406930837838443765801),(1660,123708816654469),(1661,107598678076773038438522948),(1662,13909394532861196697679),(1665,1441220604597854240),(1667,11806479192865621934111),(1668,9003038048546163638420),(1669,10920940921525859852293),(1679,15436906723),(1682,257511175503540295367743766536),(1686,74357129229057802106028178),(1687,14020088509750731038780),(1688,255035295425001063863829135382),(1693,563003283426557983),(1698,131951932645510),(1701,1616826354777866278),(1702,309521886338974364513270726688),(1706,31133566412661804285370376),(1711,563016480854884414),(1713,14362091606),(1717,4464634540573453582367),(1719,130307430326404),(1720,7261909808262209505806627541467208),(1722,13134969046239419998249),(1725,138555311210687),(1726,309520072839564499570479824976),(1727,9076870068535266394247),(1729,9445872513900143747292),(1730,562980193548099613),(1732,557131354289632110836292427817),(1733,107603142224867673168977988),(1737,623990695655919133978085867574),(1742,135254360244374),(1748,136895036653622),(1749,134155184300228),(1752,11437445226701668032534),(1755,4612231017761222754364),(1757,1396151622304153622),(1758,4612194980714980483113),(1759,1720443784716410942),(1760,15436030054),(1761,134155184259205),(1764,4612231013362907389981),(1766,4612194981816908103728),(1767,1387137825576951828),(1772,2150190453584401461496005454520324),(1773,139103322169540),(1776,139103322169477),(1780,175926222913567),(1784,139103322128532),(1787,1108003719927685270),(1796,206716307046501),(1797,1945623766286172220),(1799,170427993727007),(1803,1720442135448633391),(1804,13577312604388730609711),(1809,15033098312),(1811,9187577559523157352663),(1818,11363757332347545362452),(1821,138003609215111),(1823,1441187619047702557),(1825,11363739317949035880468),(1833,1441187618913443888),(1839,79169669570593),(1840,11437445244293988393001),(1841,1873531533537984534),(1852,51181200588555842052574401777100816388),(1863,9150666049822886010953),(1870,3468280652822214918176),(1873,2150098845719558045365482201071620),(1875,563016481458937918),(1891,1139547611433074913),(1898,2031703),(1901,1835095),(1903,125908712800453),(1915,1139536065151516876),(1918,1139543212379906212),(1921,136349106503689),(1936,1080990367291875392),(1943,1153060607929049303),(1944,139103321989303),(1947,14362288214),(1948,16644751446),(1954,1720442135448510495),(1956,1108005919286091926),(1961,37782326356633689086230550),(1962,2535563672459985595237813312790574),(1966,8449622215535994978376),(1969,122060220711091),(1971,37783101282017120587538480),(1977,37783101291024319976538153),(1978,136903627669652),(1981,1121528813937500375),(1984,563016481257619518),(1985,269902968640626434001976442908),(1990,126457864577158),(1991,4612194981816908365865),(1992,210014103363639),(2001,1153054010859167904),(2002,1387177408263913501),(2011,37783211921949166198325279),(2012,37783101282033065653624863),(2015,37783211921949164319268893),(2017,4612194981816908169281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695528 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbb41dc80db0049 0x257407082050aa6 0x1d0c0e0893f0b02 0x398a05ac4d10592) (w 0xf0c012829b023e 0xe141788743066e 0x1c5c26880b501ef 0xe401f82ec816b)) (q (w 0x7e42d285a10ca6 0x3845b0836f10d2 0x237c2c081b3106e 0x1d0c1c2875f02a6) (w 0x1e7405a89dd139e 0xb403d82c5054a 0xe638b870f0e52 0x196c674842f1af9))) (q (q (w 0x27cc4fa803f8d16 0xb1407b80898112 0x1c5c268870f005a 0xe44066894c81f7) (w 0x292c52b89dd0cb6 0x47e15289d8821f 0x3f0c09bc3911295 0x15945b084231b26)) (q (w 0x6ac4698aa70ee6 0x43c08f813f953a 0x3ec1628089070a 0x1c3c394802d0072) (w 0x22f44a9403984ea 0x278c46f8391106e 0x27ec1c280f7153a 0x1c3c01c8a51058a)))) (q (q (q (w 0x3438b84d104ea 0xe6039804b003a 0x28dc4f680c707e9 0xb451680b3058a) (w 0x7401c8a291466 0x8d404f40398096 0x37c4039cde10aa2 0x26204fc4d100be)) (q (w 0x9fc07c892b032a 0x8842bf8df70526 0x1e5c2688729005a 0x26452d40b3803a) (w 0x250413f80f9032a 0x153c00a40998f2e 0x24c207dc57f046a 0x9fc0ca81c70382))) (q (q (w 0x154c3cb80b30132 0x26600e80fb01c2 0x26405a80f713f5 0x7438b84d1001a) (w 0x39410340998102 0x144f1891b13ba 0x27d4034894c8167 0x1ee40e640698e1e)) (q (w 0x224446f81e10806 0x1d0c18c875f16a6 0x2d61dc80690e1e 0x27ec4a981a91f6d) (w 0xbb406d80b51262 0xd1c1c88b6b0772 0x108c04c81d50166 0x3844a08b610aa6))))) (q (q (q (q (w 0x1c3c02f828701f6 0x34276809f04ea 0xb4610804b0e52 0x4fa04cc039003a) (w 0x1c3c0348089070a 0xe140cf8fb680d3 0xe4403489fb12a6 0x9d4117870f064e)) (q (w 0x1cfc02f8ec70f2e 0x1ca4006809905d2 0x1c5c01680390096 0x50c1174069803a) (w 0x362413f4089864e 0x50c1748a3701f6 0xd1c3cb89d5158e 0x2661438729005a))) (q (q (w 0x159403e8cdf00b9 0xf240cf8b191686 0xb0c4ea8391128a 0x1ca404c89ed024e) (w 0x28b4519868b1452 0xe40258069005a 0xc8c7054039803a 0x10aa025c3c3070a)) (q (w 0xb14257405d820a 0x3dec4f84069803a 0xe40348253058a 0x90c01c4069803a) (w 0xcac5244099803a 0x16640088940813f 0x92414581c50812 0x4638b84d10f2a)))) (q (q (q (w 0x44525809f13b1 0x18dc353802d068e 0x743ca8099192e 0x12bc008c0690072) (w 0x2462a880908133 0x36c07281f30b71 0x25043e8896c813f 0x10247d28599102e)) (q (w 0x2ce04f8195123a 0xbbc3818d7b073d 0x10442b98cc5028a 0x2cc2a98645003e) (w 0x8bc0488275013e 0x79c26887170516 0x270c3c98d1f13e6 0x20404c89f1050e))) (q (q (w 0xb400889ed13ea 0x1a401c801d0e52 0x28dc07b89d48023 0x9d407b89d880d3) (w 0xa94034850b0123 0x1c544e184d107b6 0x13540ee80148133 0x52c7a48df7087e)) (q (w 0x45c1db89411b3a 0x1c3c1c2894516ba 0x6d42858a370272 0x31ac2688729005a) (w 0xf9404c8637045e 0x51c21f80b6813f 0x252408b89411b3a 0x1d7c46f8837117a)))))) (q (q (q (q (q (w 0x9d43a1870f070a 0x1344635822f013e 0x270c1f28729005a 0x26604c87150c6e) (w 0xf6c152850b00d1 0x242034c4d10e2e 0x1c5c1ed8e27054a 0x1a6034825309a2)) (q (w 0x52c08b850b0171 0xb41ac801308a2 0x163401c83e50e52 0x1ea2009c011003a) (w 0x37c48487f5099a 0x2d4c5ae8bf301ce 0x181c1f983850e86 0x28ac51b81e70e22))) (q (q (w 0x142c5008a2f145a 0x1a404c802d0026 0x6d4006801d0072 0x154420440138022) (w 0x15440b040918346 0xe400e805f0346 0xe444a6409f87ca 0x2922059ca4b13ba)) (q (w 0x35c62140b5826e 0x16440bd81790326 0x2d40f385b717ee 0x22f40598613045e) (w 0x20dc3fd87b9110e 0x12c46f88d903aa 0x9d43878385153a 0x342768081013e)))) (q (q (q (w 0x12e1f2801d005a 0x24413a83851f6d 0x6541178391128a 0x28ac3c9828b0e22) (w 0x2641f2804b1452 0x3400e803900d2 0x2ab2006c0130022 0x262a008c38f07fe)) (q (w 0x9f41d94013801a 0x8b41f38bff0ea6 0x2a747c1875c803b 0x1a5c15a40398e86) (w 0x1e943d488011212 0x27f2025c06f00ea 0x1b3a034ca7d0606 0x1d602f806f801a))) (q (q (w 0x8a048c81f0ee5 0x344f78013001a 0x266162865c8047 0x2e2204fc0130046) (w 0x8c04f822f00e2 0x4c03a858d04ea 0x1dec6d888fa816b 0x2e240838e35101e)) (q (w 0x4c016802301ca 0x4c05a8099071e 0x3cc432e40b58046 0x4a05bc58d04ea) (w 0x2d4011865d068e 0x275c0638274816b 0xb40068047147a 0x40a05cc58d0026))))) (q (q (q (q (w 0x6a428389d5020e 0x2e603a80b50172 0x2e406bc0651485 0x198c05e40b9801a) (w 0x3284240882f1062 0xe0c152870f0586 0xb451e8a3f140a 0x289c13a800d0026)) (q (w 0x1634009800d008e 0x8ea05ec1a901ca 0xb0c34586d90cda 0x28ac2e484990912) (w 0x141c5008a2d18fa 0x2a9c58988b116da 0x32844178831106a 0x1e241528c210d1a))) (q (q (w 0xe0c2c6802d04ea 0x4c39581a901ca 0x141c05e4103817a 0x4161528012817b) (w 0x48c6ec823f19a1 0x2cb45898b6d155a 0x14d429d882f1062 0xb0c0e78ca100ee)) (q (w 0x28bc51681051842 0x40c38780bd1402 0x3941c18013005a 0x3405c80d70352) (w 0x8ba03bc0b500ea 0x30b462840b587ca 0x198c3308b2d154e 0xb0c6508ba5105e)))) (q (q (q (w 0x3dcc1e383bd0e86 0x1dc00682828173 0x2f60238a4680ef 0x40e05e8e230a0e) (w 0x182082c00d0026 0x43e1328135059e 0x273c5f18abb092d 0x264044807d016e)) (q (w 0x1dc00680bd029a 0x226009810500fa 0x2660be81651031 0x132c2e78083021d) (w 0x2e042d985610c8a 0x86437786f3156a 0x2aec099807b02ca 0x85c3c485590132))) (q (q (w 0x126203dca031a8a 0x2aec2e481651702 0x3b1c17487890ab2 0x2241f2822f0e56) (w 0x1f403d8a03005a 0x1ee0098077020a 0x4c0068c730e75 0x22603b80750aa6)) (q (w 0xb400680c71479 0x28b204cc07b0026 0xb404c8507018e 0x2de03d809f0026) (w 0x31e009800d0fa9 0xfd2082c02d11f5 0x4c05b80c70a0e 0xb447d8022816f))))))) (q (q (q (q (q (q (w 0x24473040c78026 0x2242b28023018e 0x262044c0b700f6 0x2241c282c30482) (w 0x2f6a044c0b700f6 0x224009800d1b52 0x2660ee833c8123 0xec00a8edf0406)) (q (w 0x26201dc5650afa 0x50405884cb1dbe 0x6340c883390b56 0x6ec086849b0076) (w 0x6ac7b98947076e 0x289c04082c3070a 0x154c6de8a3b11aa 0x28ec39588d50152))) (q (q (w 0x154c0068a3d13ae 0x1d403b87170342 0x36f40448013005a 0x26605b807b0122) (w 0x2c604c81050025 0x1fc00a806d1709 0x28419c818b0076 0x6ec2a981130936)) (q (w 0x20bc27785168077 0x23fc0d885230172 0x3dcc4a283b70076 0xb0c1c287430356) (w 0x36f45158a01145e 0x28ac39588d50152 0x264058850713aa 0x1ec04480911b7a)))) (q (q (q (w 0x1dc38b81a10aa6 0xb405b8c2100ea 0x3406b403b8026 0xb144f7403b8076) (w 0x2b9203bc013001a 0x20c447283ed18f6 0xf0c07b829b0a62 0x2b1c379872b13ae)) (q (w 0x1d0c0378a390f26 0xe1401d82530e2e 0x3403b8013017a 0x1ee0068d6280ef) (w 0xa82044c327045d 0x131c0de85b11f46 0x22f448089470123 0x28ec1d58831181a))) (q (q (w 0x275c3958ac70c6e 0xf9405e83850112 0x28e43c980770046 0x3401d801300f6) (w 0x141c006c00d144e 0x1bbc6c187368047 0x1de03e8ac70aa2 0xe1422487430735)) (q (w 0x1da03dcac70de6 0x1d4009803b04a6 0x94c38b807a80eb 0x34009809f0076) (w 0x308c11c407580ea 0x1de2a981bb0a4a 0xa9403a8b890019 0x1e4c76d40758026))))) (q (q (q (q (w 0x4c006803b00ea 0xa84629801480eb 0x69a03dcfa304aa 0xec35380130046) (w 0x26603a80b50113 0x28b204fc1bb00f5 0x286009802d0046 0x252a058c4c50029)) (q (w 0x23fa05aca4900f6 0x22f460689450122 0x5f41b984851062 0x17fc31b85511456) (w 0xec3c38c7d1452 0x4c04c872b00ea 0x24603780890046 0x2de31b81851451))) (q (q (w 0x1e4c03d40b99456 0x23fc0de8a29128a 0x147c4188c0d128a 0x2e41c2807500be) (w 0x4c01d80990e56 0xe1464280b90c0e 0x224037809104ea 0x3401d80a10046)) (q (w 0x4c04c872b00ea 0x4e0cb891c801b 0x107a011c793013d 0xee57283850e86) (w 0x1440088890031 0x1444444019864e 0x1c2c4e2831280df 0x98c1354075801a)))) (q (q (q (w 0x22605789ee80f7 0x341b480fd07ad 0xe444884091904a 0x123456140999236) (w 0x4741ea8ad919de 0x48c33085350a4e 0x1c2c0728dc905c6 0xc3a04fc743001a)) (q (w 0x2860068dcf069e 0x1562f080550bc5 0x282044c089148d 0x3203dc68b00f6) (w 0xa341ea40a18a1e 0x1c2c0918ea707de 0x176418940af801a 0xcd2063c00d0e16))) (q (q (w 0x35e2688de1042e 0x154c26887bb02e9 0x5b414a40f78b02 0x3f63988ddb1bc2) (w 0x1b6c36f828500a9 0x2ef40a841058d16 0x112c34c410d8b02 0xa2a087c7ff0a32)) (q (w 0x1634164879914b6 0x1b0c7c182fe8227 0x19a08bc00d0e16 0xaca033c00d0e16) (w 0x13040f5411d8aa2 0x3ae3cc80ea823f 0x26604c81a308f1 0x36ec0288ea300e9)))))) (q (q (q (q (q (w 0x39c17882890786 0xf64063405181be 0x99c18b4075871a 0x1c2c39a8a0f119a) (w 0x1c2c09640c7801a 0x8347294127801a 0x4b61c0800d0e16 0x1c6c62f801b03c9)) (q (w 0x16ec3158efd0cde 0x298200dc78d0466 0xc4a099ca491e62 0x3438582f306f6) (w 0xf0c0378b8c826b 0x275406b8a2880df 0x143405640d79246 0x35ac35a848d1c2e))) (q (q (w 0x3864349819d078e 0x2b615b800d0e16 0xb2451b807102cd 0x34286805f0142) (w 0x129c5de894480e3 0x53415481378142 0x34286805f0e66 0x35e06b82a88273)) (q (w 0x1a9c05087330272 0x35a09cc00d0a1a 0x1ccc09c817f0d4e 0x4e6006850d0142) (w 0x1ee4412812700de 0x343858735119a 0x4ac06080d680df 0x2b403780e701ca)))) (q (q (q (w 0x20dc4128aa71162 0x1cd446688c31196 0x1a9c050870b0e66 0x28b451b800d0a1a) (w 0x2752037c0a100e2 0x4da056c9ed05a2 0x10c40d18373117a 0x143402f80a11466)) (q (w 0x233441b82a9001a 0x3438587330e6a 0x1c45168a370183 0x1c2037c0a100de) (w 0x1cd44618aa714de 0x1bc327864b03aa 0x3b7a037c00d0e16 0x376c39685bb01aa))) (q (q (w 0xb740e440d58e3a 0x68c14581d30b02 0x2da477b878d023a 0x35206bc4d10bfe) (w 0x134461c80d701fa 0x28dc1f280d5801a 0x143402f8071145a 0x284500806f001a)) (q (w 0x4ae286800c80df 0x1be03780a1144d 0x1bc09bc5090019 0x35406d80c680df) (w 0x143402f81430b26 0x4e406040c7801a 0x17c0388f3101aa 0x3406389d50a1a))))) (q (q (q (q (w 0x28dc050806f145a 0x284185406f8142 0x3403780c18d9a 0x1ee40dc809080df) (w 0x14178800d0e16 0x6c6464091864e 0x1cd4286805f11fa 0x28bc0388091119a)) (q (w 0x1bc516800d0e16 0x85c491401b8142 0x251447e80a902fe 0x16541c880fd1bc2) (w 0x28b4050800d13aa 0x284286805f00e2 0x28dc00d806f001a 0x6e00680c10142))) (q (q (w 0x1be4f681991451 0x1df40258053025d 0x242403580550f56 0x1b7c17a81050336) (w 0x4d450a83ed0db6 0xe9c1aa85fd02fe 0x20dc07283830352 0x2cb446687b90fa6)) (q (w 0x1cd44618aa7078a 0x2f2a025c00d0e16 0x29bc13087850dae 0x1f22029c3c3078a) (w 0x1544035ca330f1a 0x14c345805f1956 0x390c14480f906e6 0xf0c1b4812d00a2)))) (q (q (q (w 0x209441b88cb05e2 0xf1459688cd0f72 0x1cd44618aa709da 0x146006806f0e16) (w 0x15443086950855 0xccc655806a80a7 0x4bc07c810b0792 0xc54189802706e6)) (q (w 0x2a9c46687b90fa6 0x3438587351186 0x9e000800309da 0x1fbc402884700a5) (w 0x26451940538f6a 0x67c1f4833300d7 0x14c36f8313004e 0x154459680010426))) (q (q (w 0x1ee409388050f56 0x2a9c27683c5119a 0x1bc38587351186 0xdcc2184027801a) (w 0x7bc082830f1466 0x1e8c3f380271cf2 0x2a9c27683c5165a 0x1ee403781271186)) (q (w 0x343858735119a 0x1ec6b5806a804f 0x1ee402f80271b9e 0x1cd446588b1119a) (w 0x12c028800d0e16 0x28a2013c06f09da 0x9c025c0db0b26 0x105c335890e804f)))))))) (q (q (q (q (q (q (q (w 0x3cbc00f801508ca 0x17c2a88a330f1a 0x20fc451868b0002 0x2014403805500a6) (w 0x23343dc81271052 0x2a9c27683c5165a 0x1bc38587351186 0x9c02585b7001a)) (q (w 0x28400d812b00a2 0x15e441e88748003 0x1d242f0848f1ae2 0x1e043c28d6b0dae) (w 0x2cb434b819b078e 0x1c2c39a88c3154e 0x1bc2768001001a 0x600d80a10256))) (q (q (w 0x284000851b0019 0x7e03c80d68003 0x1bc1f2805f1466 0x430480a10256) (w 0x482000c01b001a 0x600680010a12 0x9e4ea80fd1455 0x17c0138d751bb5)) (q (w 0x20944f088c5110a 0x1c2c3088735119a 0x3428d806f001a 0x6c0958a010002) (w 0x28451b40018142 0x1ee403a40018002 0x6e4628a8d119a 0x12e0068445013d)))) (q (q (q (w 0x14600180070031 0x2004401880d0ffe 0x2a9c1828f91100e 0x198c35485350ef6) (w 0x283c012880f0f72 0xe3c22280d30022 0xbc43a1800d0e16 0x25140868a2a8023)) (q (w 0x1340974053944e 0x200400c8c7917c2 0x233434988250fa6 0x185421d8e09029e) (w 0x390c1c680530cb6 0xbc4500870b0246 0x14a00cc00d145a 0x4ac02f8a2d0c2a))) (q (q (w 0x2512026c0a1001a 0x654513892301ee 0x23341b987b90032 0x28b40268735141e) (w 0x4050870b0022 0x46095805f001a 0xe9200cc0b31479 0xf544038a8310f2)) (q (w 0x6c349837d154e 0x53c67e8db71186 0x196c30a8e091682 0x1c2c008801900a6) (w 0x405087431402 0x46095805f001a 0x203426780070971 0x226442a84070fda))))) (q (q (q (q (w 0x43a003c6291136 0x92c40688a900a2 0x199c2e088071002 0xc1429383cb000e) (w 0x11c429a877b154e 0x283c012880f0f72 0x1c2c1c7844501a6 0xbc43a1800d1402)) (q (w 0x2840898a26800f 0x2b200cc12b00be 0x445198019000e 0x1e050812b0002) (w 0x296c2a9891319b5 0x248c514805309a2 0x2845138a2d13da 0x64519804d118e))) (q (q (w 0x1c2c00380db01ca 0x4ac000800d0142 0x29408a8280800f 0x2ebc52d855317e2) (w 0x289c4f68923128a 0x1774721801186e6 0xedc46687b90d4e 0x1d0c61585651d4e)) (q (w 0x100c345814f154e 0x1c2c39a88c3165a 0x34ba00cc00d0c12 0x2bc2488ac30022) (w 0xedc2b2805f0032 0x100c025814f113e 0x1d0c3458ea71856 0x1ee400d86a70bba)))) (q (q (q (w 0x2cb44628a8d119a 0x232c45888c3154e 0x3438586090e6a 0x27b407589228023) (w 0x25143cc82488033 0x17c513801b93da 0x4600880259466 0x20941788cd70129)) (q (w 0x2b44618aa7119a 0x1d0c34584031816 0x4ac00880df01ce 0x231454680a10002) (w 0x182439a88c3165a 0x9400680070e16 0x2752003c12b0142 0x1a008c9ed0576))) (q (q (w 0x199467d4007826e 0x44514402588da 0x28451780068097 0x1ffc00183be800f) (w 0x200440187e91012 0x3d1408b8615100e 0x230c4768c0b0e6a 0x15c42bb8b13151a)) (q (w 0xa9c40e877b104a 0xbc41e88e0f0532 0x2b43a1800d0e16 0x2804003812b0002) (w 0x6451340038142 0xf44153805f009b 0xc51980ad001a 0x1c09580010142)))))) (q (q (q (q (q (w 0x21241e68c2a8007 0x2a345968aa71816 0x1cd446288c3113e 0x1a9c34586091d4e) (w 0x1463a1800d0e16 0x441e882a70031 0x66519800d144e 0x284001805100be)) (q (w 0x28bc003812b0002 0xe2001c1370142 0x2b2c54685710aee 0x3341e488310c92) (w 0xe14385819f117a 0x1e3a1800d01ca 0x7467c8b450029 0x5d43968b610376))) (q (q (w 0x28b44a289230b02 0x1c06d80a1144e 0x43ab80a11402 0x4dc00183e50256) (w 0x12ec2fa401d81ca 0x13442d684e50f36 0x160422e81bb0aa6 0x1c51389451246)) (q (w 0x43ab800d0e66 0x36c00183e50256 0x280400e85dd01ca 0x4ac02f80a1026e) (w 0x2a345008038803b 0x20c432485710aee 0x1c2c45e80cd02c6 0x397a029c385001a)))) (q (q (q (w 0x27543cd876b098e 0x16041c885530b5a 0x2514491845d0376 0x1c2c3998053144e) (w 0xe141f28757001a 0xfbc2e1832080ab 0x2a9c5898a8d061e 0x20c423881ad0ae2)) (q (w 0x58c0bf8fb7105e 0x1c2c45e80cd0792 0x6a43a1800d070a 0x25141c889d480d7) (w 0x6a43b5806b144e 0x343858a0100aa 0x741c2812b0142 0x17c0008003026e))) (q (q (w 0x38fc01c40038256 0x2b7c4188d2f0926 0xa6c01d88df11da 0x3438580670786) (w 0x14a00ec3850e86 0xe444a2800700d6 0x28ac390801d13aa 0x28042c6800d059a)) (q (w 0x1e51384d1145e 0x32341c88a0f13a9 0x76006801b128a 0x370c11a82c70235) (w 0x14c439085951872 0x27541718a2b145a 0x3614311834b00a2 0x3941c7801d0032))))) (q (q (q (q (w 0x28bc006870b029a 0xc0038a2709a2 0xc0200cc0a10002 0x68405488730e62) (w 0x28ac39088d5046a 0x1342a98a330696 0x134400380191246 0xc0508733144e)) (q (w 0x17a000c001001a 0x3400080038a1a 0x25ba000c00d0a12 0x41b6400781f2) (w 0x18c00080ee801b 0x8cc0af833b1dbe 0xed439685bb0446 0x416d40198002))) (q (q (w 0xe607c8296803b 0x1a2c1e188c305be 0x13626f81d88077 0x239c08a8893049d) (w 0x1cd450889450da6 0x222c345803b06d6 0x2a45d8872d145a 0x15440768419046a)) (q (w 0x37c43df806f1bc2 0xfc4268850d002e 0x1de200bc0011466 0xb82026c001009a) (w 0x143c4ea40518002 0x1e42868a2880a7 0xa00bc3f1002e 0xfc42df8017004e)))) (q (q (q (w 0x5e2848f370a1e 0x29f2013c001005d 0xbb2018c0170062 0x9c660405581ea) (w 0x184156809680c7 0x409d86590b9a 0x159c01c882e80c3 0x184026837307da)) (q (w 0x1cb453484270d16 0x38ec0d483c30dea 0x106453c89fd1762 0x8d44998bbb1772) (w 0x1e40a180ed1442 0x37842a882eb1bb6 0x27940318a530b26 0x4ec0288027146a))) (q (q (w 0xc42688017076a 0x1cc2c940398002 0x18600b8c6e809b 0xf0c396835314d1) (w 0x14144f28a7910e6 0x1e40768a21046a 0x37842a882eb01fa 0x27f40308a530b26)) (q (w 0xc42688017146a 0x7d2030c0010072 0xac4ea80f90786 0xb0c4e9894506da) (w 0xed44f68a33145a 0x40988729005a 0x13441f58bc90a16 0x195c0f8402b8002))))))) (q (q (q (q (q (q (w 0x292c52880810586 0x13451489f10906 0xfac0988c210056 0xc42688061005a) (w 0x1502015c0010072 0x5c018802b0606 0xae000802b0bde 0x5e01580171315)) (q (w 0x4552831f1575 0xe401581028073 0x16f200bc031002e 0x1dec3d0402b8d16) (w 0x14ec2ef882f1586 0x38fc56586950a6a 0x6a45988bd51426 0xf0c51689231916))) (q (q (w 0x28bc00c82eb0e86 0xc9c0028757144e 0x42c680170e0e 0xc400e89ec8063) (w 0x402a40319466 0xc28780308073 0x1aa450940318a12 0x322c0d48d4d1662)) (q (w 0x1d0c38387570786 0xb6c4f6404d9246 0x5c51382eb009a 0xc4284850f0002) (w 0x29fc5ec40318006 0x3c0c16e8084809b 0x150202ac00100da 0xd743b040618062)))) (q (q (q (w 0x301c37885d30cb2 0x5c1da80f90202 0x42c68327000a 0x9a4136803480c7) (w 0x1eb402a841101b6 0x8446d584e5047a 0x14d429d884d0406 0x3d4c11583310a62)) (q (w 0x2a9c5468ca500c6 0x20bc41888350ef6 0xfb456586950d2e 0x16fc3a183c31662) (w 0x13445388005076a 0x4ec1398349063a 0x744fe83890a0a 0xbac4998017064e))) (q (q (w 0x29e400c8a6900c2 0x660008031148a 0x35fc2f989cb0279 0x16ec13b872d1872) (w 0x2cc4344868b14d2 0x5c1c484d10e86 0x18400082eb1266 0x6600c8031148a)) (q (w 0x2afc2c08ced0501 0x16341db83d112aa 0x6416d89fc806b 0x6676a80010062) (w 0xc0fe82eb1245 0x289a018c0010a1e 0x44918a2905d6 0xc9c1f282e680ab))))) (q (q (q (q (w 0xff451640618032 0x5dc054406397ea 0x1cb47ae857b051e 0xe408080630466) (w 0x134400b80030036 0x19e2878a33144e 0x3002031c10100c5 0xedc2f182810dbe)) (q (w 0x3a9c3458581037e 0x28a451689450416 0x188c4f6850d00c6 0x230c59688cd104a) (w 0x18e00b80671966 0x1ed4197884300b9 0x178c33184910dbe 0xf2c1e7814f0bce))) (q (q (w 0x28f41058ea70d16 0x188c1938005147e 0x2a9c59688cd104a 0x19c0318cb31186) (w 0x2cdc054405d802e 0xe40148f5d0952 0x1cb42868a291872 0x289c000805d09a2)) (q (w 0x3ea02ec01900c2 0x172030cc0704e2 0x150202ec5090a1e 0x402e893305d6) (w 0x19e02e8c6e80c7 0x14ec28a82291a99 0x349436a82f70926 0x2d6c2de82451d3a)))) (q (q (q (w 0x141c481a90786 0x1ae3a1820b064e 0x1e7c04d842900ad 0x3740718a730fce) (w 0x208c3fc87d1025e 0x65408087a11042 0x3c41458955121a 0xc9c00287990492)) (q (w 0x4309820b0102 0x15c5ce8a7880af 0x1d0c03589fd006a 0x82c2ee808114e2) (w 0x5c2df8a350c26 0x294c01c80630032 0x6602e8a4500ce 0x139459b80ff1875))) (q (q (w 0x1cb461c89cb0442 0x19c529801914d2 0x1741da8a4509a2 0x14c00cced50002) (w 0x15e0a68030806b 0x322c1c88a1d1289 0x1a9c0258a27006e 0x400b87070eae)) (q (w 0x419f89ec8097 0x1cd446688370762 0x15451980170e0e 0x14428680030096) (w 0x44408c80a88007 0x12e39880610072 0xd402b850f0005 0x1445fa85090032)))))) (q (q (q (q (q (w 0xe00080350196 0x2794522804b0a81 0xe76a80030032 0x660f1836711b5) (w 0x2406c808b0091 0x91201ac00109a2 0xd464589230a72 0x28b41058d3b128a)) (q (w 0x17c28581b513aa 0xe4013802d0eae 0x24c201ac0170006 0xe246458c8906a6) (w 0x1263ab83c31ea6 0x27744f18c870251 0x14c40d9844d0092 0x3e41b780e10152))) (q (q (w 0xa1c175806101f6 0x5c3ab80351386 0xe40138729005a 0xa01ac0010006) (w 0x22017c001005e 0x1e4c2a9873f0de6 0x1ac49286cf1472 0x18dc51380810c26)) (q (w 0x28fc00b83b50b7e 0x4001802d147a 0x275c017820b024a 0xc0168035147a) (w 0x270c3e28042806b 0x172c01a80030e52 0x10e00080350006 0x4024c5ef13d9)))) (q (q (q (w 0x15e001850b0097 0x1f741e880191291 0x82c02b8a510d16 0x308401c872909a2) (w 0x5c3a18003005a 0x642858a4a8033 0x66001804b005a 0x1a2c49f83d10fb9)) (q (w 0xb244fd82050416 0x1d0c00c85ef00c2 0x308401c8729002e 0x10c0008003005a) (w 0x273a00cc035005e 0xd400180190bde 0x17bc00140198002 0xd400c89ef0002))) (q (q (w 0x42a980088033 0x388c05b86f30013 0x6428185070006 0xcc45768e3e806b) (w 0x141c10589231916 0xd447d8039820e 0xbc01680190eae 0xd600183c3002e)) (q (w 0x20944768dbf1465 0x41c283820b0662 0xc01688fb002e 0xbc00c80350786) (w 0x5c5c48018802f 0xc2838048802f 0xdb400080170032 0xaa001c0010006))))) (q (q (q (q (w 0x42f740178c1a 0xae000833e8033 0x3ca017c0010649 0x407640358002) (w 0x126000831e8087 0xdda025c00101e9 0x41ce40578002 0x18600083a880bb)) (q (w 0xc6a031c00105f9 0x41d140678002 0x1c600083ac80db 0x2aa039c0010775) (w 0x406c40758002 0x1ee00082fa80f3 0x190a042c0010809 0x4216408b8002))) (q (q (w 0x25600084328123 0x210204bc0010869 0x407f40998002 0x27e00083928137) (w 0x1c12050c00105d5 0x402240a58002 0xde0008036808b 0x30a055c00103b1)) (q (w 0x42464940018002 0xde41c38374815b 0x2be4528d5f1f02 0xf0c45e8aed178d) (w 0x2de1e18ea68167 0x261a060c27514f9 0x30e3ee86db1a96 0x29a2037c06f146d)))) (q (q (q (w 0x2912063c9f50032 0xa7404940cb881e 0x1fc58580a9022a 0x20c2a680710ab2) (w 0x1c60de858100f2 0x289203cc2c31bd1 0x2c2005c00b00f6 0x17a03dc0bf097e)) (q (w 0x12c054407f9982 0x11fc02c40438086 0xc0078421160e 0x12e013807e801f) (w 0x3e421181d70661 0x16610584f909ea 0x3d8c08a80c5005d 0x19941c5402f89ee))) (q (q (w 0x91405980c31d3a 0x1d0c38683891a9a 0x1fe10583c30c0e 0x12a041c20b0b1d) (w 0x12e02f80030116 0x33d445782bd0149 0x336c3a186070416 0x1c34345865b048e)) (q (w 0x12e76d804a80bf 0x22e0018b0914bd 0x24e001850f1455 0x29742c980490861) (w 0x2984001804b1476 0x12429540a58006 0x2e437786f30eea 0x13b404585510a0e))))))))) (q (q (q (q (q (q (q (w 0x298402e878d014a 0xc52e804b0b1a 0x22e2b28a9880bb 0x20403580a11251) (w 0x28ac01389f30bfe 0x15c00c8e2714ae 0x12c0498a5f005a 0x28ec02e8a5d14b2)) (q (w 0x3452f406b8006 0xc03589db0126 0x24a2052c50900d7 0x1dc0ca882f179e) (w 0x1bcc4a580b50ef6 0x2e405683310dde 0x163401385070416 0xb452b804b0f26))) (q (q (w 0x297c00181070786 0x17452e806b014a 0x344ed405d8006 0xc0528a5f00ba) (w 0x1741a089f280bb 0xc0528a5f00d6 0xa2c06b837080bb 0xf943c68f370862)) (q (w 0x1c24012406b8006 0x1de3ef80258c06 0x33bc2498571015e 0xf244718f811abe) (w 0x340c4618aa7110a 0x2a340c388cd106e 0x1d0c3848735118a 0x9418640a580ba)))) (q (q (q (w 0x2940b980e9065a 0x61c44288cd104a 0xf0c3a188c5151a 0x1cd44618aa715ca) (w 0x34b2012c05d0e12 0x2a600184d1010a 0x1c24025806b07e1 0x1522035c3c300ba)) (q (w 0x2a6448f82b906be 0x4046b5836b117a 0x23344128837033e 0x187439a88c3154e) (w 0xf0c5e3805d0e12 0x187439a88cd104a 0x2512057c05d0e12 0xfc408e850f0b02))) (q (q (w 0x1ae03580af0096 0x942c683950061 0xc9c0028f810c96 0x3222012c04b0786) (w 0x9445280e9000e 0x357c32585650142 0x1c2402587351f02 0xc9c00283c300ba)) (q (w 0x21cc02140078eae 0x2b2c014856509ca 0x322c0d4872d1872 0x134405080550c1e) (w 0x1d0c003861b00c2 0x16341e1806b0eae 0x1e001805d0096 0x24f4012c5810239))))) (q (q (q (q (w 0xdcc21883f08053 0x233441b804b117a 0x15602e87090e6a 0xa4022c3910089) (w 0x12c02a858d08f2 0x7c1f84029800e 0x17402580290c3a 0x2c400401f87ca)) (q (w 0x35ac68380a519de 0x2a9c4668837033e 0x231454681871186 0x1743a187090e6a) (w 0x14c1c880408017 0x1c0ea800b0096 0x144592400b803e 0x174003800b0c3a))) (q (q (w 0x143c03740078006 0x1c025800b8b1a 0x7b403b8c24803f 0x15c414886df05ee) (w 0x1e844bf864b0aee 0xc9c002836b176e 0x2a3444288cd104a 0x1743848735118a)) (q (w 0x143c00d40298e86 0x7c003804b0052 0x187400e82c88037 0x1c02e801b0c06) (w 0x12c28780108037 0x1e0fe801b000e 0x10c04885431a11 0x160410f81751872)))) (q (q (q (w 0x4600184d100c2 0x1e003850f1465 0x16c05182d700f5 0x11fc02181c9156a) (w 0xa2c77b80751ade 0x37846ed85930aa2 0x1e3479784d10862 0x2644fe401b8006)) (q (w 0x3040d1801a803f 0x9402583e50b1a 0x6e025858d0182 0x6c00f80190605) (w 0x12c2c680070182 0x7e0238a448037 0x7a012c01112a9 0x12c2c680c10036))) (q (q (w 0x284025401b800e 0x199c1488168803f 0x2cc4565853b0a6a 0x2f54014cd4d009a) (w 0x106c00f89330712 0x1d0c4aa808d0202 0xc9c002805d0e1a 0xf0c00d800714e2)) (q (w 0x29a429d838a8083 0x445ea8b311596 0x7c49985050712 0x12c2c6804102e2) (w 0xc9c002870d0e86 0x6c02e800714e2 0x15945c940418786 0x2c1c09785a90f96)))))) (q (q (q (q (q (w 0x36ac2728dc301b6 0x12c26880610202 0x17942fd40478006 0x168c61c8a6909e2) (w 0x1d5c023854f1396 0x13441e88a350102 0xc025828b032a 0x17400e804b0f32)) (q (w 0x6c02089fd12aa 0x27f43cc8249000e 0x106003804b0082 0x69c64583c303f5) (w 0x195c4a6404d8eae 0x1340408047127e 0x95c35286cb055a 0x11f403387030eaa))) (q (q (w 0x166400a8d091b56 0x2a42b2857f0b3a 0x6c3ab84d10516 0x15c00c8729064e) (w 0x12c1438793004e 0x7c020802d1a3e 0x4c49f40158006 0x6400f8015089a)) (q (w 0x16dc02c40138082 0x1d5c1e18bd51912 0x362c36540158e1a 0x355444882ad110a) (w 0x104400a80c7195e 0x26c7c685311eea 0xdbc0b58423093e 0x1c342688b6101c2)))) (q (q (q (w 0x1e4c0138729005a 0x311c0258345032a 0x16041a281bb037a 0x12c02080270026) (w 0x4e00d800700ba 0x16542b28c4b14d1 0x13946e180431882 0x20bc553806109a2)) (q (w 0x14c429d85350cce 0xe247df8d4d07da 0x287c38687430792 0x5401589fc802b) (w 0x255400f8933032e 0x6c003805d13ca 0x159405440418026 0xf2400f8c871596))) (q (q (w 0x3449e89cf033e 0x1d5c02087290032 0x106009801b0e86 0x1d7a023c21b0095) (w 0x26e44188a8d01a2 0x273c643891b11ee 0xd1400681bb037a 0x16040238019004e)) (q (w 0x1c02580130082 0x6c38687430eae 0x187c51a401380ba 0x3efc20d80288083) (w 0x65c38687430712 0x27f2014c3d10202 0x25544f28029003a 0x1045388a1f1266))))) (q (q (q (q (w 0x106020801c808f 0x65c023801513fa 0x1402023c93312aa 0x2cc4565853b0a6a) (w 0x14141c483c317aa 0x29c43a1804b0b1a 0x1364f28933143e 0x5c402089fd0722)) (q (w 0x1c025801f008e 0x4c02e801b0e1a 0x12c00985ff1ef6 0x4c0138a448027) (w 0x154c1124041800e 0x10469882c11202 0x32c522804b033e 0x15d41e880070026))) (q (q (w 0x1c52289d70bda 0x340118013128e 0x12c0098007148a 0x16340d4807e8083) (w 0x249401385750096 0x281402e801b0082 0x344eb80cb147e 0x4e0098007148a)) (q (w 0x6e009801f1485 0x4c003802714f1 0x11e1748ec68083 0xc0168a430e52) (w 0x14c42b280e080ab 0x1c341c48fbf1596 0x24c402a807d0e86 0x67c1e480410036)))) (q (q (q (w 0x644fd805d12a6 0x1c53c8a430096 0xe444f140598026 0x10402a807d00fe) (w 0x16400d89310352 0x29b450d805d0b1a 0x644fd802d14ce 0x290c025800714f2)) (q (w 0x4e76a80078026 0x405582790401 0xc01a806102de 0x4a00dc7010003) (w 0x1ec0e44035804e 0x32a42c184a5007a 0x19d435f80bb0842 0x16a454f84e509c6))) (q (q (w 0x25408f80490b66 0x25c45d817d009e 0xc3c980570aa2 0x2b40118944807b) (w 0xb4516820b0072 0x12c1f2803d00fa 0x1c5c485070786 0x69a011c0350026)) (q (w 0x8c00980070a0e 0x8c00680128047 0x8e024817c8027 0x1e003801300c9) (w 0x4e003868b0105 0x295a01ac003011d 0xe600189db0026 0xb0c0098c891ecd))))))) (q (q (q (q (q (q (w 0xec5164013800e 0x251201dc0070a1e 0x4428780a90116 0x209401d872d0096) (w 0x38244618aa7119a 0x14c00380930c2a 0x1de42cf8e3a8077 0x10c6b7817d001e)) (q (w 0x164c2a88de11bb6 0x3e15683730006 0x30403981a5117a 0x2c5c486804b0b1a) (w 0x2bba01ec00713ca 0x24cc2828e3f001e 0x243401e895500e2 0x1cc1f286a7162e))) (q (q (w 0xf0c025858d0182 0x3242007c9e5000e 0xaac23784610066 0x191c36d86d10e92) (w 0x22c465284251522 0x1dec5968aa7110a 0x3c4178831106a 0x1a2c2db80c3041e)) (q (w 0x29c452f8005000e 0xc51a89e50786 0x12c01e8024801f 0x9601d800f14d2) (w 0x44054808b12a9 0x2a9c39689e50096 0x29a4012882f0ef6 0x28d2007c03b001e)))) (q (q (q (w 0x297c003800f0c2e 0xf9417380030076 0x3241c48030801f 0x192c41b8a8d154e) (w 0x3e0446688c51186 0xf0c05b8b030e6a 0x3c3838005000e 0x28448d40258006)) (q (w 0x276c5518e0906fe 0x1c353804b03aa 0x3c0128003000a 0x24cc014804c804b) (w 0x1c344f28a71000a 0x94050800314be 0x112007c04b001e 0x1c025805100f2))) (q (q (w 0x2c0c1834025801e 0x944198b230a1e 0xcd2014c003000e 0x12c26880851bc2) (w 0x29a400180070d4e 0x144421e84008067 0x329c51a80330d16 0x20d459688b100a2)) (q (w 0x297c0608025105e 0x1c025858d0052 0x24ca012c003001e 0xdc02580150142) (w 0xa404e800314be 0x3e025800f004a 0x1a9c03e8047004d 0x12c394802d000e))))) (q (q (q (q (w 0x307414f40158006 0xa6013800e804b 0x18644e68d0b05f1 0x295c3bd87f70202) (w 0x20bc41989dd03b6 0x67c1e480791686 0xc00382c30e86 0x276c00b8a568067)) (q (w 0x4a00bc003000e 0x18643ab804b0142 0x77c017403b800e 0x1b8448d842306e6) (w 0x5747e184630b02 0xec4ee893d0d16 0xcc00b870d0cb6 0x1c00280290586))) (q (q (w 0x12c02b8733005a 0x3400780150e86 0xd4523400f801e 0x16b200ac00f0096) (w 0x240429881570386 0x27e45a08db70aca 0x29143cd86151abe 0xf0c1f286a70096)) (q (w 0x5432d870d0eae 0xc0078a3b000e 0x8421c829e802f 0x23941bc848b110a) (w 0x36fc06780a7057e 0x16dc7e1835b1b9a 0xb451e868b0c02 0x543a1865b002e)))) (q (q (q (w 0x3c51f8a3b000e 0x3c4eb80030786 0x3c05e8f38802b 0x860288014802f) (w 0x55c29881bb0001 0x233c5a0894706e6 0x18c1f2804b1ad6 0x196c00a80370c32)) (q (w 0xb0c0078a3b0e1a 0xc00b80070042 0x40068a448003 0x276a000c00f002a) (w 0x29844f981330286 0x2a007c0030b1a 0x5f2005c04b0002 0x273c4f3879100da))) (q (q (w 0x2c03440158006 0x5e013804b0002 0x230c59689790029 0x1c00b86190e6a) (w 0x12c000800f0e12 0xfc2007c0010592 0x54025800f0286 0x1cfa007c04b0002)) (q (w 0x2ac4016872905d2 0x3c060807300d2 0x5c04486a70b1a 0xc0258001000e) (w 0x2c0068068801f 0x2e000804b001e 0x1a2c4f989f704dd 0x7400180070c12)))))) (q (q (q (q (q (w 0x3e00580050002 0x4469685650291 0xdfc00f84d1010a 0x1cd46e0872d0096) (w 0x24c00387070c2a 0xc0058005001e 0x10440308daa801f 0x2d04298800f0c9a)) (q (w 0x1cd446288850cb6 0x2c38380930c2a 0x4164400f800e 0x2c659865b0462) (w 0xdfc0184015800e 0x3c6598093000a 0x253a00bc0070016 0x332c1b584ab05a6))) (q (q (w 0x5400b864b13be 0x22c40498ce90a62 0x32cc46288cb151a 0x2c025800f0c46) (w 0x644f9400f800e 0x1dca00ac00314be 0x36ac2b28411004a 0x14c402b800701c2)) (q (w 0x31c79089ed007e 0x1c3435389fd005a 0x5e0038001002a 0x104447281551275) (w 0x36ac7dc8a85010e 0x15940cb83d10202 0x34b449989551396 0x28404280111872)))) (q (q (q (w 0x1d0c025806109a2 0x3a3c39689e50cb6 0xc00386a7146a 0x7400b4011818e) (w 0x213a00bc00b001e 0x76455853b0fd6 0x2cb46748989013e 0xf2c57588af0d82)) (q (w 0x3e3c4bc81b7048e 0x31c3458cf50416 0x27dc4fe89cf005a 0x196c38680050e86) (w 0x7e00380150c32 0x2cb467489890039 0x17c12388af0d82 0x33d41058f8f12f2))) (q (q (w 0x196c38687430d16 0x4400ec0070c32 0x7c00c8a7113ca 0x140078015002e) (w 0xe62005c00b0002 0x3e000800b0056 0xac000800d13f9 0x27ba005c00b001e)) (q (w 0x6005800104ba 0x183401c400b8a12 0x297c0168a57000e 0x297c01380030016) (w 0x2007c0030016 0x5601380119daa 0xb9c50187890045 0xc02580070d4e))))) (q (q (q (w 0x7e00a83e5002f 0x241b981bb0035 0x4c7b3894d0aa6 0x1c16186190ade) (w 0xb42c6800b0182 0x11b47aa40098096 0x3e3c23182470312 0x1a2c2db835b132a)) (q (w 0xb400489df13ba 0x196c3868743000a 0x7c0608ae9001e 0x1c161858d0016) (w 0xb9c02580150002 0x5a000c3e5002a 0x12c2c680c10286 0x27d2003c0150016))) (q (q (w 0x144f989f7003a 0xb400380150002 0x4400c80030022 0x279400c89ce8007) (w 0x600580010006 0x800d0021 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  intro h12 h28 h44 h59 h63 h64 h76 h92 h100 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695528 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z932,(R Z4079 u100 100),Z932,Z932⟩,(R u37 (R u1 Z1666 1) 37),Z2648⟩,⟨⟨(R u12 Z161 12),Z3774,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u85 Z1112 85),(R u101 Z1939 101),Z2799⟩,⟨⟨(R u12 Z518 12),Z3908,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u121 Z1271 121),(R u44 Z2228 44),(R u121 Z2944 121)⟩,⟨⟨Z749,Z4003,Z749,Z749⟩,Z1511,Z2415,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3577,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z979,Z4098,Z979,Z979⟩,(R Z1761 u100 100),Z2664⟩,⟨⟨Z331,Z3816,Z331,Z331⟩,(R u85 Z1159 85),(R u101 Z1997 101),Z2851⟩,⟨⟨(R u12 Z567 12),Z3948,(R u12 Z567 12),(R u12 Z567 12)⟩,(R u92 Z1327 92),(R u101 Z2310 101),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u12 Z784 12),Z4024,(R u12 Z784 12),(R u12 Z784 12)⟩,Z1537,Z2475,Z3318⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1021,Z4128,Z1021,Z1021⟩,(R u44 Z1833 44),(R Z2697 u100 100)⟩,⟨⟨Z403,Z3854,Z403,Z403⟩,Z1199,Z2051,Z2903⟩,⟨⟨Z648,Z3967,Z648,Z648⟩,(R u92 Z1422 92),(R Z2355 u42 42),Z3105⟩,⟨⟨Z817,Z4042,Z817,Z817⟩,Z1559,Z2542,Z3388⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1077 21),Z4146,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u101 Z1901 101),Z2767⟩,⟨⟨Z465,Z3880,Z465,Z465⟩,Z1224,(R (R u106 Z2164 106) u108 108),(R u57 Z2928 57)⟩,⟨⟨Z705,Z3985,Z705,Z705⟩,(R u21 Z1461 21),Z2375,(R Z3182 u64 64)⟩,⟨⟨Z894,Z4060,Z894,Z894⟩,(R Z1603 u127 127),(R Z2615 u59 59),Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3540,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z944,Z4085,Z944,Z944⟩,(R u101 (R u65 Z1692 65) 101),Z2652⟩,⟨⟨Z258,Z3780,Z258,Z258⟩,(R u21 Z1131 21),Z1958,Z2806⟩,⟨⟨Z531,Z3913,Z531,Z531⟩,Z1282,(R u44 (R u12 Z2233 12) 44),(R u57 Z2948 57)⟩,⟨⟨Z771,Z4009,Z771,Z771⟩,Z1516,(R Z2432 u127 127),Z3302⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3602,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z983,(R Z4105 u100 100),Z983,Z983⟩,Z1775,Z2670⟩,⟨⟨Z335,Z3825,Z335,Z335⟩,(R u85 Z1170 85),Z2009,Z2860⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z3953,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,Z1358,(R u101 Z2317 101),(R u121 Z3028 121)⟩,⟨⟨(R u12 Z789 12),Z4028,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1543,(R Z2482 u108 108),Z3325⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3652,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1038,Z4133,Z1038,Z1038⟩,(R u37 Z1878 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z429,Z3861,Z429,Z429⟩,Z1203,(R Z2058 u100 100),Z2908⟩,⟨⟨(R Z669 u69 69),Z3972,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u92 Z1429 92),(R u106 Z2361 106),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z824 u76 76),Z4046,(R Z824 u76 76),(R Z824 u76 76)⟩,(R u63 Z1563 63),Z2565,Z3428⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3727,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1083 21),Z4151,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u37 Z1907 37),Z2776⟩,⟨⟨Z491,Z3884,Z491,Z491⟩,Z1229,(R u106 Z2168 106),(R u121 Z2932 121)⟩,⟨⟨Z719,Z3989,Z719,Z719⟩,(R u85 Z1487 85),(R u63 Z2388 63),Z3187⟩,⟨⟨Z899,Z4065,Z899,Z899⟩,Z1609,(R Z2620 u59 59),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z956,Z4089,Z956,Z956⟩,Z1712,Z2656⟩,⟨⟨Z287,Z3786,Z287,Z287⟩,(R u21 Z1142 21),(R u37 Z1970 37),(R u63 Z2814 63)⟩,⟨⟨Z554,Z3940,Z554,Z554⟩,(R Z1310 u28 28),(R u44 (R Z2244 u42 42) 44),(R u57 Z2955 57)⟩,⟨⟨Z775,Z4013,Z775,Z775⟩,Z1520,(R u44 Z2440 44),Z3306⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,(R Z4109 u100 100),Z990,Z990⟩,Z1810,Z2678⟩,⟨⟨(R Z349 u69 69),Z3829,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1188,Z2023,Z2882⟩,⟨⟨Z618,Z3957,Z618,Z618⟩,(R (R Z1366 u28 28) u59 59),Z2329,(R u121 Z3041 121)⟩,⟨⟨(R u12 Z794 12),Z4032,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1547,(R Z2486 u108 108),Z3331⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3660,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u85 Z1062 85),Z4137,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u101 Z1889 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z443 65),Z3868,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1215,(R u121 (R u106 Z2093 106) 121),(R u57 Z2915 57)⟩,⟨⟨Z677,Z3976,Z677,Z677⟩,(R u92 Z1438 92),(R u106 Z2367 106),(R u121 Z3138 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4051,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u63 Z1572 63),Z2588,Z3437⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3749,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u85 Z1104 85),Z4156,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u37 Z1913 37),Z2791⟩,⟨⟨(R u106 Z503 106),Z3899,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u57 Z1239 57),(R Z2196 u59 59),(R u121 Z2936 121)⟩,⟨⟨Z724,(R Z3993 u100 100),Z724,Z724⟩,Z1496,(R u63 Z2398 63),Z3205⟩,⟨⟨Z908,Z4070,Z908,Z908⟩,(R (R Z1631 u28 28) u64 64),Z2639,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z968,Z4093,Z968,Z968⟩,(R u106 Z1755 106),Z2660⟩,⟨⟨Z300,Z3793,Z300,Z300⟩,Z1154,(R u101 Z1987 101),Z2829⟩,⟨⟨Z558,Z3944,Z558,Z558⟩,(R u92 Z1316 92),(R u37 Z2287 37),(R u121 Z2976 121)⟩,⟨⟨Z779,Z4019,Z779,Z779⟩,Z1530,Z2465,Z3310⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1014 u28 28),Z4124,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1819,Z2686⟩,⟨⟨Z378,Z3835,Z378,Z378⟩,Z1193,Z2031,Z2887⟩,⟨⟨(R Z643 u5 5),Z3963,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u92 Z1375 92),Z2345,(R u92 Z3091 92)⟩,⟨⟨Z806,Z4037,Z806,Z806⟩,Z1554,Z2511,Z3339⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1068 85),Z4142,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u101 Z1894 101),Z2753⟩,⟨⟨Z455,Z3876,Z455,Z455⟩,Z1220,(R u121 Z2106 121),(R u57 Z2924 57)⟩,⟨⟨Z694,Z3981,Z694,Z694⟩,(R u92 (R Z1445 u76 76) 92),Z2371,Z3178⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4056,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1587,Z2592,Z3449⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3757,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u85 Z1108 85),Z4162,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u101 Z1934 101),Z2795⟩,⟨⟨Z512,Z3903,Z512,Z512⟩,(R u57 Z1251 57),(R Z2219 u108 108),(R u121 Z2940 121)⟩,⟨⟨Z737,Z3999,Z737,Z737⟩,Z1504,Z2404,Z3209⟩,⟨⟨Z927,Z4074,Z927,Z927⟩,(R u92 Z1644 92),Z2644,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z936,(R Z4080 u100 100),Z936,Z936⟩,(R u37 (R u1 Z1672 1) 37),Z2649⟩,⟨⟨Z173,Z3775,Z173,Z173⟩,Z1128,(R u101 Z1940 101),Z2802⟩,⟨⟨(R u12 Z519 12),Z3909,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u121 Z1274 121),(R u44 (R u12 Z2230 12) 44),(R u121 Z2945 121)⟩,⟨⟨Z759,Z4004,Z759,Z759⟩,Z1512,Z2417,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨Z35,Z3578,Z35,Z35⟩,⟨Z980,Z4099,Z980,Z980⟩,Z1765,Z2665⟩,⟨⟨Z332,Z3817,Z332,Z332⟩,(R u85 Z1166 85),(R u101 Z1998 101),(R Z2856 u127 127)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z3949 u100 100),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,(R u92 Z1328 92),(R u101 Z2311 101),(R u121 Z2981 121)⟩,⟨⟨Z785,Z4025,Z785,Z785⟩,Z1539,Z2476,Z3319⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 Z1023 92),Z4129,(R u92 Z1023 92),(R u92 Z1023 92)⟩,(R u44 Z1836 44),(R Z2698 u100 100)⟩,⟨⟨Z404,Z3858,Z404,Z404⟩,Z1200,Z2052,Z2904⟩,⟨⟨(R Z665 u69 69),Z3968,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u92 Z1424 92),(R u106 Z2356 106),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z818,Z4043,Z818,Z818⟩,(R u63 Z1560 63),Z2554,Z3395⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3721,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1078 21),Z4148,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u101 (R Z1904 u69 69) 101),Z2768⟩,⟨⟨(R u12 Z470 12),Z3881,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1225,(R (R u106 Z2165 106) u108 108),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z708,Z3986,Z708,Z708⟩,(R u85 Z1475 85),Z2379,Z3183⟩,⟨⟨Z896,Z4061,Z896,Z896⟩,(R Z1605 u127 127),(R Z2616 u59 59),Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3545,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z945,Z4086,Z945,Z945⟩,(R u101 (R u65 Z1698 65) 101),Z2653⟩,⟨⟨Z262,Z3782,Z262,Z262⟩,(R u21 Z1133 21),(R u37 Z1959 37),(R u63 Z2811 63)⟩,⟨⟨Z538,Z3914,Z538,Z538⟩,Z1288,(R u44 (R u12 Z2241 12) 44),(R u57 Z2950 57)⟩,⟨⟨Z772,Z4010,Z772,Z772⟩,Z1517,(R Z2434 u127 127),Z3303⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3608,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z984,(R Z4106 u100 100),Z984,Z984⟩,Z1787,Z2674⟩,⟨⟨Z336,Z3826,Z336,Z336⟩,(R u85 Z1171 85),Z2011,Z2863⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z3954,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2320 101),(R u121 Z3029 121)⟩,⟨⟨(R u12 Z790 12),Z4029,(R u12 Z790 12),(R u12 Z790 12)⟩,Z1544,(R Z2483 u108 108),Z3326⟩⟩,⟨⟨⟨Z88,Z3653,Z88,Z88⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4134,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u37 Z1879 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z434 65),Z3862,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1205,(R Z2060 u100 100),Z2909⟩,⟨⟨(R Z670 u69 69),Z3973,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u92 Z1431 92),(R u106 Z2362 106),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z826 u76 76),Z4047,(R Z826 u76 76),(R Z826 u76 76)⟩,(R u63 Z1566 63),Z2567,Z3432⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3742,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1085 21),Z4152,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u37 Z1908 37),Z2777⟩,⟨⟨(R u106 Z492 106),Z3885,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1230,(R (R u106 Z2169 106) u108 108),(R u121 Z2933 121)⟩,⟨⟨Z720,Z3990,Z720,Z720⟩,(R u85 Z1488 85),(R u63 Z2390 63),Z3188⟩,⟨⟨Z901,Z4066,Z901,Z901⟩,(R (R Z1628 u28 28) u64 64),Z2626,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z957,Z4090,Z957,Z957⟩,Z1724,Z2657⟩,⟨⟨Z288,Z3787,Z288,Z288⟩,(R u21 Z1143 21),(R u37 Z1972 37),(R u63 Z2815 63)⟩,⟨⟨Z555,Z3941,Z555,Z555⟩,(R Z1311 u28 28),Z2276,(R u121 Z2973 121)⟩,⟨⟨Z776,Z4014,Z776,Z776⟩,Z1521,(R u44 Z2448 44),Z3307⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z992,(R Z4110 u100 100),Z992,Z992⟩,Z1811,Z2680⟩,⟨⟨(R Z352 u69 69),Z3830,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1189,Z2025,(R Z2883 u64 64)⟩,⟨⟨Z619,Z3958,Z619,Z619⟩,(R Z1367 u59 59),Z2332,Z3052⟩,⟨⟨(R u12 Z795 12),Z4034,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1548,(R Z2487 u108 108),Z3333⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3661,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1064 85),Z4138,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u101 Z1890 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z446 65),Z3873,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1216,(R u121 (R u106 Z2096 106) 121),(R u57 Z2916 57)⟩,⟨⟨Z678,Z3977,Z678,Z678⟩,(R u92 (R Z1441 u76 76) 92),(R u106 Z2368 106),(R u121 Z3150 121)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4052,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u63 Z1573 63),Z2589,Z3439⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3752,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u85 Z1105 85),Z4157,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u37 Z1915 37),Z2792⟩,⟨⟨(R u106 Z504 106),Z3900,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u57 Z1242 57),Z2214,(R u121 Z2937 121)⟩,⟨⟨Z731,(R Z3994 u100 100),Z731,Z731⟩,Z1500,(R u63 Z2399 63),Z3206⟩,⟨⟨Z922,Z4071,Z922,Z922⟩,(R (R Z1632 u28 28) u64 64),Z2641,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,Z4095,Z969,Z969⟩,(R u106 Z1756 106),Z2661⟩,⟨⟨Z305,Z3794,Z305,Z305⟩,(R u85 Z1156 85),(R u101 Z1988 101),Z2838⟩,⟨⟨(R Z559 u76 76),Z3945,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u92 Z1317 92),(R u37 Z2291 37),(R u121 Z2977 121)⟩,⟨⟨Z780,Z4020,Z780,Z780⟩,Z1532,Z2469,(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1015 u28 28),Z4125,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1822,Z2688⟩,⟨⟨Z400,Z3839,Z400,Z400⟩,Z1194,Z2045,Z2893⟩,⟨⟨(R Z644 u5 5),Z3964,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u92 Z1377 92),Z2349,(R u92 Z3093 92)⟩,⟨⟨Z807,(R Z4038 u100 100),Z807,Z807⟩,Z1556,(R u121 Z2516 121),Z3341⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1069 85),Z4143,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u101 Z1895 101),Z2764⟩,⟨⟨Z459,Z3877,Z459,Z459⟩,Z1221,(R u106 Z2148 106),(R u57 Z2925 57)⟩,⟨⟨Z697,Z3982,Z697,Z697⟩,(R u92 (R Z1446 u76 76) 92),(R u106 Z2372 106),(R Z3179 u64 64)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4057,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1591,Z2593,Z3452⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3762,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u85 Z1109 85),Z4163,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u101 Z1936 101),Z2796⟩,⟨⟨(R u12 Z513 12),Z3904,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1256,(R Z2220 u108 108),(R u121 Z2941 121)⟩,⟨⟨Z745,Z4000,Z745,Z745⟩,Z1506,Z2409,Z3210⟩,⟨⟨Z928,Z4075,Z928,Z928⟩,(R u92 Z1650 92),Z2645,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3524,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z941,Z4083,Z941,Z941⟩,(R u37 (R u1 Z1677 1) 37),Z2650⟩,⟨⟨Z179,Z3776,Z179,Z179⟩,Z1129,(R u101 Z1941 101),Z2803⟩,⟨⟨(R u12 Z520 12),Z3911,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u121 Z1277 121),(R u44 Z2231 44),Z2946⟩,⟨⟨Z763,Z4007,Z763,Z763⟩,Z1513,Z2421,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3579,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z981,Z4100,Z981,Z981⟩,Z1771,Z2666⟩,⟨⟨Z333,Z3820,Z333,Z333⟩,(R u85 Z1167 85),(R u101 Z1999 101),(R Z2858 u127 127)⟩,⟨⟨(R u12 Z570 12),Z3951,(R u12 Z570 12),(R u12 Z570 12)⟩,Z1339,(R u101 Z2313 101),(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z787,Z4026,Z787,Z787⟩,Z1541,Z2477,Z3321⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 Z1026 92),Z4130,(R u92 Z1026 92),(R u92 Z1026 92)⟩,Z1841,(R Z2699 u100 100)⟩,⟨⟨Z405,Z3859,Z405,Z405⟩,Z1201,Z2053,Z2906⟩,⟨⟨(R Z666 u69 69),(R Z3969 u100 100),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u92 Z1425 92),Z2358,(R u57 Z3111 57)⟩,⟨⟨Z819,Z4044,Z819,Z819⟩,Z1561,Z2562,Z3399⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1080 21),Z4149,(R u21 Z1080 21),(R u21 Z1080 21)⟩,Z1905,Z2770⟩,⟨⟨(R u12 Z471 12),Z3882,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1226,(R (R u106 Z2166 106) u108 108),(R u121 Z2930 121)⟩,⟨⟨Z709,Z3987,Z709,Z709⟩,(R u85 Z1481 85),Z2382,(R Z3184 u64 64)⟩,⟨⟨Z897,Z4062,Z897,Z897⟩,Z1606,(R Z2618 u59 59),Z3467⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3557,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z946,Z4087,Z946,Z946⟩,(R u101 (R u65 Z1703 65) 101),Z2654⟩,⟨⟨Z284,Z3783,Z284,Z284⟩,(R u21 Z1140 21),(R u37 Z1960 37),Z2812⟩,⟨⟨Z550,Z3915,Z550,Z550⟩,Z1305,(R u44 (R u12 Z2242 12) 44),(R u57 Z2951 57)⟩,⟨⟨Z773,Z4011,Z773,Z773⟩,Z1518,Z2435,Z3304⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z985,(R Z4107 u100 100),Z985,Z985⟩,Z1808,Z2675⟩,⟨⟨Z344,Z3827,Z344,Z344⟩,Z1182,Z2017,(R Z2880 u64 64)⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z3955,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2322 101),(R u121 Z3039 121)⟩,⟨⟨Z791,Z4030,Z791,Z791⟩,Z1545,(R Z2484 u108 108),Z3327⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3654,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1060 85),Z4135,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u37 Z1882 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z437 65),Z3864,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1206,(R u57 Z2083 57),Z2910⟩,⟨⟨Z671,Z3974,Z671,Z671⟩,(R u92 Z1433 92),Z2365,(R u57 Z3124 57)⟩,⟨⟨Z830,Z4048,Z830,Z830⟩,(R u63 Z1569 63),Z2579,Z3433⟩⟩,⟨⟨⟨Z141,Z3746,Z141,Z141⟩,⟨(R u21 Z1086 21),Z4154,(R u21 Z1086 21),(R u21 Z1086 21)⟩,(R u37 Z1910 37),Z2778⟩,⟨⟨(R u106 Z495 106),Z3886,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1231,Z2170,(R u121 Z2934 121)⟩,⟨⟨Z721,Z3991,Z721,Z721⟩,(R u85 Z1490 85),(R u63 Z2392 63),Z3192⟩,⟨⟨Z903,(R Z4067 u100 100),Z903,Z903⟩,(R (R Z1629 u28 28) u64 64),Z2630,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3568,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z959,Z4091,Z959,Z959⟩,Z1728,Z2658⟩,⟨⟨Z289,Z3789,Z289,Z289⟩,(R u21 Z1144 21),(R u101 Z1985 101),(R u63 Z2823 63)⟩,⟨⟨Z556,Z3942,Z556,Z556⟩,(R Z1312 u28 28),(R u37 Z2278 37),(R u121 Z2974 121)⟩,⟨⟨Z777,Z4017,Z777,Z777⟩,Z1524,(R Z2459 u64 64),Z3308⟩⟩,⟨⟨⟨Z61,Z3617,Z61,Z61⟩,⟨(R Z1011 u28 28),(R Z4111 u100 100),(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R Z1813 u100 100),Z2682⟩,⟨⟨Z353,Z3832,Z353,Z353⟩,Z1190,Z2028,(R Z2884 u64 64)⟩,⟨⟨Z621,Z3959,Z621,Z621⟩,(R u92 Z1369 92),Z2339,(R (R (R Z3074 u28 28) u59 59) u64 64)⟩,⟨⟨(R u12 Z796 12),Z4035,(R u12 Z796 12),(R u12 Z796 12)⟩,Z1550,Z2488,Z3334⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3663,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1065 85),Z4139,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u101 Z1891 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z449 65),Z3874,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1217,(R u121 (R u106 Z2100 106) 121),(R u57 Z2918 57)⟩,⟨⟨Z681,Z3978,Z681,Z681⟩,(R u92 (R Z1443 u76 76) 92),Z2369,(R Z3155 u127 127)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4053 u100 100),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1574,Z2590,Z3446⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3753,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u85 Z1106 85),Z4158,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1932 101),Z2793⟩,⟨⟨(R u106 Z505 106),Z3901,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u57 Z1245 57),(R Z2217 u108 108),(R u121 Z2938 121)⟩,⟨⟨Z735,Z3997,Z735,Z735⟩,Z1501,(R u63 Z2401 63),Z3207⟩,⟨⟨Z924,Z4072,Z924,Z924⟩,(R u92 Z1637 92),Z2642,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3574,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,Z4096,Z971,Z971⟩,Z1757,Z2662⟩,⟨⟨Z308,Z3797,Z308,Z308⟩,(R u85 Z1157 85),(R u101 Z1995 101),Z2839⟩,⟨⟨(R Z562 u76 76),Z3946,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u92 Z1325 92),(R u101 Z2304 101),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u12 Z782 12),Z4021,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1533,Z2470,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 Z1017 92),Z4126,(R u92 Z1017 92),(R u92 Z1017 92)⟩,(R u44 Z1823 44),Z2691⟩,⟨⟨Z401,Z3840,Z401,Z401⟩,Z1195,Z2046,Z2897⟩,⟨⟨Z645,Z3965,Z645,Z645⟩,Z1393,(R Z2351 u42 42),(R u92 Z3096 92)⟩,⟨⟨Z812,Z4040,Z812,Z812⟩,(R u63 Z1557 63),Z2537,Z3347⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3701,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1073 85),Z4144,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u101 Z1896 101),Z2765⟩,⟨⟨(R u12 Z460 12),Z3878,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1222,(R u106 Z2152 106),(R u57 Z2926 57)⟩,⟨⟨Z698,Z3983,Z698,Z698⟩,(R u21 Z1449 21),(R u106 Z2373 106),(R Z3180 u64 64)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4058,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1596,Z2594,Z3454⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3763,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u85 Z1110 85),Z4165,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u101 Z1937 101),Z2797⟩,⟨⟨(R u12 Z515 12),Z3905,(R u12 Z515 12),(R u12 Z515 12)⟩,(R u121 Z1265 121),(R Z2221 u108 108),(R u121 Z2942 121)⟩,⟨⟨Z747,Z4001,Z747,Z747⟩,Z1507,Z2412,(R u63 Z3231 63)⟩,⟨⟨Z929,Z4076,Z929,Z929⟩,Z1656,Z2646,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3525,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z943,Z4084,Z943,Z943⟩,(R u37 (R u1 Z1678 1) 37),Z2651⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3778,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u21 Z1130 21),Z1957,Z2804⟩,⟨⟨(R u12 Z522 12),Z3912,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u121 Z1280 121),(R u44 (R u12 Z2232 12) 44),(R u57 Z2947 57)⟩,⟨⟨Z764,Z4008,Z764,Z764⟩,Z1515,Z2426,Z3301⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3598,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,(R Z4104 u100 100),Z982,Z982⟩,Z1773,Z2667⟩,⟨⟨Z334,Z3823,Z334,Z334⟩,(R u85 Z1168 85),(R u101 Z2000 101),Z2859⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z3952,(R u44 (R u12 Z572 12) 44),(R u44 (R u12 Z572 12) 44)⟩,Z1341,(R u101 Z2316 101),(R u121 Z3027 121)⟩,⟨⟨(R u12 Z788 12),Z4027,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1542,Z2481,Z3322⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1033 92),Z4131,(R u92 Z1033 92),(R u92 Z1033 92)⟩,(R u37 Z1875 37),Z2700⟩,⟨⟨(R u1 Z408 1),Z3860,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1202,Z2057,Z2907⟩,⟨⟨(R Z668 u69 69),Z3971,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u92 Z1427 92),Z2359,(R u57 Z3112 57)⟩,⟨⟨Z823,Z4045,Z823,Z823⟩,(R u63 Z1562 63),Z2563,Z3403⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3724,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u21 Z1081 21),Z4150,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u37 Z1906 37),Z2771⟩,⟨⟨(R u12 Z473 12),Z3883,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1227,(R (R u106 Z2167 106) u108 108),(R u121 Z2931 121)⟩,⟨⟨Z715,Z3988,Z715,Z715⟩,(R u85 Z1482 85),(R u63 Z2385 63),Z3186⟩,⟨⟨Z898,Z4063,Z898,Z898⟩,Z1608,(R Z2619 u59 59),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z954,Z4088,Z954,Z954⟩,(R u101 (R u65 Z1704 65) 101),Z2655⟩,⟨⟨Z286,Z3784,Z286,Z286⟩,(R u21 Z1141 21),(R u37 Z1969 37),Z2813⟩,⟨⟨Z551,Z3916,Z551,Z551⟩,(R Z1309 u28 28),(R u44 (R u12 Z2243 12) 44),(R u57 Z2953 57)⟩,⟨⟨Z774,Z4012,Z774,Z774⟩,Z1519,Z2437,Z3305⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,(R Z4108 u100 100),Z989,Z989⟩,Z1809,Z2677⟩,⟨⟨Z346,Z3828,Z346,Z346⟩,Z1187,Z2019,(R Z2881 u64 64)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z3956,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,(R (R Z1365 u28 28) u59 59),Z2325,(R u121 Z3040 121)⟩,⟨⟨Z793,Z4031,Z793,Z793⟩,Z1546,Z2485,Z3328⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3658,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1061 85),Z4136,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z440 65),Z3866,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1214,(R Z2086 u42 42),Z2911⟩,⟨⟨Z674,Z3975,Z674,Z674⟩,(R u92 Z1435 92),(R u106 Z2366 106),(R u121 Z3137 121)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4050,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u63 Z1571 63),Z2586,Z3434⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3747,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u85 Z1103 85),Z4155,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u37 Z1911 37),Z2790⟩,⟨⟨Z502,Z3897,Z502,Z502⟩,Z1235,(R u44 Z2175 44),(R u121 Z2935 121)⟩,⟨⟨Z723,Z3992,Z723,Z723⟩,(R u85 Z1493 85),(R u63 Z2394 63),Z3198⟩,⟨⟨Z906,Z4069,Z906,Z906⟩,(R Z1630 u64 64),Z2636,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z962,Z4092,Z962,Z962⟩,(R Z1734 u42 42),Z2659⟩,⟨⟨(R Z298 u69 69),Z3792,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1145 21),(R u101 Z1986 101),(R u63 Z2824 63)⟩,⟨⟨Z557,Z3943,Z557,Z557⟩,(R Z1314 u28 28),(R u37 Z2285 37),(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u12 Z778 12),Z4018,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1527,Z2464,Z3309⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1013 u28 28),(R Z4112 u100 100),(R Z1013 u28 28),(R Z1013 u28 28)⟩,(R Z1814 u100 100),Z2684⟩,⟨⟨Z369,Z3833,Z369,Z369⟩,Z1191,Z2030,(R Z2885 u64 64)⟩,⟨⟨Z622,Z3962,Z622,Z622⟩,(R u92 Z1370 92),Z2343,(R u92 Z3085 92)⟩,⟨⟨Z805,Z4036,Z805,Z805⟩,Z1553,(R u57 Z2490 57),Z3337⟩⟩,⟨⟨⟨Z113,Z3665,Z113,Z113⟩,⟨(R u85 Z1066 85),Z4141,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u101 Z1892 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z450 65),Z3875,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1218,(R u121 Z2102 121),(R u57 Z2923 57)⟩,⟨⟨Z692,Z3979,Z692,Z692⟩,(R u92 (R Z1444 u76 76) 92),Z2370,Z3158⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4055,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1582,Z2591,Z3447⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3756,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u85 Z1107 85),Z4159,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 Z1933 101),Z2794⟩,⟨⟨(R Z506 u76 76),Z3902,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u57 Z1248 57),(R Z2218 u108 108),(R u121 Z2939 121)⟩,⟨⟨Z736,Z3998,Z736,Z736⟩,Z1503,(R u63 Z2402 63),Z3208⟩,⟨⟨Z925,Z4073,Z925,Z925⟩,(R u92 Z1643 92),Z2643,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z972,Z4097,Z972,Z972⟩,(R u106 Z1758 106),Z2663⟩,⟨⟨(R Z323 u5 5),Z3810,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1158 85),(R u101 Z1996 101),Z2842⟩,⟨⟨(R u12 Z566 12),Z3947,(R u12 Z566 12),(R u12 Z566 12)⟩,(R u92 Z1326 92),(R u101 Z2307 101),(R u121 Z2979 121)⟩,⟨⟨(R u12 Z783 12),(R Z4022 u100 100),(R u12 Z783 12),(R u12 Z783 12)⟩,Z1536,Z2471,Z3317⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 Z1020 92),Z4127,(R u92 Z1020 92),(R u92 Z1020 92)⟩,(R u44 Z1827 44),(R Z2696 u100 100)⟩,⟨⟨Z402,Z3841,Z402,Z402⟩,Z1197,Z2047,Z2898⟩,⟨⟨Z647,Z3966,Z647,Z647⟩,(R u92 Z1421 92),(R Z2352 u42 42),(R Z3099 u108 108)⟩,⟨⟨Z813,Z4041,Z813,Z813⟩,Z1558,Z2541,Z3384⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3703,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4145,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u101 Z1898 101),Z2766⟩,⟨⟨(R u12 Z462 12),Z3879,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1223,(R u106 Z2161 106),(R u57 Z2927 57)⟩,⟨⟨Z701,Z3984,Z701,Z701⟩,(R u21 Z1452 21),(R u106 Z2374 106),(R Z3181 u64 64)⟩,⟨⟨Z883,Z4059,Z883,Z883⟩,(R Z1601 u127 127),Z2601,Z3456⟩⟩,⟨⟨⟨Z160,Z3767,Z160,Z160⟩,(R u85 Z1111 85),(R u101 Z1938 101),Z2798⟩,⟨⟨(R u12 Z517 12),(R Z3906 u100 100),(R u12 Z517 12),(R u12 Z517 12)⟩,(R u121 Z1268 121),Z2222,(R u121 Z2943 121)⟩,⟨⟨Z748,Z4002,Z748,Z748⟩,Z1510,Z2413,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z930,Z4077,Z930,Z930⟩,Z1659,Z2647,Z3519⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
