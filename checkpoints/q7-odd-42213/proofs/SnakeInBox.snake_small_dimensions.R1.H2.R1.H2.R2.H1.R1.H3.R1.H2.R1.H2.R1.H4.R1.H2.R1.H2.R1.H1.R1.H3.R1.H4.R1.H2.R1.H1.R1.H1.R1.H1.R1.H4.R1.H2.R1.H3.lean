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
private def s2695335 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11363464594523139899412) (lf 1892455) (lf 3424613)) (node (lf 6493974569610265067656) (lf 12953575613) (lf 132507057823949) (lf 92369580261406)) (node (lf 103914386186389) (lf 7449747535) (lf 2040053) (lf 123157382692916)) (node (lf 26940786663461) (lf 68725987057755) (lf 3326211) (lf 15772336214))) (node (node (lf 4630683653) (lf 16711688375) (lf 66527500755045) (lf 3359091)) (node (lf 10537312403) (lf 1630403) (lf 132507192058031) (lf 11274616867)) (node (lf 10805829789) (lf 62128917192781) (lf 1024123) (lf 12214689846)) (node (lf 3288703013) (lf 139103322218653) (lf 3408169) (lf 15435915366))) (node (node (lf 11208351879) (lf 12819325083) (lf 66528037642281) (lf 3441021)) (node (lf 47832446984199) (lf 963883583311200390) (lf 9445818463007429755056) (lf 15033720928)) (node (lf 123708011454609) (lf 14430134419) (lf 141304224768221) (lf 16913006716)) (node (lf 7449468967) (lf 123710025195679) (lf 3408183) (lf 7449468967))) (node (node (lf 112710479126669) (lf 106115557073053) (lf 1925227) (lf 10469269532)) (node (lf 1319063) (lf 1679437) (lf 2023635) (lf 11274879016)) (node (lf 125905692598437) (lf 1108007568553951382) (lf 141304224751809) (lf 16644595832)) (node (lf 106114751766673) (lf 6913040483) (lf 3342667) (lf 106114751766673)))) (node (node (node (lf 1597573) (lf 93091568025196665124454420) (lf 13208337187768711561254) (lf 3408231)) (node (lf 1543675923) (lf 12953559201) (lf 132507057627309) (lf 10603749406)) (node (lf 8117414157133615890572) (lf 14027448519) (lf 16980549813) (lf 15772057652)) (node (lf 10920940892388331929608) (lf 68725718491165) (lf 3178765) (lf 125359358771296))) (node (node (lf 11074117765) (lf 1581237) (lf 62129454243913) (lf 3252619)) (node (lf 10537312389) (lf 55530236715013) (lf 1076488969238724782) (lf 12214255651)) (node (lf 10805829777) (lf 123709085573265) (lf 1007675) (lf 138550679928886)) (node (lf 7315365933) (lf 9298167940976811278492) (lf 3162411) (lf 138553901154406))) (node (node (lf 13356032135) (lf 33539064504349) (lf 136904835916005) (lf 3383707)) (node (lf 10671546503) (lf 5436416071) (lf 1007715) (lf 1925283)) (node (lf 417827) (lf 134155184259220) (lf 9445872513899808129212) (lf 14362894422)) (node (lf 16040452263) (lf 122610245099679) (lf 3522871) (lf 16040452263))) (node (node (lf 17043571204103) (lf 7084401006900703232156) (lf 1007723) (lf 12886179868)) (node (lf 32437673631771) (lf 7315628109) (lf 1859795) (lf 126455112319016)) (node (lf 1368103) (lf 8120967255) (lf 141303956250849) (lf 15033172040)) (node (lf 132504104607913) (lf 1876069) (lf 3277149) (lf 132504104607913)))) (node (node (node (lf 1335443) (lf 1396149973036711974) (lf 9076870068535266394310) (lf 3178861)) (node (lf 12013707411) (lf 17248559265) (lf 1957999) (lf 123155906297886)) (node (lf 7010483411371519295630) (lf 14966972615) (lf 16712130775) (lf 12886392886)) (node (lf 1433773) (lf 123709890977949) (lf 3490079) (lf 131956428636256))) (node (node (lf 13221798021) (lf 1581225) (lf 57731273269289) (lf 3449251)) (node (lf 99516339626117) (lf 15369543813) (lf 13577312605488510992432) (lf 1597475)) (node (lf 123708011454623) (lf 1080987069898670284) (lf 16846119099) (lf 14362869846)) (node (lf 11611185293) (lf 6510338079) (lf 3326251) (lf 16644923512))) (node (node (lf 22541129293829) (lf 68723570810925) (lf 136904835915945) (lf 3539327)) (node (lf 118208171532435) (lf 1794253) (lf 13651140117477859147826) (lf 16644333688)) (node (lf 1859747) (lf 1761367) (lf 8255299647) (lf 15302418532)) (node (lf 62125695688745) (lf 1843297) (lf 3227973) (lf 62125695688745))) (node (node (lf 96217938927759) (lf 4228341815) (lf 2056427) (lf 117658213859356)) (node (lf 837756402579759250) (lf 15906513101) (lf 8389599349) (lf 136350717116456)) (node (lf 56627600613383) (lf 14967087323) (lf 1157563659344281792) (lf 1925192)) (node (lf 3691421747) (lf 107598678058756990325784612) (lf 3408225) (lf 3691421747)))) (node (node (node (lf 1409359877) (lf 12953510069) (lf 9076870068535266164902) (lf 3408241)) (node (lf 1220629) (lf 581699) (lf 7449927759) (lf 15771877406)) (node (lf 8191210140077751713934) (lf 14966972559) (lf 206716307144808) (lf 117659958689846)) (node (lf 1925295) (lf 16980386013) (lf 3309861) (lf 15772450916))) (node (node (lf 4764917767) (lf 1116998272919437480) (lf 66527500738633) (lf 3219847)) (node (lf 30238650327059) (lf 127008023109831) (lf 132506789224625) (lf 1335368)) (node (lf 106113677893777) (lf 1761491) (lf 14020088513050675347516) (lf 1572971)) (node (lf 1433647) (lf 6376054815) (lf 3424565) (lf 138554572243056))) (node (node (lf 9731907717) (lf 106115557187741) (lf 1080992019110461608) (lf 13087408144)) (node (lf 7896026205551422750854) (lf 1925327) (lf 2007251) (lf 100066832859176)) (node (lf 29139809902597) (lf 118211661586583) (lf 210014103650366) (lf 1925315)) (node (lf 11216124826914795126800) (lf 1013431976714698912) (lf 3195211) (lf 11216124826914795126800))) (node (node (lf 927837190414786694) (lf 4228309023) (lf 68727060930605) (lf 136349911810076)) (node (lf 1286173) (lf 13758931085) (lf 8389566517) (lf 12080144436)) (node (lf 127004935774343) (lf 14967070875) (lf 3227907) (lf 123159664394326)) (node (lf 12148170899) (lf 9003074085041039229124) (lf 3309923) (lf 12148170899))))) (node (node (node (node (lf 1106053) (lf 11363716799950764785700) (lf 61029808136231) (lf 3457381)) (node (lf 7674638256168252850316) (lf 12953575601) (lf 132507057823917) (lf 98966650126366)) (node (lf 103914386186381) (lf 6375989319) (lf 16712114357) (lf 125356405981236)) (node (lf 10920688686960707141640) (lf 68725718605853) (lf 3350935) (lf 131955757547606))) (node (node (lf 9463472261) (lf 1499305) (lf 57731273498697) (lf 3391859)) (node (lf 12147925139) (lf 1728707) (lf 132507191861423) (lf 11275624488)) (node (lf 88521357631633) (lf 62128917192777) (lf 8389615707) (lf 15772074038)) (node (lf 4094042157) (lf 16980353229) (lf 3424553) (lf 15772467302))) (node (node (lf 13355835527) (lf 12550824091) (lf 62129453998121) (lf 3473789)) (node (lf 10256777031044682629126) (lf 1035941177349128326) (lf 1007733) (lf 15302156388)) (node (lf 1335331) (lf 14698569875) (lf 9445872513900345131228) (lf 589891)) (node (lf 7449600047) (lf 123710025162959) (lf 3424567) (lf 7449600047))) (node (node (lf 112711552966797) (lf 139101174472877) (lf 893035) (lf 10940022812)) (node (lf 1319061) (lf 6241787981) (lf 2023603) (lf 117659019165736)) (node (lf 125905424130181) (lf 1108003719927611542) (lf 141304224686305) (lf 16912449603)) (node (lf 132504104607917) (lf 106993846205060452603936802) (lf 3473751) (lf 132504104607917)))) (node (node (node (lf 1204359) (lf 11363716799950764670996) (lf 13208364209916567142438) (lf 3424615)) (node (lf 1812111379) (lf 17248559293) (lf 139104127590605) (lf 13087522846)) (node (lf 1302559) (lf 14966989007) (lf 2007269) (lf 131953475846196)) (node (lf 10920940892388331913224) (lf 12839366271999406604316) (lf 3522833) (lf 126458870415456))) (node (node (lf 13221601413) (lf 16711688373) (lf 62129454243881) (lf 3375481)) (node (lf 1286293) (lf 11953832472922519257092) (lf 1974385) (lf 12215148598)) (node (lf 12953329823) (lf 132506252353741) (lf 8255135803) (lf 1572931)) (node (lf 11879686309) (lf 1826911) (lf 3195179) (lf 16107044971))) (node (node (lf 1122313) (lf 68723570860085) (lf 128108608659625) (lf 3408255)) (node (lf 14429708439) (lf 12175328519692063703106) (lf 1007667) (lf 16107044899)) (node (lf 811043) (lf 134154513055892) (lf 9335178535360133824700) (lf 15033172035)) (node (lf 12819226767) (lf 122609976598687) (lf 3391803) (lf 12819226767))) (node (node (lf 25840603766799) (lf 9298023808194401697964) (lf 1941739) (lf 10469531676)) (node (lf 87421711769747) (lf 7315496973) (lf 1728691) (lf 11275165736)) (node (lf 30239724216359) (lf 8120885321) (lf 141303956250817) (lf 15301640264)) (node (lf 132504104607889) (lf 59930162274341) (lf 3211615) (lf 132504104607889)))) (node (node (node (lf 1597587) (lf 1396149973036711958) (lf 9076870068535266394278) (lf 3285391)) (node (lf 12013723795) (lf 9445602264933595480224) (lf 7584211047) (lf 125354929586206)) (node (lf 8191075032088930599054) (lf 16040714439) (lf 16577781975) (lf 12214362166)) (node (lf 1532077) (lf 16980353243) (lf 3211553) (lf 136354475212896))) (node (node (lf 1105927) (lf 16711688361) (lf 66528037642341) (lf 3473785)) (node (lf 10537312389) (lf 1026932878448541828) (lf 13577312605488242360368) (lf 1335363)) (node (lf 10805813393) (lf 1080978823360118928) (lf 2072701) (lf 15033958496)) (node (lf 15906218149) (lf 6376087639) (lf 3178801) (lf 16912449643))) (node (node (lf 40134926016521) (lf 68723570810909) (lf 136905372803301) (lf 10939924496)) (node (lf 118208171532423) (lf 1925325) (lf 2023669) (lf 16912449571)) (node (lf 1351717) (lf 5839052823) (lf 210014909087838) (lf 15435874371)) (node (lf 62125695672361) (lf 6510338129) (lf 3293509) (lf 62125695672361))) (node (node (lf 113810124972175) (lf 4228341791) (lf 1941613) (lf 123155772080156)) (node (lf 981871590655615122) (lf 14027432077) (lf 8121131109) (lf 138549740404776)) (node (lf 56628540203047) (lf 16846135515) (lf 1157563658807279808) (lf 16107044936)) (node (lf 3959857203) (lf 107598678076773038304034852) (lf 3514795) (lf 3959857203)))) (node (node (node (lf 4630585349) (lf 1499317) (lf 9076870067985174806694) (lf 3441009)) (node (lf 29139004465171) (lf 680003) (lf 7449927727) (lf 131951999451166)) (node (lf 18144022470673) (lf 8781650092566125265038) (lf 17249018101) (lf 123157516910646)) (node (lf 1532067) (lf 15101304989) (lf 3211559) (lf 131956697071716))) (node (node (lf 9597689991) (lf 4228358203) (lf 66527500738601) (lf 3375485)) (node (lf 47832446984211) (lf 118211393151111) (lf 9445818464107210014896) (lf 14362001443)) (node (lf 123708011454621) (lf 1794259) (lf 14020088513050675216444) (lf 1925312)) (node (lf 3288719399) (lf 6375989279) (lf 3473717) (lf 138555109113976))) (node (node (lf 756683911430455428) (lf 139101174472891) (lf 1117020816129425576) (lf 15771762704)) (node (lf 10134659209) (lf 1794243) (lf 2007219) (lf 12886278184)) (node (lf 55528894308389) (lf 135804653068487) (lf 1720442135247568958) (lf 16107044931)) (node (lf 106114751783057) (lf 1153045214564941984) (lf 3244363) (lf 106114751783057))) (node (node (lf 927837191354310790) (lf 4228243487) (lf 68726792429613) (lf 138548935098396)) (node (lf 33537051025429) (lf 15906611405) (lf 7852564533) (lf 13087703092)) (node (lf 127005338427527) (lf 14698569883) (lf 3252619) (lf 125358687682646)) (node (lf 12550824083) (lf 9003074085041039229092) (lf 3342691) (lf 12550824083))))) (node (node (node (node (lf 1204357) (lf 11363716799950764785684) (lf 13208364209916567371846) (lf 3539301)) (node (lf 7674638256168252850312) (lf 17248559295) (lf 139104396091597) (lf 100066161770526)) (node (lf 8117288054694580748428) (lf 7449731143) (lf 16980549861) (lf 126455917625396)) (node (lf 10920940892388331929636) (lf 68725987057741) (lf 3547567) (lf 136353804124246))) (node (node (lf 11074084997) (lf 2039991) (lf 57731273498665) (lf 3473779)) (node (lf 1220755) (lf 1859779) (lf 131407143362735) (lf 12080021539)) (node (lf 106113677910173) (lf 62127843385361) (lf 8389615675) (lf 131953610063926)) (node (lf 7315267629) (lf 14832738461) (lf 3457321) (lf 131956831289446))) (node (node (lf 11208417415) (lf 16845856923) (lf 66527500509225) (lf 3539325)) (node (lf 10671546515) (lf 44535120453701) (lf 958563) (lf 15436374118)) (node (lf 303139) (lf 134155184259268) (lf 9445872513900345131196) (lf 1597512)) (node (lf 16040468655) (lf 123710025162911) (lf 3473719) (lf 16040468655))) (node (node (lf 918828891648401540) (lf 139101174472861) (lf 909419) (lf 92369446043676)) (node (lf 87970997764232) (lf 7315529805) (lf 2056419) (lf 123156577386536)) (node (lf 6641602578041397330052) (lf 1108007568553853078) (lf 141304224686273) (lf 16913031292)) (node (lf 132503030833297) (lf 15504023779) (lf 3539287) (lf 132503030833297)))) (node (node (node (lf 1335431) (lf 9002857884217955877012) (lf 128108608413863) (lf 3457383)) (node (lf 10134659219) (lf 12953460897) (lf 8855504637150434525356) (lf 10603790366)) (node (lf 86441664369572614550798358) (lf 16040730831) (lf 2007221) (lf 136351522422836)) (node (lf 128104984289447) (lf 15101305051) (lf 3178773) (lf 15033262176))) (node (node (lf 11074183301) (lf 1482921) (lf 66527500755017) (lf 3408249)) (node (lf 1220741) (lf 15369609413) (lf 62129856946281) (lf 1572899)) (node (lf 15100813471) (lf 123709085556881) (lf 16980599003) (lf 1597632)) (node (lf 12685025453) (lf 6510338139) (lf 3244331) (lf 16108052592))) (node (node (lf 22541129293831) (lf 68723570860061) (lf 136905372803303) (lf 3441023)) (node (lf 14429642887) (lf 1695949) (lf 811091) (lf 16107462768)) (node (lf 1351843) (lf 1098999269451923604) (lf 9445872510601273245884) (lf 15033983072)) (node (lf 16040452239) (lf 1008928926708908190) (lf 3178813) (lf 16040452239))) (node (node (lf 87420906365063) (lf 1564735) (lf 1958123) (lf 13087506460)) (node (lf 120407194837147) (lf 14027432133) (lf 9224480056518695862450) (lf 15771959336)) (node (lf 30239321546759) (lf 8120967241) (lf 141303956119745) (lf 15435874376)) (node (lf 7084346957107568115856) (lf 107598678076773038304280644) (lf 3318163) (lf 7084346957107568115856)))) (node (node (node (lf 873787397950718084) (lf 1396146124410372118) (lf 8781695141208057757862) (lf 3342703)) (node (lf 14161240211) (lf 1597507) (lf 7584211023) (lf 126454441230366)) (node (lf 8191210140627843104918) (lf 13893165199) (lf 16577650871) (lf 13087719478)) (node (lf 1925293) (lf 14832853149) (lf 3178789) (lf 138553498501216))) (node (node (lf 4764803079) (lf 2040001) (lf 62129454227529) (lf 3539321)) (node (lf 12147990677) (lf 1630279) (lf 13577312604388730732592) (lf 1597603)) (node (lf 12953329821) (lf 1728595) (lf 68726792364093) (lf 15302393956)) (node (lf 12684992653) (lf 6376087583) (lf 3375413) (lf 16913358972))) (node (node (lf 9731907719) (lf 68723570745373) (lf 132506789388457) (lf 98965710602256)) (node (lf 118209782210711) (lf 1695939) (lf 2056437) (lf 16912769148)) (node (lf 29140078370853) (lf 52232641470487) (lf 210014909087806) (lf 15436636262)) (node (lf 62125695639569) (lf 12986944728738600452128) (lf 3342661) (lf 62125695639569))) (node (node (lf 113810124955783) (lf 34638307647519) (lf 68727060930661) (lf 126454307012636)) (node (lf 981886983952629915) (lf 14832738501) (lf 8121131061) (lf 100067638165556)) (node (lf 88859811084653856798556166) (lf 14832853147) (lf 3162371) (lf 16643981384)) (node (lf 3959873587) (lf 130307766132933) (lf 3539297) (lf 3959873587)))) (node (node (node (lf 1409392645) (lf 16711606453) (lf 1908841) (lf 3457393)) (node (lf 29139004465157) (lf 811075) (lf 110620845065368920025317422) (lf 136350046027806)) (node (lf 53328528793629) (lf 1712209) (lf 1153058410315284712) (lf 125356540198966)) (node (lf 1925307) (lf 139103322218701) (lf 3309863) (lf 136354743648356))) (node (node (lf 10134560903) (lf 94905178124558541550665754) (lf 57731139051561) (lf 3391869)) (node (lf 30238650327047) (lf 127007486173319) (lf 8892402629997261095088) (lf 14362632278)) (node (lf 15100813457) (lf 1728659) (lf 14020088513050138345532) (lf 16107700336)) (node (lf 4228259887) (lf 105784551419033653416149022) (lf 3522869) (lf 4228259887))) (node (node (lf 9887797121271134789636) (lf 139100906021045) (lf 1117024664621465768) (lf 136349106503696)) (node (lf 1237141) (lf 1925339) (lf 2056439) (lf 11274838056)) (node (lf 55528894275589) (lf 1108007568553951430) (lf 141304224751857) (lf 16107724912)) (node (lf 132504104607919) (lf 1153045214564843680) (lf 3260747) (lf 132504104607919))) (node (node (lf 82209907356971112272592904) (lf 106115691405471) (lf 110016382146554406048989228) (lf 10603487262)) (node (lf 33537050976269) (lf 1695823) (lf 16980582645) (lf 12080185396)) (node (lf 6715398561535624495238) (lf 9224371956933029675162) (lf 3260675) (lf 126458199326806)) (node (lf 6863008549520194945170) (lf 9003056068993060733092) (lf 3375461) (lf 6863008549520194945170))))) (node (node (node (node (lf 1335429) (lf 11363716796102272647188) (lf 13208364209916567371814) (lf 3359079)) (node (lf 7674638256168252833928) (lf 12953559217) (lf 139104396091565) (lf 12886196254)) (node (lf 8117414157133615939732) (lf 7449731087) (lf 2072821) (lf 12080472116)) (node (lf 10920940888539839889416) (lf 68725987057693) (lf 3383707) (lf 138552827412566))) (node (node (lf 13221568645) (lf 12953493673) (lf 66528037642343) (lf 3539315)) (node (lf 10537312403) (lf 1613893) (lf 1080995317913600174) (lf 12080930868)) (node (lf 123705863954589) (lf 132506252353743) (lf 1007707) (lf 136351656640566)) (node (lf 7315234853) (lf 16980353181) (lf 3522857) (lf 136354877866086))) (node (node (lf 13355901063) (lf 1548349) (lf 132506789404901) (lf 3359103)) (node (lf 14429642899) (lf 40136939708425) (lf 958515) (lf 1925155)) (node (lf 319523) (lf 120960373522580) (lf 9445872513900345000124) (lf 14362001475)) (node (lf 11745419407) (lf 123710025097375) (lf 3506487) (lf 11745419407))) (node (node (lf 918828892453707908) (lf 139100905971885) (lf 876643) (lf 98966515908636)) (node (lf 17044376608787) (lf 7315497029) (lf 2056403) (lf 125355600674856)) (node (lf 8412490009117514285188) (lf 6510272585) (lf 141304224555201) (lf 14362001480)) (node (lf 106114751733905) (lf 8634112179769926238370) (lf 3178845) (lf 106114751733905)))) (node (node (node (lf 1597575) (lf 1499191) (lf 127008828350631) (lf 3539303)) (node (lf 10403094675) (lf 17248559281) (lf 9298240007368015970476) (lf 117658348077086)) (node (lf 86441664369572614550765582) (lf 14027448463) (lf 16712130791) (lf 138550545711156)) (node (lf 10994736881380318609442) (lf 139103322218715) (lf 3277079) (lf 15772418144))) (node (node (lf 13221666949) (lf 2039989) (lf 66527500754985) (lf 3424633)) (node (lf 1482901) (lf 13758931077) (lf 13577312605488510992464) (lf 1573027)) (node (lf 123705863954577) (lf 132506252353681) (lf 16980598971) (lf 1572936)) (node (lf 12684992677) (lf 6510338127) (lf 3309867) (lf 16643981419))) (node (node (lf 40134925950983) (lf 33538661785629) (lf 132506789404841) (lf 3473791)) (node (lf 14429905047) (lf 1679555) (lf 811059) (lf 16643981347)) (node (lf 1368227) (lf 134155184144532) (lf 8255299679) (lf 15301640259)) (node (lf 1450033) (lf 1004422578034032798) (lf 3547567) (lf 1450033))) (node (node (lf 96216999387271) (lf 34638576148511) (lf 1925347) (lf 10469572636)) (node (lf 120409073901723) (lf 14832771277) (lf 2007157) (lf 131952670539816)) (node (lf 56628540153895) (lf 6376104027) (lf 141303419248833) (lf 876616)) (node (lf 8855234388183685070992) (lf 107598678076773038304280612) (lf 3375457) (lf 8855234388183685070992)))) (node (node (node (lf 1089541) (lf 1396149973036613654) (lf 9076843046387410583718) (lf 3375473)) (node (lf 7748434236364146507923) (lf 565315) (lf 7584210991) (lf 10604077086)) (node (lf 8191210140627843072142) (lf 16040845519) (lf 2039929) (lf 12214403126)) (node (lf 1532079) (lf 15101305037) (lf 3227941) (lf 126459138850916))) (node (node (lf 2617434119) (lf 2039977) (lf 62129454227497) (lf 3187075)) (node (lf 1237015) (lf 56630687899719) (lf 132507192107217) (lf 589859)) (node (lf 15100813469) (lf 6107586579) (lf 14020088513050675347548) (lf 15436611686)) (node (lf 15906349229) (lf 6376054863) (lf 3391797) (lf 136355548954736))) (node (node (lf 11342520455) (lf 11658617006051033448476) (lf 136904835899561) (lf 12886081552)) (node (lf 118209782145159) (lf 1794255) (lf 2007267) (lf 98967321215016)) (node (lf 55528357437477) (lf 12617996332616565440534) (lf 210014908956734) (lf 1925187)) (node (lf 11215841098488869093392) (lf 1153045214564942032) (lf 3162443) (lf 11215841098488869093392))) (node (node (lf 783713206245908614) (lf 4228309039) (lf 68727060930637) (lf 15771861020)) (node (lf 981886983818403986) (lf 15906480325) (lf 8389566565) (lf 12886376500)) (node (lf 127005338443943) (lf 16846151899) (lf 3187075) (lf 16912449608)) (node (lf 3691405331) (lf 130307497435301) (lf 3228003) (lf 3691405331)))) (node (node (node (lf 2483200005) (lf 1581239) (lf 62129454243941) (lf 3482023)) (node (lf 1243008891726479364) (lf 1614019) (lf 132507192058063) (lf 138549069316126)) (node (lf 1297089471455674396) (lf 62127843418185) (lf 2056315) (lf 126456051843126)) (node (lf 1053944579064430754) (lf 123709890863261) (lf 3375401) (lf 138553766936676))) (node (node (lf 13355786375) (lf 12685107355) (lf 66528037642313) (lf 3416479)) (node (lf 47832447049751) (lf 127008023044231) (lf 9445818464107209818288) (lf 15033172003)) (node (lf 15101075617) (lf 14698602707) (lf 14020088509751603462204) (lf 16644571256)) (node (lf 7449485359) (lf 123710025195735) (lf 3359031) (lf 7449485359))) (node (node (lf 95118293082253) (lf 139101174472885) (lf 1117024664621449384) (lf 86871887822876)) (node (lf 10805764233) (lf 1053962173398220994) (lf 2023651) (lf 13087604776)) (node (lf 88255274378863047984037892) (lf 999917328870719638) (lf 141304224751841) (lf 16643981379)) (node (lf 132503030849681) (lf 1153045214430625952) (lf 3293515) (lf 132503030849681))) (node (node (lf 114908697059465) (lf 106115691307167) (lf 139104396091621) (lf 10940039198)) (node (lf 88521223397525) (lf 6376005711) (lf 16712114405) (lf 117659824472116)) (node (lf 1384489) (lf 1810525) (lf 3293443) (lf 14362173526)) (node (lf 1482805) (lf 9003074083391570215076) (lf 3391845) (lf 1482805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9e43dec5210aad 0x17fe31f85fe8f7f 0x1522032c2f900c9 0x16fa2a4c54d09aa) (w 0xec43df454d8c92 0x18f631f863c8f83 0x5ac10845f18be2 0x16b40af818f04ee)) (q (w 0x15e42bb857b0b2a 0x15522cac0010aea 0xbc15947c38926 0x150c1a2834908fe) (w 0x1f1619d85070a5a 0x3fe07f808f01e1 0x1f1e2ab84cb0425 0xd2401780a70029))) (q (q (w 0x13641a347c9868a 0x139c1a44347869e 0x84a1a7c5070a86 0x1f3605f87cb83e2) (w 0x18ec3e7c6490c8d 0x31406480148fa3 0xd7c27083648fa7 0x14dc31e861886bf)) (q (w 0x8dc36d4365895e 0x11fc38146198e7e 0x1cca3eac70b0e1e 0x1d023ebc5610abe) (w 0x1f663eb87950ada 0x1b6a3edc4dd0a85 0x67a116c22d0452 0x101213ec27d04fe)))) (q (q (q (w 0x192431547dd87c2 0x2bc1a447df8c8e 0x1f8e11a86188fc3 0x1bc22ecc6390bb1) (w 0x186630c87e30462 0x1f9609f812b0d21 0x18862c3862109a1 0x14723f3c4fd0a39)) (q (w 0x18c42dc47e98a02 0x1fae21384b28b73 0x16d23f6c4c50a31 0x14842a947ef8a9a) (w 0x1fce00c82068fe3 0x15523fac3c506c1 0x14343f047f78a42 0x1fe6324863a8fc3))) (q (q (w 0x8423fdc0af0ccd 0x7c410345bf8b7e 0x82c26382008ffb 0x82e05786d68403) (w 0x1522263c6490c2d 0x8c436b47ff88fe 0x177a116c22d0dee 0x63c16585af0bda)) (q (w 0x200e12f85469003 0x16c2402c12b022d 0x18b22d8c18f0b06 0xd22403c5b70c7e) (w 0x133c1f848098672 0x203609080e49017 0x15623fdc0ab0ff5 0x141c1a4480f8926))))) (q (q (q (q (w 0xe9416f4811874e 0x18fc2db4813872a 0x1b443b080148b6f 0x1bac11187208ec3) (w 0x205624285488dd7 0x205e380813f0ded 0x20663bc813f0e61 0x206e09b81350e65)) (q (w 0x18ba40ec4730a91 0x4dc072481f8c62 0x208e1e2835e9043 0x17f4412c6490c0d) (w 0x14b41be48278812 0x20ae1ce83d69053 0x191a2d7c5af031d 0xdd41ed44c7898e))) (q (q (w 0x20be18984a8905b 0x20c61b882f505bd 0x20ce1ee83df0622 0x20d606680c70029) (w 0x1a2e33f868b0029 0x20de06580cd018e 0x1af43a487d30d1d 0x65c0fe47d3906e)) (q (w 0x53c119822b02fa 0x16e62dc86409073 0x19023e4c8130f91 0x16e429d48138c62) (w 0x20ee1c3853a8b73 0x20f605680a50029 0x1cc241fc5210a71 0xac41a54841846a)))) (q (q (q (w 0xabc1b983a89087 0x13b41a583490f92 0x31c3e4c83503fa 0x20c41a4483581ba) (w 0x1f22418c83d0696 0xa8406e80c706b2 0xd821acc20f07a2 0xd643e4c3391062)) (q (w 0x65c28d82a1045e 0x53c107817d0332 0x1bd2418c17f0092 0x20d241ec225045e) (w 0x1c8c0be87c9032e 0xf4419c814f044a 0x20f40ff851b02fe 0x20c602482a11062))) (q (q (w 0xd240fe854109d9 0xce43e480dd018e 0x5f40cb819901bb 0x5fc0a78225045e) (w 0x12415088310a36 0x143c20788410572 0x1f2406e835883fb 0x1b640be86ed032e)) (q (w 0x1404112822f046e 0xae4024814f0542 0x7f4287840f1082 0x376206850f0fd2) (w 0xd9c0fec2350e5d 0x13b206ec0dd06b3 0x16e4101440d8a62 0x148427c8253070e)))))) (q (q (q (q (q (w 0x193431885c2881f 0x14c62ab82110a37 0x42d686290af1 0xff40d9848e8a83) (w 0x99c0cf45b987f2 0x186c31885a284cf 0x97612e82668b47 0x80a133c2b10b71)) (q (w 0x13241f745c383e2 0x161e2c385be8f93 0x8422dfc4cf0421 0x56c1f8483183e2) (w 0x16062c18580906b 0x6122c1c51f0aad 0x148429b483d82b6 0x14c613c8530908b))) (q (q (w 0xfc2423c5210762 0x2424c15b087a 0xfe22bcc57b0af2 0x2dc10b457b89fe) (w 0x169e2c285a69097 0x16f22e4c5850b91 0x15040c745858b0a 0x16b62d6818e8a83)) (q (w 0xb2a2dec4c907d9 0x187c30e45db8bb6 0x13b411088388c3b 0x15dc2ba80009073) (w 0x15de30f85a48aeb 0xd222d2c1f10429 0xff2426c09906fe 0x9e434d484f8562)))) (q (q (q (w 0x56c21e818690a3 0x2dc1d5836090a7 0x215e075810690ab 0x14ea42cc05f0105) (w 0xac41a3485b8996 0x14f6290853c90bb 0x21404082f30661 0xcc6324859e85e7)) (q (w 0x14da42fc3a70691 0xce41b0486188ea 0x91412184ec90c7 0x11e412885388487) (w 0xb2c2ec85ea848b 0x17ae11f826a8bb3 0x12c2432c2530cd1 0x812263c553098e))) (q (q (w 0xf141ec47ef8fde 0x21a6153834690cf 0x622435c30907b1 0xce41a545a38b46) (w 0x21be32485fc90db 0x81c438c4cf07dd 0x21d60e3807a90e7 0x191a43bc4930aa5)) (q (w 0x18c4326464790de 0x11241f2841690df 0xf0c1ae48798a1e 0x21f6264853690f7) (w 0x96612c8261033d 0x181a130c4930815 0x11d420385390ff2 0x129a3fcc4f707c2))))) (q (q (q (q (w 0x18c430d487f8626 0x200230dc60b0962 0x11e413882770766 0x15542a982ff05ca) (w 0x185c32684b30962 0x181c30586490c62 0x124c290816f0816 0xd5e266835685cb)) (q (w 0x124c23a861b080d 0xee43df44cd87c2 0x192624984048c37 0x1012440c4930961) (w 0x18c430048838992 0x221623985448c03 0xf72437c86f0c15 0x187c30648878756))) (q (q (w 0x222619383dc8c1b 0xf72445c3c507b9 0xf6a446c3270786 0x181a1c8c3bf0722) (w 0x1ac2a043318662 0x43c07480e700d2 0x14e2034c11b021a 0x187c301406b88ea)) (q (w 0x43e409862e81cf 0x1db208dc56f0975 0x16a301c445085e 0x1512303c0670106) (w 0x2bc1a5461f88fe 0x204e28683390c5f 0x2447c2f107bd 0x144c20b45818b02)))) (q (q (q (w 0x101a448c3e5088e 0xc06c489387c2 0xa408440d9800a 0xadc1f084088053) (w 0x182e318860a912b 0x67a318c3990691 0x104244bc26304b6 0x9c1a5489987ca)) (q (w 0x111422087729137 0x1960158064913b 0x12a2020c04110e9 0xa8416144a988da) (w 0xf9e15283e68587 0xaca160c2a10581 0x53c0be42b3853e 0x129e23684a682fb))) (q (q (w 0x123a246c46b0919 0x5340b3448f88d6 0x5960a6816482cf 0x21fa417c46d105d) (w 0x118c23e487588da 0x5d60a3817488fb 0x1272155c2970555 0x119c1f1449d88ca)) (q (w 0x57e0a2815e87c7 0x213a3fec4f50ff9 0x1434317484f8a16 0x21fe21188948c5f) (w 0x21223f1c5170fc5 0xa7c419484989f6 0x133620f84cc9067 0x99a3e2c2db0f89))))))) (q (q (q (q (q (q (w 0x107c3fc42678a16 0xb9621582e48ff3 0x22cac1450b29 0x15f4000457f8afe) (w 0x15f62d4818e8003 0x8f20c7c5ab031d 0x175c165423d8b96 0x16ae2ee82ca8b53)) (q (w 0xb2a2e5c5df0595 0x17dc1f142cb8bc2 0x17762fd83e28baf 0x13421f1c5f907c5) (w 0x189c26845df8c46 0x134631284d08bc3 0x177a11ec63f0479 0x17cc2c845df8c7e))) (q (q (w 0x162e2e7858a8b23 0x16a22bec6370af9 0x18e40c745a98c6e 0x165e3148596831f) (w 0x175a2e7c6290ba1 0x184c00045d18c52 0x16ae30985aa8003 0x15fa2e9c5ed0ba5)) (q (w 0x17b42e5457f8bda 0x175e3ac80148b97 0x5216ac2d50029 0xa7c00a42a38546) (w 0x17b63588014853f 0x5214ac2950029 0xa9400a42a18542 0xb3e1678014854b)))) (q (q (q (w 0x5216dc2db0029 0x1d4400a45f38dbe 0x17e63a280148bef 0x522fdc72d0029) (w 0x1d7400a46138eca 0x18963a480148c47 0x52313c7150029 0x1d3400a46298eaa)) (q (w 0x18e637d80148c6f 0x5231fc6590029 0x4c16f40158cda 0x196635a82de8027) (w 0xb7a004c00905bd 0x1b2432c400f801e 0x175e36485d685bf 0x17b21f3c15107cd))) (q (q (w 0x1acc14a41438286 0x5460a882a4852b 0xf8a152c14b0bb9 0x52c2e843e38296) (w 0x174635185f28297 0x17e22eec6c30bed 0x1abc2fd45ed8d72 0x17de36a86128be7)) (q (w 0x18922fdc6cd0c45 0x1aac31346138d7a 0x189636286288c47 0x18e2313c6c10c6d) (w 0x194c31f46298d4e 0x5633180148c6f 0x21ca31cc2d10f89 0x11cc1ff463f82b6))))) (q (q (q (q (w 0xd2c1bf84e90a7e 0xfca329c50b068e 0x202c101465982b6 0x10ec3b5466382b6) (w 0x17fc331466d888a 0x1d82331c4fb0b6e 0x1ec4004800f0026 0x180443882028d57)) (q (w 0x14e432286410b0a 0x13e40ad843708ea 0x1ae27b806a8d63 0x1944359c5c90425) (w 0x2fc0f882790c36 0x12340db85468d6b 0xd1c17b84e7036f 0xe641a785070692))) (q (q (w 0x1b7e13c87cc8d87 0x7c428c88070409 0x29405685d08df7 0x1c2c24987048e2b) (w 0x10cc21f876a8e5b 0x6de0db85428e8b 0x1c0a3a4c32707ad 0x1c0a3a6c4f309ea)) (q (w 0x1f323a8c6fd0872 0xfba3aac1f10fde 0x80c26485bb01ce 0x56c27d84370d62) (w 0xa9c1a6475988ea 0x1ac426587588ebb 0xfba3acc2470d63 0x13dc2ff863d10fa)))) (q (q (q (w 0x7840ed819e8ecb 0x124c0b7840683b7 0x5bc44941e187c2 0xd0406880968f8b) (w 0x201e0b784088fdf 0x2d41a4480b87c2 0xf2c1e486aa90e3 0x21f61f0864890e7)) (q (w 0x2400780130be5 0x227e0b68214912b 0x22862318465095d 0x17bc2e487cf0f8d) (w 0x1f1e1ea85ef8bea 0x1d8c451c47507d9 0x229614b829d0e9e 0x95a453c52100d5))) (q (q (w 0xac15942578b9a 0x4241a685cd85f2 0x14da454c50d016a 0x143443848ab88d2) (w 0xf2c1af48718672 0x13dc23a8844915b 0x22c6289835c915f 0x1d82459c3a50d55)) (q (w 0x1552068c0d101a6 0x16ca45ac1bd037e 0x17520ecc1d90afa 0xfba2eac2ab0b02) (w 0x133c20448b788ce 0x22ee0de82109173 0x61a455c4631155 0x102245ec147028a)))))) (q (q (q (q (q (w 0x6ec44940398072 0x39c31948bf837e 0xe601b80389183 0x11a623484650aa5) (w 0xd32461c5290aad 0x118c45b48c58672 0x11ec0d18538916f 0x16f62de8538918f)) (q (w 0x231a464c031053d 0x61a465c47b0f92 0x3c2ee48cd803e 0x2322467c0090026) (w 0x2dc1af414d829a 0x23461d5835e9193 0x234244ac73b1129 0x234e05b88d1856a))) (q (q (w 0xea246ac5290aa9 0x18ca46bc34b05ea 0x185424e48d98c1a 0x240078612893b) (w 0xd7a30ac7810026 0x1022068c0d110e6 0xf8421287c5060a 0xbd4159430582de)) (q (w 0x151246dc3490696 0x2415948dd8a5e 0xd241a582f511bf 0x238e2e4860e91c3) (w 0x23961d783ad0bb5 0x22522c3c5870b3d 0x67a473c3c90796 0x154a0f1c1e303ba)))) (q (q (q (w 0x7240be48e591ca 0xf9a474c4170822 0x212c1af48eb88de 0x221612388849097) (w 0xfbc44981810961 0xd0415148ed8c3a 0x186030810891df 0x1aaa478c2f70565)) (q (w 0x8c03348f385da 0xd92011c083010a 0x1e2042c4930a42 0x1e608a81130396) (w 0x131a0e5c5df0c95 0xd2a1b2c4930a42 0x158c2a144c78a02 0x23de1cc834691eb))) (q (q (w 0xb0a47cc47f0a85 0x32c3fa48fb807e 0x17c62f883d48feb 0x44247ec0cf06c1) (w 0xc44161411180e2 0x24061b1836111ff 0x1ba2481c7bd0de5 0x1bba482c6e1085a)) (q (w 0x3742094907887e 0xf941fd40dd8822 0x11241f2857a9213 0x243619c83629217) (w 0x228e1f084f71145 0x1522487c3390689 0x21bc2aa49118732 0x35e06b890c9227))))) (q (q (q (q (w 0x24560a381490421 0x18aa48bc5210ec5 0x14842ef49198a9a 0xd1401783489237) (w 0xa5248ec501005f 0xd9c3a1408f811e 0x157c09683da923f 0x23e056808e9243)) (q (w 0x1d0a48dc91b0c59 0x134c1a4492386da 0x23041f6492586c2 0xa5c27984330a32) (w 0x1d2a460c475053a 0x246c28c49279246 0x24a618e83d89237 0x3ca435c3c310d5))) (q (q (w 0x1d0a495c137025a 0x24be3a3892d86d6 0x24c600980090529 0xd8a499c30f022d) (w 0x11143a149358a26 0x18b428c49378dba 0xe6448d87629273 0xa6c3a1836d0e96)) (q (w 0x1be427a81f1053a 0x17fc49c493b8452 0x1c4c49b893a927b 0x152249bc72b0462) (w 0x141c48b493b84ca 0xdac3a383390692 0x7c42ef8743011e 0xa7414d82290df2)))) (q (q (q (w 0xa6440345df8c5a 0x177c3894917853a 0x1d0a2efc9370e56 0xd24285874f0872) (w 0x146449b808f0672 0x1be2047c92f0bbe 0x1cac04784f50452 0x15bc460875a811f)) (q (w 0x24de28386308bbf 0x1b7249fc91f0e8d 0xa5c41a4941846e 0x147c3104835853a) (w 0x18124a1c29d0536 0x251e10389458b0a 0x25261b0831106c5 0x252e31085b50409))) (q (q (w 0x20224a6c4fd0c61 0x143c28e494f8746 0x253e27e894e92a3 0x254e1a482f50695) (w 0x245a46bc8d70691 0x7c431049558862 0x2566437840492af 0x229437c89570bf9)) (q (w 0xa6c277850309fe 0x256443b4957853a 0x148414e82990926 0x256e11a872a92b3) (w 0x23e047895d8ebe 0x257e287844d0a39 0xd1a4a8c44912a1 0x56c4a34961872e)))))))) (q (q (q (q (q (q (q (w 0x11c1b04835906a 0x25643ad494786ba 0x3dc12188eb08a6 0x1d4c00789530156) (w 0xeac1bc82bf0576 0x140419c894706c6 0x2c3ab8763019a 0x23ae20e8511011e)) (q (w 0x3dc15683e70485 0x253c1d180ab068a 0xd8c15f82bb001e 0xde427e800b019a) (w 0x23ac2888339128e 0xd7a121c757011e 0x34e06982bb8576 0xe841ce80f3001e))) (q (q (w 0xce44a343e78016 0x16442e348eb8a22 0x1d6c2158958929f 0x1b74280851d0ad6) (w 0xeac39585110466 0x1584395456b91d6 0x1d8c27e85110a3a 0x15ae121808f0ad6)) (q (w 0x258e28885690a39 0x144427480cd06c5 0x14444864965857e 0xafc4b28417008a) (w 0x23c121856b0ea6 0x15b439542438a22 0x15b648f874b0ad7 0x14742fe84491149)))) (q (q (q (w 0x148427c89570c42 0x143c14e829b0ec6 0xd9c3a548a583e2 0x12340c980f70742) (w 0x151c2a2837505f6 0x16144a18203048e 0x56c42486050bfa 0x112436e874f09f6)) (q (w 0xa5c27e851d08a2 0xa5e0f8850f053a 0xa5c45284431281 0xa5e255822f0df2) (w 0xa5c3ad844d0fd1 0x2c389856d0e86 0x143c1218747011e 0xe8611b8458852f))) (q (q (w 0x3dc245823f1221 0x2ac1e38379001e 0x85405f86891242 0x5bc48b860f0b92) (w 0x1d5c1d084570dba 0x1be40f8856b0016 0x10a43a58399045e 0x24821d0c7530eb6)) (q (w 0x40407b80f106f2 0x147426e8547047e 0x13f42b5800b0742 0x14721d0c74b0732) (w 0xd3c47b84e107ea 0xe844a686c307eb 0x1d2c1cc84fd0ad6 0x11fc24282b28743))))) (q (q (q (q (w 0xe641a788f708a3 0x13ec41a894088af 0x26437c874f0846 0x40407b448d88ae) (w 0x115c24687ff047e 0x2c1cc83a10c72 0x7c43a5856b0006 0xe3a9822f0df2)) (q (w 0xde4185832b001d 0x45a080c3db07be 0x904005892b0192 0x3cc07b83c700ea) (w 0xdd41cb839b001e 0xe863a5800b0eae 0xeac3ad842912b1 0x1d5c09683db0202))) (q (q (w 0xde418583ce8203 0x1caa22bc3db07be 0x40422b848d827e 0x15ac00187630742) (w 0x1d0c3a387530e96 0x1c4c0478243052e 0xc121893e8007 0x7c427c82048007)) (q (w 0x90e04c82048203 0xa5e28380ab10bd 0xa4407243a18672 0xc491875e8523) (w 0xdec1ba834888af 0x15b613c82128ad7 0x20d6001892d0ebd 0x151a424c50511f1)))) (q (q (q (w 0xf14079485f89ce 0x139c4a340f386f2 0x253c10948a589ba 0x223c2a4410d821a) (w 0x2c1d080f2911f 0xf6c2b3872a91f3 0x2c3ab892b07ce 0x159c09f83da87cf)) (q (w 0xf9c1ba872b122f 0x23c41a874711f2 0x8121bac4570e96 0xe6c1a443e783e2) (w 0xd8c07984d30156 0x2552079c33906be 0x1b7429084d10c1a 0xafc11881f10ea6))) (q (q (w 0x33411480f30df2 0xa7414d836b0e8e 0x20b2079c4f10016 0x3cc3a1437986f2) (w 0x1d2c1ba87630e56 0xc3af808f08ae 0x7a426040038e26 0x3ce19c892e811f)) (q (w 0xce43f043758fc2 0x146222bc36b0e8e 0xd0404b44c18c56 0x28e06380a303f2) (w 0x23720fcc00f1261 0x1d5c0fc44d188fe 0x7e4446892e83f3 0x15bc1ba8397071a)))))) (q (q (q (q (q (w 0xaea1bac72b027e 0xa541e182bb819a 0x204c05181f90562 0xdac3a3838d072e) (w 0x1b762b388028147 0x115a401c39908ad 0xc460874f0146 0x1d6c3a188030ec6)) (q (w 0x141430f40a386ea 0xc3c03f807886eb 0x1e608980e50076 0x1fe14e829b1235) (w 0xae419c83c31161 0x10b41b587530e8e 0xe5c1c681f90e86 0x7c41cc876300fe))) (q (q (w 0xbc14a407f89ea 0xd7406680c709a6 0xdac3a3833906be 0xa5618583090e86) (w 0x1d1c1e1848d07b1 0x1d0c03f829506d6 0x72c3df42958df2 0x72e14e829b0a42)) (q (w 0x18ac12389430a95 0x13d40f885190df6 0x1d3c22bc439061f 0xd1404c82f7055a) (w 0x1d8c28386310e86 0xefc34481f90396 0x24b43a38339078a 0x1fc27a81f10756)))) (q (q (q (w 0x1c4c05182950df2 0xd1427385428397 0x123628382ed05e2 0x187e0fc833b1051) (w 0x81412980ab0cd5 0xd2431080990b6a 0xcec1be84d50a3e 0xa6e27a829d0536)) (q (w 0x1d3c2efc5df0e55 0xd1417682ad07ae 0xcac2ef83d68cd7 0x19aa2efc8c10eb6) (w 0x177c3a7850b01e6 0xa540e5829b03f2 0x28c37c81f100fe 0xfe2079c0030e26))) (q (q (w 0x264274830f083a 0xab42458347068a 0xbdc22b41f98a0e 0x18c41a287430132) (w 0x1d3c49687470672 0x187c283807f03f2 0xa540e580f30ec6 0x28c37c807f0006)) (q (w 0x4fc1ee40038e26 0x28e09683ce80ff 0x3ce09b839b07bd 0x25720e5c41f10f9) (w 0xbbc24640038006 0x1404055880883f3 0x1d7c0018926852b 0x2b4421400392b6))))) (q (q (q (q (w 0xc3e161835c8537 0xd8222bc0af1011 0x33c431448b867e 0x158c3ff448d8a2a) (w 0x187e1b883cc8bbf 0x19ae1cc85070689 0x1a26001821f0e55 0x1922389c2d10799)) (q (w 0xa663ad829d0532 0xd7c1b082bf11dd 0x71425346498a26 0xba41b782ca838b) (w 0x9c413b880085d3 0xc601881648e57 0x1e92120c24101ed 0xba23a7c42d087e))) (q (q (w 0x81429c801f0b02 0x44a174c2030a76 0x94c41d47538482 0x227c0af475b8a42) (w 0x16b42bf85970182 0x69c29f45978b5e 0x18f42db82510406 0x6440cb826a8a7f)) (q (w 0x1d8e288886284d7 0x1ada02ec2eb00b9 0x18cc28c42eb86da 0x236420347ff8aee) (w 0x111435b48038a32 0x14241cc84569053 0x13062a684c088af 0x1b2e365843f0d6d)))) (q (q (q (w 0x2400780130285 0xbae17586be905b 0x1fd241ac51b0aa9 0x8a4356483b8672) (w 0x21f61b586ce9087 0x51c02587ff030d 0x94c33048b1828a 0x52404c80ab0412)) (q (w 0x210c35284f9028a 0x230618982c08413 0x1adc356823510f9 0x2366220851890fb) (w 0x207246ec2150d51 0x8d4356481d848e 0x21a604c886891df 0x18c247cc5b71271))) (q (q (w 0x18c6283839910be 0x245c42fc30b07bd 0xbdc356800f027e 0x139c29681430cd6) (w 0x24442a380ad014a 0x141c36382470c62 0x1b1c41641438732 0x2dc06788dc8d8f)) (q (w 0x21f435d8149028e 0x237627a8518905b 0x1b3a0a1c1430405 0x1302414c8ef1052) (w 0x1a9447786cf09ea 0x22c407249179086 0x245413c867d0256 0x210c35284f5122e))))))) (q (q (q (q (q (q (w 0x81a33ec8ef0d9e 0x20a433e809911f2 0x1a9427a81450292 0x1b3c10f86a91086) (w 0x8c4350467d91de 0x1304418467d8cfa 0x19f633e86ac9163 0x13d40a285b70285)) (q (w 0x210c35288ef0d9e 0x23bc36782eb0292 0x50e33e882d0b82 0x73c35681350525) (w 0x223a175c26d048e 0xcbc1ee467d873a 0xce449b413d827a 0x23bc1b686ce911f))) (q (q (w 0x50c36946b78d6e 0x60c17589148287 0x8c410f86a10d52 0x51c41680e50096) (w 0x94c330813b028a 0x51e42186a50286 0x17320c1c2f90565 0x4241a382eb8a16)) (q (w 0xe3436345cd8692 0xcac3634661872e 0x22341ed83df077e 0x2234330887d0d76) (w 0x1adc35f887d0d76 0x1ab435b86bf027e 0x13d436585188cc3 0x1b3c33088430d4a)))) (q (q (q (w 0x51c356466191de 0x169c2c282030412 0x52433086350b92 0x23bc36784f5028a) (w 0x1afc0a188430d4a 0x21bc43b41438d6e 0xe6c2858348828f 0x198611886ac8413)) (q (w 0x1aa633088290d41 0x172441682910d59 0x2642d388bd0096 0x146431a8585040e) (w 0x13d433086a10286 0x1a940a488ef0d9e 0x50e35481451086 0x52a0a2c29d07c5))) (q (q (w 0xa741524149853a 0xa4628088088297 0x134206ec50f01b9 0x145406b429d8a0a) (w 0xa9628486dc81af 0x7821f1c3930c71 0x13ec32c41e18856 0x18e627b88c689a3)) (q (w 0x18fa32cc4f90eb5 0x13dc2de463f89f6 0x6860d088ca8b7b 0x105620a84df0831) (w 0x1bea20cc4250f89 0x13dc0d0466189ea 0x56c27d83f08343 0x180c48246a187c2))))) (q (q (q (q (w 0x22401c85408d4b 0x81c10181bd0476 0x16144188215030a 0x5bc0f885c90b4e) (w 0x68c101423b8286 0x169c2c2823b030a 0x6120d1c16f03e2 0x109445f81c30b0e)) (q (w 0x15fa0e1c41902de 0x85401080390112 0x17fc2a6820707e2 0x13ec2d0859f0b6e) (w 0xf84107800303e2 0x50c0b7842502b6 0x16143f981a28073 0x226107800303e2))) (q (q (w 0x6c16382e70555 0x22430283f107de 0x16bc2e98039030e 0x5bc212840909f6) (w 0x56c0f881c307c2 0x68e0a1841908ca 0x8ee29583370bc1 0xb9c2ed85cf0555)) (q (w 0xaac11d85d48557 0xb1c17381a50346 0x22430283f107de 0xc14107800309f6) (w 0xd40c2841908ca 0x5bc2128409030e 0x81a01ac14307c2 0x15743f3415d82ba)))) (q (q (q (w 0xaae17b85488477 0x13ec103894507e1 0xb9e2df8406858f 0x10120dfc1bf037a) (w 0x1e644674305856e 0x46409080f6866f 0x7dc10a4119822e 0x10e43b940bb8176)) (q (w 0x1aa1f8c7450f36 0xdac3b444198f92 0x1d9a2a0c7790a57 0x18da2c3c36906da) (w 0x196c00780090026 0x173e42f83da8b7f 0xd7a2e9c5ff0c7d 0x14622eac03d007e))) (q (q (w 0x18de3df85e18fbe 0x149e29383b30aa5 0x196e19683290011 0x1a211dc5110475) (w 0x50c17240698286 0x15d60a1857485cb 0x1602000c1430001 0x50c2bc45818286)) (q (w 0x15fe0a1857e8af3 0x16c22d7c1430b5d 0x50c2d645b18286 0x15f60a1857c8b5b) (w 0x20020c7c143031d 0x50c0ec46a98286 0x1ab60a1872a83b3 0x165a174c14305d1)))))) (q (q (q (q (q (w 0x16740ba41438286 0xd9c3ba45978afe 0x6cc0d584bc8b3b 0x57c2bf85988357) (w 0x1ade19184b2897b 0x4c004800f0c4d 0x20d441846bb8f1e 0x5cc24d82770d7f)) (q (w 0xaae17a82aa8d8f 0xf7a17ac15b040d 0xdec07b46cb827e 0x17540724095812a) (w 0xb0c1af437b819a 0x7c25e45d58c92 0x12ba25ec203040a 0x12542a986cf85fe))) (q (q (w 0x18cc30e862b0f9e 0x6440cb82688da7 0x5e415f841684d3 0x7a437641798a26) (w 0x14142a246dd8f5a 0x1dc237dc46b08e2 0x1d6e3d8872b86da 0x11ac23885070a89)) (q (w 0x104c02484108f8b 0xee41b086148f93 0xb7416c82d30756 0x1f9e26082128fbf) (w 0x1fce3d8836b0ee1 0x20c2400c4fd0a89 0x10bc36e480982de 0x14843e146dd884e)))) (q (q (q (w 0x20a640f85188f87 0x200623584711001 0x15ec1fd822b0061 0x11ac0ca84ff08a6) (w 0x97c2a2457b88de 0x13c427a87b50e12 0x62a416c46b08e2 0x54c3b880530ffe)) (q (w 0x11bc23581cf07fe 0xb7416c81eb0b7e 0x20d63d8882d05a6 0x87c34c86370e45) (w 0xf7430a83ab078a 0xb7416c82d306d6 0x8a401883fa9087 0x1e3c3b888430972))) (q (q (w 0x1bec3da88350eb6 0xa3c1468287105a 0x1bb4237846b032a 0x142c2bd87b10dba) (w 0x23ac19c830e851b 0xc74443430f8a22 0xfea25cc4b30aa6 0x142c237846b08ba)) (q (w 0xc842bc88e48af7 0x12cc0b8809b0996 0x18740c282010406 0x18cc2d385850f9e) (w 0x1aec28c86350c56 0x1c240b28399002e 0x97c2a182470cee 0x11c40ca86fb04ca))))) (q (q (q (q (w 0x118416e82d905a6 0x1bb4215875708d6 0x124c0a9850b105a 0x154c1e984b284bf) (w 0x18ac31987cf0c3a 0xc8629084930856 0x18cc3e7861d0971 0x20b40a085190c56)) (q (w 0x14843d887ad0a16 0xc8428c43d38f6a 0x97c3da83d30d76 0x142c416857b0926) (w 0xb6416981cf0f62 0x6540f7840105ba 0xa343d6842b0332 0x65614786ed0f32))) (q (q (w 0x6520f7c4790d51 0x133c1824195846a 0x97e2c28825040a 0x5bc0ad87ff0309) (w 0x87c11487230e12 0x65421281cf09e6 0x92c2d7428d8dda 0xfbc01c81c30352)) (q (w 0x16dc2ff88250406 0x56c0c285a10b3e 0x5bc0f887b509f6 0x8ac39188010e12) (w 0x73c1478221050e 0x65421283e108c2 0x6a40d140398dda 0x7c4404820304e2)))) (q (q (q (w 0x167c412854d0b6e 0x56c2d085ff07de 0x1ec20cac42507c2 0x61201cc28d0072) (w 0xc943b841a3832a 0x1464319861d0fd6 0x1ec436e84f50926 0x73c11382330e12)) (q (w 0xb7416c81e70b7e 0xe40f487ad05a6 0x5060a083de8073 0xfe20e1c0270565) (w 0x1982018c3fb0062 0x10c08c41e78132 0xb0208cc00b008e 0x20ec3c7422785b2))) (q (q (w 0xb04289877106da 0x1e8c16c82350f62 0x2dc35942338072 0x18dc28c87df0c6a) (w 0x111427a81f104f2 0x1bb43d887230f6a 0x8d410f87090f8a 0x8a414782870462)) (q (w 0x144c11986990672 0xe43d182270ee2 0x46608c8698844f 0x1dc41b582350f61) (w 0x89c15f87810467 0x5f2113c0390f46 0xd8c0c680cf008a 0x144c19c841b0822))))))))) (q (q (q (q (q (q (q (q (w 0x66423682330f02 0x89c01c87a308de 0x1ef427885e08073 0xe601c873a831b) (w 0x11ac23885070a85 0x89e19c866a8333 0xe642838339005d 0xa1e1cd88708467)) (q (w 0x5bc0ad84fb0345 0x13cc28c41a3884a 0xb0645c8210851b 0xc161b188fb01c9) (w 0x23b2190c2350e75 0x190432188250c02 0x80a1e9c3e10c76 0xb0a230c15b09f6))) (q (q (w 0xa2c08444718086 0x7ce0f982028967 0xebe1d784990aa5 0x184224cc39b10cd) (w 0x5b42bc44b98afa 0xdbc29b457b8b5a 0x92c29c436f8a46 0xe640cc45a18a4a)) (q (w 0x148443b41998ace 0x166e0c7859a8b7f 0x11dc29b82e3095d 0x18cc30e862d0c7a) (w 0x5d62cd817485c7 0x1a622cdc3210fe5 0x18461d583c50f7e 0x79a359c2290e75)))) (q (q (q (w 0x9c1a346dd848e 0x84c13c86988df7 0x175234cc0b70196 0x15bc072833300b2) (w 0x2641ed83d906f6 0x1b2429d866106fe 0x1ec427a82d905a6 0x462169c13f0642)) (q (w 0x1e8c404826d04f2 0x2a405086490bae 0xd7c16e819d0d92 0xd82050c1f10d32) (w 0x9c28983ff09b2 0x56c3cc85d50586 0x11ac16c86c902a6 0x218a08cc35f08de))) (q (q (w 0x5bc3d1819d8a26 0x3940258119030e 0x1a642d380a106f6 0x146431a85c903e2) (w 0x1ec4359870909ea 0x8c437640a18642 0xb4c12986770142 0x166c3c086110d32)) (q (w 0x1f3c10f872303e2 0x18b431585c90c7a 0x1ed429085190c6a 0x13d439d813f0332) (w 0x1ec43c786b30e12 0x46c3d640a18642 0x11ac2368771087e 0x1e3c19087b10072))))) (q (q (q (q (w 0xe639d80a1083a 0x21dc050c4c9080d 0x1cac01c41198926 0x61a01cc3210f62) (w 0x2260ad83e10112 0x46e2a5851f0aa5 0x224a0ccc4af0f55 0x6446641818302)) (q (w 0xb6613888c285a7 0x56c0f881550b29 0xc860a2862085bb 0x1cca0f9c24b03e5) (w 0x102a203c5630aca 0x158c385446b82de 0x124c190446d8e02 0x13941fc43218a9e))) (q (q (w 0xf9422383f888df 0x67e01c819e89cb 0x9f22a7c0391065 0xe4133427d8072) (w 0x154e01c85b884cf 0x225a12cc03904b1 0xe412e45958072 0x2601c800884bb)) (q (w 0x3a0edc03903b5 0xe4009400f8072 0x166e01c88e08027 0x78a2dcc03911bd) (w 0xe432d41e38072 0x4d409f86728073 0x184600486288baf 0x1f212bc57d04ad)))) (q (q (q (w 0x3c312407d823e 0x184208fc0090026 0x1742308c013001e 0xfba32dc0090026) (w 0x1d4c08b467787c2 0x52a03ac0c900ea 0x11d41f9414b8b62 0x49c09d868687e7)) (q (w 0x4fc09b86688d33 0x196e007865a8d67 0x18a2364c47307dd 0x9b408b46ed811a) (w 0x1c8e24b85548e13 0x1d02395c1a70405 0x12c239dc56f0ac6 0x141423744b1892e))) (q (q (w 0x11be424845508fe 0x102a3a9c8750825 0x102e24987c310de 0x1d5e06280c90ec1) (w 0x1aaa250c4a10825 0x128c25f475b878e 0x1dc62b188488947 0x123a3c0c4931105)) (q (w 0xf5a3c7c3fb05ee 0xb4417883df0146 0x28e0db8543059a 0x7ba258c8b50961) (w 0x7042aa41ef88ee 0xe3c1ce86108383 0x1e8e48988928f33 0xf7a23ec4b908f9)))))) (q (q (q (q (q (w 0x3242f944b98656 0x209401a47ad818a 0xb760ac82dc8f63 0x18142fe85a70f61) (w 0x7c41f0815b07de 0x1ec646088e88bfb 0x18fe100881d0c7d 0x1b82022c045082d)) (q (w 0x10cc3c447b5913a 0x11043d247c58f22 0x194408c44418dd2 0x20943e781188fbf) (w 0x1fae3a984168233 0x4c004800f0bd9 0xa7614e81e28fe7 0x1ffe1c7839d1129))) (q (q (w 0x1aaa400c487033d 0x41c08480ed00c6 0x3b6212867680c7 0x203a083c4471211) (w 0x6da28dc8090a36 0x4dc1ef41b785e2 0x6de0db854285e3 0x62233bc1550405)) (q (w 0x13fc4a84189809e 0x1a8621286a0905b 0x1262419c4f11089 0x13d41f34127824e) (w 0x126627888d887cf 0x22020aec4fb02b9 0x13e41224835884e 0xfce27b83f2848b)))) (q (q (q (w 0x14fa421c4f710c1 0x2c03a453f89f2 0x1d623181ee8017 0x6fa0f7c4f50c6d) (w 0x10942fe41bf82e6 0xd60ad80348bfb 0xba21e9c42b07a5 0x13ec0ca42e989f2)) (q (w 0x2e16b800a832b 0x1e922fec4fb0bf9 0x200231bc4430862 0x20062a385490a5e) (w 0x2116296838f0145 0x217e41285770069 0x9823adc3c10eb5 0x392130c2b702de))) (q (q (w 0x1834160405980b2 0xb062f285e30b92 0x1b822f1c55d12bd 0x10bc37745e58cda) (w 0x10e43734861884e 0x1ed22f2c66d0bca 0xc2373c89d120e 0x6be1f28107035e)) (q (w 0x108621c84210ed9 0x10843b5842d0f2d 0x1dcc213876c8843 0x16dc2ff863e8f6b) (w 0x16dc2e9463f82b6 0x219e2af87e88ba7 0x177a438c52d0a85 0x6be223847f035e))))) (q (q (q (q (w 0x177e37e83670e01 0xd1a1d3c3a71275 0xb6158884f005a 0x45a149c1dd0525) (w 0xe8c355407380e6 0xc7c25748758726 0xf940b1884e863f 0x92412785ae90fb)) (q (w 0x221e17682b29103 0x21e242bc0a710ad 0x13ec17a47538ea6 0x21e621f84ae85eb) (w 0xb7c0078013053d 0x225e15882ad1127 0x16e400982a30699 0x16e616f800f0012))) (q (q (w 0x50a45ac2a70cc5 0x1b0a0a1c15b02aa 0x9f20aac55f105a 0x4e609c828310b2) (w 0x55627e85e302a9 0x83c00181f10285 0xe4c1d186108287 0x15d42c6809e8507)) (q (w 0x5ac418409f8d12 0x2b4313457584ee 0x1bc040458d814a 0x306060889e80df) (w 0x84c2ab83550641 0x15fc138852911aa 0x7c406087cf05ba 0xa8c14f866a8643)))) (q (q (q (w 0x3c004801305be 0xf7c2e783e30656 0x1d721aac5630732 0x141c31f86630132) (w 0x198c43482008ebb 0x12762d8849c8403 0x21a604d809d0afd 0x139c44fc2b30cd5)) (q (w 0x11241ef80a303f2 0xe642af80ad01c6 0x178c287815510ce 0x21a444041558a0e) (w 0x21a60f8846090cf 0x1bda440c86705e9 0x57245cc235045e 0x27401a415d813a))) (q (q (w 0x16dc2bb860d05ea 0x22f60f885c10b8a 0x12fa45fc30b097d 0xd12460c487035a) (w 0x141c2a1891d11e2 0x161416982f48a87 0x17f407686050b4e 0x7c427d842502b6)) (q (w 0x1442bc40ed82de 0x69413885ad03b2 0x61c05d80c10aea 0x109445e80ed1062) (w 0x7c40b781950346 0x1460ad820f0006 0x11820d2c1bb03b1 0x6ee0f880ed110a))))))) (q (q (q (q (q (q (w 0xcc643f833110a5 0x150e26e84e10a85 0x2124237852d112d 0x17f628385e288df) (w 0x1342429c13f06a9 0x11cc1a68885854e 0x1b2447a434d89ce 0x1d7423084e7099e)) (q (w 0x56c2ff83990a0e 0x24441a685468d93 0x18fc04c86c9048e 0xd362ff83990a0e) (w 0x128a07dc0fb05e9 0x78e12d859503c6 0xd3627d85b70699 0x2002251c16f10fd))) (q (q (w 0xe8c35d463f8b2a 0xdac39746c98726 0x141c017889e8ebb 0xa7c1a248018732) (w 0x2940fc82df001e 0xf7c42284e7015a 0x141c09f80a30d86 0x154037487f8732)) (q (w 0x4fc2e7406f85b6 0x5ec15e841a913f 0x1d3c3da417b894a 0xe6444f887e857b) (w 0xd241238242894b 0x128a121c5070a8e 0x1bdc397834d0c12 0xd3628b8619046a)))) (q (q (q (w 0x1c42304c8530e6d 0x1ed611a874f844a 0x178c304822f0699 0x11621a6c7b50a0e) (w 0x14741a8834d02aa 0xd3628383990a86 0xf7a28ec4e71001 0x151c0db82898512)) (q (w 0x7e414482aa8a87 0x150c2738801068a 0xa261cc850710a6 0xaae37080ed0df9) (w 0x141c0db81f90a39 0xfd44a641b78732 0xa8a1fac3990a0e 0x10ac3b6451d85be))) (q (q (w 0x1cda2a1c6370ee6 0x178e39e872f0852 0x6ee30785850375 0x2262d3816f0111) (w 0x222295c3690a55 0x67a304c15b116e 0x5bc08c41df83be 0xffe27483fe8233)) (q (w 0x23a293c4930a4d 0x11940cc408f8aca 0x15941d3419988c6 0x1cba31bc72f0cde) (w 0x1bf221cc7350872 0x1cd243fc705085a 0x1d7245bc73d0866 0x1bf2461c52b10a6))))) (q (q (q (q (w 0xdac38b48c786d6 0x23361b586e09197 0x12bc3f9847310e1 0x18cc18e81f90c3a) (w 0x4fc44f851907be 0x1dcc37e849309ea 0xe64373850706d6 0xdac3b6431d8eba)) (q (w 0xc7629588c3063a 0x14ac18e85670eb9 0xa9427387e0863b 0x1d7418e852b0732) (w 0xc7605786c2854b 0x1292257c0ab0b99 0xd443ae84a58ace 0x1cba438c52b1186))) (q (q (w 0xa94461c36b0462 0x152c1fb820c854b 0xa7c0bd825c87ef 0x97610f871682f7) (w 0x14b419d824303e2 0x227c1ef81f90fe6 0x1cbc1cc8567027e 0x13d428c86350b0a)) (q (w 0x141c0d786fd0dce 0x14ac1cc8871054a 0x5ec1fb41af86d6 0xcec47b88970562) (w 0x138427384eb067a 0x1ae40d787e1015e 0x21c41f2850706d6 0x230c2958399054a)))) (q (q (q (w 0x1e9c076870c82f7 0x7f43ba41af8f3a 0x15742b2873e8487 0x1cd407686f6854b) (w 0x6bc37843f78e6e 0x8d41fb87e2835f 0x13861b3872e87ef 0x6ba2b0c7d70ac2)) (q (w 0x219a0d7c17b07ee 0x20f417a8461037a 0x169c2c2804f1012 0x183c19886790b92) (w 0x128c0b781f1074e 0x1e9c386873f084a 0x6f60bd879d0de2 0x1bdc26e81bb0945))) (q (q (w 0x1fa43f187370e6a 0x141c12181bd046a 0x1e4a0ddc68902f6 0xcc62b081bd8b3a) (w 0x6bc23184730375 0x1c420d7c17b0662 0x1ed40de41bb846a 0x1daa0d7c17b035e)) (q (w 0x6f2155c76d0556 0xd9c38b433182f6 0x1cca1d3c2250e36 0x116c1b383f7846a) (w 0x11cc31b44a3835e 0x1dbc37082ab00a2 0x12ac251876d0ed6 0xe9c2ef81af08b2)))))) (q (q (q (q (q (w 0x1b6a028c1af08b6 0xd3439a41af90a6 0x10c4155c17b0e7e 0x6be2b18853035e) (w 0x4b440082cd079d 0x28c1eb83df09ce 0xe6428381b7108a 0x28c2af873e8147)) (q (w 0x6bc0bd8351094a 0xa2439b41af80a2 0x5ec0d787a70abe 0xa2439741af80a2) (w 0x5ec0d787750abe 0x8bc198405180a2 0x214c15541af80a2 0x1e9c3ce8425035e))) (q (q (w 0x6bc18e817b0de2 0x146028822f00a2 0x157c144c5670e7d 0x1460bd81af00a2) (w 0xcc41fb83590661 0x1441a88154835f 0xd440514051835e 0x214c39f40a3835e)) (q (w 0x1440d780a302f6 0x5ec0d780510512 0x1eac191819880a3 0x43e08785188147) (w 0x1dba0aac33906b9 0x11143b740a38146 0x11a4326881f0a32 0x200a0ccc3610756)))) (q (q (q (w 0x6be2338465085e 0x1c1c27a83390331 0x33c28a821b0dd6 0x66639082250f5e) (w 0xd72144c49f1131 0x35443142ab89b2 0x6660cc877e863b 0x27a198c16b0af5)) (q (w 0x1a242bc85db0706 0x3a6074823c813f 0x17242c281430405 0xe341ec434d83e2) (w 0x24cc1ec43a78782 0x110c35b43cf878e 0xd8c1e582c288b3 0x5cc3d1445b86c2))) (q (q (w 0x1240be417384ee 0xcca024c4130822 0xf5c16882d707c6 0x4be1c783db025e) (w 0x1cc20bec9470585 0x8fc07f446782f6 0x14b419d893706fa 0x14b42838547071e)) (q (w 0x3fe097838f07b6 0x4be24382630a91 0x12fa07fc3bf01fd 0x9ec391423f8626) (w 0xd74274841a84c7 0x5bc45844a38a26 0xc2400782c2894b 0xb7c14f82268a93))))) (q (q (q (q (w 0xcb401c800f0026 0xd540fc83328073 0xf6c2e783bf0072 0x4fc2b383990d96) (w 0xb7e26987da8073 0x15b2155c4d30555 0x6041f74355816e 0x192c32685ff0c16)) (q (w 0xf842df849306ca 0x1c320c0c47509ee 0xe5c1a243659172 0x94433b4561912e) (w 0xde41cd82408adb 0xe04165424187b6 0xa84151835c86f3 0x15e61d5818c8703))) (q (q (w 0x16f22bdc4f31051 0x15ec32084f3127a 0x167622285ec8af7 0x1ac22edc36d0bd9) (w 0x11241fe45df84a6 0x149429180748c6f 0x19de0bd86fe8a4b 0x1d4a35bc56912bd)) (q (w 0x442f946eb8892 0x1552391c00d000e 0x1d4e27885210bc2 0x1c2f6836b0d79) (w 0xef235ec011001a 0xdfc29e43bd8bb2 0xdac2f645d9868e 0x123447f83628f47)))) (q (q (q (w 0x1eae19c8515019e 0xfae15383eb0bb1 0xb5c18a80f70225 0x34008835b0586) (w 0xc5408b40f78336 0x66e13c88088227 0x3da2ecc36d0d71 0xb0c1848863024e)) (q (w 0x4ac1e2835f001a 0x1c8c003867f0fa6 0x176436083510802 0x202411886a281ef) (w 0x10b428c86350b92 0x1c8c07b82790d72 0xc2416140f789ea 0x3de07b86bc824f))) (q (q (w 0x1b442ecc2350e45 0x60207bc0f70cff 0x1e8c3b04181884a 0x3dc10f86228d47) (w 0x1c8c00680070022 0x3dc11486a681ef 0x9c446a40f78e46 0x1b463e586288d7b)) (q (w 0x19fe35c836d0cfd 0x1f6e316863d1065 0x7c42da885f0b75 0x200e1cd83469003) (w 0x1baa40fc2790a35 0xbbc1ed46eb8a1e 0x21161c683da9053 0x11d42bd485f877e)))))))) (q (q (q (q (q (q (q (w 0x2266114872290e3 0x17643b0843f0d71 0x1ae60068011000e 0x1c351c5d90d45) (w 0x1f9a458c00d0022 0x2dc31181f104f2 0x1a2c27a8863091a 0x1a2a3f3c3390fea)) (q (w 0x1f9c3fa83ab03de 0x144c10f86230672 0x3dc01c86c50daa 0x2264314867f0d82) (w 0x1d8445886130d72 0x3400880070bb2 0x32c411467f8e46 0x1b0628986248d73))) (q (q (w 0x1b5621384930ea5 0xd8a3f3c8130c51 0x208e33f82a30542 0xe02162c2c507d9) (w 0x232410943818756 0x1f4c13c862287db 0x1fca3e9c351019e 0x1a2c35c86bb06da)) (q (w 0x1444311876104f2 0xa8c15083630a2a 0x19fc16782db05aa 0x19fc2fc47d38fa6) (w 0x218e285834a8bf3 0x105c20881c9094d 0xb6c11088948393 0x88633f82d5059e)))) (q (q (q (w 0x1f7a20bc42b0231 0x1f7e2e285c90c1a 0x147c20d84fd1071 0x155c31284910bee) (w 0x54440785590f7a 0x20e633f82a30542 0x19442e4822b0da1 0xa841b180b71072)) (q (w 0x14443e988950546 0xb3c16a82210c46 0x14441c0867f05b6 0xa7c40942218cfe) (w 0x72431243818cfe 0x544255841d084e 0x1b0433f82d50542 0x7261108761084e))) (q (q (w 0x1b0628c84f50fcd 0x15541d584cb07d9 0x18ac2e487cf101e 0x189424986c10c6a) (w 0xa7c28a85130c46 0x1d843e9867f0542 0x208a1f6c1c90442 0x5a4418862301aa)) (q (w 0x18a431284910836 0x1f3c1c0880f0ab2 0x18d431583cd0b92 0x6342fb86c1044e) (w 0xa8414f81510756 0x7241f682db05aa 0x19fc3e982210ec2 0xa8c15083ed06ba))))) (q (q (q (q (w 0xe6c1a240d58cfe 0x1f6c28c41c98a02 0xa7c151862e8443 0xd9c30a43818cfe) (w 0x97c31d43ed81aa 0x1484249853b0c8a 0xcdc2a984490c4a 0x17dc12984f90d62)) (q (w 0x19ac00a837f0132 0x12ac0e48345098e 0x1854151829f02a2 0xb6c16782d501aa) (w 0x14041c086290cfe 0x17e411b85d10886 0x7241f686ba8393 0x19fc16d82cf05aa))) (q (q (w 0x12c435441c98bf2 0xe241c1824d04aa 0x3541b58614849b 0x19fc16d82cf05aa) (w 0x3562fc81c90ec2 0x7261e3812d0015 0x251a12fc3c3128d 0x95429c4337877e)) (q (w 0x50212ac5b100ea 0x5420a0c56f065e 0xd844a380c70536 0xa6e27484d709be) (w 0x20cc369824d00d5 0x18b431e84750a42 0x18cc30e862b0f9e 0x18f442d846080d7)))) (q (q (q (w 0x1fb4204424d8b6e 0x167c2bb88250c66 0xfb61fa86c28703 0x1692144c2b90511) (w 0xf24245441b82de 0x131e19c84c68963 0xf741c683970a91 0xc4444b455387b6)) (q (w 0xce4324836306e2 0xc5c1ae43118a26 0xd7a2acc5130822 0x23a2189c313062e) (w 0xe540044045808a 0xae443d459f874a 0xe3449245d18a26 0xb1a2fcc339077e))) (q (q (w 0x20bc0d5461587c2 0xe5c25c46c18322 0x1b0e12583308973 0x17ae08285eb0211) (w 0x122a30ac15b0c29 0x15a41eb46d1877e 0xf9431b46d3864e 0xf2444b463789fe)) (q (w 0x1f6e1ca83488fa7 0xf84350816f104d 0xaa440047e7884a 0xaa60f884610fce) (w 0xd8a3f3c0ab1005 0xb5c1d447ed818e 0xeac2ea43a9859a 0x200e21f86fc8bab)))))) (q (q (q (q (q (w 0xdc418582ef0c21 0xe1c3fd83489047 0xab44b0482786fe 0x384184835e905f) (w 0xf5e1e185cf07ae 0x210a41cc1910091 0x1f4629087bf0fa2 0x1842421c51102a9)) (q (w 0x31c314485b872e 0x182c173487b819a 0xcac308460b8b92 0xf7c1df8899864e) (w 0x223442d48b187b6 0x216e458838d1162 0x1c32458c2790d05 0x14da461c8b9118e))) (q (q (w 0x9cc12a80750716 0x16ac1de85e904f6 0xc7229bc5210596 0x11ac37a831d8a2a) (w 0xeac1dd83030d06 0x11ac15a86b88607 0x1a0c18e86f50b57 0x1be41818537076a)) (q (w 0xb8c37f83d10e0e 0x10bc3a9852109e2 0xeac412862d0c7a 0x126431587cf0b7e) (w 0x1c14461870d0dae 0xc0e45c870b0e5a 0x1bfc18180390e1d 0x4fc42d43039186)))) (q (q (q (w 0x1bfc18185378ade 0xb143ee43039186 0x18ec32088250c02 0xafc06b42c587c2) (w 0x1944305864c81af 0x74c25a45e98aaa 0x165414e44b58886 0x231c37f41dd83ba)) (q (w 0x18061b686fc853b 0x1584308460b8e02 0xddc27645618a16 0x246046809106c2) (w 0xdcc188809309d9 0xce404883490696 0x2461f285130a16 0x1392049c5130511))) (q (q (w 0x1844144c8970902 0x21f431480910126 0xf9436b870b02f2 0x1bf443f8445087e) (w 0x1d44285841d0d4e 0xc46401870a82f3 0xcdc1a4802f0dd9 0x17442b0838d0da2)) (q (w 0xdce289850b0672 0x182a048c0050121 0x14dc37b437386e6 0x20cc41383778e02) (w 0x1f54239850b0672 0x5e408784ab07d2 0x12ac1f487d509e2 0x13961b687008903))))) (q (q (q (q (w 0x61c0298655065e 0x5bc0a986c10702 0xad437a83fb0062 0x5e41af848d0536) (w 0x1b5c1b987050a16 0x1bf4158887b0902 0xe061df860a8537 0xd7a14dc8970536)) (q (w 0xc40d5830b0a92 0x252418984df07f6 0xa6c16b887b0902 0xac41b9850b0672) (w 0x5fc11641ab855a 0xf0c27241ab8356 0x120628582b28537 0x137e1a3834905da))) (q (q (w 0xd7c380823310f5 0xc2437e867706da 0x145447e44ed9046 0x13b627682828a6f) (w 0xc461c688990621 0x1bfc18883690e01 0x144c0aa431182f2 0xe342e8861082ab)) (q (w 0xdb437f87010672 0xda617786fd06d6 0x1a0c13c872d0ea5 0x1bfc24686b90dea) (w 0x226418486fd06d6 0xbbc411838d0c22 0xda418884ed0e1e 0x122a188c6010e02)))) (q (q (q (w 0xd921b4c5110196 0xefc187448b8622 0x1784407430f85ae 0x1e640f186f689db) (w 0x147c3b883750622 0x1c3435382790aae 0xc46387847f1172 0x1bd42b0c21f0ded)) (q (w 0x772188c3110bc3 0xad420241dd8aca 0xeb61d686ac8c83 0x24a326c2cd0e25) (w 0x18043864093888e 0x19e0da80668cab 0x6d61ee848b07b5 0x181a245c2bf1269))) (q (q (w 0x205c0da8231051e 0xe6c07a81930dee 0x18a405280970692 0x226a303c10b07a2) (w 0xa1437b4677815a 0x1a0c09681b5022e 0xb5c18a86770c0e 0x144c1618127059a)) (q (w 0xd7c1b084d309c6 0x15bc37b41278672 0x199c381806b0e16 0x1f9c43184ef0a32) (w 0x9c33b81b50e1e 0x21ec06f80db0466 0xce438386f9024e 0x2b437d40df82f2))))))) (q (q (q (q (q (q (w 0x63613c818c824f 0x29449b870f0bc2 0x1a0c1cb81270c52 0xf0c1df83c50c22) (w 0x5e419c80df0756 0x122c18186f681bf 0xce406f80cd00ae 0x9c263865480af)) (q (w 0x1c0206fc87b01b6 0x224a0dac60100ae 0xa44263895306e2 0x252401f8629014a) (w 0x14443b1867706c6 0xce40da870d0a02 0x131c02b870c836b 0x36c06f80270e02))) (q (q (w 0x22c202bc1b510f6 0x36e06786f50196 0x1c0c0ab847b07dd 0x5bc198870506e6) (w 0x85c26781f503ee 0x17242ff80db0426 0x8b428c86350c5a 0x1bd400b87070df2)) (q (w 0x33c1b2817909e2 0x139206dc0b710f6 0x21ec06d870f0466 0x225a06dc6fd06ca) (w 0xa0c3a683450702 0xce427784f10e1e 0x1b5c22a81aa81bf 0x1024202816f0e5a)))) (q (q (q (w 0xdcc38284c502f2 0x1dc427241578e9a 0x13c438786fd0e9a 0x9e440286828357) (w 0x6d62aa86f704da 0x183432781ab0e5a 0x1bd415a804302ae 0x14b406f848d06be)) (q (w 0xd1405288970c52 0xce4141802f0692 0x1c3c26184ef01b6 0x37e3a6837309e2) (w 0x1014306864f0369 0xa6c1af82b5062a 0x13920abc7050e5a 0x1c3c37e81ab0732))) (q (q (w 0x1bd40ab84dd09e2 0x37c19c89490a2a 0x13143a683730dfa 0x37e06d81790986) (w 0x89c18888f111e9 0x1c0423682330732 0x1c3c28f85070c02 0x18ac3e787bd0aae)) (q (w 0x55e37a82790956 0x55c34183c50c15 0x5e406f85190756 0x84402187088357) (w 0x2b405284cf0c52 0x4ac0b780e50812 0x15c15a86f7045a 0x209431a85c90dea))))) (q (q (q (q (w 0x5e406f85190c56 0xd84289870506be 0x10e06d83390356 0xdda0d5c0ab1041) (w 0x10c34181570762 0x10e06f81790a32 0x55e33387fb1019 0x11aa021c5610085)) (q (w 0x1c14396811911a2 0x8b4035870306e6 0x15c38386f902ae 0x1bd4021870b01b6) (w 0x158428c862b104a 0xd8202bc17901be 0x1d4c1d5872d0a26 0x15c34182790f7e))) (q (q (w 0x1bd428c862b0f9e 0x5e406d83390ac2 0x1392021c04301be 0x1c3c37e86f70072) (w 0xa82021c3650086 0x210c4758763011a 0x2362b784b880af 0x231206dc4f1107d)) (q (w 0xa4206fc50b0562 0x15e19c891d00ae 0x4662ff863d0b79 0x17ea0abc3430819) (w 0x19fc36640d581aa 0x29405682d482f3 0xe341cb865a836b 0xa0e2b4882c83ef)))) (q (q (q (w 0x9e428c8919042d 0xe5c355429b89e2 0x7c42984303871a 0xd0e43084408623) (w 0x6f21b2c3990d91 0xf1418e41bd8a56 0xda61e48368863b 0x16821b9c55f07e9)) (q (w 0xcfc19b437789f2 0xe062af83ec866f 0x218a1a0c3410fd9 0x159431f43ed8672) (w 0xfd627c856c87df 0x1272202c2b90ab1 0x7c401a440988ca 0x78e2b281e2806b))) (q (q (w 0x1852206c3e50dd5 0x13dc1264441884a 0xb1621182c4849b 0x1822182c9490609) (w 0x10940444423884a 0x1ae219806a8113 0x1fca18dc3270635 0x35208fc11f085a)) (q (w 0x69c2e144658012 0x1614278825101b6 0x69e316863d0c6a 0x1d412a838b1065) (w 0x179c165852109e2 0x1a843c542558b52 0x22ec0c2438b8f12 0x31c0668626830b)))))) (q (q (q (q (q (w 0x6c00c82c688db 0x6542e181871002 0x56c1f081f102de 0x6e2b189108033) (w 0x222a23dc45312c5 0x1fc224ec3c51052 0x47a17fc30105fe 0xc3423783a30726)) (q (w 0x11fc04785650976 0x1a940f48421083a 0xf04422408f857a 0x7a611a8740823f) (w 0x17a20bec17d0555 0xfb2180c16f0926 0x9e434f430d8562 0xfb61b687768783))) (q (q (w 0x1dda210c1590b01 0x219c3fe446f86d6 0x1d0225dc4f50b86 0xe343f044c58452) (w 0xabc1a344c78676 0x77e0f281de855f 0x5f20f2c4ff08f5 0x142c083417d89b2)) (q (w 0x1c34021829c820f 0x2a402c40439172 0x2a623c84b480b3 0x1b60368285022d) (w 0xe406581130ffd 0x32c08982c2853b 0xc54238411386f6 0x17242d38184862b)))) (q (q (q (w 0x78c2a2416b82d6 0x78e12983e6830b 0x97e19b825f001d 0x14a40fa82710479) (w 0x8f62b1882a83eb 0x48c081811104b1 0x44613f82588207 0x6a407e801d00b9)) (q (w 0x1760bd8766803b 0x3f628582891129 0x91c084836d1035 0x1cfc23a84350af6) (w 0x167c40882910e82 0x1462091c73d0672 0x13c43168259887e 0x21da13fc72f0e82))) (q (q (w 0x29406a43378f02 0xf9e19c89370466 0xa9c39a847509a1 0x29436d8347105e) (w 0xaba21ac3970446 0x1d0421a82cf015a 0xcdc39b848b07ce 0x96431588250f9e)) (q (w 0xe5c3f0804309ea 0x25241d582b5112a 0x33c24683630da2 0xce421f86af0a2a) (w 0xdb4399836b0e62 0xe5c15744358956 0x16f4091886488e3 0xa9c015873508ea))))) (q (q (q (q (w 0xe34021834701be 0x1d042388895098e 0x17fc25580ad0466 0x37e19c85d10c7a) (w 0x97c16d80c70da1 0x422091c6af112a 0x91c12986690d66 0xa9c17c84750b7a)) (q (w 0x1d0441783470e6a 0x10c31e85ff126e 0x122a16dc3970fc2 0x2941678479819a) (w 0x174406f812305b6 0x37e19c86af0a26 0x152c08d83ab1149 0x19ac24987cf05ee))) (q (q (w 0x9643a0862b0a0e 0xb3c27a824704a6 0x29402186610cd2 0xb6c3f080990156) (w 0x1c4419c86af072e 0x37c39b85ff086a 0xdb4399836b0e62 0x16cc0eb411b887e)) (q (w 0xc94164857d08d6 0x11cc41a8879037e 0x152c2e488250c3a 0x18ac31983990926) (w 0x1d0426984dd0c6a 0x964123824f0492 0x13d4330825304be 0x294021866901aa)))) (q (q (q (w 0x1ce404c80af0156 0x10d438884ab0672 0x1cc406f87370bfe 0x10fc1b6873306d6) (w 0xeac15d41238236 0x3342fc85bf112a 0x6fe19c89370e82 0xd7c343812d0aa5)) (q (w 0x22543e183c304f2 0x35406385f90ae2 0x96431587cf037e 0x48c49b874109e2) (w 0x12ac19c85170236 0x1cdc2ff84350e22 0x1ccc1b5873101be 0x44a08dc43f06da))) (q (q (w 0xeac34386b9025a 0x1f0c2df826d04f2 0x96431587cf0e6e 0x2b4119874109e2) (w 0x10d438880df0236 0xdac398843f0bfe 0x10a06fc36d0e66 0x9fc12c845709ea)) (q (w 0x1ccc39880df0c5a 0x10a06fc36d06d6 0x94c330411b8456 0x4ec1cd83da8247) (w 0x14d444283468277 0x86402141bf86fe 0x36e08780da83af 0x1aa2087c37f0441)))))))))) (q (q (q (w 0x142c462421986ee 0x9cc13d86a88457 0x13fc3c7863684b3 0x97e0b2844907ca) (w 0x11615f80450915 0x9fe0c884a70091 0x4a023c047022d 0xbec485415782ae)) (q (w 0xf9401682670562 0x123c018402d8892 0xb262af80fe8063 0x1d942e98099037d) (w 0x10a0dfc15b0bfe 0x16dc100421d843a 0xdfc126420182b6 0x190c453424d8402))) (w 0xfcc08480e7048e 0x106216dc2a70056 0x11d427b85ff0c7a 0xbee2b487e885ef)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(1,1491011),(4,119860593524869),(5,8191286701821508419719),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,287233524986002379870711488553),(13,1139543212715417788),(14,1207024627612819469),(17,515044718053547161499015979150),(20,66497856797758229383905413),(22,9298280541413728624773),(23,134155184259205),(24,41875631369449486008200257408884637864),(26,886454532439467932373360123908),(28,139103322169537),(32,113260906135695),(33,1474612),(34,4990047236500344320194109387374727),(35,67102725648525156399825031),(36,609138438975003871658447847592),(40,139103523110999),(43,1121518367771648162),(44,720662262109577349),(46,139102583201864),(48,66498484090639526938181777),(49,41210530509533317509903960959219826808),(50,108313439240333),(51,918838238302544004),(52,389300641935207681905832873525591345864708),(53,933444573017660715312148398109),(54,636368282696837949030854172807),(55,4442283510990026350577335271522436),(57,67103020796430335752716433),(58,309519165997544756919495245870),(60,67103094448298091678449812),(62,47857724901377831845008427745496104968),(63,1153045214564843713),(66,309520072839564499570479824976),(68,8783169758512061568340150718996521),(70,1085491219013312672),(71,1139537162514931817),(72,8523427206779433664659),(73,1085494519158989007),(74,116010960257179),(79,2535563671855190644012429787316228),(80,13208422760010325221414),(81,1657456611449176161),(84,111225787599515054718165033),(93,1396163716931960851),(96,11437373169107428777991),(104,74961333834901890245099640),(105,999917328669073543),(106,131951194325124),(107,127008022913159),(108,963870386419851397),(109,4612231017761222754364),(110,9187550532977523703905),(111,105561237364809),(115,3481957),(116,1032478867289171909012273487901),(118,3984960646211910934569),(121,140752589553821),(123,1335399),(125,762601591827481013987880181787),(126,8892371100950639263936),(127,1153060607929049303),(128,11363757332347545362452),(129,3914975527847423274356054047203469),(131,1085497268072390820),(134,232751467765222564116929134614),(135,8154023897061282119784),(136,7121303503895436451997),(137,569519521387259810858090619028),(140,126035128867289459990233148),(141,16711688244),(143,1153045214363123871),(145,37783396443427600794361876),(147,14765072517),(151,9445872508950931841197),(156,515041394060900506934109675662),(157,1153045214564720797),(158,1153054010859307153),(160,1085491220019945617),(161,421967749017621098016838501415330152333316),(162,222108194734179),(163,1616859344019447902),(164,218259904036963),(165,32040297805993102333558828),(166,108312969494662),(168,124804368744580),(170,127008492937414),(171,609140252142259762632718696595),(174,11363649242107862032389),(175,10773348923201055662084),(178,810742502202318980),(179,1026915284316102788),(181,130870057143776410199203876),(185,36876296250373398803701807),(186,262474118076930293647676858374),(188,1966243),(189,16979533911),(190,9076901592632542290126),(192,4612194981816908365865),(193,125357547167876),(194,42540427933790804815619321815931297954),(196,89464347903039054343880711),(198,4612231011163213062175),(199,1769972931565568044),(202,10957829906074121445417),(204,7181353014),(205,11437445226701668032543),(206,127008492937366),(207,102266259734690),(208,114861087508177387602190381),(209,3800484172986658979881),(210,33853833920188962692194320),(211,13909408048054568132653),(213,123705595445384),(215,4464634542225271103526),(218,113810326331526),(219,9445872508401713160401),(221,16711598134),(222,16644833367),(223,1032479775680835256239520129065),(224,1720442132025958439),(225,125358017388681),(226,131957436039345),(228,1013423726283423879),(229,1612350795918647366),(235,12953509940),(236,33853833920188962826453008),(237,869296994543485073),(238,9335137994714264248482),(239,1085469776657268881),(240,13208377720165559099433),(241,93091900341310668878880788),(242,1121528813736173783),(243,5497674726698989838389),(244,16913473660),(247,37783396443449041405517855),(249,11363757363134139375652),(250,1878034033922203674),(251,1013431426019033128),(252,140754468610253),(254,2039880),(256,126038633730647414276530217),(260,1031448023820116116),(261,92368976379944),(268,517249969098023311461261407400700556984364),(270,16711606324),(272,4612231017761222754396),(275,139103322169540),(277,1031445275376910484),(278,426024),(281,139103322169477),(285,1139547611097530583),(286,9335137992517187403981),(287,77380144848943670346965168),(288,77379554490073567854813330),(289,983112),(290,14020088513050473570349),(294,126035128849273409461723177),(298,4237311749011144477127889244471517599710527534),(299,32038784983802034472189980),(300,262470492037476332793527369759),(302,12952600630),(303,5111783786803857670274693641601156),(304,886399224120123076028819497001),(305,1720442135448510495),(307,76171182117838041390874757),(308,864795044384989340),(309,1135012671898681519),(318,869299742987010207),(319,4990067043843388858160299040415912),(321,1121528813870424289),(323,123709488013469),(324,73753367367593330296340685),(326,206716307046501),(328,136903963369620),(329,77380144655278989490118816),(330,136903963369629),(331,16980263069),(332,1612420614974136387),(333,37783396443427599787745302),(334,5132006769845088456258192042885279),(335,887298196832829572),(336,896305396087570564),(337,950348591616016516),(338,141304224686200),(340,255046176163273525740431646761),(341,134705074331846),(343,120960037585029),(345,125358017388676),(349,122060220784775),(350,131956831363177),(352,103669226418631032005124134),(353,126457663250566),(354,943345372842998735326683996233),(355,257522057164172478927826354196),(356,1139547610023682263),(357,15053020595190753755202),(359,923326993851793540),(361,10920940888539839766533),(362,932334193106534532),(364,210013029621815),(365,299481218375396345892905510703662973624356),(366,51509734935509093791522631834990166022),(367,1153060609405583580),(369,933444573054567718107344601165),(370,20771479608898944531284343423091736617),(371,886458763938104537795170590758),(372,34714098371530974360876913147404806476809793323014),(373,16443285645),(376,1153045214430625949),(377,594278926303732231058777817224),(378,11363649242107862130708),(379,126035128889807458127020068),(381,1121531563320606945),(383,210015110176847),(384,36876406930837838443765801),(385,1117016417478754424),(386,74357424376962979982393492),(390,125908510998661),(391,1121522766153736407),(392,4501428922590230265887),(393,131406069620886),(394,15436669071),(397,72846562295392469364818062),(398,123709488029855),(399,111225344864161882050240585),(400,309071608111263740474642383307061949402243750525288452),(408,2150098843603716459575852614696964),(411,115465624150917801633890374),(416,135254360244371),(417,1080990365681393769),(419,14765555860),(422,4828269244114166887945519191159154856819834884),(423,1153060608667254932),(426,1396198901304147999),(427,12618018854463328534550),(428,16710901847),(431,122060220711062),(434,139103053660256),(436,136903896260767),(439,14020088509751603486811),(441,1139547610292166804),(442,9445872513900143747260),(444,1010196854899879905402200621122),(445,999917325514866823),(448,1139547611030364308),(453,881482829618542753614930550825),(456,9445746396066401747101),(464,16980304029),(467,1013430326641557663),(468,1135030266232430748),(470,2150175607069564678944540447924268),(471,1720442134777831503),(478,2150173131189928875084353894891550),(480,1134993975837974583),(487,68010194853064910488985750),(489,943345372953688209717109497897),(491,1153045214430683343),(497,140754468872411),(499,1139542662221324422),(501,114853413662641073013882917),(502,138546787590241),(503,76473561187221734990135458),(504,131956697145449),(505,107599010140684363212816420),(506,11363757328498919055401),(507,16711942240),(511,9003074083390563582116),(514,8560329705974398599375),(515,141304224686176),(516,33854018585804027250196524),(517,37783101295548810861723686),(518,9187559539626887987366),(519,4612122896731656716317),(522,1071984270166769830),(523,15237519568273140015145),(525,11437445226701668032534),(528,123615100264526885496700934),(529,8783169831047979680099375392399401),(540,125357211459689),(544,31133566403653505653219348),(552,1139543212782297220),(555,139103322169525),(556,111225344864155832655675433),(557,74357424376962979915284614),(560,11363649245956354228265),(562,8855419053362740609158),(563,139102583783545),(564,25636462686),(565,108202919607636518030991401),(566,1008924524165496928),(567,138546787590231),(568,123708816654469),(572,127008023134343),(574,277331515939669825596911108140),(576,134703866224772),(581,1040449725516660871),(582,14899929271),(583,1135039063399170220),(588,1693422187489140777),(590,9445746393866707402911),(592,74357830281905344559308966),(593,8781690632659889864870),(594,299616552193217522953412321321),(595,131957436039342),(596,131407076245678),(599,990907379360202909),(600,1108005919286091926),(601,77681601346915056227614860),(604,1153054010859167904),(605,51177732271744540592822693277680771078),(606,419247151880939454853230208444748456411142),(608,170982179242088),(610,16912916604),(611,15101288629),(614,4612194981816907989030),(623,990907380769390724),(624,12885696599),(630,36574286196931572561330238),(653,34155954856764911877791785),(654,65894242622850078675615876),(658,37783470270965980770877486),(659,1720437186975457367),(661,15033376855),(667,122060220809399),(670,1711436585126035516),(671,15385147558008279416877),(672,123159664599136),(673,131956831232041),(676,1035947775090065607),(678,3383607),(679,9445746390018014355616),(681,9445768917363543564448),(693,134155116699796),(698,1396146124611772457),(699,3481897),(700,1004371444501381182),(702,1751958533056086060),(703,1823994134176776196),(704,1842008532686258180),(705,210023566000190),(706,3547445),(707,14362288225),(709,3547409),(710,123155302629472),(712,3514655),(714,1139516821281816738),(715,252559716987521837668862312452),(717,9003038048546163638420),(718,5387052824449145184297),(719,121509860581509),(721,13614165527149926465544),(722,1396146124611698710),(723,3547433),(725,7261659776110605797251718872227881),(726,1783483730447679532),(727,1819512527466643500),(728,1842030525603495980),(731,3416373),(732,73752887702701769827647636),(735,1720443784716410974),(737,11363716799950899028004),(740,3547447),(741,14942340130748496445506),(742,8117513251718782230676),(743,1153045214430617760),(744,1040455223410835663),(746,64987363592510298475495519),(747,106113677393948),(748,2039971),(749,657599221734514785),(750,1026900988382969956),(751,4612194980714175078429),(753,131956831944809),(754,125355600846953),(756,36876296250373396186456102),(757,5111711971772587458231506138464396),(758,80273342496840),(759,1589822349669490710),(760,14056855885013754445856),(761,105562915258500),(763,1134987379439861884),(766,139104932995303),(767,3416421),(769,126451958226985),(774,3481959),(777,963850593599782998),(780,983080),(781,1720443782971187231),(782,3481969),(783,1008928926910234782),(784,15237560107816880586802),(785,819735405523927094),(786,1035908187637710950),(787,1008886589873487968),(791,14094467253),(792,1153060607928795284),(796,14020088513049668231213),(798,3416445),(800,13208765033582005379170),(803,3137893),(804,8523395679379461947524),(806,123160269267102),(809,940903648091924295048869347388),(812,1711436584387518493),(813,981897982156013608),(816,4464580473187998277652),(817,126034354072493372836585513),(822,125352446599209),(827,134154512572549),(830,9445872500153832145056),(836,67),(837,711649014467035166),(844,123705863938078),(848,13134545706772720951337),(849,734167012603887703),(850,126455112474729),(853,1117012568181407864),(854,262470492037476332793527459884),(856,4612194980714644938793),(857,15100813340),(858,562997785868541983),(859,1121530463808970977),(860,123709488152735),(861,1008926177124515936),(862,210014103363639),(863,4501500984032693231654),(865,170158797070203461017491916287379673071620),(867,549495783079452719),(869,1153045214430625985),(871,111225344864161882050388047),(872,1108009218089869462),(873,9187564039927511089359),(874,563016481458937918),(878,6973540362734121967669),(879,1396163716932083743),(883,131952670613609),(906,92368977051688),(913,1573027),(917,93091568245876895357747245),(925,141303419248764),(930,125352446664809),(932,9445818456959444811983),(935,16711680054),(937,563016481257619518),(938,287228385538451353318900097044),(939,1116980128896811128),(940,6973432271944817221673),(941,9150598493085333971064),(942,12885893207),(944,1116972980930379896),(945,136904097587350),(977,657599221734514775),(981,126458267099270),(982,105563787812996),(984,4990064567963310287404147288637574),(986,2039862),(991,1720443783440949279),(992,1720443783642275871),(993,1720443784716410942),(994,8855464099249048592480),(995,240188780772685948737334542358),(996,9076870068535266394247),(997,1396149973036736534),(998,11437373172956055117855),(999,3383679),(1000,37783101282033065653624863),(1001,8449613206687204286623),(1003,141304224751712),(1004,141303955292256),(1005,1098998719695790228),(1007,11474383777786751598630),(1008,14765670581),(1009,2039848),(1010,106113677393950),(1011,15101100189),(1013,74357793388417197140197542),(1015,7932901679850289528979),(1016,210015110414430),(1017,119860593524808),(1018,1108009217821393055),(1019,210015110414398),(1020,309521886228302928163606331430),(1022,11363739315200122454036),(1027,108202698242201285109932073),(1028,11437445230550093045801),(1029,108202698242202934377373737),(1033,14430011573),(1034,9445872508950931939516),(1036,117658549485654),(1037,10805813344),(1038,1153060607592603709),(1039,34155954856761063452778527),(1042,3383655),(1046,140754200355045),(1047,125909182554260),(1048,1396149973036736550),(1051,118207634505758),(1052,609138438975003871658447839400),(1053,135255031472287),(1054,89464348029142593159110694),(1056,16711860310),(1057,136904097587398),(1059,4612122897831168360479),(1060,9445872513900143747292),(1061,93699942342885263777652774),(1062,134154512211989),(1063,1044961022799282309),(1064,1080950779504222263),(1065,139104395993281),(1066,1108003719926767639),(1067,8117414157133750182035),(1068,62870636653085369849487502),(1070,125908846542981),(1071,1153045214363574432),(1074,864776898751209525),(1075,262463237855265752723526688774),(1076,11363649245956488470569),(1077,8302025743298712887456),(1078,134154848600212),(1079,3137895),(1080,37783396483986938697121852),(1081,9150589481488032718968),(1082,1139547059999326328),(1083,1720442135448969310),(1088,419245490366227133614272204014627229769734),(1089,13208422760010325221446),(1091,125358352932996),(1092,9445818456959444705440),(1094,9445818456958974943392),(1095,139103322169492),(1096,8892371100950437871782),(1098,119860593524928),(1099,125908712800453),(1102,131949516365865),(1103,1153045214430617793),(1104,1657386792460812368),(1105,107599010140684363347304516),(1107,1711436585461653564),(1108,68916889231285583149793437),(1109,1711436585663029340),(1110,968387732626989206),(1111,1711436585461653596),(1113,9150580475938179620984),(1114,126037785180420023637155881),(1115,1080989267780378729),(1116,2039860),(1118,93997782959210404992327709),(1119,77380144857966263838302384),(1120,77380587593335930254500013),(1125,100063679012918),(1126,92367097618472),(1129,118203875909655),(1131,76171329655755785660235924),(1133,1099003667498041476),(1134,206716307046453),(1137,2941239),(1139,1004420928095387807),(1145,9150566960191495512184),(1146,76473782561672966145056988),(1149,126457663250569),(1152,9076834030390988685446),(1153,14094447471785480273960),(1158,135254360244374),(1159,134155184300228),(1166,136903963328645),(1172,1013431976714305617),(1179,139103322128532),(1186,2924853),(1187,1108007568553951367),(1188,1108003719927685270),(1189,302092432050332777926875299860),(1193,134154513129620)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695335,get4 s2695335 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695335 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236a192c59f005d 0xdde19285f3014e 0xb1e0f8815b058d 0x39402c80550545) (w 0x1664a283f280ab 0x10a151c5d10b35 0x132429d42298452 0x10d6280890e8833)) (q (w 0xaba192c32511b5 0x862157c0090b3e 0x33406a4219848a 0xf1414e83da88f7) (w 0x1cc214ec12d0d72 0x1f5c416829d00a2 0xbb42dc40518e66 0x1f9c05580f30b9e))) (q (q (w 0x1ac412986690736 0x47c35b80430e7a 0x20b439a8501045e 0x60a079c12d0db6) (w 0x1f9c055810905b6 0x1ac412382530cd2 0x9fa0c1c3e902b6 0xb43d6825f079e)) (q (w 0x60c39a83e50892 0x4b43da820f0a1e 0x1b6c397844303fe 0x20e213fc5690e7a) (w 0xf9422480310f62 0x72412986b10e6a 0xe6c1cb88950cd2 0x83c287827f071a)))) (q (q (q (w 0x15a439e86db0f6a 0x3cc45c81ff0a02 0x1a1c02881e91076 0x1ed428782790e66) (w 0xc611a823704da 0xf7a028c0e30701 0x144079c399036e 0x6de41685fd00a3)) (q (w 0x192213fc44d05f5 0x6fc325429d88f6 0xb6e358843708ea 0x19a4359839b0305) (w 0x1b6c21b86b104a6 0x60e11a83f7046e 0x143c0c1827f0e79 0x1afa0c1c23507ee))) (q (q (w 0x103402481690922 0xa0c016825f0322 0x60c39a83e50892 0xc43da820f0a1e) (w 0xfdc11b81ff0a66 0xb645c8521046a 0xb43a087d9036d 0x1f1a016c23507ee)) (q (w 0xeac343811d04f2 0x252442180b70196 0xe4c1d188950572 0xb43da850f06fe) (w 0x11e414f40318672 0xa4421a891d014a 0x138439840498672 0x1d0401683a10307))))) (q (q (q (q (w 0x6de0c1802c8323 0x1cbc19180310091 0x1d040c88669036e 0xc639e8723005a) (w 0x2ac19c89490649 0x103c33480cb0a02 0x1f04343815b03e2 0x1cf4416873505b6)) (q (w 0x14cc2b9822f0086 0x8dc36d850f07a2 0x60c3da802d0062 0x9443614031805a) (w 0x19220c8c20f0006 0x60a12fc29d018e 0x103c33483a50092 0x1cd43a081f102b6))) (q (q (w 0x1ed407e85fd1172 0x1b6c01882d1059a 0x3f60168723046e 0x239c0b488470d0d) (w 0xdda0c1c35d082a 0xdda13fc2b9057e 0xd8c0c180cd093e 0x56c207866904fe)) (q (w 0x135c27483e50e6a 0x7c407e86db0a1e 0x8dc226822f0086 0xb42fe87410f6a) (w 0x1220c1c031036e 0x84c05b836106e2 0x1f0413c86510b92 0x22541b4833f0d0e)))) (q (q (q (w 0x7c40c180dd093e 0x8bc2fe80430e82 0xc422680fd036e 0xb43da850f0e46) (w 0xc606588ac805b 0x1f6a016c2350059 0xfac17b40498676 0x37631e84750232)) (q (w 0x17ba057c0af0085 0x73404140fd816e 0x147208cc1c5094e 0x3c23241838012) (w 0x3c0c141b78026 0x71624a80748307 0x7361c983a3036d 0x5a40ba81b90fd5))) (q (q (w 0x7ec0ab41758802 0x944395853882af 0xd0c3a941b989f2 0x8be44b834483f7) (w 0x1f2a11bc41f1145 0x124c0fd425184f2 0x1bbc3f186f10dd2 0x1a9404985e483f7)) (q (w 0x1b9422b86e284ff 0xdb41b586f30086 0x1a9428c84f109ea 0xd22141c6f10dc2) (w 0x142c022c0450e2a 0x146420e85e507ca 0xce43f0804309ea 0x7dc022429d8a26)))))) (q (q (q (q (q (w 0x144c2e883e50a16 0xce420e86a50bca 0xeac49b8902808b 0x2dc24583610e2a) (w 0x7c42e487cf0426 0x9e402186350c56 0x7dc34087e1053a 0x83c28985d10fea)) (q (w 0x4fc36d429d8672 0x7ec2b7888c857f 0x1bcc36d813f04f2 0x154c14286da83f7) (w 0x1a0409686b90226 0xce449b83c303f6 0xaac1d581ee8227 0x1f841a486810086))) (q (q (w 0x44c16181f70d72 0xce438a89370de6 0x5f20f7c20f008a 0xd2413c84d30af2) (w 0x83c022811303ee 0x1f8c37841138672 0x44e340811302fb 0x16dc31687e30505)) (q (w 0x7c43328253040a 0x26410580ab09f2 0xa1c02141138226 0x2d605a804283f7) (w 0x8f2105c3c30da5 0x142c144423d8656 0xa1e05684708507 0xf3a097c565025d)))) (q (q (q (w 0x94c1144289850a 0x83610680428557 0x10a058c0b10085 0x142402142db8a06) (w 0xbde286804285db 0x8e210dc21b0085 0x7fc0b2423983fe 0xbee317804282cb)) (q (w 0x10a192c8130085 0x115c021433f9152 0x9ae0ff826a8687 0x17aa134c1ff04d1) (w 0x131c02141ff83fe 0x10e262804286bb 0x9620c4c1d10311 0x16ba12cc3bb076a))) (q (q (w 0x163c061826f04ea 0x6da000c0010afe 0x952061c395074a 0xeec1de827304f6) (w 0x79c1a44255876a 0x173a0f3c33b06ba 0x9be1e888190516 0x16040af816d0311)) (q (w 0x14942e582cb0b32 0x14f404d852308ee 0x57e338853f0a76 0xdfc1cc839b0f0e) (w 0x20bc0db82fd04de 0x12ac3a3877f07d2 0x18b431e85a70132 0x18d42c28203003e))))) (q (q (q (q (w 0x19840f884f50a32 0x3ca0c4c21f0e32 0x1dec06e87870ace 0x198404c84ab1032) (w 0x13d438c85190c5a 0x18c206ec3d1043e 0xe6c0af426f8ace 0x7c43a3877f06fe)) (q (w 0x52a0afc01f0c7a 0x22c22e81f50802 0x1b8c04f83fb0aea 0x188429d847308ee) (w 0x14840d380db0462 0x13a419e86130066 0xac40af8349066a 0xbf413787870ca6))) (q (q (w 0x142c4178189036e 0x54c00f80dd07d2 0x169c2c2863d0406 0x18d4316862b0b92) (w 0x198427a85190132 0x1c6428b877f03e2 0x7e11484ab043e 0xd740f3850b01b9)) (q (w 0x87c38c801f071a 0x19f42e781b6803f 0x142c11740338ace 0xbbc355408b8672) (w 0x17c432c409f86e2 0x2b442e40db870e 0x844267880681bb 0x18d431585c9104a)))) (q (q (q (w 0x8cc22882268297 0x100c425401b8036 0x5bc0a54153856a 0x5b405e82148297) (w 0x626114873082bf 0x2820f3c8410f09 0x7d62e285e90c1a 0xbd435080210069)) (q (w 0x7d4404402183e2 0x78c338403582de 0x7d60f380990156 0x8ce10f81010e4d) (w 0x60e19e833b0305 0x9be44684b90cb5 0x179413f82830cb5 0xd0c02142738d4a))) (q (q (w 0x9ba13ac4f509e2 0x123409f856f077e 0x9be3df86d90db6 0x44a13dc0390db5) (w 0xeac29b86d9053a 0x1f3c13d86f304de 0x9d419c85190c56 0x8e4057410b8216)) (q (w 0x7bc2a9837b0ade 0xf1435c86d90a26 0x1a04096831d0fea 0x42e19c85170216) (w 0x45c05782850471 0x7bc18a855306f6 0x32c35c86d90a26 0x4b418e87f5078a))))))) (q (q (q (q (q (q (w 0x8e20f7c3390a2e 0x44c37983430072 0xa7410781ef0a2e 0x7dc26f83de8227) (w 0x1c541f3821f0ae2 0x1f3c19b86e901ae 0xa1c28c862b104a 0xefc48681b7056a)) (q (w 0x145406783ab0786 0x145c08986d9091a 0x42c37782750672 0x33c368410b857e) (w 0x1b9c02282730a26 0x1b8a022c10b0d4a 0x1b82022c045119a 0x5f402286e506da))) (q (q (w 0x42e016830e808b 0xde41880370f95 0x2052089c1f106a9 0x96c07a417d873a) (w 0xe6444f4097812e 0x8c402240f58ace 0x7de1df86aa83df 0x141c2a3852d0065)) (q (w 0xe64429813f0ace 0x24dc052806e8067 0x19c0db818303b6 0xf7c06e81f90666) (w 0x96c132859501e6 0x5e409f83990066 0xce2b380f510a6 0xcc39f40678e62)))) (q (q (q (w 0x20c2079c1bd00df 0x9dc2a687cf0382 0xb5c168833281eb 0x76e426853a8383) (w 0x1c9a0fcc0eb0fdd 0x10f4126420f8436 0x96e10d87188463 0x632039c12900e5)) (q (w 0xdb434642658756 0x3dc362426f8f82 0x9ce1b6871681ef 0x1f0213ac8e3100d) (w 0x3343b0427b8c96 0xf440de427f818e 0x16fc437846a837b 0x36a14ec4930856))) (q (q (w 0xcac36540db8762 0x76c08042bf873e 0x76e27c85b70c7a 0xf8a168c483097d) (w 0x48c3ca42d7854a 0x1e2c1b6876c8247 0xe8c1c9800e85df 0xc3e13c87e485fb)) (q (w 0xcce1e583c90d75 0xcee23b83850109 0xcf6214843f0f4d 0x52a0bec56302f9) (w 0x12dc0834355856a 0x144c44884130a9e 0x1c8c07b856f027e 0x53c0a6815101aa))))) (q (q (q (q (w 0x111c07b414d853e 0xa7c06a814d01ef 0x3542b786ca829b 0xacc14f8723072e) (w 0x184a0a6c14d110e 0x53614f814d0d46 0x8d40a7c5db0ec1 0xdc61b6862686d3)) (q (w 0x189c0a785d9053d 0xda4313414d829a 0x53e2f985f70066 0x27a069c3cb01a5) (w 0xf14199409f8616 0x2ce05982ae853f 0xa0a0f9c4f903e5 0x5e412f4283859a))) (q (q (w 0xabe231847c84bf 0x40a0b9c49b02e5 0x125c0e241038222 0x71627d84228223) (w 0x6217dc18305f5 0x4cc02a4019884a 0x6162b2818480ab 0x50a119c2350465)) (q (w 0x1a24000414382b2 0x6fe0df824c8003 0x112185c4550089 0x113c02243338896) (w 0x88e111804486d3 0x1120bbc1770089 0x58c022416182c2 0x58e0bf8166808b)))) (q (q (q (w 0x7b20b2c17f02c9 0x5fc22f416782fe 0x16e0bf805a83db 0x17520bfc17f0471) (w 0x1a2c14d818d016e 0x35422387aa8473 0x189c35c82388537 0xb54150814f06da)) (q (w 0x114c3b085ed083a 0x189414d862302de 0x8e606a830b088e 0x59214dc14d0649) (w 0x5961fe83f90366 0x5340a8829b0a16 0x7bc2f941b38472 0x543f383708473))) (q (q (w 0x1464316823104a6 0x8e40a784f1029a 0x6cc07b8164802b 0x35400a85dd0a16) (w 0x184c11c8151029a 0x1e8c11c859d0bda 0xb3c16a82fa802b 0x53400a82290e46)) (q (w 0x1d8411a85f2802b 0x6840d24015802a 0x83206ac18b030e 0x8d439b40f785ee) (w 0xf0c0fb414d805a 0x3c0048014829f 0xec04140098026 0xe6c257400f810e)))))) (q (q (q (q (q (w 0xee35a846e8027 0xacc31083e90291 0x16b417c802b066a 0x91c12581090b9a) (w 0x54610f872e810f 0x5ec01d818b8e2e 0x165a01dc36b0d1a 0xba400b824b0662)) (q (w 0x20c401b80b904be 0x17242c2863d0f96 0x18d431681a7092e 0x14643a983ab0776) (w 0x1d0c25584f5031a 0x1db40f885210ede 0x520d0c2790daa 0xb843f982670122))) (q (q (w 0x17041da863d0432 0x5a415c88310622 0x12b420987c90822 0x5e42488497092a) (w 0x14843b787430956 0x107428982790eee 0x92c25e416987ca 0xdc0dc80b902ea)) (q (w 0x161431e87cb1062 0x1fdc328864b0b92 0xfc421983e502d2 0x144c0d0841d113a) (w 0x7c413c86d50eda 0x1dbc3a184ab09ea 0x1d9c0c587770a42 0x1f2c42a818c82d3)))) (q (q (q (w 0x5d638d879504f2 0x204078819700f5 0x135401585cd06fa 0xd1c145828f0382) (w 0x217c1ec802f024e 0xa1c0db838d077e 0x4fc19c8005015a 0x46402084128103)) (q (w 0xf7c17c828f0106 0x137c1a384d703da 0xe5c4a9882f00b6 0x31c05281b701ca) (w 0x20412f8015077e 0x11e40ba85d1027e 0x145c06f81ef0672 0x1724289836d0956))) (q (q (w 0x5a421f85190c6a 0x6fa020c4f50076 0x87c06f408188ea 0x10601d81690082) (w 0xb8c13c819904a9 0x18f424986d50b7e 0x146431587cf0c5a 0x4c33a40838a42)) (q (w 0xeec174824704a6 0x1f2c01b818d0172 0x87c38f81f104f2 0x1e843c580df027e) (w 0x1a241b685210106 0x18f431a85850b92 0x13d421f85190c5a 0x19041af40138672))))) (q (q (q (q (w 0x155405b83ab0992 0x172413c87cb09da 0x18ac3e788250c6a 0xde24984f50a32) (w 0x24341d582b5066d 0x1ca428a80cf091a 0x1f3c00987a9006e 0x13d428c862b104a)) (q (w 0xec0208169087e 0x1f9c1cd80868027 0x1c6433881f103ea 0x98c00f821f04a6) (w 0x1f3c3988819048a 0x18b431585850c7a 0x148428c80830c6a 0x4c3bf87870ef2))) (q (q (w 0x5a41b6843f0d12 0x37a009c03b09ea 0x1d9c2c387790066 0x1cba01dc0130076) (w 0x87c38d404181be 0x252206fc0390107 0x16341a483650226 0x18d428984790b92)) (q (w 0x37c01b85190f16 0xe427a85070672 0x10401c8769087e 0x5206fc03b0026) (w 0x7340178349014a 0x1f2c05b894901e3 0x18d428984790b92 0x9e401b85190eda)))) (q (q (q (w 0xce428384ab09ea 0x44e1b6825c806f 0x11e41f2840501e1 0xdc20e808f07e2) (w 0x141c19c872f0226 0x4c25580df06da 0x94438d40138076 0x1a4201bc0b7019e)) (q (w 0x1f14438403b831a 0x52047c7890f22 0x1262062c0c9018a 0x32621d80810c5a) (w 0x23c123881b0b99 0xe942858347054e 0x1e54055833912a6 0x23e29587790742))) (q (q (w 0x37e1d282ad068d 0x20943228419100d 0x213a078c5b50b0a 0x11619983e5008a) (w 0xee1d5829f0075 0x1e4c11480130d21 0x1c6a009c733046a 0xe8c339821f0246)) (q (w 0x254c1a280990156 0xf241e5829f112e 0xce411a87930452 0x1552089c50b0e66) (w 0x9b441287cf1106 0x146424981170c56 0xad4289878b062a 0x8a427a835f06c2)))))))) (q (q (q (q (q (q (q (w 0x1e4c3b48339087e 0x32c399812b046a 0x105c0f741198026 0x18ac1d585130f16) (w 0x4640898789051a 0x1e4c3b4843f0026 0x166a091c733046a 0x1e5423c85070b1a)) (q (w 0x19cc0e5806b0f16 0x48c1b1808f056a 0x1d2c146862b104a 0xf2406583390f1a) (w 0x44c3c4829f0796 0x1da421f80130232 0x1ccc11a87930f22 0x1202009c7330106))) (q (q (w 0x187c1a48347024e 0x87c39940838c9a 0x4662408346811f 0xc401bc0370d21) (w 0x48e28982b91292 0x7bc22288dd0451 0x1da439982350f26 0x1ccc091822882d3)) (q (w 0x16c1e580728247 0x9e423680e50d22 0x2024158826d061e 0xa9c091878b0716) (w 0xf8c4a9834b0d76 0x4c1148507080e 0x163419c808f0e36 0x18d42e4873303de)))) (q (q (q (w 0x5e60b4862d0bfe 0x65e33b807300b5 0x2dc07286910a16 0x9b418782790f12) (w 0x5bc4048089042a 0xb34091803b0f16 0x1c6c0f884f50f1a 0x163419c8229011e)) (q (w 0x8d43c981ef088a 0x18d42e487690e66 0x1e540b4862b104a 0x44c1af403b82f2) (w 0x9e43c480b70d22 0x5bc4048089042a 0x13d43c6878b0586 0x8a4047871b03e2))) (q (q (w 0x8d43c981ef088a 0x18d42e487690e66 0xec0b4862b104a 0xaac00e807c8077) (w 0x164c2c482ff060e 0xbd40ad80d5037e 0x63c2be84090462 0x44c3f882d90f12)) (q (w 0x3941b0804b0756 0x5d434887e50196 0xfd401d84010a26 0x1f3c2ba81790f2a) (w 0x16142c585ff0c7a 0x18b431585c90b4e 0x7bc22281690c6a 0x4c255878d0b1a))))) (q (q (q (q (w 0x8a4047871b03e2 0x8d43c987690672 0x14c0ec401d8e66 0x3b40ca81870352) (w 0x5bc0ad80190346 0x12e18a81168077 0x1e24089807d86be 0x202413682710076)) (q (w 0x12ac27a878d0aea 0x8a4047871b0026 0x11e43c5842d019a 0x1e4c3b48339003a) (w 0x1ccc3f28691046a 0x8a427a81ef0982 0x7423c878b085a 0x8d43c987690672))) (q (q (w 0xbf416f40138e66 0xee19c89470576 0xec1e68317117d 0x7ba01dc47f03ba) (w 0x10b40098279094a 0xce400e84790f16 0x23c38d84f50ed2 0x1ccc11a87930452)) (q (w 0x7613a88088027 0x8d43c980130a81 0xac419240138e66 0x23e19c89008113) (w 0x116c01fc03f1219 0x356288802d0672 0x102a01ec03d007d 0x1084165403f8852)))) (q (q (q (w 0x44e03a847703e6 0x762091c309047d 0xcc441e8187009a 0x93c12484bb0136) (w 0x21a40ad82f502d6 0x7c42c2815d0b4e 0x5762c28868809b 0x5a61b481770941)) (q (w 0x18d42e4816f05cd 0x220bac62b104a 0x1d220bbc39d071e 0x71c03b41798786) (w 0x4f415d86b90946 0x1de1e182b90636 0x12a44608167097d 0x52c0a98174827b))) (q (q (w 0x54e31a85c904f2 0x59e1958489097d 0x1ea4394819b0d3d 0x63e25c800882eb) (w 0xf6c193838d0011 0x1fe09f807f0972 0x47c0ccc88d0011 0x63a098c131093a)) (q (w 0x220c7c88d10be 0x220d0c11f078e 0x4fc4468391057e 0x5842418106834b) (w 0x5861958008820f 0x832030c13300c1 0x12ea014c0b10052 0x18d42c281f102d6)))))) (q (q (q (q (q (w 0x1ff2058c4f50a32 0x2e4000815905a6 0x169c404841b02de 0x17240f8815f0b0a) (w 0x4ce11487108003 0x1cd20acc1f107e9 0xe4c00441a78452 0x1c00680148353)) (q (w 0x11c16140078022 0x10439e400d862a 0x11e05580608023 0x8aa030c0ad0029) (w 0x22d43cf41b3912e 0x11c0d98347048e 0x1cd2023c0090156 0x5c40c341b3849a))) (q (q (w 0xcf43ba404f809e 0x29423c801482e3 0x134c18241878672 0x2ac06581210692) (w 0x7e400a41218672 0x252425880b309b6 0x2ac06584790692 0x1aaa0dbc5130672)) (q (w 0x4820dcc0930506 0xf2c3e94121836e 0x1e740dc87b6837f 0x1c420e3c43d0886) (w 0xa441538099058e 0x72e1f08425086a 0x5820aec15d0c09 0x82c2b482f10216)))) (q (q (q (w 0xca4196800882c3 0x12a40ef816683b3 0x9a409e852f033e 0x1214195817d11ea) (w 0x13f4016820b0012 0x4f600382c90abe 0xb2421a889700a1 0x22028c55f07ae)) (q (w 0x158c11e80ff02f2 0x3b440e801882cf 0x9b401a417989f6 0x40c082417d8926) (w 0x49405380eb10ae 0x87c39340a7800e 0xefc1e1808a81d7 0x94c358879c8117))) (q (q (w 0x41600380568207 0xeac04581810e69 0x1c016873700ae 0x77e0f7873e824b) (w 0x6fc068817d0019 0x5c43d3812b01a6 0xab410f87270f6e 0x5f61d8881e82e3)) (q (w 0x11043ce81710d3a 0x1e9c10f872703e2 0x2940c382a7002a 0xd2401783450132) (w 0x1cfc1bf85070672 0x1e4c0ef87b70f76 0x225c13f894882e3 0x139c296802f068a))))) (q (q (q (q (w 0x141423f884905be 0x1c9a0efc2a506fe 0x87c1f08425058e 0x2640c382a70f4e) (w 0xce41a4802f068a 0x1e7439f837f0a0e 0x1eec0b881ef03be 0x14d40ae41718e7e)) (q (w 0x9ea076c0ed0d42 0x173421e82470402 0x1e9c0db869d0eea 0xa9c3ce861901da) (w 0xd241a387270a16 0xce40558135043e 0x1e4c0b883870cf2 0x11aa076c73f06fe))) (q (q (w 0x9c429c87b70222 0xd7c404856f056a 0x1534412864507b6 0x1e742da85850116) (w 0x1c9c29080190202 0x9fc3d3821f0862 0xdfc04c80ad030e 0x186427c813f0d12)) (q (w 0x1eec3ba838304a6 0x446076873f0072 0x1edc0aec56f031d 0x56c2dd80e707e6) (w 0x7c43ce8461087a 0xd1c393850b054e 0x1dd4088821f0692 0x4fc1bf82530672)))) (q (q (q (w 0x186439f80390f76 0x15bc0d240e781da 0x11840ad80588223 0x142c12384430f3a) (w 0xd242e68775054e 0xdfc19c80ab0fce 0x186401c87bb027e 0x1edc10f872703e2)) (q (w 0x3b407386790222 0x5f439e40598e7e 0x6fc44b868705ae 0x89438881cb0e6a) (w 0x29400a80cd1292 0x15c21a8291123a 0x19a41c387410672 0x1ccc0a6851106fe))) (q (q (w 0x1c30c8059046a 0x39e0bc873480af 0x1641bf829500ad 0x3b61bf812480af) (w 0x1cf4076805103d1 0x1463f1823506fe 0x13ec43280190e9d 0x79409e873503d2)) (q (w 0x8d41bf814d00a2 0x21ac00640518fc6 0x9e434383c50d72 0x10ac249803504da) (w 0x584112873d0e22 0xf443f180511036 0xb411a814d00ae 0x22006c37f00b2))))))) (q (q (q (q (q (q (w 0x1e72028c3a5072a 0x1c0cf40578eb2 0x3b6003827c80b3 0x4e2092c00707dd) (w 0x1c0484139800e 0x4f600381dc8123 0x1520b0c0070369 0x1c0c24055800e)) (q (w 0x1e003803a82e3 0x124c0b785a308b1 0x734117403b8886 0x61619c89490962) (w 0xd7c0e681bf0689 0x67e06583390062 0x9b40cf835b0095 0x144c3d38493006a))) (q (q (w 0x110c065812b030a 0x12e28387750f6e 0x3740c2c0910029 0x25241b081cd079a) (w 0x67e28983390916 0x67c08e80fd07a9 0xec413c817d0f4e 0xc8c006804b0d3a)) (q (w 0x3ac3db87930eea 0x166c01781868097 0x252425881cd005f 0x3f606583390a26) (w 0x183c0e885851101 0x7840d18195009e 0x56c27d84430032 0x219c434404f83e2)))) (q (q (q (w 0x2f42c2816b05ea 0x9e41ea85ef0bea 0x3f434e811d0762 0x340f8804f0f4e) (w 0x110c191875f0f5e 0x1e740ad87b70eea 0x1e4c283804b01d6 0x12e39f86790c32)) (q (w 0x1f0c1d783ad0e4d 0x1e9c10f833b10ee 0x1dd4191875f0f5e 0x26446b404f8a42) (w 0x13c28984b10466 0x161412984f90196 0x196431d87cf0c8a 0xce43c987bb0cf2))) (q (q (w 0x2f608e80da809f 0x110c027850b0205 0x1964321861d0152 0xc8c3dd80bd0d3a) (w 0x13e33c87930eea 0x1862054c0ad0619 0x1cfc3db804b009e 0x1a7441285aa8097)) (q (w 0xd429d82790c76 0x87c24985210e4e 0x1eec27c800d0f4e 0x13e3ba84430072) (w 0x2a4417814f04bd 0x3ac12981010132 0x14ec3ce86450b0a 0x186402785210d62))))) (q (q (q (q (w 0xe43dd84f904a6 0x19e43db800d0e7e 0xa041ba404b8096 0x137415481170f3a) (w 0xd7c1b082b5062a 0x32c19c87a70eea 0xab43ce404f8256 0x2f61d18179068a)) (q (w 0x21b407283750385 0x2c0b084dd048e 0x4ac4398361009e 0x2e19c804b0196) (w 0xc4c1af809f097d 0x58413f8123069e 0x1c054813d08fe 0x9e440488bd0f3a))) (q (q (w 0x2f4355800b0d3a 0xa9428382d70c32 0x1c9c39f804b0cf2 0x23ea005c3390f4e) (w 0xd2407280d10752 0x264054850b12a6 0x186400c81010f3a 0x1f0434e80cb0256)) (q (w 0x191431d85850f9e 0x1eec27c82530cb2 0x1cfc33c83390016 0x2e3d387270f26) (w 0x6619c8875005d 0x17042db80fb0cc5 0x47413c810d0426 0x21b41d5869d054e)))) (q (q (q (w 0x5840aa8031016e 0x1e7400c82b91292 0xf8c0dc8479038e 0x12c33c85070672) (w 0xa9428981f10eea 0x2a40c240198096 0xbe19c84790372 0xbc3ce815b081d)) (q (w 0x7c43c9804b0cf2 0x2c30c80190f76 0x1cfc10f87930e4e 0x6609f815c8017) (w 0x2e025873f0016 0xea025c49f00ed 0x2a01dc05303aa 0x4e4039404f8742))) (q (q (w 0x34c02d83150a92 0x1aac43986770062 0xc141ca83a509a6 0x1a74065812101ca) (w 0x2ac19c87bb108e 0x1c9c0b781350742 0x18640f887a7043e 0x1cfc005821f0e4e)) (q (w 0xf1403e40538f26 0x9b413c869d0196 0x1c9c3db8493006a 0x14c09b821f0222) (w 0x1e9c30c84310016 0x30a029c73f0eea 0x144c06581b71292 0x142c02b40778672)))))) (q (q (q (q (q (w 0x1aaa02bc3490b9a 0x37c05b80491292 0x17243ce82130a16 0x9e41d886510fa2) (w 0x1eec34e83390f82 0x7c41d080ab00ee 0x3439f821f0e4e 0x1e4c02985130016)) (q (w 0x252445940778f6e 0x144c2588339036e 0x27e06580530016 0x17344a4861f06c1) (w 0x8c41098247016e 0x9e4328864b0b92 0xbc0f8879d0f82 0x87c39380ab0672))) (q (q (w 0x1cfc09a804f0f76 0x1dd402985130016 0x1a7403b86190f26 0xce402b402f813e) (w 0x2c09b839b0156 0x186401c87bb005e 0x13e3db802f0e7e 0xbc02781110e7d)) (q (w 0xb14042400b8016 0xbe2498475115e 0xf0c04583970011 0x14e3f1800a809f) (w 0x354486831505e5 0x105c30b8459039e 0x4a403e83ab0796 0x1a1c13686570196)))) (q (q (q (w 0x1c440be80350076 0x124c2a18511044a 0x1ccc11a802d0e6e 0x4b403e403b846a) (w 0x9e434380cb078a 0x1d3c39b803504da 0x8d401687370926 0x123201ac02d0a86)) (q (w 0xd401d4057809e 0x1cf201ac00b00a6 0x2c01a803b846a 0x166a01ac00b03fa) (w 0x114c07340539292 0x1cdc2ae823b05fa 0x3c41024077805a 0x1dc3a084f910ca))) (q (q (w 0x1d3c016873703e2 0xad44a980990156 0x2434047894911ce 0x144419c85010ec6) (w 0x1cdc39787e30862 0x1de0658235005a 0x183422980210e69 0x8ec2db85ff0aee)) (q (w 0x8443a085c10b8a 0x7c40b78279108e 0x1a1c3a7802d0e6e 0x8611a87e300ee) (w 0x63c07080e300a5 0x144408581e50ad2 0x1ccc029c5010672 0x2c01a8021046a))))) (q (q (q (q (w 0xc64181400b801a 0x2c0de8784801b 0x49407682928043 0x2940304035825e) (w 0x1c4077805880c3 0x1cc08b81150d56 0x173c47940718252 0x982039c11f07be)) (q (w 0x1b40e040778886 0x1cc44b875b074e 0xb62036c303055a 0x5242e585ad076e) (w 0xd1419a894b028a 0x11dc1c1807700da 0x191429c82450a76 0xc0c41287cf01ea))) (q (q (w 0x8cc0e485b50b0a 0x1ebc3af809900c2 0x148427c813f03e2 0x3e439386b50d3a) (w 0x177c3ce850b04a6 0x1edc01987bb0c32 0x1e4c00587850eea 0x941ff40858042)) (q (w 0x1c402d8677004e 0x9628580ed091e 0x15ac04a81970d55 0x902013c0e5022a) (w 0x76403c805b000a 0x9c142811f07ba 0x142c01980250326 0x20bc3ad813f01ca)))) (q (q (q (w 0xc0c0368346800b 0x1e7404280050392 0x1a7409f80f90bbe 0x1e4c01987bb0d6a) (w 0x1c9c3db86190042 0x192002c00b0f0a 0x18c084885700aa 0xa1414583cf0b9a)) (q (w 0xe6c3f380ab00e6 0x1a740028679027e 0x1e4c01987bb0d6a 0x2c3c287270042) (w 0xc82002c61902fe 0x16142e181010136 0x14ec322863b0b92 0x177c3ce80dd06fe))) (q (q (w 0x1e143d7875f04a6 0x148427c86190016 0xac2594025802e 0x19e41cd87e70276) (w 0xa1c056875b004a 0x1e4c01987bb027e 0x1ad434e87570042 0x1eec393800b0f0a)) (q (w 0x1edc01087930066 0x1630c817f000a 0x504168800d0045 0x197424881eb065e) (w 0x564034855b0f3a 0x16dc2c8865110d2 0x17042e385c9013a 0x2fc13c87cd0eaa))))))))) (q (q (q (q (q (q (q (q (w 0x94c1d5875b0d3a 0x1eec03f84f90a42 0x4fc019856f011a 0x2c3c287af0ebe) (w 0x19e401087930c32 0x1c9c30c817f001b 0xf7c0c184de8047 0x5fc2b7808d113e)) (q (w 0x6ac1cd80ab024e 0x1e4c30c8023026e 0x3439f40238042 0x3642408048801b) (w 0x23444f80730d56 0x1f9c1cd81370ade 0x8c006817f0156 0x14393800b0c32))) (q (q (w 0x1cfc10f80210f26 0x2164007807a800b 0x7fc13581ad00be 0x1bc3dd400d8212) (w 0x80c4338206801f 0x2c1ac81e68043 0x960098023800a 0x51a013c2350e71)) (q (w 0xd4c010846b0986 0x85406080bb0286 0x1f7c2da827704e2 0x7c40b784170a36) (w 0xeac39e842b0926 0x8d438880e307b6 0x21041cc83810c32 0xf4400581e90fb2)))) (q (q (q (w 0x14013814d0d12 0xae11a80048043 0x1af429c83b700e9 0x1f3c32285bf0a4e) (w 0x1b1c10285b50b0a 0x148424981f109f2 0x274138834c80ab 0xfc363860f0136)) (q (w 0x13e4290807700aa 0x18640b782b704a6 0x79c39780270d12 0x1c44002814d0016) (w 0x8601280210056 0xec01082250009 0xac3344021800a 0x1f8c00240218042))) (q (q (w 0x7a405583808057 0x860108005004a 0x1ab403a8617063d 0xedc41281d304e2) (w 0x1dc172803f0766 0x1484249829d0d8e 0x1a1a012c2b702de 0x1a24012403f846a)) (q (w 0x7f43da814d004e 0x2c015854303ce 0x860028021005a 0x86010803b0009) (w 0x47c0d088890011 0x962b4812d0972 0x9e400e82c106ad 0x10c405f816f0772))))) (q (q (q (q (w 0x9401f872f056e 0x8d40a681e70e9e 0x8c0098021000a 0x4a002c6190016) (w 0xcc39c400b86da 0x19c3c3401d8f66 0x22011c88f0043 0xbac1a44025877e)) (q (w 0x12013c339068e 0xdb4002402b86d6 0xee1d181a88067 0x5ec01fc0210ef1) (w 0x17e1c2837880ab 0x21da031c56f0261 0x1f3c122829904b2 0x18ac171863d104a))) (q (q (w 0x109c36a85190c5a 0x1427a84ab0926 0x234c23540658a42 0x15a033c4170836) (w 0x1d1400240698da2 0x140f7843880db 0x1c60f7873080df 0x18400a882f02ad)) (q (w 0x41c19c805908f2 0x5a4049850b008a 0x13a02cc51307ca 0x116022825f077e) (w 0x1c4037801300b2 0x1e9400c873680b3 0x1643c5877d00df 0x1421f876680b3)))) (q (q (q (w 0x1143b4407380b2 0x10fc255806d00e6 0xaf2022c00500b2 0x11400280590956) (w 0x1efc42a87ca808b 0x1663fa868704f2 0x18ac2e487cf0672 0x7bc38885190c6a)) (q (w 0x14111851309ea 0x1ca401c871080db 0x184447874080e7 0xce40c78479027e) (w 0x116022806d0e76 0x1c402281ef0e79 0x116009807100de 0x1140f780410009))) (q (q (w 0xde0658036808b 0x15bc04681a100fd 0xac397406d827e 0x1160f7804500df) (w 0x19a203ac8cb0009 0x1404c80ab03c6 0x1e62c3800480ef 0x11403dc36d0e5d)) (q (w 0x1160f780050802 0x1dda037c1ef00dd 0x1bc038402b8056 0x76c1cd886480df) (w 0x148403b84d30692 0x16142e4862d00b2 0xce431587cf0c6a 0x1c603d800480b3)))))) (q (q (q (q (q (w 0x1d0444786dd0035 0x4c388801100b2 0x1bc27a851900e2 0x10b43974011800a) (w 0x2ac104401b8e6e 0x6c00240598672 0x460f78011008a 0x6e33980390cf5)) (q (w 0x5fa008c2230021 0x11600280110a2e 0x1be05581190091 0x16a038c0710025) (w 0x9c0938887001a 0x1f9c49b803d1292 0x4419c80590736 0x1454067813701ca))) (q (q (w 0x11418e8071008a 0x1a2006c0ab00e2 0xc740224027819e 0x14a412480e8807b) (w 0x84c05880b905ba 0x1a240f8827902be 0x146431a85c90c5a 0x1a6002801109ea)) (q (w 0x18b443280570365 0x1400884f50a32 0x33c28a86d1001a 0xd44011407780e2) (w 0x1c4403b874100e2 0x34334868700d2 0x1a8439b40238e72 0x15c06b82a70e6a)))) (q (q (q (w 0x146431685ff044e 0x1454368801109ea 0x1dc3a08071019e 0x19a434380690e22) (w 0x18439c8005001a 0x36038803d0046 0x1419c848b0c05 0x1cba011c0cd0022)) (q (w 0x44002800d088a 0x1c6c0cd8690801b 0x19d201ec0110f16 0x9e4349405780d2) (w 0x17240088809038a 0x209431685ff0c6a 0x172403340718c56 0x146431588250c6a))) (q (q (w 0x124c002801109ea 0x138c04b837480cf 0x184047801509ba 0x1c405b80070152) (w 0x18d42e480110836 0xf8c19c82970072 0x15a003c00d0aca 0xa5c00386950f42)) (q (w 0x1427a85190672 0x146431a85c902ea 0x1e002801109ea 0x9b403e83c50015) (w 0x143bb87a91012 0x32c31a85c90022 0xd2038c00d0256 0x4ac00283490dba))))) (q (q (q (q (w 0x5c201ac5070aca 0x1f426e80ed090e 0xc41e589490a92 0xf8c01a83a30076) (w 0xce403885650a0e 0x1464006812b0196 0x1e003800509ea 0x146431587cf04dd)) (q (w 0xf2018c00509ea 0x172400680310032 0x1427a85190c6a 0xb841574031800e) (w 0xf2402f80090442 0x9c403e85b10796 0x7141d781af04da 0x1a2427a816f1012))) (q (q (w 0x1f3c412862d0bfe 0x161400281590c56 0x18d42e480110aea 0x3409580cb0a42) (w 0xd600283d105de 0x142c1a282af021d 0xa7c3c4889705c2 0x1f41e283cb0792)) (q (w 0x20240e2826d04e2 0x209431685ff09ea 0x161400281590c56 0x18d42e480110aea) (w 0xce4006812b0196 0x18c3c5403b806a 0x12ac00680350076 0x13d428c80070062)))) (q (q (q (w 0x19c4284007800a 0x146431a85c91012 0xc6002801109ea 0xe8401880570d29) (w 0x5d401c803d0146 0x187431a85c9001a 0x4427a85190c66 0x243a01ac007000a)) (q (w 0xf2400483a3055a 0x1ee403e85050796 0x714033826d0f36 0x17fc31a85c91012) (w 0x146431588250c5a 0x32c002801109ea 0x2a02bc00d0256 0x15c3b687a90072))) (q (q (w 0x1c002800d006a 0x21ac0378008806b 0x6441bf82e1002e 0x44c17482210432) (w 0xed405b80b906be 0x1f2c01e83ab0776 0x57c2eb86751062 0x1a413c87c10f7e)) (q (w 0xc434a87a10f4a 0x18b431e800d0d12 0x1c0f8862b0f9e 0x18d42c285c90aea) (w 0x1400884f50a32 0xea00bc0350a42 0x1427a851900ce 0x19d402c800a8063))))))) (q (q (q (q (q (q (w 0x1e5c28581db04a6 0x1400883390102 0xc43d2876d0c5a 0x146401a8521002e) (w 0x1e003800509ea 0x1c5c00280730015 0x12018c007002f 0xee003803584e6)) (q (w 0x3401d80190e35 0x1a1401880650e4a 0xf6003871f0e42 0x15bc13686d50e49) (w 0x1ae41e2855300fa 0x1c7c002803b0e36 0xf409580cb000e 0x392003c031001a))) (q (q (w 0x144c4a4819d0106 0xc619c847900c2 0x1a4c1d0804d0cbd 0x9e405486970d3e) (w 0x2dc06387cb002a 0x146431a85c90d12 0xee002801109ea 0x141c34f80690cf5)) (q (w 0x187c09a84690692 0x25240ce80310756 0x146431587cf001a 0x184289800509ea) (w 0xc6003833908f2 0xe840ad80b10cbd 0x2a4051869f0d26 0x54255827902da)))) (q (q (q (w 0x31c01d87cb0b4a 0x17243448031016e 0x1464319861d0c6a 0x11e4002801109ea) (w 0xee1e880070672 0x244a9850707d9 0xec06584b11292 0x11e40308513000a)) (q (w 0x1a3201dc0070672 0x18ac3e787c10066 0x1427a85190076 0x54053805a807b) (w 0x19ba026c0b300a2 0x21a2019c6590066 0x134019405184a6 0x4ac258894901ca))) (q (q (w 0x3401d803d0196 0x13d428c862d0c7a 0x18428980050022 0xce003833908f2) (w 0x1a402d80470035 0x39434f8471072e 0x4fc01c801d0012 0x25240ce8031077e)) (q (w 0x4427a85190c5a 0xce423c80610a26 0xcc0068005000e 0x1f2c01c83c08037) (w 0x3400d80b7006e 0x13d428c86350b92 0x1a6a00dc033000a 0x24349808d0192))))) (q (q (q (q (w 0x1f9434886d1009e 0x25240ce83ab031a 0x144c002800d0022 0x6c0198339000e) (w 0x217c2b7869a803b 0xa1c34980090192 0x4fc2e882790152 0x31c01b87cb002a)) (q (w 0x1724006801d016e 0x4427a85190c6a 0x1c19c8479000a 0x1e2200dc01b0066) (w 0x141c285879500a2 0x2402689530ce6 0x12c43fa894901ca 0xcc00d80cb0256))) (q (q (w 0x3419c847900c2 0x13d428c86350b0a 0x1c28980050022 0xd200bc0170037) (w 0x64006401d8036 0x20bc012825e8033 0x174438e80610152 0x18b419c808108f2)) (q (w 0x1400884f50a32 0x643928017000e 0x6c00e871b0036 0x225a003c00d043e) (w 0x142c00a81650122 0xf9420e80230152 0x180c44e866d0126 0x1e0088005000e)))) (q (q (q (w 0x154015400d80f2 0x340028007007e 0xeac0c6868e802f 0x142b7807f00da) (w 0xf3c3474019800e 0x202400080b704da 0x173404381830836 0x19c406f87e70736)) (q (w 0x20412382530ef6 0x148400c8783003e 0x1724315862d0aea 0x4c09f815903e2) (w 0x16140fa877f001a 0x4427a85190c6a 0x60038767000a 0x1dcc00cc06d0d19))) (q (q (w 0x1b7c006801306d6 0x13d428c86350b92 0x173a00dc0050002 0x12406280090512) (w 0xe6c28580df0562 0x19bc3b580ab0fce 0xc8200ec68d027e 0x78c058809b013a)) (q (w 0x1614315868909ea 0x440f880050182 0x7200fc6350b92 0x172436f801f06d6) (w 0x1431680810c6a 0x24a200ec0130022 0x11a4450837f0756 0x18f400d801d1156)))))) (q (q (q (q (q (w 0x187431587cf0c5a 0x1427a85190c66 0x40068013027e 0x1c62000c045002e) (w 0x6000800700ea 0x1c000821f0e61 0xdac0a88000802f 0x172000c017000a)) (q (w 0x140008445000e 0x1c3b340178022 0x440028001088a 0x1ad400c872e800f) (w 0x111400b8777113a 0x1c00880050002 0x11140c5800d0026 0x600280110002))) (q (q (w 0x8a403d4005845a 0x10c1a180130002 0xd0400a40078002 0x3628984790572) (w 0x1cfa008c0011171 0x1c00080110452 0x10c1148466800f 0x90a00bc001000e)) (q (w 0x410e401986ce 0x6600c81e68037 0x64009837301e5 0x5c00081e7015e) (w 0x4e0008043000e 0x1cfa00cc26d06a9 0x3444b401d80f6 0xce423c80150122)))) (q (q (q (w 0x360008089064a 0xd7c096801900f9 0x1cdc0a988370d0e 0x341ae804f0a32) (w 0x1ccc27884450112 0x7439f872f0e62 0x3600080050026 0x8a4006875d0e7d)) (q (w 0x4099400d8002 0x4c28a80268027 0x96a00ac18b0016 0x86a00ac0150002) (w 0x3400a40198002 0x5400688ca802b 0x3410740158032 0x445c8001002a))) (q (q (w 0x2842a88210801b 0x40c440158996 0x7e000811a803b 0x2d2011c00103ad) (w 0x416d40258002 0xae00082ec804f 0xcfa018c00105ed 0x412b40338002)) (q (w 0xde00081fa806b 0xd7201cc0010085 0x4057403b8002 0xfe0008228807b) (w 0x69a021c00101ed 0x401440458002 0x10bc13281528003 0x85c469814a8053))))) (q (q (q (q (w 0x5bc00a87cf0aae 0x18ac41286350b92 0x11e0f487ba802b 0x12639b801f0f4d) (w 0xfc39f800b0e5d 0x34022400b8022 0xf401d82a2808b 0xee00680310672)) (q (w 0x662026c0110f39 0x4b411e856301fe 0x160c47a404f878a 0x240b384850756) (w 0x1f3c39b804b02ee 0x10ec28c862b002a 0x1cc3438279000a 0xac00c804f01fe))) (q (q (w 0xfc27980390e76 0xec39b40098016 0x240058029002b 0x1cf4002843b0a32) (w 0x114279801d007e 0xad440580148013 0x209400486870d72 0x1421d85190c56)) (q (w 0x2c00e804509e6 0x643884009807e 0x1cfa004c03f0012 0x2401f873d00a6) (w 0x19a2004c00b003a 0x13ac0194015806e 0xae01f86688053 0x1ce2019c03f0e5d)))) (q (q (q (w 0xdac0194037807e 0x6c40b140098012 0xc408480010086 0x1cfa000c00d004a) (w 0x440048025807e 0x4632382368013 0x1e00580070041 0x22dc28c806b0029)) (q (w 0x12ac00587350e72 0x1c27880030012 0x2200ac03f001a 0x3402640218082) (w 0xa9c00885be8063 0x24082890f0756 0x1cbc017837f004e 0x1cfc01680490bc6))) (q (q (w 0x2401884f70956 0x46003801503de 0x185c1c486cf0d59 0x20944578639006a) (w 0x9c43fc84cd06de 0x6040f0817307a6 0x9e249830102de 0x1cfc388802d0092)) (q (w 0x13dc00185210e72 0x24018843708ea 0x13dc2908026805f 0x9e004843708ea) (w 0x44017801f0049 0x82003c007002a 0x1cfa008c0070046 0x1c00880230036)))))))) (q (q (w 0xa40004007803a 0x1ac30d802b0d32 0x1c00580370026 0x91c31587cf0006) (w 0x5c457837f114e 0x34004862d0c7a 0x5c0048499008a 0x94000c019000a)) (q (w 0x3c01e8380800f 0x24255800b008e 0x9c39b40098002 0x1400187350e72) (w 0x34003802d0012 0x1c9a001c007003e 0x6400080030376 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h28 h32 h44 h59 h63 h64 h76 h92 h100 h106
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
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
  have good : Claims4 f s2695335 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1309 u28 28),Z2594,Z3778⟩,⟨Z400,(R u92 Z1633 92),Z2791,Z3963⟩,⟨Z703,(R u37 Z1961 37),(R u121 (R u106 Z2975 106) 121),Z4041⟩,⟨Z990,Z2332,Z3327,Z4128⟩⟩,⟨⟨(R u1 Z44 1),(R u92 Z1427 92),Z2649,Z3833⟩,⟨(R u76 Z486 76),(R u101 (R u65 Z1698 65) 101),Z2839,Z3981⟩,⟨(R u76 Z804 76),Z2025,(R u63 (R u57 Z3106 57) 63),Z4059⟩,⟨(R u21 Z1077 21),Z2371,Z3509,Z4148⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1487 85),Z2665,Z3876⟩,⟨Z532,(R Z1813 u100 100),Z2911,Z4000⟩,⟨Z823,(R u121 Z2106 121),Z3187,(R Z4077 u32 32)⟩,⟨(R u21 Z1142 21),Z2412,Z3574,(R u21 Z1142 21)⟩⟩,⟨⟨Z288,Z1540,Z2700,Z3941⟩,⟨(R u92 (R u76 Z597 76) 92),Z1905,(R u121 Z2937 121),(R Z4022 u100 100)⟩,⟨Z922,(R Z2219 u108 108),Z3303,Z4098⟩,⟨Z1222,(R u57 Z2490 57),Z3670,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1313,(R Z2618 u59 59),Z3786⟩,⟨(R u1 Z408 1),(R u92 Z1644 92),Z2795,Z3967⟩,⟨Z723,(R u101 Z1985 101),(R u121 Z2979 121),Z4045⟩,⟨(R Z1014 u28 28),Z2349,Z3372,Z4133⟩⟩,⟨⟨(R u65 Z67 65),(R u92 (R u76 Z1432 76) 92),Z2653,Z3854⟩,⟨(R u76 Z496 76),Z1728,(R Z2858 u127 127),Z3985⟩,⟨(R u76 Z808 76),Z2046,(R u63 (R u57 Z3118 57) 63),Z4063⟩,⟨(R u21 Z1085 21),Z2379,Z3517,Z4152⟩⟩,⟨⟨(R u65 Z130 65),Z1506,Z2675,Z3881⟩,⟨(R u76 Z543 76),(R u44 Z1823 44),(R u57 Z2923 57),Z4008⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R u106 Z2166 106) u108 108),Z3208,Z4084⟩,⟨(R u85 Z1168 85),Z2421,Z3579,(R u85 Z1168 85)⟩⟩,⟨⟨Z305,Z1547,(R u37 (R u21 Z2720 21) 37),(R Z3946 u32 32)⟩,⟨Z621,(R u37 Z1913 37),(R u121 Z2942 121),Z4027⟩,⟨Z936,(R u44 Z2229 44),Z3307,(R Z4105 u100 100)⟩,⟨Z1226,Z2541,Z3746,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1363 u28 28) u59 59),Z2641,Z3810⟩,⟨(R u65 Z440 65),(R u92 Z1651 92),Z2806,Z3972⟩,⟨Z771,(R u101 Z1995 101),(R u121 Z3028 121),(R Z4050 u32 32)⟩,⟨(R u85 Z1060 85),Z2359,Z3465,Z4137⟩⟩,⟨⟨(R u65 Z71 65),(R u92 (R u76 Z1437 76) 92),Z2657,Z3861⟩,⟨Z502,(R u106 Z1758 106),(R Z2881 u64 64),Z3990⟩,⟨Z813,(R Z2058 u100 100),(R u121 Z3150 121),(R Z4069 u32 32)⟩,⟨(R u85 Z1108 85),(R u63 Z2392 63),Z3525,Z4157⟩⟩,⟨⟨Z153,Z1518,Z2682,Z3886⟩,⟨Z551,(R u101 Z1891 101),(R (R u57 Z2929 57) u59 59),Z4012⟩,⟨(R u85 (R u65 Z875 65) 85),Z2170,(R u63 Z3226 63),Z4088⟩,⟨Z1189,Z2435,Z3635,Z1189⟩⟩,⟨⟨Z334,(R u63 Z1566 63),(R u101 (R u85 Z2746 85) 101),Z3951⟩,⟨(R Z665 u69 69),(R u101 Z1934 101),(R u57 Z2947 57),Z4031⟩,⟨Z946,(R u101 Z2304 101),(R Z3312 u127 127),(R Z4109 u100 100)⟩,⟨(R u57 Z1239 57),Z2565,Z3759,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u92 Z1421 92),Z2645,Z3827⟩,⟨Z459,(R u37 (R u1 Z1672 1) 37),(R u63 Z2823 63),Z3976⟩,⟨Z776,(R u101 Z1999 101),(R (R (R Z3074 u28 28) u59 59) u64 64),Z4055⟩,⟨(R u85 Z1068 85),(R u106 Z2367 106),Z3495,Z4143⟩⟩,⟨⟨(R u1 Z103 1),(R u92 Z1442 92),Z2661,Z3868⟩,⟨Z524,Z1808,Z2904,(R Z3994 u100 100)⟩,⟨Z817,(R u121 (R u106 Z2093 106) 121),(R Z3180 u64 64),(R Z4073 u32 32)⟩,⟨Z1129,(R u63 Z2401 63),Z3566,Z4163⟩⟩,⟨⟨(R u76 Z178 76),Z1529,(R Z2696 u100 100),Z3905⟩,⟨Z564,(R u101 Z1896 101),(R u121 Z2933 121),Z4018⟩,⟨Z897,Z2211,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4094⟩,⟨(R Z1206 u32 32),(R Z2483 u108 108),Z3663,(R Z1206 u32 32)⟩⟩,⟨⟨(R Z349 u69 69),(R u63 Z1572 63),Z2768,Z3958⟩,⟨Z671,(R u101 Z1938 101),(R u57 Z2953 57),Z4036⟩,⟨Z972,(R u101 Z2317 101),Z3321,Z4124⟩,⟨(R u121 Z1271 121),Z2588,Z3773,(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1310 u28 28),Z2613,Z3780⟩,⟨Z403,(R u92 Z1637 92),Z2792,Z3964⟩,⟨Z705,(R u37 Z1969 37),(R u121 Z2976 121),Z4042⟩,⟨(R Z1010 u28 28),Z2339,Z3328,Z4129⟩⟩,⟨⟨(R u65 Z62 65),(R u92 (R u76 Z1428 76) 92),Z2650,Z3835⟩,⟨(R u76 Z488 76),(R u101 (R u65 Z1703 65) 101),Z2842,Z3982⟩,⟨Z805,Z2028,(R u57 Z3111 57),Z4060⟩,⟨(R u21 Z1078 21),(R u106 Z2372 106),Z3510,Z4149⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1490 85),Z2666,Z3877⟩,⟨(R Z534 u12 12),(R Z1814 u100 100),(R u57 Z2915 57),Z4002⟩,⟨Z830,(R u121 Z2109 121),Z3205,(R Z4079 u100 100)⟩,⟨(R u21 Z1144 21),Z2413,Z3575,(R u21 Z1144 21)⟩⟩,⟨⟨Z293,Z1541,(R u37 (R u21 Z2710 21) 37),Z3942⟩,⟨(R u92 (R u76 Z603 76) 92),(R u37 Z1907 37),(R u121 Z2938 121),Z4024⟩,⟨Z925,(R Z2220 u108 108),Z3304,Z4099⟩,⟨Z1223,Z2511,Z3721,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1314 u28 28),(R Z2619 u59 59),Z3787⟩,⟨(R u1 Z411 1),(R u92 Z1645 92),Z2796,Z3968⟩,⟨Z724,(R u101 Z1986 101),(R u121 (R u106 Z2980 106) 121),Z4046⟩,⟨(R Z1015 u28 28),(R Z2351 u42 42),Z3399,Z4134⟩⟩,⟨⟨(R u65 Z68 65),(R u92 Z1433 92),Z2654,Z3858⟩,⟨(R u106 (R u76 Z498 76) 106),(R Z1734 u42 42),Z2859,Z3986⟩,⟨(R u76 Z809 76),Z2051,(R u57 Z3124 57),(R Z4065 u32 32)⟩,⟨(R u85 Z1103 85),Z2382,Z3519,Z4154⟩⟩,⟨⟨Z141,Z1507,Z2677,Z3882⟩,⟨(R u76 Z545 76),(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57),Z4009⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R u106 Z2167 106) u108 108),Z3209,Z4085⟩,⟨(R u85 Z1169 85),Z2426,Z3591,(R u85 Z1169 85)⟩⟩,⟨⟨Z308,Z1548,(R u101 (R u85 Z2736 85) 101),Z3947⟩,⟨Z645,(R u37 Z1915 37),(R u121 Z2944 121),Z4028⟩,⟨Z941,(R u44 Z2231 44),Z3308,(R Z4106 u100 100)⟩,⟨Z1228,Z2560,Z3752,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1364 u28 28) u59 59),Z2642,Z3823⟩,⟨(R u65 Z446 65),Z1656,(R u63 Z2811 63),Z3973⟩,⟨Z772,(R u101 Z1996 101),(R u121 Z3039 121),Z4051⟩,⟨(R u85 Z1062 85),(R u106 Z2361 106),Z3470,Z4138⟩⟩,⟨⟨Z88,(R u92 Z1438 92),Z2658,Z3862⟩,⟨(R u106 Z503 106),(R Z1761 u100 100),(R Z2884 u64 64),Z3991⟩,⟨(R u76 Z814 76),(R Z2060 u100 100),Z3158,(R Z4070 u32 32)⟩,⟨(R u85 Z1109 85),(R u63 Z2394 63),Z3545,Z4158⟩⟩,⟨⟨Z160,Z1519,Z2684,Z3899⟩,⟨Z556,(R u101 Z1892 101),(R u121 Z2930 121),Z4013⟩,⟨Z883,(R u44 Z2179 44),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4089⟩,⟨Z1195,(R u44 Z2440 44),Z3639,Z1195⟩⟩,⟨⟨Z335,(R u63 Z1569 63),Z2753,Z3952⟩,⟨(R Z666 u69 69),(R u101 Z1935 101),(R u57 Z2948 57),Z4032⟩,⟨Z954,(R u101 Z2310 101),(R Z3314 u127 127),(R Z4110 u100 100)⟩,⟨(R u57 Z1242 57),Z2567,Z3763,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u92 (R u76 Z1423 76) 92),Z2646,Z3828⟩,⟨Z465,(R u37 (R u1 Z1677 1) 37),(R u63 Z2824 63),Z3977⟩,⟨Z779,Z2009,(R u92 Z3091 92),Z4056⟩,⟨(R u85 Z1069 85),(R u106 Z2368 106),Z3500,Z4144⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1449 21),Z2662,Z3873⟩,⟨Z528,Z1809,Z2907,Z3997⟩,⟨Z819,(R u121 (R u106 Z2096 106) 121),(R Z3181 u64 64),(R Z4074 u32 32)⟩,⟨(R u21 Z1130 21),(R u63 Z2402 63),Z3568,Z4165⟩⟩,⟨⟨(R Z190 u100 100),Z1530,(R Z2697 u100 100),Z3913⟩,⟨(R u76 Z593 76),(R u101 Z1898 101),(R u121 Z2934 121),(R Z4019 u32 32)⟩,⟨Z898,Z2213,(R u63 (R Z3237 u59 59) 63),Z4095⟩,⟨Z1216,(R Z2484 u108 108),Z3665,Z1216⟩⟩,⟨⟨(R Z352 u69 69),(R u63 Z1573 63),Z2771,Z3959⟩,⟨Z677,(R u101 Z1939 101),(R u57 Z2955 57),Z4037⟩,⟨Z981,(R u101 Z2320 101),Z3322,Z4125⟩,⟨(R u121 Z1280 121),Z2589,Z3774,(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1311 u28 28),(R Z2615 u59 59),Z3783⟩,⟨Z404,(R u92 Z1639 92),Z2793,Z3965⟩,⟨Z719,(R u37 Z1970 37),(R u121 Z2977 121),Z4043⟩,⟨(R Z1011 u28 28),Z2343,Z3339,Z4130⟩⟩,⟨⟨(R u65 Z64 65),(R u92 (R u76 Z1430 76) 92),Z2651,Z3839⟩,⟨(R u106 (R u76 Z489 76) 106),(R u101 (R u65 Z1704 65) 101),Z2851,Z3983⟩,⟨Z806,Z2030,(R u57 Z3112 57),Z4061⟩,⟨(R u21 Z1080 21),(R u106 Z2373 106),Z3512,Z4150⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1493 85),Z2667,Z3879⟩,⟨(R u76 Z539 76),Z1819,(R u57 Z2916 57),Z4004⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u106 Z2164 106) u108 108),Z3206,(R Z4080 u100 100)⟩,⟨(R u85 Z1159 85),Z2415,Z3577,(R u85 Z1159 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1542,(R u37 (R u21 Z2716 21) 37),Z3943⟩,⟨(R (R u76 Z613 76) u108 108),(R u37 Z1908 37),(R u121 Z2939 121),Z4025⟩,⟨Z930,(R Z2221 u108 108),Z3305,Z4100⟩,⟨Z1224,(R u121 Z2516 121),Z3724,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1339,Z2630,Z3789⟩,⟨(R u65 Z434 65),(R u92 Z1649 92),Z2802,(R Z3969 u100 100)⟩,⟨Z747,(R u101 Z1987 101),(R u121 (R u106 Z2982 106) 121),Z4047⟩,⟨Z1022,(R u106 Z2356 106),Z3412,Z4135⟩⟩,⟨⟨(R u65 Z69 65),(R u92 (R u76 Z1434 76) 92),Z2655,Z3859⟩,⟨(R u106 (R u76 Z500 76) 106),(R u106 Z1755 106),Z2860,(R Z3987 u32 32)⟩,⟨(R u76 Z810 76),Z2052,(R u121 Z3137 121),(R Z4066 u32 32)⟩,⟨(R u85 Z1104 85),(R u63 Z2385 63),Z3521,Z4155⟩⟩,⟨⟨Z147,Z1510,Z2678,Z3883⟩,⟨(R u76 Z547 76),(R u101 Z1889 101),(R u57 Z2926 57),Z4010⟩,⟨(R u85 (R u65 Z862 65) 85),(R u106 Z2168 106),Z3210,Z4086⟩,⟨(R u85 Z1171 85),(R Z2432 u127 127),Z3598,(R u85 Z1171 85)⟩⟩,⟨⟨Z331,Z1553,(R u101 (R u85 Z2742 85) 101),Z3948⟩,⟨Z648,(R u101 Z1932 101),(R u121 Z2945 121),Z4029⟩,⟨Z944,(R u44 Z2240 44),Z3309,(R Z4107 u100 100)⟩,⟨Z1229,Z2562,Z3756,Z1229⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1365 u28 28) u59 59),Z2643,Z3825⟩,⟨(R u65 Z450 65),Z1659,(R u63 Z2814 63),Z3974⟩,⟨Z773,(R u101 Z1997 101),(R u121 Z3041 121),Z4052⟩,⟨(R u85 Z1064 85),(R u106 Z2362 106),Z3488,Z4139⟩⟩,⟨⟨(R u1 Z92 1),(R u92 (R u76 Z1439 76) 92),Z2659,Z3864⟩,⟨(R u106 Z504 106),Z1765,(R Z2885 u64 64),Z3992⟩,⟨(R u76 Z815 76),Z2064,Z3178,(R Z4071 u32 32)⟩,⟨(R u85 Z1110 85),(R u63 Z2398 63),Z3563,Z4159⟩⟩,⟨⟨(R u76 Z172 76),Z1520,Z2686,Z3901⟩,⟨Z557,(R u101 Z1894 101),(R u121 Z2931 121),Z4014⟩,⟨Z894,Z2183,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4090⟩,⟨Z1201,(R Z2459 u64 64),Z3641,Z1201⟩⟩,⟨⟨Z344,Z1570,Z2764,Z3954⟩,⟨(R Z668 u69 69),(R u101 Z1936 101),(R u57 Z2950 57),Z4034⟩,⟨Z959,(R u101 Z2311 101),Z3317,(R Z4111 u100 100)⟩,⟨(R u57 Z1248 57),Z2579,Z3764,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u92 Z1424 92),Z2647,Z3829⟩,⟨Z476,(R u37 (R u1 Z1678 1) 37),Z2829,Z3978⟩,⟨Z781,Z2011,(R Z3099 u108 108),Z4057⟩,⟨(R u85 Z1073 85),Z2369,Z3505,Z4145⟩⟩,⟨⟨(R u65 Z116 65),Z1470,Z2663,Z3874⟩,⟨Z529,Z1810,Z2908,Z3998⟩,⟨(R u76 Z821 76),(R u121 (R u106 Z2100 106) 121),(R Z3182 u64 64),(R Z4075 u32 32)⟩,⟨(R u21 Z1131 21),Z2404,Z3570,(R u21 Z1131 21)⟩⟩,⟨⟨(R Z272 u5 5),Z1533,(R Z2698 u100 100),Z3915⟩,⟨(R u92 (R u76 Z594 76) 92),(R u101 Z1901 101),(R u121 Z2935 121),Z4020⟩,⟨Z903,(R Z2217 u108 108),Z3301,Z4096⟩,⟨Z1217,(R Z2486 u108 108),Z3666,Z1217⟩⟩,⟨⟨Z375,Z1582,Z2776,Z3961⟩,⟨Z688,Z1958,(R u121 Z2973 121),(R Z4038 u100 100)⟩,⟨Z983,Z2325,Z3323,Z4126⟩,⟨Z1282,Z2591,Z3775,Z1282⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1312 u28 28),(R Z2616 u59 59),Z3784⟩,⟨Z405,(R u92 Z1643 92),Z2794,(R Z3966 u32 32)⟩,⟨Z720,(R u37 Z1974 37),(R u121 (R u106 Z2978 106) 121),Z4044⟩,⟨(R Z1013 u28 28),Z2345,Z3341,Z4131⟩⟩,⟨⟨(R u65 Z65 65),(R u92 Z1431 92),Z2652,Z3841⟩,⟨(R u106 Z492 106),Z1712,(R Z2856 u127 127),Z3984⟩,⟨Z807,Z2045,(R u63 (R u57 Z3117 57) 63),Z4062⟩,⟨(R u21 Z1083 21),(R u106 Z2374 106),Z3515,Z4151⟩⟩,⟨⟨(R u65 Z129 65),Z1500,Z2674,Z3880⟩,⟨(R u76 Z542 76),Z1822,(R u57 Z2918 57),Z4006⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u106 Z2165 106) u108 108),Z3207,Z4083⟩,⟨(R u85 Z1167 85),Z2417,Z3578,(R u85 Z1167 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1544,(R u37 (R u21 Z2719 21) 37),Z3944⟩,⟨Z619,(R u37 Z1911 37),(R u121 Z2940 121),Z4026⟩,⟨Z932,(R u44 Z2228 44),Z3306,(R Z4104 u100 100)⟩,⟨Z1225,Z2537,Z3742,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1341,Z2636,Z3792⟩,⟨(R u65 Z437 65),(R u92 Z1650 92),Z2803,Z3971⟩,⟨Z749,(R u101 Z1988 101),(R u121 Z3027 121),Z4048⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2358,Z3427,Z4136⟩⟩,⟨⟨(R u65 Z70 65),(R u92 (R u76 Z1436 76) 92),Z2656,Z3860⟩,⟨(R u106 (R u76 Z501 76) 106),(R u106 Z1756 106),(R Z2880 u64 64),(R Z3988 u32 32)⟩,⟨Z812,Z2057,(R u121 Z3138 121),(R (R Z4067 u32 32) u100 100)⟩,⟨(R u85 Z1107 85),(R u63 Z2390 63),Z3524,Z4156⟩⟩,⟨⟨Z151,Z1517,Z2680,Z3884⟩,⟨(R u76 Z548 76),(R u101 Z1890 101),(R u57 Z2927 57),Z4011⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u106 Z2169 106) u108 108),(R u63 Z3225 63),Z4087⟩,⟨Z1182,(R Z2434 u127 127),Z3620,Z1182⟩⟩,⟨⟨Z332,Z1565,(R u101 (R u85 Z2745 85) 101),(R Z3949 u100 100)⟩,⟨Z660,(R u101 Z1933 101),Z2946,Z4030⟩,⟨Z945,(R u37 Z2278 37),Z3310,(R Z4108 u100 100)⟩,⟨Z1231,Z2563,Z3758,Z1231⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1366 u28 28) u59 59),Z2644,Z3826⟩,⟨Z455,(R u37 (R u1 Z1666 1) 37),(R u63 Z2815 63),Z3975⟩,⟨Z775,(R u101 Z1998 101),Z3052,(R Z4053 u100 100)⟩,⟨(R u85 Z1066 85),(R u106 Z2366 106),Z3491,Z4141⟩⟩,⟨⟨(R u1 Z102 1),(R u92 (R u76 Z1440 76) 92),Z2660,Z3866⟩,⟨Z512,Z1773,Z2888,(R Z3993 u100 100)⟩,⟨(R u76 Z816 76),(R u57 Z2083 57),(R Z3179 u64 64),(R Z4072 u32 32)⟩,⟨(R u85 Z1111 85),(R u63 Z2399 63),Z3564,Z4162⟩⟩,⟨⟨(R u76 Z175 76),(R Z1521 u32 32),Z2688,(R Z3903 u32 32)⟩,⟨Z558,(R u101 Z1895 101),(R u121 Z2932 121),Z4017⟩,⟨Z896,(R Z2196 u59 59),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4092⟩,⟨(R Z1203 u32 32),(R Z2482 u108 108),Z3661,(R Z1203 u32 32)⟩⟩,⟨⟨(R Z347 u69 69),(R u63 Z1571 63),Z2767,Z3956⟩,⟨(R Z669 u69 69),(R u101 Z1937 101),(R u57 Z2951 57),(R Z4035 u32 32)⟩,⟨Z969,(R u101 Z2316 101),Z3318,(R Z4112 u100 100)⟩,⟨(R u57 Z1251 57),Z2586,Z3769,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u92 (R u76 Z1426 76) 92),Z2648,Z3830⟩,⟨(R (R Z481 u12 12) u42 42),(R u101 (R u65 Z1692 65) 101),Z2838,Z3979⟩,⟨(R (R Z800 u12 12) u32 32),Z2023,Z3105,Z4058⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2370,Z3508,Z4146⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1481 85),Z2664,Z3875⟩,⟨Z531,Z1811,Z2909,Z3999⟩,⟨(R u76 Z822 76),(R u121 Z2102 121),(R Z3184 u64 64),(R Z4076 u32 32)⟩,⟨(R u21 Z1133 21),Z2409,Z3572,(R u21 Z1133 21)⟩⟩,⟨⟨Z287,Z1539,(R Z2699 u100 100),Z3940⟩,⟨(R u76 Z596 76),(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121),Z4021⟩,⟨Z906,(R Z2218 u108 108),Z3302,Z4097⟩,⟨Z1218,(R Z2487 u108 108),Z3668,Z1218⟩⟩,⟨⟨Z386,Z1587,Z2790,Z3962⟩,⟨Z698,(R u37 Z1960 37),(R u121 Z2974 121),Z4040⟩,⟨Z989,Z2329,Z3325,Z4127⟩,⟨Z1288,Z2592,Z3776,Z1288⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
