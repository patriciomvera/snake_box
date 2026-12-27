import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2741522 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3375413) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10920724715757726105608) (lf 138551887888456) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 56629748359175) (lf 130307766132901)) (node (node (lf 112711552868493) (lf 3285391) (lf 112711552868493) (lf 112711552868493)) (lf 106114751783081) (lf 1695823) (lf 8855504637150434525356)) (node (node (lf 84628054144109948558278664) (lf 109961632350236) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 31339772813353) (lf 12617996333166656897046) (lf 2023635)) (node (node (lf 35736342700049) (lf 139649252048936) (lf 35736342700049) (lf 35736342700049)) (lf 106115691405495) (lf 69825498701855) (lf 1720444884832075838))) (node (node (node (lf 78582687194285503361908741) (lf 3522881) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1925293) (lf 139653010145376) (lf 1925293) (lf 1925293)) (lf 8486466157489704943750) (lf 9076870068535266394310)) (node (node (lf 6493974569610265067656) (lf 3441021) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3691421747) (lf 62127843434513) (lf 140203773452495)) (node (node (lf 981886983952629915) (lf 125354929586206) (lf 981886983952629915) (lf 981886983952629915)) (lf 3825541145) (lf 5973401673) (lf 16980549861)) (node (node (lf 319523) (lf 12214362166) (lf 319523) (lf 319523)) (lf 7084410014100092207262) (lf 140202699612375) (lf 141304359002305))) (node (node (node (lf 9597689991) (lf 3342667) (lf 9597689991) (lf 9597689991)) (node (lf 15906250925) (lf 138554572243056) (lf 15906250925) (lf 15906250925)) (lf 1044945627757707400) (lf 1080992019110461640)) (node (node (lf 1220629) (lf 105562780467216) (lf 1220629) (lf 1220629)) (lf 93091568025198314593337380) (lf 114912724066449) (lf 132507192107185)) (node (node (lf 8117414155484147122316) (lf 13423108168) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738221977629) (lf 14967070875) (lf 720952)) (node (node (lf 125905424130181) (lf 123158187999296) (lf 125905424130181) (lf 125905424130181)) (lf 141300197728417) (lf 12986944728738600517712) (lf 3350935))) (node (node (node (lf 92918464454791) (lf 3408225) (lf 92918464454791) (lf 92918464454791)) (lf 12819243183) (lf 6241787981) (lf 68727060930637)) (node (node (lf 100615985488019) (lf 15033171992) (lf 100615985488019) (lf 100615985488019)) (lf 31339772698647) (lf 14430134419) (lf 958547)) (node (node (lf 1318945) (lf 17046683683) (lf 1318945) (lf 1318945)) (lf 139101174472861) (lf 139103053766813) (lf 14020088513050675347516)) (node (node (lf 127005338443943) (lf 15435874371) (lf 127005338443943) (lf 127005338443943)) (lf 1613893) (lf 9445746397716005126304) (lf 3522841)))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 126458199326806) (lf 92919941079177) (lf 92919941079177)) (lf 118211393167559) (lf 8707908163813707907236)) (node (node (lf 25840603766799) (lf 3457393) (lf 25840603766799) (lf 25840603766799)) (lf 106114751766697) (lf 14027448519) (lf 69826572574823)) (node (node (lf 84628054252200188107194376) (lf 138548935098396) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 4362543159) (lf 122609976631495) (lf 2056371)) (node (node (lf 88521357631633) (lf 13087703092) (lf 88521357631633) (lf 88521357631633)) (lf 106115691372703) (lf 69825364418591) (lf 140204578824415))) (node (node (node (lf 13221568645) (lf 3293509) (lf 13221568645) (lf 13221568645)) (node (lf 1532067) (lf 131956697071716) (lf 1532067) (lf 1532067)) (lf 40136939708425) (lf 9076870068535266164902)) (node (node (lf 7674638256168252850312) (lf 3359103) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550840499) (lf 62128917192777) (lf 9372026984762366017742)) (node (node (lf 51129237069837) (lf 11274616867) (lf 51129237069837) (lf 51129237069837)) (lf 94905178124558541550665754) (lf 53332287234073) (lf 16443547829)) (node (node (lf 1368227) (lf 123157516910646) (lf 1368227) (lf 1368227)) (lf 35738356260913) (lf 122609976598687) (lf 141304224686305))) (node (node (node (lf 10134610055) (lf 3359063) (lf 10134610055) (lf 10134610055)) (lf 12684992653) (lf 1695949) (lf 893035)) (node (node (lf 99516339626131) (lf 10469212184) (lf 99516339626131) (lf 99516339626131)) (lf 93091568025198314593222676) (lf 123709085524113) (lf 141303419347153)) (node (node (lf 52231030431771) (lf 15033720928) (lf 52231030431771) (lf 52231030431771)) (lf 68723570745373) (lf 1810525) (lf 8389615675)) (node (node (lf 125906229436549) (lf 15772155968) (lf 125906229436549) (lf 125906229436549)) (lf 9445602264933595480224) (lf 12986944728738332016672) (lf 3482023))) (node (node (node (lf 110510650499205) (lf 3514795) (lf 110510650499205) (lf 110510650499205)) (lf 16040452263) (lf 5167947789) (lf 139104396091621)) (node (node (lf 118208171532423) (lf 1925144) (lf 118208171532423) (lf 118208171532423)) (lf 11437260579666835849238) (lf 14832672917) (lf 1007667)) (node (node (lf 53328528793629) (lf 105564391079976) (lf 53328528793629) (lf 53328528793629)) (lf 139100905906333) (lf 139103322218701) (lf 139105067180253)) (node (node (lf 100617059360903) (lf 16107724912) (lf 100617059360903) (lf 100617059360903)) (lf 13758963909) (lf 6913040483) (lf 3227941)))) (node (node (node (node (lf 1335443) (lf 3473719) (lf 1335443) (lf 1335443)) (node (lf 8560081976655523119240) (lf 138552827412566) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 118210990497927) (lf 1892455)) (node (node (lf 96217938927759) (lf 3539315) (lf 96217938927759) (lf 96217938927759)) (lf 132504104607917) (lf 16040714439) (lf 69826438291535)) (node (node (lf 87421711769747) (lf 92369580261406) (lf 87421711769747) (lf 87421711769747)) (lf 35737953542185) (lf 999917328870719638) (lf 9224480056518695862450)) (node (node (lf 106113677893777) (lf 125356405981236) (lf 106113677893777) (lf 106113677893777)) (lf 140200686117023) (lf 140202833862875) (lf 9445881521099734106334))) (node (node (node (lf 11074183301) (lf 3375433) (lf 11074183301) (lf 11074183301)) (node (lf 3288703013) (lf 131956831289446) (lf 3288703013) (lf 3288703013)) (lf 12101460473106039095304) (lf 128108608659625)) (node (node (lf 10134659219) (lf 3473791) (lf 10134659219) (lf 10134659219)) (lf 6863008549520194945170) (lf 123709085573321) (lf 9372022478413690945710)) (node (node (lf 85837127663781805736230924) (lf 12214255651) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 16845873339) (lf 6241869907) (lf 17114783927)) (node (node (lf 55528894308389) (lf 15772074038) (lf 55528894308389) (lf 55528894308389)) (lf 106115691421873) (lf 8265145767599913156766) (lf 1157564759124345056))) (node (node (node (lf 13356032135) (lf 3539287) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 1695939) (lf 1941739)) (node (node (lf 12147990677) (lf 11274616856) (lf 12147990677) (lf 12147990677)) (lf 1098981675319574692) (lf 8855446076609906966672) (lf 9445818464107210014928)) (node (node (lf 88521357615255) (lf 15436374118) (lf 88521357615255) (lf 88521357615255)) (lf 103916399665309) (lf 53332555702301) (lf 17114833147)) (node (node (lf 8412526040113556504708) (lf 13422362691) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 565315) (lf 123710025212065) (lf 3522823))) (node (node (node (lf 900799099506311300) (lf 3457381) (lf 900799099506311300) (lf 900799099506311300)) (lf 8781505959783715618958) (lf 15906513101) (lf 139104396091565)) (node (node (lf 963857191810515078) (lf 86871887822876) (lf 963857191810515078) (lf 963857191810515078)) (lf 135802505322647) (lf 134155184259220) (lf 13651140117477859147826)) (node (node (lf 53328528793617) (lf 117659019165736) (lf 53328528793617) (lf 53328528793617)) (lf 1564735) (lf 139103053652125) (lf 9445872513900345131228)) (node (node (lf 8486285992611741450374) (lf 17047249022) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13490495621) (lf 59930162274341) (lf 3424553)))) (node (node (node (node (lf 1409359877) (lf 3522875) (lf 1409359877) (lf 1409359877)) (node (lf 10994736881380318609442) (lf 15033262176) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 127008023044231) (lf 1612349146650951718)) (node (node (lf 927828394321764486) (lf 3219847) (lf 927828394321764486) (lf 927828394321764486)) (lf 132503030800529) (lf 16040714383) (lf 132507192058031)) (node (node (lf 120409073885339) (lf 13087522846) (lf 120409073885339) (lf 120409073885339)) (lf 3825639449) (lf 9076798001593970114710) (lf 958517)) (node (node (lf 864779649745649808) (lf 131953475846196) (lf 864779649745649808) (lf 864779649745649808)) (lf 105015642808479) (lf 123710025162911) (lf 9445881518900173848766))) (node (node (node (lf 2617434119) (lf 3195211) (lf 2617434119) (lf 2617434119)) (node (lf 7315365933) (lf 16912449643) (lf 7315365933) (lf 7315365933)) (lf 114912455614601) (lf 132506789388489)) (node (node (lf 10403111059) (lf 85771570872336) (lf 10403111059) (lf 10403111059)) (lf 31339638579221) (lf 123709085573265) (lf 1657386792661942320)) (node (node (lf 121506840682645) (lf 1597475) (lf 121506840682645) (lf 121506840682645)) (lf 16845856923) (lf 16846135515) (lf 950360)) (node (node (lf 95119098552453) (lf 12885450816) (lf 95119098552453) (lf 95119098552453)) (lf 141300197744817) (lf 9371950412022486253726) (lf 3162371))) (node (node (node (lf 22541129293829) (lf 3277149) (lf 22541129293829) (lf 22541129293829)) (lf 4228243495) (lf 1925339) (lf 1941613)) (node (node (lf 30238650343447) (lf 548888) (lf 30238650343447) (lf 30238650343447)) (lf 1098981675319459988) (lf 1761491) (lf 9445818464106941382832)) (node (node (lf 105014032031887) (lf 16107044899) (lf 105014032031887) (lf 105014032031887)) (lf 106115557138589) (lf 15101305051) (lf 17114816699)) (node (node (lf 56628540203047) (lf 15033172035) (lf 56628540203047) (lf 56628540203047)) (lf 1614019) (lf 141302345474209) (lf 3408153))) (node (node (node (lf 86321394720901) (lf 3424615) (lf 86321394720901) (lf 86321394720901)) (lf 35737416572945) (lf 13758931085) (lf 130307497500845)) (node (node (lf 48932092846103) (lf 100066027552796) (lf 48932092846103) (lf 48932092846103)) (lf 1107989974220161174) (lf 1761367) (lf 2007251)) (node (node (lf 53328528777241) (lf 11275165736) (lf 53328528777241) (lf 53328528777241)) (lf 69823216705567) (lf 69825498701911) (lf 9335178535360133824700)) (node (node (lf 31339370061863) (lf 126457259802696) (lf 31339370061863) (lf 31339370061863)) (lf 15369543813) (lf 13134604253569890156580) (lf 3195179))))) (node (node (node (node (node (lf 1106053) (lf 3391797) (lf 1106053) (lf 1106053)) (node (lf 10920724719606218145800) (lf 139651399532616) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 56630687948871) (lf 130307497435301)) (node (node (lf 918820095555379332) (lf 3375473) (lf 918820095555379332) (lf 918820095555379332)) (lf 132503030849705) (lf 5436465223) (lf 9298240007368015970476)) (node (node (lf 84628054252200188107210772) (lf 117658213859356) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 31339772813337) (lf 12617969311018801217558) (lf 2023603)) (node (node (lf 53328528744465) (lf 100067638165556) (lf 53328528744465) (lf 53328528744465)) (lf 106115691405471) (lf 52232909938719) (lf 1720444884831944766))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (node (lf 1433763) (lf 126459138850916) (lf 1433763) (lf 1433763)) (lf 1646665) (lf 9076870068535266394278)) (node (node (lf 7674566190327676371080) (lf 3473789) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3959857203) (lf 44535388905489) (lf 140203773452463)) (node (node (lf 981886983818403986) (lf 131951999451166) (lf 981886983818403986) (lf 981886983818403986)) (lf 94298575369917379513745432) (lf 48934106505241) (lf 2072821)) (node (node (lf 417827) (lf 13087719478) (lf 417827) (lf 417827)) (lf 9371810785588751483038) (lf 122610245099679) (lf 141304358904033))) (node (node (node (lf 10134560903) (lf 3391821) (lf 10134560903) (lf 10134560903)) (node (lf 12684992677) (lf 139654083887216) (lf 12684992677) (lf 12684992677)) (lf 1044949476249747592) (lf 1080992019110461608)) (node (node (lf 29139004465171) (lf 117657408552976) (lf 29139004465171) (lf 29139004465171)) (lf 93091568025198314593337364) (lf 132506252353741) (lf 141303419363537)) (node (node (lf 8117414157133615890572) (lf 14362001443) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723839311901) (lf 14698569883) (lf 2056315)) (node (node (lf 99517413499013) (lf 125357211287616) (lf 99517413499013) (lf 99517413499013)) (lf 869299194305052832) (lf 106389051217826615441096736) (lf 3375365))) (node (node (node (lf 110510650499207) (lf 3440993) (lf 110510650499207) (lf 110510650499207)) (lf 16040468655) (lf 5436448781) (lf 68727060930605)) (node (node (lf 118208171532435) (lf 15301640216) (lf 118208171532435) (lf 118208171532435)) (lf 11437260579666835947558) (lf 14698569875) (lf 958515)) (node (node (lf 18144022470681) (lf 17046986878) (lf 18144022470681) (lf 18144022470681)) (lf 103915996946589) (lf 15101305037) (lf 14020088513050675216444)) (node (node (lf 100616656707719) (lf 15436636262) (lf 100616656707719) (lf 100616656707719)) (lf 55530505183301) (lf 1153045214564843680) (lf 3522845)))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1204359) (lf 1204359)) (node (lf 128104984289445) (lf 14362173526) (lf 128104984289445) (lf 128104984289445)) (lf 127007486189767) (lf 9003056068993060733092)) (node (node (lf 43432789811215) (lf 3482023) (lf 43432789811215) (lf 43432789811215)) (lf 97318390276241) (lf 14966989007) (lf 62129856897103)) (node (node (lf 17044376608787) (lf 139648446742556) (lf 17044376608787) (lf 17044376608787)) (lf 31339772715033) (lf 122609976533143) (lf 1859795)) (node (node (lf 106113677910161) (lf 109963242962996) (lf 106113677910161) (lf 106113677910161)) (lf 140200686117047) (lf 69825364353055) (lf 140204578824383))) (node (node (node (lf 10000375941) (lf 3342661) (lf 10000375941) (lf 10000375941)) (node (lf 1925307) (lf 138553766936676) (lf 1925307) (lf 1925307)) (lf 48933166964745) (lf 9076870067985174806694)) (node (node (lf 7674638256168252833928) (lf 3383707) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148170899) (lf 62127843385361) (lf 9372026984762366017710)) (node (node (lf 51131384569883) (lf 11275624488) (lf 51131384569883) (lf 51131384569883)) (lf 12819341499) (lf 6510288921) (lf 2007221)) (node (node (lf 1466531) (lf 125356540198966) (lf 1466531) (lf 1466531)) (lf 11806208975238779568160) (lf 140202699579551) (lf 141304224686273))) (node (node (node (lf 13355835527) (lf 3424599) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 1679555) (lf 909419)) (node (node (lf 10537312403) (lf 10603446296) (lf 10537312403) (lf 10537312403)) (lf 103915996881045) (lf 132505178546321) (lf 132507057660081)) (node (node (lf 86440483642843358226989070) (lf 15301640227) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 106115557187765) (lf 53332555816989) (lf 8523833435)) (node (node (lf 6641602578041397330052) (lf 131954281152576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1153027620231053472) (lf 12986944727638820388896) (lf 3514795))) (node (node (node (lf 110512261111941) (lf 3375461) (lf 110512261111941) (lf 110512261111941)) (lf 12819226767) (lf 100344827939109294114897932) (lf 132507057823949)) (node (node (lf 118209782210711) (lf 16107044888) (lf 118209782210711) (lf 118209782210711)) (lf 11437260579116744491030) (lf 16443285653) (lf 811091)) (node (node (lf 18144022437905) (lf 11274838056) (lf 18144022437905) (lf 18144022437905)) (lf 7084401006900703232156) (lf 16980353229) (lf 139105067180221)) (node (node (lf 127005875364007) (lf 16912449603) (lf 127005875364007) (lf 127005875364007)) (lf 125907840344261) (lf 15504023779) (lf 3227943)))) (node (node (node (node (lf 1597587) (lf 3506487) (lf 1597587) (lf 1597587)) (node (lf 1044928033423917192) (lf 139652339056726) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 127007083520135) (lf 1612349146651181126)) (node (node (lf 113810124972175) (lf 3252619) (lf 113810124972175) (lf 113810124972175)) (lf 132503030833297) (lf 13893165199) (lf 69826438291503)) (node (node (lf 102815008792731) (lf 98966650126366) (lf 102815008792731) (lf 102815008792731)) (lf 4362543157) (lf 1108007568553951382) (lf 2007157)) (node (node (lf 123705863938193) (lf 126455917625396) (lf 123705863938193) (lf 123705863938193)) (lf 105015911309471) (lf 123710025195679) (lf 9445881521099734106302))) (node (node (node (lf 13221666949) (lf 3457353) (lf 13221666949) (lf 13221666949)) (node (lf 4094042157) (lf 138553901154406) (lf 4094042157) (lf 4094042157)) (lf 12101460473106039078920) (lf 132506789404873)) (node (node (lf 10403094675) (lf 3506559) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 132505178595529) (lf 1974385)) (node (node (lf 88521223397525) (lf 12215148598) (lf 88521223397525) (lf 88521223397525)) (lf 12819325083) (lf 8255152219) (lf 16577781975)) (node (node (lf 55528894341157) (lf 131953610063926) (lf 55528894341157) (lf 55528894341157)) (lf 106115691421857) (lf 9371954918371161194654) (lf 1157564759124345024))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 1794255) (lf 1958123)) (node (node (lf 12147925125) (lf 12080021528) (lf 12147925125) (lf 12147925125)) (lf 1098981675319574676) (lf 1728595) (lf 9445818464107210014896)) (node (node (lf 105014166282391) (lf 1925155) (lf 105014166282391) (lf 105014166282391)) (lf 139100906021045) (lf 68725987057693) (lf 16980599003)) (node (node (lf 1368103) (lf 13423370312) (lf 1368103) (lf 1368103)) (lf 581699) (lf 123710025113761) (lf 3522833))) (node (node (node (lf 15944059559941) (lf 3539301) (lf 15944059559941) (lf 15944059559941)) (lf 1450033) (lf 14027432077) (lf 132507057627309)) (node (node (lf 963870386419851410) (lf 10940022812) (lf 963870386419851410) (lf 963870386419851410)) (lf 135801968320663) (lf 134154513055892) (lf 2023669)) (node (node (lf 53330676293663) (lf 123156577386536) (lf 53330676293663) (lf 53330676293663)) (lf 35738356211743) (lf 9298167940976811278492) (lf 9445872513900345131196)) (node (node (lf 8486322024707295297670) (lf 117661166649416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125907571875973) (lf 13134604257418382426180) (lf 3457321)))) (node (node (node (node (lf 4630585349) (lf 3375425) (lf 4630585349) (lf 4630585349)) (node (lf 1433773) (lf 15772418144) (lf 1433773) (lf 1433773)) (lf 7896134315035445444742) (lf 128108608413863)) (node (node (lf 927837191354318991) (lf 3375485) (lf 927837191354318991) (lf 927837191354318991)) (lf 132504104607889) (lf 8781650092566125265038) (lf 140203907735759)) (node (node (lf 120407194820755) (lf 109961766567966) (lf 120407194820755) (lf 120407194820755)) (lf 35737953443865) (lf 53332287348809) (lf 8389566565)) (node (node (lf 1008894837821505680) (lf 138550545711156) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 140200551833775) (lf 140202833862863) (lf 9408965512754617893054))) (node (node (node (lf 4764917767) (lf 3244363) (lf 4764917767) (lf 4764917767)) (node (lf 11879686309) (lf 16913358972) (lf 11879686309) (lf 11879686309)) (lf 1044949476249747652) (lf 132506789388457)) (node (node (lf 12013723795) (lf 9663963152) (lf 12013723795) (lf 12013723795)) (lf 33538930286629) (lf 132505178595473) (lf 1657386792527724592)) (node (node (lf 6936696433977169445004) (lf 1335363) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9224227824150620029082) (lf 14832853147) (lf 950328)) (node (node (lf 125905692598437) (lf 13087801408) (lf 125905692598437) (lf 125905692598437)) (lf 141300197744801) (lf 1843297) (lf 3187075))) (node (node (node (lf 22541666230281) (lf 3211615) (lf 22541666230281) (lf 22541666230281)) (lf 3154436111) (lf 1053962173398220994) (lf 68727060930661)) (node (node (lf 47830836387863) (lf 1597464) (lf 47830836387863) (lf 47830836387863)) (lf 1499191) (lf 1794259) (lf 9445818463007429755056)) (node (node (lf 8191075032088930599054) (lf 16107462768) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 139101174472885) (lf 139103322218715) (lf 9372081034554964132026)) (node (node (lf 88858040197222780681601030) (lf 15033983072) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1630403) (lf 1153045214564942032) (lf 3424537))) (node (node (node (lf 95117487743109) (lf 3457383) (lf 95117487743109) (lf 95117487743109)) (lf 62126769446953) (lf 15906611405) (lf 139104127393965)) (node (node (lf 31338296188949) (lf 105563585773596) (lf 31338296188949) (lf 31338296188949)) (lf 1107986125593821334) (lf 52232775721031) (lf 2007219)) (node (node (lf 35736342732817) (lf 15771959336) (lf 35736342732817) (lf 35736342732817)) (lf 34638307647519) (lf 53332690001951) (lf 9445872510601273245884)) (node (node (lf 31339370061861) (lf 13422649416) (lf 31339370061861) (lf 31339370061861)) (lf 8412634141899923931268) (lf 13134604257418382180388) (lf 3244331))))) (node (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218129416) (lf 123159664394326) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 56630687883271) (lf 9003074085041039229124)) (node (node (lf 918828892453707908) (lf 3408241) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751783057) (lf 6375989319) (lf 9298226494919463764140)) (node (node (lf 84628054252196339615170568) (lf 123155772080156) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 3825655861) (lf 12617996333166656798742) (lf 2056419)) (node (node (lf 53330676293657) (lf 105565196386356) (lf 53330676293657) (lf 53330676293657)) (lf 140200686117051) (lf 69825364451359) (lf 1720444884026638398))) (node (node (node (lf 10000343173) (lf 3178821) (lf 10000343173) (lf 10000343173)) (node (lf 1532079) (lf 15301697636) (lf 1532079) (lf 1532079)) (lf 44535120453701) (lf 8781695141208057757862)) (node (node (lf 7674638247921714299016) (lf 3506557) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3557187603) (lf 62128917192781) (lf 131407143362735)) (node (node (lf 981886983952621714) (lf 138549069316126) (lf 981886983952621714) (lf 981886983952621714)) (lf 1531963) (lf 5973401625) (lf 16980549813)) (node (node (lf 811043) (lf 109963377180726) (lf 811043) (lf 811043)) (lf 9371806279240076607646) (lf 140202699612319) (lf 141304358904001))) (node (node (node (lf 11208302727) (lf 3440973) (lf 11208302727) (lf 11208302727)) (node (lf 11611185293) (lf 139654889193596) (lf 11611185293) (lf 11611185293)) (lf 1044949476249731208) (lf 1049465172316979368)) (node (node (lf 29139004497941) (lf 123154966773776) (lf 29139004497941) (lf 29139004497941)) (lf 93091568007182266614972436) (lf 132505178579089) (lf 132507191877809)) (node (node (lf 1302559) (lf 14362632278) (lf 1302559) (lf 1302559)) (lf 68723570810925) (lf 16846119067) (lf 8523849851)) (node (node (lf 125906229502117) (lf 126456722931776) (lf 125906229502117) (lf 125906229502117)) (lf 1153027620231151792) (lf 12986944728738600517664) (lf 3416479))) (node (node (node (lf 110512261111943) (lf 3473761) (lf 110512261111943) (lf 110512261111943)) (lf 12819226791) (lf 6241755205) (lf 68726792429645)) (node (node (lf 118209782145171) (lf 15435874328) (lf 118209782145171) (lf 118209782145171)) (lf 11437260579666835947542) (lf 14832787605) (lf 1007715)) (node (node (lf 18144022470673) (lf 98967321215016) (lf 18144022470673) (lf 18144022470673)) (lf 139100905971885) (lf 16980386013) (lf 14020088513050138345532)) (node (node (lf 127005875314855) (lf 1925187) (lf 127005875314855) (lf 127005875314855)) (lf 55530505150469) (lf 1153045214430625952) (lf 3522847)))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 1335431) (lf 1335431)) (node (lf 792726454291169416) (lf 15772336214) (lf 792726454291169416) (lf 792726454291169416)) (lf 113812943986823) (lf 9003074083391570215076)) (node (node (lf 87420906365063) (lf 3539313) (lf 87420906365063) (lf 87420906365063)) (lf 132503030833321) (lf 16040730831) (lf 62129856897071)) (node (node (lf 32437673631771) (lf 10603487262) (lf 32437673631771) (lf 32437673631771)) (lf 3825655849) (lf 135804653068439) (lf 1859763)) (node (node (lf 123705863954577) (lf 117659824472116) (lf 123705863954577) (lf 123705863954577)) (lf 106115691307167) (lf 105784551419033653416149022) (lf 140204310388927))) (node (node (node (lf 11074117765) (lf 3211591) (lf 11074117765) (lf 11074117765)) (node (lf 1053944579064430754) (lf 139653278580836) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 48933703852101) (lf 132506789404901)) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (lf 12550856883) (lf 62128917192721) (lf 8855513644349823500462)) (node (node (lf 51131384602653) (lf 12080021539) (lf 51131384602653) (lf 51131384602653)) (lf 12685107379) (lf 5973286937) (lf 17114783975)) (node (node (lf 1859747) (lf 126456051843126) (lf 1859747) (lf 1859747)) (lf 11806208975238511067168) (lf 140202699514015) (lf 141304224555201))) (node (node (node (lf 11208417415) (lf 3473751) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 1794253) (lf 876643)) (node (node (lf 12147925139) (lf 286744) (lf 12147925139) (lf 12147925139)) (lf 134702322458773) (lf 132506252353681) (lf 141303419314353)) (node (node (lf 86441664369572614550798358) (lf 15302156388) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557187741) (lf 68725718605853) (lf 8523833403)) (node (node (lf 8412490009117514285188) (lf 138551351017536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1153027620096835744) (lf 123710025212113) (lf 3547567))) (node (node (node (lf 110512261177481) (lf 3391845) (lf 110512261177481) (lf 110512261177481)) (lf 16040583343) (lf 14027432133) (lf 132507057823917)) (node (node (lf 118209782145159) (lf 16912449560) (lf 118209782145159) (lf 118209782145159)) (lf 105015642742935) (lf 134155184259268) (lf 811059)) (node (node (lf 35736342749209) (lf 13087604776) (lf 35736342749209) (lf 35736342749209)) (lf 9298023808194401632412) (lf 14832738461) (lf 141304224653501)) (node (node (lf 127005875298439) (lf 16913031292) (lf 127005875298439) (lf 127005875298439)) (lf 112713432342661) (lf 8634112179769926238370) (lf 3375401)))) (node (node (node (node (lf 873787397950718084) (lf 3522871) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1044931881915957384) (lf 125359358771296) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 127008023109831) (lf 1612349146651181094)) (node (node (lf 113811198713999) (lf 3449251) (lf 113811198713999) (lf 113811198713999)) (lf 106114751733905) (lf 16040845519) (lf 140203907735783)) (node (node (lf 120407194837147) (lf 100066161770526) (lf 120407194837147) (lf 120407194837147)) (lf 31339638497305) (lf 1108003719927611542) (lf 1024117)) (node (node (lf 123708011454621) (lf 12080472116) (lf 123708011454621) (lf 123708011454621)) (lf 140200551866551) (lf 123710025162959) (lf 9445881521099733975230))) (node (node (node (lf 13221798021) (lf 3490121) (lf 13221798021) (lf 13221798021)) (node (lf 7315267629) (lf 139653412798566) (lf 7315267629) (lf 7315267629)) (lf 128106595147973) (lf 132506789404841)) (node (node (lf 12013707411) (lf 3539327) (lf 12013707411) (lf 12013707411)) (lf 33538930286643) (lf 114912858284177) (lf 1657386792662171728)) (node (node (lf 103914654638235) (lf 12885426211) (lf 103914654638235) (lf 103914654638235)) (lf 16845889723) (lf 104576584825608357357961242) (lf 16577781943)) (node (node (lf 88253503491431971867082756) (lf 138550679928886) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 141300197744829) (lf 9371954918371161129118) (lf 1157564758318907584))) (node (node (node (lf 1122313) (lf 3490139) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 1925327) (lf 1925347)) (node (node (lf 810733704834072708) (lf 12214255640) (lf 810733704834072708) (lf 810733704834072708)) (lf 1098977826827436180) (lf 6107619411) (lf 8892402629997261095088)) (node (node (lf 122606352326807) (lf 1335403) (lf 122606352326807) (lf 122606352326807)) (lf 139100906021021) (lf 68725718491165) (lf 16980598971)) (node (node (lf 56628003282983) (lf 14362001475) (lf 56628003282983) (lf 56628003282983)) (lf 680003) (lf 141302345490593) (lf 3522835))) (node (node (node (lf 24740957921293) (lf 3359079) (lf 24740957921293) (lf 24740957921293)) (lf 62125695688721) (lf 14832738501) (lf 139104127590605)) (node (node (lf 963870386419851398) (lf 92369446043676) (lf 963870386419851398) (lf 963870386419851398)) (lf 855784546461073558) (lf 1098999269451923604) (lf 2056437)) (node (node (lf 18143888220177) (lf 125355600674856) (lf 18143888220177) (lf 18143888220177)) (lf 69823350956087) (lf 1826911) (lf 9445872513900345000124)) (node (node (lf 1384489) (lf 123158724870216) (lf 1384489) (lf 1384489)) (lf 15369609413) (lf 13134604257418382426148) (lf 3522857)))) (node (node (node (node (lf 4630683653) (lf 3408193) (lf 4630683653) (lf 4630683653)) (node (lf 1417379) (lf 131956428636256) (lf 1417379) (lf 1417379)) (lf 8486430125394151096454) (lf 127008828350631)) (node (node (lf 927837191354310790) (lf 3391869) (lf 927837191354310790) (lf 927837191354310790)) (lf 8855234388183685070992) (lf 1712209) (lf 140203907735727)) (node (node (lf 837756402579759250) (lf 117658348077086) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362543145) (lf 6510288983) (lf 8389566517)) (node (node (lf 1335331) (lf 139650057355316) (lf 1335331) (lf 1335331)) (lf 140200551833759) (lf 123710025097375) (lf 141304359002353))) (node (node (node (lf 4765048839) (lf 3260747) (lf 4765048839) (lf 4765048839)) (node (lf 12685025453) (lf 17046683755) (lf 12685025453) (lf 12685025453)) (lf 936859236700815496) (lf 128108474212521)) (node (node (lf 14161207443) (lf 98965710602256) (lf 14161207443) (lf 14161207443)) (lf 31339638464533) (lf 123709085556937) (lf 132507192107241)) (node (node (lf 8117414157133615939732) (lf 1597603) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1548349) (lf 14967070931) (lf 7785349176)) (node (node (lf 99517145063557) (lf 109964048269376) (lf 99517145063557) (lf 99517145063557)) (lf 106115557105825) (lf 53332690051153) (lf 3227907))) (node (node (node (lf 40133852274697) (lf 3318163) (lf 40133852274697) (lf 40133852274697)) (lf 7449600047) (lf 1679437) (lf 62129722662989)) (node (node (lf 47832447000599) (lf 13422362648) (lf 47832447000599) (lf 47832447000599)) (lf 34638441930791) (lf 1728659) (lf 1007733)) (node (node (lf 8191210140627843104918) (lf 16912449571) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557073053) (lf 16980353243) (lf 2072701)) (node (node (lf 100617059377319) (lf 15301640259) (lf 100617059377319) (lf 100617059377319)) (lf 1728707) (lf 1013431976714698912) (lf 3473689))) (node (node (node (lf 95118293082253) (lf 3506535) (lf 95118293082253) (lf 95118293082253)) (lf 62125695639569) (lf 15906480269) (lf 9298240007368016167116)) (node (node (lf 31337759285257) (lf 10469531676) (lf 31337759285257) (lf 31337759285257)) (lf 1107989974220062870) (lf 48934106488855) (lf 2056439)) (node (node (lf 53328528777233) (lf 131952670539816) (lf 53328528777233) (lf 53328528777233)) (lf 69823216672799) (lf 69825498701903) (lf 2089087)) (node (node (lf 10920724719606218145828) (lf 15772221512) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1630279) (lf 130307497681093) (lf 3309867))))) (node (node (node (node (node (lf 1335429) (lf 3506485) (lf 1335429) (lf 1335429)) (node (lf 97318121824421) (lf 125358687682646) (lf 97318121824421) (lf 97318121824421)) (lf 98530627489893313900199942) (lf 9003074085041039229092)) (node (node (lf 17043571204103) (lf 3441009) (lf 17043571204103) (lf 17043571204103)) (lf 132504104607919) (lf 7449731143) (lf 1957999)) (node (node (lf 84628054252200188107210760) (lf 10469859356) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953558553) (lf 12617996332616565440534) (lf 2056403)) (node (node (lf 53330676293649) (lf 12080144436) (lf 53330676293649) (lf 53330676293649)) (lf 106115691372719) (lf 52232641437727) (lf 141304358756543))) (node (node (node (lf 11074084997) (lf 3227973) (lf 11074084997) (lf 11074084997)) (node (lf 1925295) (lf 15772450916) (lf 1925295) (lf 1925295)) (lf 48933166964805) (lf 9076843046387410583718)) (node (node (lf 7674638256168252850316) (lf 3539325) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12282405043) (lf 62127843418129) (lf 140203773255855)) (node (node (lf 1286173) (lf 139648580960286) (lf 1286173) (lf 1286173)) (lf 4228358203) (lf 6510288969) (lf 2007269)) (node (node (lf 1351843) (lf 117659958689846) (lf 1351843) (lf 1351843)) (lf 1581121) (lf 140202699579599) (lf 141304358772929))) (node (node (node (lf 13355786375) (lf 3178833) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 12175328519692063703106) (lf 1080992019110232232)) (node (node (lf 29138736029701) (lf 138548129792016) (lf 29138736029701) (lf 29138736029701)) (lf 93091568025196665124454420) (lf 132506252353737) (lf 132507057856721)) (node (node (lf 52231030448159) (lf 15033172003) (lf 52231030448159) (lf 52231030448159)) (lf 68723570810909) (lf 9224371956933029675162) (lf 8389615707)) (node (node (lf 125905692565637) (lf 12885778496) (lf 125905692565637) (lf 125905692565637)) (lf 1153027620231151776) (lf 12986944728738600452128) (lf 3449251))) (node (node (node (lf 92918464454789) (lf 3490145) (lf 92918464454789) (lf 92918464454789)) (lf 11745419407) (lf 7315497029) (lf 68726792429613)) (node (node (lf 100615985488007) (lf 876568) (lf 100615985488007) (lf 100615985488007)) (lf 11437233557518980268054) (lf 14161584277) (lf 1007699)) (node (node (lf 35736342749213) (lf 100066832859176) (lf 35736342749213) (lf 35736342749213)) (lf 139100905971869) (lf 15101304989) (lf 14020088509751603462204)) (node (node (lf 127004935774343) (lf 1597547) (lf 127004935774343) (lf 127004935774343)) (lf 11953832472922519257092) (lf 1859683) (lf 3178789)))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 1597575) (lf 1597575)) (node (lf 1044931881915957412) (lf 131955757547606) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 127008023060679) (lf 9003074085041038983332)) (node (node (lf 113809185431687) (lf 3359091) (lf 113809185431687) (lf 113809185431687)) (lf 106114751766673) (lf 14966972615) (lf 69826572574767)) (node (node (lf 50029859676187) (lf 10940039198) (lf 50029859676187) (lf 50029859676187)) (lf 3825655833) (lf 1108007568553951430) (lf 1728691)) (node (node (lf 123708011454623) (lf 123157382692916) (lf 123708011454623) (lf 123708011454623)) (lf 140200686117039) (lf 123710025195735) (lf 140203773386943))) (node (node (node (lf 13221601413) (lf 3227975) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 15435915366) (lf 1417261) (lf 1417261)) (lf 12101460469257547055112) (lf 128108608659657)) (node (node (lf 82814444134824463330082835) (lf 3441023) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12282388627) (lf 101553901283135817486237712) (lf 9372026984762365821102)) (node (node (lf 85837127663781805736280084) (lf 12080930868) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12685107355) (lf 1794139) (lf 17114783959)) (node (node (lf 1351717) (lf 12214689846) (lf 1351717) (lf 1351717)) (lf 11806208974138999439392) (lf 9371954918371161194702) (lf 141303419248833))) (node (node (node (lf 13355901063) (lf 3490135) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488437388) (lf 1925325) (lf 1007723)) (node (node (lf 10537312389) (lf 1335320) (lf 10537312389) (lf 10537312389)) (lf 846776247694688404) (lf 8855378520966094717072) (lf 141303419117745)) (node (node (lf 86441664369572614550765582) (lf 15435874339) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139101174472891) (lf 68725987057741) (lf 8255135803)) (node (node (lf 8412526037914533249156) (lf 139650862661696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1597507) (lf 141302345490653) (lf 3383707))) (node (node (node (lf 756683911430455428) (lf 3424613) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040452239) (lf 14832771277) (lf 139104396091597)) (node (node (lf 819742003734659206) (lf 17046683672) (lf 819742003734659206) (lf 819742003734659206)) (lf 135802505322663) (lf 120960373522580) (lf 679987)) (node (node (lf 53328528793625) (lf 109962437656616) (lf 53328528793625) (lf 53328528793625)) (lf 9298010295745849426076) (lf 16980353181) (lf 139104127525053)) (node (node (lf 6715398561535624495238) (lf 17046683715) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 15369576645) (lf 1876069) (lf 3408169)))) (node (node (node (node (lf 1089541) (lf 3211577) (lf 1089541) (lf 1089541)) (node (lf 1044931881915941000) (lf 126458870415456) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 118211393151111) (lf 1612345298024710182)) (node (node (lf 96217938911367) (lf 3187075) (lf 96217938911367) (lf 96217938911367)) (lf 132504104607913) (lf 14966972559) (lf 132507192058063)) (node (node (lf 120407060603027) (lf 105563719991326) (lf 120407060603027) (lf 120407060603027)) (lf 3825639465) (lf 1108007568553853078) (lf 958565)) (node (node (lf 123708011454609) (lf 15772057652) (lf 123708011454609) (lf 123708011454609)) (lf 140200551866527) (lf 140202833862871) (lf 9445881521099197104318))) (node (node (node (lf 4764803079) (lf 3162443) (lf 4764803079) (lf 4764803079)) (node (lf 4094009381) (lf 16108052592) (lf 4094009381) (lf 4094009381)) (lf 110514274869385) (lf 128108608430249)) (node (node (lf 14161191059) (lf 9663873040) (lf 14161191059) (lf 14161191059)) (lf 31339638579237) (lf 132506252353743) (lf 1657386792662171696)) (node (node (lf 103914654638229) (lf 12886237248) (lf 103914654638229) (lf 103914654638229)) (lf 12550824091) (lf 14967087323) (lf 16577650871)) (node (node (lf 99517413531813) (lf 139650191573046) (lf 99517413531813) (lf 99517413531813)) (lf 106115691323553) (lf 9371954918370892693662) (lf 1157563658807279808))) (node (node (node (lf 40133315338247) (lf 3178845) (lf 40133315338247) (lf 40133315338247)) (lf 7449485359) (lf 1794243) (lf 2056427)) (node (node (lf 1237015) (lf 12885426200) (lf 1237015) (lf 1237015)) (lf 9002857884217955877012) (lf 6107586579) (lf 9445818464107209818288)) (node (node (lf 105014166282383) (lf 1925283) (lf 105014166282383) (lf 105014166282383)) (lf 106115557138605) (lf 12839366271999406604316) (lf 17114816731)) (node (node (lf 56628540153895) (lf 14362894422) (lf 56628540153895) (lf 56628540153895)) (lf 811075) (lf 123709890896033) (lf 3375385))) (node (node (node (lf 42333143965709) (lf 3408231) (lf 42333143965709) (lf 42333143965709)) (lf 62125695672337) (lf 15906480325) (lf 139104127590573)) (node (node (lf 31337759301653) (lf 98966515908636) (lf 31337759301653) (lf 31337759301653)) (lf 1107989974220161190) (lf 134155184144532) (lf 2007267)) (node (node (lf 35736342732825) (lf 126455112319016) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956063) (lf 69825498701915) (lf 9445872513899808129212)) (node (node (lf 31338833174565) (lf 125357748158536) (lf 31338833174565) (lf 31338833174565)) (lf 13758931077) (lf 13134568224772871192612) (lf 3162411)))) (node (node (node (node (lf 4630814725) (lf 3440961) (lf 4630814725) (lf 4630814725)) (node (lf 1532077) (lf 138553498501216) (lf 1532077) (lf 1532077)) (lf 8486466154191170060422) (lf 131407143297191)) (node (node (lf 82208726765350394861289480) (lf 3416479) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1466419) (lf 62128917192783) (lf 132507191861423)) (node (node (lf 981871590655615122) (lf 123155906297886) (lf 981871590655615122) (lf 981871590655615122)) (lf 4362543129) (lf 53332287348761) (lf 7852564533)) (node (node (lf 303139) (lf 105565330604086) (lf 303139) (lf 303139)) (lf 140200551768223) (lf 140202833862815) (lf 141304359002337))) (node (node (node (lf 79187223900077411688054791) (lf 3293515) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 11879686285) (lf 17047576702) (lf 11879686285) (lf 11879686285)) (lf 8560226109437932765320) (lf 132506789159081)) (node (node (lf 7748434236364146507923) (lf 100065222246416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 93089501971846011145191444) (lf 132505178579145) (lf 132507192107217)) (node (node (lf 8117414157133615939724) (lf 13422362659) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723570860061) (lf 16846151899) (lf 7785349176)) (node (node (lf 125906229469349) (lf 117660629778496) (lf 125906229469349) (lf 125906229469349)) (lf 141300197728433) (lf 53332555800657) (lf 3293443))) (node (node (node (lf 40134926082057) (lf 3375457) (lf 40134926082057) (lf 40134926082057)) (lf 11879702695) (lf 5436448837) (lf 62129722662957)) (node (node (lf 47832447049751) (lf 14362001432) (lf 47832447049751) (lf 47832447049751)) (lf 34638441930775) (lf 14698602707) (lf 958563)) (node (node (lf 8191210140627843072142) (lf 16912769148) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 139101174472877) (lf 14832853149) (lf 14020088513050675347548)) (node (node (lf 96218610196615) (lf 15302418532) (lf 96218610196615) (lf 96218610196615)) (lf 1859779) (lf 1153045214564941984) (lf 3490073))) (node (node (node (lf 112710479126669) (lf 3539303) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446929) (lf 8707854109071898083468) (lf 9298240007368016167084)) (node (node (lf 84626873552489231146975240) (lf 13087506460) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 9076653868811560468630) (lf 12617996333166656897094) (lf 2023651)) (node (node (lf 53330676293661) (lf 138549740404776) (lf 53330676293661) (lf 53330676293661)) (lf 69823216607263) (lf 53332689936415) (lf 1720444884832075870)) (node (node (lf 10920688686960707141640) (lf 131954818023496) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 56630687899719) (lf 125909316706469) (lf 3326251))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x291e4df851d1381 0xbd617a870305f9 0xbf63ed889510c5 0xb3e16786fb05b1) (w 0x1e0a16cc2a705f1 0x292e1be8a498e8a 0xe161c2838f0459 0x21b2526c6e70f05)) (q (w 0x29464428a4f913e 0x1dde3bd86f50eed 0x1dee39785a70a1d 0x20c4529c8ab1091) (w 0x185c37682e694ab 0x1f243e5887b1026 0x75c282884d109e 0x22ac40547c987fe))) (q (q (w 0x292a52cc7d714af 0x227c44e4a5b8b02 0x183a430c86114bb 0x188a304c6090dee) (w 0x1e02307c7030e1a 0x6dc3404a5f8d12 0x139c23b82d7037e 0x23c0524a618e1e)) (q (w 0xe82047c45b010a 0xe863c887970e62 0x298e38087070f21 0x13c4334803307f5) (w 0x1c8c3a9877109da 0x2cc08e4a6589b6 0x294c3eb41338266 0xb92534c50114cf)))) (q (q (q (w 0x22bc40987830dd2 0x212c42787c70f96 0x29ae37785008f8f 0x29b62cd859108b5) (w 0x13be27b86f909dd 0x1c8c3b8870709e1 0x29be15082e489ef 0x29c639187510ee1)) (q (w 0x22a2539c72f0a25 0x29de44d8a759156 0x1d142c487630f06 0x1444380851694f3) (w 0x29ee2ca84090a23 0x13ca53ec6f305a5 0x2a060698a7f87e2 0x2212541c7070dea))) (q (q (w 0x2a1635a875f14ba 0x26644cd86691321 0x2a2637e8770950f 0x2a2e1c1838d0459) (w 0x1cf2546c5e90c25 0x1e843ba4a8f8e2a 0x227c40e4a918ea2 0x270c3348a709527)) (q (w 0x226441c4a959396 0x2a663a88774952f 0x2a6e395835b1521 0x2a7646b88ed11de) (w 0x22a454fc8ab10bd 0x1bc2551c5c91543 0x1dd2447c7cf111e 0x2a963cf875106ca))))) (q (q (q (q (w 0x14a402c8951009 0x222c4264aa78822 0x295c400484d90f6 0x2aa638c873c9003) (w 0x1cf2555c63d0c09 0x2a7c4244aad8a3a 0x189a557c4ff153f 0x2344207873303ca)) (q (w 0x235447288df11ba 0x219e43488669563 0xbe2559ca931005 0x18dc5584ab58e6e) (w 0x2ac647288dd11a2 0x1dfa55bc40f0a29 0x1b9c3bf4ab98e8a 0x1f2e3e588b29577))) (q (q (w 0x1e0255ec3e909d9 0x1d443b94abf8e8a 0x6fc513822c9583 0x1442561c1a7036e) (w 0xdd43c14ac58822 0x2b26371873c958f 0x226a565c79f1531 0x1c0c1694acd9156)) (q (w 0x2b46144822c959f 0x13ba569c3050e79 0xa5c1e64ad587d2 0x202e40582e295af) (w 0xafa56cc4c70bc9 0x220a15fc2c90dc6 0x2b6e43a82c99156 0x20fa56ec6690eed)))) (q (q (q (w 0x86422387fd10ba 0x194c34e822c95bf 0xbea570c34f06be 0xaac1694ae383c6) (w 0x33400a4ae5819a 0x2ba614b83c495cf 0xb3a575c4110029 0x1c5c39e4aed836e)) (q (w 0x2bc61ad877495df 0x1f043ff4af38e4a 0x136427847c18432 0x2bd639882f88fff) (w 0x2bde1c481e305e9 0xd6c0db83850789 0x2bee15782f895f3 0x2bf61b387250ee9))) (q (q (w 0x292a57fc7550459 0x2b4a580c5c71542 0x1c8c2784b038e32 0x11b42214b058ade) (w 0x8ec1164b078882 0x2c2e44f88029613 0x1452403c869100d 0x32c2774b0d8822)) (q (w 0x52587c3e90ada 0xc4c39e4b11855e 0x77417a4b138e32 0x2c5e1ca822c962b) (w 0x116a575c3db15d5 0x17543ba4b198962 0x69c0d482128bab 0x2c7632c87769637)))))) (q (q (q (q (q (w 0x21ac58fc8ab10e9 0x1c0438782fa9643 0x2c963a985469647 0x862593c5690bb5) (w 0x159456547fd8ffa 0xb244544b298e46 0x2cae3c286b90593 0x852596c2c90f01)) (q (w 0x1ac2597c63703ce 0x2c4417d4b318922 0x2c460f287350826 0x2cce29b847508b5) (w 0x151a59ac6fb0ee1 0x85a59bc4e3022e 0x1dd259cc289036e 0x29342804b3b8dfa))) (q (q (w 0x1f3c42488a9167b 0x212628e85c910be 0x243e48789190029 0x212248cc73705f5) (w 0xa5c10a48498af2 0x20144504b3f8c7e 0x2d0e44a88a09683 0x2b9a5a0cb410ec5)) (q (w 0x154c3b14ae781a6 0x2d1e29c8710968b 0x13c25a4c56d15a9 0xb8a599c4f31666) (w 0x97c1e14b4b86ea 0x2a4c44e4b4d84ca 0x225440f4a938756 0xfbc30547f18fe2)))) (q (q (q (w 0x154c5a082c0969f 0x525a0c71d068e 0x5cc4654b518162 0x212e44a884a96a7) (w 0x2d5e27f8b55915e 0x203a5acc7510f21 0x1ef2407c8af112a 0x1ef600087fb1126)) (q (w 0x181430582470d05 0xd4c1b2822c96b7 0xbe419a875a96bb 0x1d8a5afc2af0e22) (w 0x1d8a5b0c7c5113a 0x1b942fa4b6390c2 0x2d9e2bc84fe96cb 0x8b25b4c2a105c5))) (q (q (w 0x1e0a1aac35506d2 0x16042e483699542 0xaac05f4b6b86ee 0xe4c121822c96db) (w 0xa9c16c82d505a6 0x2dc6156871096df 0x204c5b9c869109d 0x2dde156822c96eb)) (q (w 0x1c425bcc7450ebd 0x1d143b14b7b8ea6 0x172e43085ca96fb 0x17125bfc381078d) (w 0x196c4d94aaf955e 0x2a4c3b14b819356 0xb0c55983aa9707 0x1224339845a9567))))) (q (q (q (q (w 0x2e161ed86d90da6 0x1b425b1cb630b89 0x1a145c3c6d90482 0x1d641164b898da2) (w 0x2dd65ba82e69717 0x50241ac8691069 0x1f343f041418182 0x2e3625685c88fc3)) (q (w 0xf123e7c7cf1015 0xf22405c26504be 0x1a125c7c26504be 0x2e4636986d908e2) (w 0x5725c9c49d0db1 0x119c3af41138226 0x7ac5bb82f8972b 0xa9c1684b978352))) (q (q (w 0x1fd63e687f49733 0x8b240ac7cd1029 0x1f344044b9b83c2 0x1ef63de82189013) (w 0x8625cec1c51731 0x1b942f947fb8ff6 0x20ee41d8446973f 0x8b25d0c34b0459)) (q (w 0x22221a8c36306a2 0x219643288899116 0x2e8e401889f0fb1 0x22325d2ca4f0fdd) (w 0x1f3641086bb0f9a 0x20ca5d3c24305a5 0x181a3eec7dd1116 0x36417448338cee)))) (q (q (q (w 0x6140bc88fa9753 0x2eb637487829757 0x1ee63dd87b90001 0xf0a3ddc37d1751) (w 0x222c3f94baf8712 0x9cc19e83c28fe7 0x213c3e5877e9763 0x213e5ba85028f97)) (q (w 0x14125bac38b0f25 0x195c5c54bb381ae 0x207c44a87da9717 0x1d443c947db8206) (w 0x2ede06d8914976b 0x525dcc3f90c15 0x137416b8bbb806a 0x2b9c27884ef0e1e))) (q (q (w 0x2efe088813c977b 0x227416186e90ec5 0xb0a3e2c7c51006 0x41a401c7df100e) (w 0xfe427748078fba 0x25c42bc89809783 0x137415787109787 0x32c08880be978b)) (q (w 0x267c0f28968978f 0x2f2e45587ec9793 0x144a5e6c65b0ebd 0xcdc3884bcf89b2) (w 0x2a5c42d43378672 0xd5c5d04339888e 0x2a5e121836c90b7 0x2e863bf82c90d6d))))))) (q (q (q (q (q (q (w 0x13ca3edc7db075d 0x13843884bd189b2 0x2f56455886a97a7 0x2f5e2c483770f05) (w 0x2f6616286ed0be9 0x2f6e36c84710da5 0x3c2596cb2d0d6d 0x14125eec011001a)) (q (w 0x148e29183ff0b12 0xf2c1e3828510b5 0xf34147838497bf 0x8ec1684be1878e) (w 0x2f8e12087730e12 0x148e2918a670201 0xb54533c03509e5 0x29f25f2c01515ce))) (q (q (w 0x1bcc1538b990062 0x2fa6344877e97cf 0x2fae086810f15bd 0x17e45eacbd51151) (w 0x158c2ac8b1897db 0x2c661f784ed087a 0xfbc0218ae709e5 0x190a5f7c72b1632)) (q (w 0x2fc621e8441098e 0x3c25f9c895115d 0xa725fac0050006 0xf2c1e38263047a) (w 0x2d0e5a1886e97ef 0x16542874bf98ec2 0x137c2c7850e97f7 0x2ffe270851497fb)))) (q (q (q (w 0x1452600c73701ca 0x301639b8c0389b2 0x1cdc1c585970f29 0xd6c51d885a980f) (w 0xd341ae822c9813 0x2b3656688749817 0x17a432d86150ec2 0x7341684c0d8e36)) (q (w 0xf32607c21f0552 0x1f740804c11832a 0x14417d41018862 0x124435747dd809e) (w 0x1a443498ade9827 0x295652a842e982b 0x221a60bc5eb0c45 0x185443c86b7112a))) (q (q (w 0x1d143448c0c910f 0x1a2432d88869833 0x162452548878bd2 0x17d452886b69837) (w 0x307e14383ca983b 0xf2c1e683871815 0x8b46058b7e9843 0x2dfe6108291050e)) (q (w 0x1792611c6e50c25 0x309e2b48c25897a 0x3072437c89510dd 0x221c38d865b03ee) (w 0x4ba60ec6890bd2 0x2fcc43c4c29821e 0x30ae165860c97e7 0xf1c1e682911515))))) (q (q (q (q (w 0x21ee445887a985b 0x51e0a38149025d 0x178a0a4c5990bc5 0x21d2617c4b70b2a) (w 0x2245f548759796 0x21c04487bc9797 0x5340a7810d0216 0x196c3b04c3182ca)) (q (w 0x21c644588709867 0xb54169832b152d 0x2a5e12f83ca9117 0xe1442d828f0799) (w 0x30d60cb8bdf071e 0x8b261bc70905a5 0xf341c083870522 0x7ac17b4c39878e))) (q (q (w 0x30f638a87389877 0x232c07380e117c9 0x148439c4be58b12 0x17e40fb8614987f) (w 0x22ac44a886b10f2 0x1a1c3bf88a9115e 0x3074475828704e2 0x23741f788e30bd2)) (q (w 0x1244658589187e 0x13b457383e101ce 0x234c46d88cf09e2 0x1bcc3a28715062e) (w 0x239439b88df0e02 0x23541c382f50e6a 0x18e434241f7861a 0x1ebc14386d90dae)))) (q (q (q (w 0x23a4343868911d6 0x31045f2877e9883 0x237444f84b1115a 0x1d8c22d8521113a) (w 0x15242b18559187a 0x23a446d88cf03ee 0x1c5418b88d3054e 0x1c0437988ed0e8a)) (q (w 0x1cd4472873711be 0xc3446a838705ea 0x14841f788dc83ef 0x13cc01a8c3d039a) (w 0x7a457382d517cb 0x1c0439b88df03ee 0x236c46781f50de6 0x234c18688d5054e))) (q (q (w 0x18620fbc8ed062e 0x73230cc77f09f6 0xf2c31c818f17ea 0x23ac3d784c70db2) (w 0x21dc45686190d12 0x148444e88dd113e 0x1c544678c3d0ec6 0x2eea30cc4f90e8a)) (q (w 0x227627884ef017a 0x1c4427985ff0bd9 0x18643ad88df09b2 0xb5444e85490ab2) (w 0x236c467872b15ce 0x23943be88ed11d2 0x17a41fe86168bff 0x7a412f85fe8c33)))))) (q (q (q (q (q (w 0xbdc0e981eb04d2 0xa9c0fa81f705b2 0xe1c1ab834b067a 0x235446788e910b6) (w 0xc5c469835b061a 0x3c40588b3283ef 0x1c1c2cd859f0b2e 0x7a43c987990dea)) (q (w 0x1e9c16c82f704d2 0xe1c0fb88ef0e62 0x23a446d88cf10b6 0x234c18688d5054e) (w 0x1ca45de41f7862e 0x23ac4778c1d11c6 0x1ebc3d385d911da 0x202c5a688e50f5a))) (q (q (w 0x236c46781eb03d2 0xc3446a831711a6 0x30fc5f788dc913b 0x23a446d88cf0e2a) (w 0x1eb42b287749667 0x13c59988ed169b 0x2e6446f8015039a 0x1cdc5f38a7d0162)) (q (w 0xbd437986fd0e02 0x86c1c3889d05ee 0xa9c46d88cf03ea 0xc5c469830d11aa) (w 0x2eee1c0822c913b 0xe0417a804f1665 0x23a446781c5045a 0x13f45f5814c977b)))) (q (q (q (w 0x1a1c30a861303aa 0x175c22d86d70902 0xf8427685630ab2 0x17d42fc87390cca) (w 0x225443587e510f2 0x22d445788ab1046 0x232c2c487831152 0xf140b0818f06e2)) (q (w 0x91c47587af079a 0x17a460e822f0476 0x23245de88e3039a 0x23b438a874501a2) (w 0xb4c46f81af169a 0x1bf438087371732 0x236c46781f50de6 0x233447488e711b2))) (q (q (w 0x234c18688d5054e 0x756001889d062e 0x21ac2fc83e10879 0x23ac46e88ab098e) (w 0x292460e8c3f1152 0x1dda5dec5e90e2e 0x23b43d68bef8aca 0x91c4718bbd183b)) (q (w 0x234c5cc81af038a 0x8b418688d5062e 0x1cac467889d11d2 0x10c46588df0b12) (w 0xdc41c4838101da 0x75417b82fb0fba 0x234c18688d5054e 0xf9401041d5862e))))) (q (q (q (q (w 0x30c45f5805900e6 0x53c45b808b0112 0x23640b08197029a 0x1d82010c8cd11ce) (w 0x196c0a6875f0256 0x1ebc45b88eb02ca 0x232401083cd0142 0x226c3e187e501a2)) (q (w 0x22a445a88ab1046 0x3042c487451492 0x238c60e80598e2e 0x71411d8247048a) (w 0x1cac5cc82d3035e 0x232c11688df045e 0x35c07680490086 0xbec1b883890702))) (q (q (w 0x754472873505ee 0x235415388e9119e 0x227418b88d3061a 0x1cc41c582f680e7) (w 0x2f9c5a88a7c83ab 0xf9615382f705ea 0x233c3798ae705a5 0xb4a53ec2a711b6)) (q (w 0x13e4078872b0162 0x2ef63958b9896a3 0x237c07280150386 0x8b453e82fb16a2) (w 0x1cc1f283890702 0x236c46781d511de 0xc3446a82a711d2 0x1ce44e831711a6)))) (q (q (q (w 0xf960cb828f0151 0x15d42c48bcf11bd 0x232c03982ed05de 0x23541c588ef0712) (w 0x1f7400a4a7d861a 0x145e2898517016e 0x17a45a8c3e10bf1 0x7b402888e517e2)) (q (w 0x233c29088dd15ce 0x2f9e471871711b6 0x7c400a861d16bd 0x145c3ee858f0a12) (w 0x2f9c284c8df180a 0x1fb443581ff00aa 0x292439c88a91156 0x74c46d81f50eba))) (q (q (w 0x6bc15382d311de 0x71447187170386 0x233c474822d1732 0x8b45cc8247183a) (w 0x29f439588cf11d2 0xe2c1c082ef05da 0x234c18688d506e2 0x7dc039889d062e)) (q (w 0x9401382ce83ff 0x145e3d38c0685df 0x187618b872b11a5 0x29f639a80b105b1) (w 0xf125afc1f1002a 0x8ec4758c058f5e 0x233c47181cd110e 0x307661f88dc980f)))))))) (q (q (q (q (q (q (q (w 0x23b438a8c071632 0x1cdc5a688ef11be 0xb6437e87010e62 0x134022805111ca) (w 0xb4c0188b5f03da 0x74c0ff861d1732 0xa9c0fb889d00e6 0xc5c18688d311aa)) (q (w 0x233c46d88e911ae 0x1dca039c32103ea 0x30f450841f78cd2 0x18761308b0883ff) (w 0xb4244ec0470c4d 0xb52584c6f70e1a 0x18aa58cc6f70e1a 0x11c42f24b5f8e66))) (q (q (w 0x18e426386d8980f 0x4c403a8bea9883 0x188a03ac165025e 0x163c2884c438e5a) (w 0x311e143885a988b 0x2a5e1c38a9705ed 0x2dd637a86f316e9 0x1ce2624c1ed05f5)) (q (w 0xe1c42d4c4b8e26 0x57a626c3cd0796 0xcac1d140918122 0x31461bb8a78989f) (w 0xb5258bc39b162d 0xbda629c7290392 0xe6c3c98c5584d2 0xbea62bc7310ea2)))) (q (q (q (w 0x316615382d904ca 0x316e37e8755045a 0x30ea62ec5e90c29 0x1cd416c4c3b8e6a) (w 0xb6462c8c4e98bf 0x1b5c33581cc989f 0x318e209844298c3 0x29ca5d3cba705a9)) (q (w 0xdc417a4c658b2e 0x1a2435b4c6783a6 0x31ae3958ba698d3 0x31b618e830d133d) (w 0xb62410c8231041 0x17a430b4c6f962e 0x31ce5aa850098e3 0xb4c62c8b6f189d))) (q (q (w 0x1cc46374c4f854e 0x1594123877698df 0xb441c08387045a 0x1eb4392835b078a) (w 0x17fa63bc2a718eb 0xbdc02681eb04d2 0xe1c4748c77054e 0x1cdc5f288de8bff)) (q (w 0x216c2ff8be58e02 0xb54169833d0696 0x31dc47682a7174e 0x31822ffc72b11d2) (w 0x165c2e98a6d17ea 0x23ac5ba879905aa 0xd5c42d827d04d2 0x31341e288b7031e))))) (q (q (q (q (w 0xe2c39881d5186a 0x7d42ff88ef0f4e 0xa9c47488db04e6 0xbdc0268ae68bff) (w 0xa9c46d885b070e 0x1644714a6d91d2 0x8b41178245038a 0x237c1b88381070e)) (q (w 0x12402182f71196 0x5402680e701da 0x236c53682d10062 0x31dc47680d7054e) (w 0x301202cc0b111d2 0x1a2413888eb10b6 0x227c43b8c5d0d0e 0x17a41f085f910da))) (q (q (w 0x2ccc46e88e317e2 0x1240278043187e 0xbc447288df15ce 0x1c0439a873705e6) (w 0x31dc476871511b6 0x1cac02c42f191d2 0x1e6202cc1f505e2 0x216c07882690b2e)) (q (w 0x31341e2804d031e 0x1e9c1c5873103aa 0x17fc058805911de 0x16615388e904e6) (w 0xa9c474827318e9 0x216c5f28c5885e3 0x23a45d382d505a6 0x1145f345ff854e)))) (q (q (q (w 0x22a4455886b15ce 0x236c2c48a490e72 0x7140e185090e2a 0x216c465822d05a2) (w 0x31641b883890702 0x23a446d82d905f6 0x23b42ff877d054e 0xbd40f48ae68387)) (q (w 0x236c42d8509870e 0x236c284486d91d2 0x22dc13e88ea8a13 0xf140cb87af14db) (w 0x30e2573c2730786 0x13f447580210f5e 0x17d430b88c90cb6 0x21ac3f2887901a2))) (q (q (w 0x22ac41188950f86 0x22a445a88af0bd2 0x714524873911c6 0x232c1168589045e) (w 0x2b9c1b883890702 0x237c43682d10a12 0x70c39a873711ca 0x7d439585ff0182)) (q (w 0x23b438a82a711d2 0xb62010c05905e2 0x23bc0e1c38b0e62 0x235c46a80590042) (w 0x7e40fd8321061a 0x2e2c3c9402180e6 0x13cc1f781cc80b3 0x2c842fc407385aa)))))) (q (q (q (q (q (w 0x3d400580f283f3 0x63c54583ca81e7 0x7ee02682f681eb 0x82178c89510f1) (w 0xc844674021863a 0x159427840218042 0xd7c1a7822c8a13 0x1f0e61e899a8bff)) (q (w 0xdba436c5891225 0x2ed243cc21b044a 0xbd244ac5ff04c6 0x1f92454c1d30712) (w 0xc344c147e59046 0xc8446948ab862e 0xff428a4ae7862e 0x860108ae69643))) (q (q (w 0x2e2a599c74517ad 0x2f963cc87950d3a 0x2f9e6268c471871 0x2fc61ab82910799) (w 0x30163b887050c19 0x2e2c11683970f29 0x1e5c37e8798986b 0x1e662c48a488f2f)) (q (w 0x1d6a158c1ab0561 0x194c358475b8cae 0x1aa632986a88d63 0x1ab2210c3db0841) (w 0x194c35546ad8ca6 0x10761ed841c8d57 0x106a2f6c3df0bd9 0xf641fd441b87b6)))) (q (q (q (w 0x7be0d481ee87f7 0x7c20f9c1a903e5 0xf6c20f41f18352 0x1abe32986ae883f) (w 0x1a0233ec6510cf9 0x194434146818ca2 0x19fe328867e8d07 0x732342c6510d09)) (q (w 0x69c0e541cd834e 0x73e0d381ce8397 0x2cc20e8c1a703a1 0x69c30e4b318ca6) (w 0x194e3298c128c3b 0x101a0edc1a103b5 0x67c0da440787a6 0xf9e1e883e6836b))) (q (q (w 0x2bda552c7251549 0x1945974af781ce 0x2d3e3938b4e965f 0x2ee2419c7211065) (w 0x1c846024bb98e4e 0x2f8e1b28be2980b 0x2e125cbc735172d 0x8a460742218442)) (q (w 0x299622b8a64970b 0x2c42530c65114c1 0xefc44a4b1187b6 0x303e3258c14912b) (w 0x2dba57cc1a715f1 0x3c0474b6f98b2 0x63df8000811f 0x2ba01fc7d1007d))))) (q (q (q (q (w 0x1fdc10c40af8faa 0x8663fc82188f7f 0x111a194c8190651 0x20e422347d1906e) (w 0x1fde41e84468fab 0x111a3fcc83f088d 0x210c23544479082 0x11ae422846a9033)) (q (w 0x14d241bc8530a69 0x2244378453590aa 0x206644f88188de3 0x1f7a41bc89f106d) (w 0x21a429a47df90d2 0x1f8e41187e28a6b 0xfa3e9c8230fa5 0x208c057403f9046))) (q (q (w 0xca64118328815f 0x1f423dfc8970f7d 0x226410c47d1912e 0x1f5644c87d48433) (w 0x1faa3f4c8930fd1 0x224c41347eb9126 0x209e449882e9047 0x20a23fbc8810fed)) (q (w 0x2174000482990ba 0x1fe642e87f88003 0x52228c4510029 0xf6400a43dd87ba) (w 0x20be49c801487b3 0x5241cc9e70029 0xf6c00a43cf879e 0xf7e1ef801487b7)))) (q (q (q (w 0x52225c44b0029 0x25b400a445788ae 0x20fe4ef8014907b 0x52420c9d30029) (w 0x27b400a48439376 0x214e4f88014908b 0x5242ac9e90029 0x268c00a485d93ae)) (q (w 0x22064f1801490d3 0x52448c8db0029 0x262400a489393b6 0x5647f8014912f) (w 0x116a009c01308b5 0x2422d4899927a 0x3e007845a8013 0x17b222dc9571131))) (q (q (w 0x67441745ed835a 0x20e64aa8838905f 0xf7a1e7c93b079d 0x24ac41e43df835a) (w 0x20fe4a6883e907b 0x210a420c9411081 0x257c4224843926e 0x214e4b18852908b)) (q (w 0x217242ac95b10a9 0x24cc434485d928a 0x22064a8888090d3 0x224a448c8cf1121) (w 0x24bc44b48939292 0x564798014912f 0xbd244cc72517c5 0x1134532489f972e))))))) (q (q (q (q (q (q (w 0x23ce37c8a6091b7 0x225247fc17316d5 0xc04748958762 0x24e60d88bd8811f) (w 0x24f6007800907b9 0x254626e8a630d36 0x19bc4a8859b1279 0x13dc26e84db0ca2)) (q (w 0x24f6391856509e2 0x13bc26e83f107b9 0x2546391856509e2 0x131c31c83ef0889) (w 0x131c1f9844492af 0x1c6c619496d8c72 0x268e39a86269313 0x205417249bb83ca))) (q (q (w 0x3a4ebc8b513a7 0x1dd24edc5910b36 0x278e34089df8496 0x13bc4f3c4770e0e) (w 0x159427b872309e2 0x2624095875e93d3 0x22b43f28a5d029a 0x16241be8c1b116a)) (q (w 0xb4a4f6c65b0e8a 0x1c243ac8ba706da 0x2986182873a93e3 0x29960df82ab05a9) (w 0x1cea5b5cb1715e9 0x18fc2214b978626 0xffc4c94bd9898e 0x1a543694be39316)))) (q (q (q (w 0x128c40c4c138c6a 0x19942aa83e300ee 0x266434489928947 0xddc1b989b69033) (w 0x3056184873a86e7 0xa9c619c1bd05a9 0x1bd44f84c478e4a 0x2c8c0f183dc93e3)) (q (w 0x278e4f187709647 0x313638a87171455 0x166c630c4b70bb5 0x1c5c38c899098eb) (w 0x13b423b89e298ef 0x1c8c538875118f3 0x1c6c4f64c7b8aca 0x5345e5814e93db))) (q (q (w 0x2e2a045c14f0116 0x1e4c311866d03c2 0x17ac39686951826 0xe3c1e54bcb8c76) (w 0x2eea44ac5ff112a 0xf341e38285051e 0x31fe1c383ca98fb 0x320663e85ff050a)) (q (w 0x28244ac895078d 0xb42641c26104d6 0x2e141548c858062 0x209641283e6970b) (w 0x29742fa86e50ebd 0x1a02643c71b149e 0x1dd4168847b048e 0x322637e87030ee6))))) (q (q (q (q (w 0x1ddc3ba824115fd 0x322e3a8879495ff 0xb4c01882470399 0x1ddc3ba870905a2) (w 0xaa45c282d2991b 0xa3c142822c970b 0x323e3838514851f 0xeba648c1d718b9)) (q (w 0x38c05f4c9384f6 0x4441558c9589c2 0xe2417c40c98192 0x44639b82a701d6) (w 0x322a64bc161078d 0xe4448a4c998e5e 0xe2c4934c9b936e 0xb9264dcc9b0712))) (q (q (w 0x1d543ba4c9d8dde 0x3286046815e993f 0x185a23cc4790109 0x34c1e74ca383ae) (w 0x103421e4ca5819a 0x32a62958740994f 0x1dea655c0d109e1 0x15ac55e4cad8812)) (q (w 0x32c606984f0995f 0x2400780131085 0x32d637482e29967 0x28fc004800f10a5) (w 0x32e63d08c8a996f 0x184a65dc6590d69 0x28265ec5e90d12 0x41a65fc08d00fa)))) (q (q (q (w 0x3b44294cc180be 0x2b160748ac49987 0x331645a87e50299 0x2622663c65b0be5) (w 0xe2c3d84cc98e8a 0x2c32665c3cd0786 0x1d243b14b0d81d2 0x1cac5404ccd867e)) (q (w 0x95412b87809503 0x33463d08ac0999f 0x12be25787d1108d 0x211e399840f0a1d) (w 0x2d62669c2a705a5 0xe746454cd58f3a 0x193632685f499af 0xe2c1e2835717c9))) (q (q (w 0x3944224cd98f4a 0x67c1004cdb81da 0xec30b4cdd8342 0x95c1298c5c8077) (w 0xd6c1ac890884af 0x1c941ad8cd299bf 0xe601c803a99c3 0x17ca01dc6950db1)) (q (w 0xd6c5cc4ce38bd2 0xe2c1e24ce58e4a 0x267c3d589b299cf 0x1c243ba4ce9936a) (w 0x33ae392835b05ae 0x33b63ce87a11395 0x1882677c6950f2d 0x136427a4cf1881e)))))) (q (q (q (q (q (w 0x1936324864c99e7 0x33d639584d91955 0xf6267bcb9f0ec1 0x19c40e64cf9806a) (w 0x4c007883e99f7 0x136455b4cfd8012 0x340639b82d899ff 0x3022681c0d31089)) (q (w 0x1e0a604c35b12be 0x69c67c4d0586e2 0x32ce4e48cb299f3 0xb9a3a6c74d0f01) (w 0x11d42b94d0781b2 0x1a6c5ac4d0989e6 0xd943388ac09a17 0x1e7454c4d0d8e4a))) (q (q (w 0x4c1ed4a998e4a 0x344624e84429a1f 0x344e34c81eb0c45 0x2f9268ac79d1a19) (w 0x1cc41c58cd90522 0x3c42e4cd98f4a 0x345e50680130012 0xf1268cc3870789)) (q (w 0x1fc41014d1b8712 0x2e9c0394203875a 0x2a0439582ab019a 0x1044076851480e7) (w 0x2fcc3c247f18e6e 0xb943748ac69a3b 0x2f9268fca5714ea 0x1625f2c7a5070a)))) (q (q (q (w 0x1e941488287070a 0xd640688cd280b3 0x29d43c14d218e56 0x1d7c5a185f29a47) (w 0x349638d866508be 0x349e14d818b0791 0x17a464884870c2d 0x1a545ed4d2983ae)) (q (w 0x1e9434a80590c66 0x34b626c88469a57 0x34be06b83fd0a21 0x3640838a590f75) (w 0x18cc20784428f77 0x13cc23a83fa9a63 0x140668d3389e2 0x2a4e5498b7c9a6b))) (q (q (w 0x1dca5bec7550ee5 0x34de1168b5d0ce2 0x34e6287804f01dd 0x1d145b14d3b8a26) (w 0x3c67c4d3d8b02 0x11d400483fa9a7f 0x18826a0c4f109e6 0x21fa6a1c7910e0a)) (q (w 0xd0c5c14d45902a 0x29641744b838aa6 0x15dc41d42e9820e 0x1f3c3f645778afa) (w 0x33745d285f88f9f 0x32da52cc19f034a 0x8b251fca3f0026 0xb425d2c291050e))))) (q (q (q (q (w 0xe1265bc1ab034e 0x6441e64d0d9a1a 0x34406980149a8f 0x10242088d0e9a93) (w 0x4c00788549a1f 0x3341ed4d4b946e 0x353e26c8a809a9b 0x143a1f6c3ed0889)) (q (w 0x35226a8c4090b52 0x2dec22d4d49819a 0x2dee1ef83db0356 0x110a68fc3751a3d) (w 0x17b26a9c0630996 0xa421d45ed8caa 0x3342794d558886 0x321664282d29aaf))) (q (q (w 0x104421a8d5707b5 0x1ab221acd4f09b2 0x32645ac8d5984da 0x356e021843c9933) (w 0x1442539cd3914e5 0xf7269cc41101da 0x2a843bf4d5d89c2 0x12742e34aa18b8a)) (q (w 0x358634d8b889abf 0x358e337856b14e1 0x3596068835105a5 0x24726b3c4e905ad) (w 0x33ec1684d6981b2 0x1bf43818773190a 0x35ae24686ae99f7 0x1c6c1f186650be5)))) (q (q (q (w 0x35b623b83fa87c7 0xbda203c03d080d 0x16842874d6f83ba 0x35ce248841c9ae3) (w 0x35d628f857b16c5 0x1ce26bbc3ef0399 0x147439c4d798dc2 0x35f61f784f29af7)) (q (w 0x35e26bfc0db11a1 0x22a44884d818a3a 0x1b7c06b8d7f0c2a 0xbc46c087390a02) (w 0x1cc45e1851d1096 0x212e39a897709f2 0x1674454c4b10bc5 0x27b606f89ec9aff))) (q (q (w 0x2cb26c0c48f0841 0x2ed2596c65b0e8a 0x17442ea4d838e62 0x36163d487708bab) (w 0x1dc26c3c56509dd 0x1cc444a4d898cd2 0x2e9463f48958716 0x30e661c834f0bfe)) (q (w 0x162624c7351891 0x107202cc72d0d2a 0x144c28a8595008e 0x2276022889c9b17) (w 0x171a6c6cc3d12fd 0x2a7c280486190c2 0x1ce26c7c5c5153f 0x364e28e8d918e32))))))))) (q (q (q (q (q (q (q (q (w 0x17fc1e286c119a1 0xbd26cacbb50d3a 0x2d844564d9783d2 0x154c1a38a490e8a) (w 0x11a6234813096c3 0x2d8a6ccc68918b9 0x187c0f84d9b8dce 0x2ed26cec05104d2)) (q (w 0x1eac61c4d9f8f42 0x1aee25686ba9873 0xbbe02182ef1079 0x1454289848f0839) (w 0x368e34487849b43 0x36965f88385078d 0x1d9a67dccfb1911 0x149c61e4da79686))) (q (q (w 0x35de1f88d769b53 0x1d9a6d5cb190c15 0x2e9c0e645cb8b96 0x19dc3bc4dad85aa) (w 0x1ce436e87829b5f 0x36ce1ad8d8c9b63 0x36d633681c50c0d 0x1ce26dbc6dd0e71)) (q (w 0x36ee4ba8db98e2e 0x35d262ac26d18a9 0x147c6c786e10dce 0x39407089711222) (w 0x35dc2774d7581ae 0x34c066883c9b7b 0x370618f88d09b7f 0xa726e1c31912c9)))) (q (q (q (w 0xf141318241051e 0x3716495897b1b3e 0x14126e3c49d0dad 0xc3c4b34dc987fe) (w 0x259469089669b97 0x37364688319061e 0x7c26e7c55311ea 0x1c6c39c4dd1809a)) (q (w 0xcf46ba883c9ba7 0x23d46698c5302f2 0xa9c3948dcd1b7e 0xc644b2830f12ce) (w 0x25a46e7804d11a2 0x70c15381d51b82 0xc64187896512ce 0x25a44688dd312ea))) (q (q (w 0x14ac4684d759b82 0xd842b78a909bab 0x4e429b811e9baf 0x37140aa833b0162) (w 0x33846688c8b1b2a 0x1cc40e182a7112a 0x1c941ad8a9b0716 0xc64187896512ce)) (q (w 0x35d44bf87a10ea2 0x2344495897b1baa 0x20f244acdc112d2 0xbe417b80b1009a) (w 0x171442588629aeb 0x25c44bb85490d12 0x1bf439b87350eea 0x26042958c971aea))))) (q (q (q (q (w 0x37044b48ce1112a 0x259c1538725190a 0x234418c8965061e 0x1d0c1b485c490c7) (w 0x91c3bb87730a92 0xe04488822d02de 0x25ec1b88389070e 0x7dc4be4c979256)) (q (w 0x35d443186fd19f6 0x22544c0852b192e 0x37044b48ce519c2 0x259c1538725190a) (w 0x234418c8965061e 0x22bc6db877e90c7 0x25c44bb86891096 0xa9c6ba87370e6a))) (q (q (w 0x8b40e28dba9097 0x25f442583870702 0x339464288630f56 0x24ac4bd872519c2) (w 0x26042958dc112d2 0xc3c4b382a7112a 0x3634468831912ca 0x2d8a425c8d10a56)) (q (w 0x1d1438a8dcf02f2 0xd6c1ac897f11ea 0x14ac4b2884b067a 0x37044b488d10632) (w 0x184a425c8951302 0x1c6c6634863909a 0x213430b48958bd2 0xb2616486b492ef)))) (q (q (q (w 0x13b25b1c68917d2 0xc7c4b44c9789b2 0x1e5462a8b8a998f 0x23426c6cb170f2e) (w 0x16044884dbb998e 0x37061c583891302 0x2f0c2c081111221 0x14ac6254bc39302)) (q (w 0x14ac6d94dc591a2 0x234418c89651b76 0x32146ba8cd29b9f 0x373c6e28d75854e) (w 0x259c6e08bc30e62 0x36ec18c830f12ca 0x13b2425c8d11096 0x3b441e4bc387de))) (q (q (w 0x25bc68080e51a9e 0x36cc292852d12e2 0x23441878967070e 0x36ce495897b10b6) (w 0x372c1c587311ae9 0x36ee6d9872b11a2 0x7c26e0c3810c39 0x373e17a8dc584be)) (q (w 0x372c6e0cdc11731 0x23444bd83c7079a 0x23426eacdb30e56 0x131c36d4dcb9b96) (w 0x13643ee850e9bb3 0x15d42c489710e6e 0x25bc26c87f09bb7 0x30f4292852d12e2)))))) (q (q (q (q (q (w 0x8b41238bef12fe 0x334c1c383811b7e 0x24ac4bd8dcb1732 0x25cc6d9872b11a2) (w 0xbbc17a4dcb9096 0x1034116843d1016 0x175c08f800f0676 0x2f0c6bb85590ac6)) (q (w 0x7344b88c3f12de 0x33437e87010e6e 0x35d4642823b1b7e 0x259c1538b9919a6) (w 0x24ac4bd830f0e2a 0x63c0ca872b11a2 0xf1442589731baa 0x2cea177cdb31b96))) (q (q (w 0x259c4bf8d750aca 0x23446e5830f05de 0x36cc395884b12e6 0x2cee292873885df) (w 0x25fc38a873712e2 0xbbc18789670f5a 0x372e468884b12e6 0x3e4095c12b0299)) (q (w 0x297461e8c870ec2 0x22d4456865b0fca 0x376c0e28a4912ea 0xe04488822d02c6) (w 0x35d41b883870712 0x334c0d78dbf1b96 0x259c47a82a71732 0x1d1438a830f1b9a)))) (q (q (q (w 0x1eb43d7897f12fa 0x36cc6dd898105de 0x2344495897b0e56 0x2fa207cc84b12e6) (w 0x2fcc3c042ef96aa 0x23d60cb8c809097 0x3e646880f91b85 0x300a1b1c3631739)) (q (w 0x3e4663491181da 0x17a42fa40f991a2 0x12c46ad8a7a9257 0x15642748563001e) (w 0x68c17149678822 0x37428142e38342 0x2d56187873c8a07 0x2eea640c3190e79))) (q (q (w 0x1c425ddc3c51a32 0xdd44f74cc78bd6 0x13b401984f09aeb 0xb4c1558cf89b67) (w 0x3140814dbb859e 0x35d66ba89b89b87 0x363a6e5c69d0f2d 0x1d026e6c57b02d2)) (q (w 0x131c2ed4dd5861e 0x37762928b549bb7 0x261c530c71914c1 0x33c1f884ee9bbf) (w 0x144c37984f09bc3 0x37961878a8e9bc7 0x14ac6f3cdd51341 0x14ac39e49d993b2))))) (q (q (q (q (w 0x1d026f5c7191bd3 0xc2439f4ded8612 0x1c5c39d4def8e2e 0x37ce38a8c149be3) (w 0x1a846fac40b0c41 0x6fc1674df78e5a 0x1cb434a87909bf3 0x37f654789ea9bf7)) (q (w 0x17726ffc7130e75 0x1cf2700c5950962 0x166c3cb4e038a42 0x4c00483ce9c0b) (w 0x1c542b289ea9c0f 0x29963948a649c13 0x1c5c705c30d0e7d 0xf441e9842e9c1b))) (q (q (w 0x383e3998514885f 0x1dda708c2470395 0x1ccc55b4e1386c2 0xf5c1e98ca2956f) (w 0x328e1b0877487af 0xb3c15581bd079d 0x35f44e843cf85a6 0xc3c39d4e158a5a)) (q (w 0x385426c89d49c2f 0x16b43cb4e158a4a 0x15bc3bc4e198d36 0x385c46c4e1b8e46) (w 0xd7c3b94e1d9342 0x19dc39087511c3f 0x388e38a873a9c43 0x14943a04e25861e)))) (q (q (q (w 0x2142714c30f1c4f 0x140c06e86e313a6 0x37524e9c5251bba 0x1c8c2844e2b8a56) (w 0x12e625c85e29c5b 0x1452717c80910e5 0xb92718c513091e 0x38ce15080d90606)) (q (w 0x38d6278847509e5 0xeb2684cd0909e1 0x2fcc3094e3784f2 0x38e62b184ee97e7) (w 0x38ee287804f0a25 0x144271ec4770d01 0x146271fc0e9082e 0x19a43034e4181d2))) (q (q (w 0x391602685149c87 0x29462f98a510d69 0xfea6b5cd6b0885 0x41a723c6690cde) (w 0x35643ca4e4980ba 0x1c545564d598f22 0x392e28e8740955b 0xb926bec7271af9)) (q (w 0x1c8c6574ac99592 0x1462727c4d91c9b 0x12cc2224417882e 0x394e29387409ca3) (w 0x14ee2a1853b09e1 0x2b4a2a1c52b16a9 0x274a569c7190a56 0x36224e9c3d507a6))))))) (q (q (q (q (q (q (w 0x35d44e94d898e42 0x274e18787ad0f3e 0x38ea6bac7190e75 0x1dda72ac6fd0e0e) (w 0x1b7439d4c07980e 0xc241ba8a5f1caf 0x396e0bb83aa9cb3 0xb0a72ec5991589)) (q (w 0x1c547054e5f8542 0x398e296873c9cc3 0x1d02732c2970db5 0x11c1ee4e678a5a) (w 0x2d3c013843b09ba 0x131c4ab83ef1786 0xc3c49d8e6713a2 0x39a639489a111b2))) (q (q (w 0x2754735c4d91785 0x39b6296852513a2 0x37f2737c3ef09dd 0x39b427685fd1b0a) (w 0x1c1438588d9061e 0x17f639489a11cd2 0x2744217805f11b1 0x37f629688d8885f)) (q (w 0xf5c43e8835085e 0x18ec4f089d112d6 0x26842fe862d0c72 0x10be2cb85da87af) (w 0x17f64ee87171c39 0x382c4b543d787ae 0x277626e84f0906b 0x1cfa4f0c30f11b1)))) (q (q (q (w 0x26844f083d71c12 0x381e0078e069c3b 0x1b6c36c847b092a 0x2df2734c53713ca) (w 0x39a42f14b7d8cd2 0x381e4f28e069cd3 0xc34736ce090e75 0x25ae1eb89a112d6)) (q (w 0x39a2738cdfd13a1 0x39b2734c7af052e 0x18fc73489b90612 0x2a4a734ce71098e) (w 0x1a6c1a189ef06ea 0x27ac5c48e0711fa 0x15942ac85670ac6 0xf3a4f7c54913ca))) (q (q (w 0x2f6421d806509d2 0x26e434f849110b6 0x158c4f78b891c0e 0x18fc2b2872b0ab2) (w 0x58470489e51276 0x39a44f085d90bae 0x26841eb8e1d12d6 0x23621e7ce1d1ce2)) (q (w 0x10ec0238ca51c2a 0x131c394895707de 0xf3c6fe89d10c72 0x18f441a43cf9c3a) (w 0x176626e8d7c87af 0x13b241ac5eb0c15 0x2bc249dc4d912ce 0x13b44dc89d30e0e))))) (q (q (q (q (w 0x1c54704817713d6 0x21443f0873d0206 0x275429280dd0a06 0x329406888fd1276) (w 0xf544f283d30182 0xf5c5ad43d3861e 0x361c70485630e16 0xf4c70a84ef1afa)) (q (w 0x279439488d907de 0x2c921e7c3cf1342 0xf3c2fe43d38b1e 0x27442968de6879f) (w 0x1eb457843cf879e 0xf3e1e788d887ab 0x375a0fbc72103ed 0x1d5c2a343d78e46))) (q (q (w 0x12343cb45fd8b22 0x38ec1ed48518916 0x26841e78dde91fb 0x24ee3838770879f) (w 0x1c8c236847109da 0x1ccc207862892cf 0x2686125868292d7 0x1b624dccaa30f09)) (q (w 0xf3c4ec49d18966 0x18e41f7843a879f 0x1b4a4e9c4090966 0xf3c46c49d98d3e) (w 0x2786245843c879f 0x1b5a4f2c41d0a1d 0x149c39c49eb90a2 0x2a4e1828e2293df)))) (q (q (q (w 0x144a592c37105fd 0x149c6c84b8989be 0x375e3858604994b 0x1c2c3058e110c09) (w 0x131c2224ddf8df2 0x37f628e8b129bcf 0x1cea703c0210e75 0x384638c8e09862e)) (q (w 0x36c65b988b31b61 0xbfa70ac7a915b9 0x1e743b84e1d8e6e 0x39a639087510cd2) (w 0xbe2736c7171af5 0x1c5c61f4e718e1e 0x159439184ec9ce7 0x15943cf8a709ceb))) (q (q (w 0x39e60f282fa9cef 0x1d0273dc44d0b69 0x1cdc5e74e7d863a 0x3a0618b87409cff) (w 0x3a0e153872905a9 0x2fa685c59b1a15 0x3a0a08bc4e3022e 0xc843a04e85837e)) (q (w 0x3a2618c8aa89d0f 0x1cf2745c0650425 0xc7c3a04e8d8642 0x112425b8d609d1f) (w 0x29ac1734d618f46 0x144c20c8d5c9d23 0x1aba6aec7330a22 0xaa41684e9384c6)))))) (q (q (q (q (q (w 0xa045684e95837e 0x3a5e39a82f695a3 0x111424880470841 0x1cb43104e998876) (w 0x1894399841a9d37 0x1ccc67f4e9d8c46 0x2dc639a8b7099ff 0x3a7e34a872d0c51)) (q (w 0x23ea750c0350395 0x17ac4dd4ea386ce 0x2d4e0c28b529d4b 0x2242753c6e305c9) (w 0x23a4004800f0026 0x13740668b6c9d53 0x156c26f83d296db 0x48e199812287a7))) (q (q (w 0x3aae25884bd001d 0x1be43838c2b0ef1 0x2c5c6c14c2b8e16 0x37453582e49b07) (w 0x8b2172ca5314ae 0x1dd43b8824b0656 0x28dc0048d4a9d5b 0x352e0b18dc2946f)) (q (w 0x8e01680230419 0x370e01880250419 0x35c2735c7271cd5 0x2d126b8c72f09be) (w 0x1cf25a2c745068e 0x18c47524eaf863e 0x1c141b087729d4b 0x158c55e4eb18dee)))) (q (q (q (w 0x3ad638586f71d67 0x170254bc709152d 0x1b745eb4eb790be 0x2f5e5b988b30e7a) (w 0x3ae628086e10e79 0x1624292831f17ae 0x3aee11e820c97af 0x20ba75ec3871add)) (q (w 0x10d46a78c011222 0x1ce429289430e6e 0x23343958715033a 0x1cac0698c329d7f) (w 0x2b8e0768ae29867 0x24fc760c52d0e71 0x3afe38a88cd1d7e 0x3002761c3210e75))) (q (q (w 0x20ba21ac72b086a 0x20ba21ac4350fe2 0x36e44a54ec583c6 0x3b2629587389d8f) (w 0x6fc4a58717119a 0x3b2e75f895d19ca 0x2332766c52b1199 0x3b2c49a8ecd1d1e)) (q (w 0x3b2c74389289d97 0x2eea765c8cd0a56 0x254c0ce81b70416 0x3b2c4a387ad06b6) (w 0x2eee75f895d19ca 0x1c5c4a5860117dd 0x2eec49480210e76 0x25741ad87ad19ca))))) (q (q (q (q (w 0x2eee76589471d7e 0x250c26c8d4f0869 0x23342968525127e 0x233221ac19d0e82) (w 0x2eec49a8435063e 0x2eee619882e886b 0xa9c17d81e3019a 0x6f401282129d7f)) (q (w 0x24d45eb89609d97 0xb2c0db8dc1162e 0x84c10a890d059a 0x3b402180e71286) (w 0x6741768ecb105e 0x35c466843512a6 0x1345dd42cd8162 0x3afc05882cd05ee))) (q (q (w 0x6fc76342cd854e 0x3b2c41780430426 0x149421a80b105e6 0x233416687371286) (w 0x370638b8b3a85e7 0x23340df8ebf9296 0x3b1e16687371286 0x216c765c3871629)) (q (w 0x254c0ce8ec705a2 0xbcc16686f3054e 0x2d74547895c9d8f 0x250c2928953033a) (w 0x24d4466831f0e6e 0xb3437982d11d8e 0x9841074ecf854e 0x10d476781dd05ea)))) (q (q (q (w 0x36c5eb42f385e6 0x3b3e577894a97af 0x24d418f82f3037e 0x1cdc4a185251d8e) (w 0x3b3a166c8cd059a 0x149418f82cd1d0a 0x2e407842f3919a 0x6f41074ec783c6)) (q (w 0xbdc0728261105e 0x2b8c21a81dd18b2 0x2eea767c2a70e6e 0xa9c39b8ae301ca) (w 0x30ca5ddc2f31286 0x31ac1164ed1854e 0x20bc27080bf0666 0x3b3c5dd82d91da2))) (q (q (w 0xbcc4a1873715c6 0xb341538953033a 0xbdc05c8ec485e7 0x8b41c0833b05b2) (w 0x1bcc37a81bd036e 0x67442d82d3059e 0x24d416682a712a6 0x3afc4a142f385e6)) (q (w 0xb3474282f31d9e 0x149461e42cd919a 0x3946a7882e85e7 0x149449f894301da) (w 0x7ac60b43338a5a 0x24a419088cc9777 0x2aec2804c17859a 0x31ae2c78d0e9577)))))))) (q (q (q (q (q (q (q (w 0x253a60bcc170e81 0x6841fe840f18e2 0x110c1f081f91d7f 0x1c5c0d2819f088a) (w 0x1324766894683f3 0x3372762c43503f2 0x30041908ebf10ea 0x18c034882f119a)) (q (w 0xb344948ec500aa 0x13643f8806e90eb 0x110266ec2cd1a9e 0x12f46a78bcf18d6) (w 0x16c52c894707c2 0x2334190852b0666 0x21d445d8cdd03f2 0x254c0ce894b0e2e))) (q (q (w 0x1cdc1668929086a 0x2f0c2e68444833b 0x251c26c8bcf07de 0x1cdc21a852b0666) (w 0x7e6466819d0e52 0x138460084371aad 0x33740318069105e 0x6760ce872903f2)) (q (w 0x67449f852d1199 0x250c29288cc833b 0x322a0cecc17033a 0x25841b8872f0b2e) (w 0x68c0d08b4b05c6 0x21ec30a41f98612 0x1c3c16a42cd9022 0x15a4340877285c7)))) (q (q (q (w 0x24fc2ba8d2c8667 0x14b44a78ac71286 0x1d0472c86dd0a4a 0x2d2c40a88b50e76) (w 0x25840d081a3061e 0x1eb43cf8959126a 0x23340ce89310f52 0xb9c06e8942886b)) (q (w 0xc3c0d181a103f2 0x39d438b8b5083f3 0x24fc73584d91296 0x1d04292852d1286) (w 0x7e44068a4f0aca 0xc3c21a81a5033e 0x7e60ce8931119a 0x167440a8d071219))) (q (q (w 0x3aac00788730bb6 0xf844a5882f0bee 0x39d45e18caf019a 0x1c1c3a98a830a12) (w 0x15945f78af10cb2 0x67c4a981a30342 0xc3c21a8725034a 0xd6c0ce8931119a)) (q (w 0x24fa0cfc1f9126a 0x2334187819f1cce 0x20ca0cfc19d1262 0x13646be41a1838a) (w 0x1a543968bb48347 0x24c418788cc834b 0x32a446641f9833a 0x67e0fc819f128e))))) (q (q (q (q (w 0x83a0fcc5eb19e1 0x347430a4435836e 0x173640787808a13 0x1e522fbc57517d1) (w 0x149439e480f8e5a 0x1ce26e8072905f 0x21d631284891d39 0x22ee394834b1d29)) (q (w 0x1c540ce8e171261 0x307a0cec19f12ba 0x36945f8885b070a 0x6760ce88cc833f) (w 0x243631184910835 0x24a639383ef09e9 0x189a498c69b13a1 0x85a49ac1e70826))) (q (q (w 0xc64466493f8372 0x250e19e8b1c919b 0x251e0ce8d751259 0x17924a5c69d0bfd) (w 0xddc1d5494f8916 0x256639a8bba92a7 0x67449688cd128d 0x23361c382f4833b)) (q (w 0x37aa496c3191ae9 0x15a460349478632 0x258626c8e2c92bb 0x38824e8c3131ae9) (w 0x1e740d24a598f42 0x2b1e3d18c74834b 0x2f0a1b1c72906c5 0x11bc4b34af18e4e)))) (q (q (q (w 0x2c763908b7c92cf 0xf52488c7371221 0x1cac65843d58e4a 0x2b8e39b8ae29697) (w 0x236a5bec7291d29 0x1d444f848db8aba 0x2eee3958d3493e3 0x3582039c01100e5)) (q (w 0x1c745a24bc388aa 0x2be63d08af8968b 0x31ea49ec7a31279 0x1bcc6444c078f3e) (w 0x2e0e0bf8b82982f 0x349260fc72d1a55 0x1cac6b2446188c2 0x31d63978c9898d7))) (q (q (w 0x323263dc6f319f5 0x1e940cf4c898e4a 0x32363d28d0c833f 0x24e247ac7ad11e9) (w 0x1c9469b49398e3e 0x32be38d8cf69933 0x3652658c7311b19 0x114c2db4cdd8f42)) (q (w 0x1bfc31445b38b66 0xc7407c45b78c4a 0x18a626e8bba8c4b 0x2d825ddc44f183d) (w 0x2c45ff4b618e3a 0x307e0db8ce497ff 0x2bf2678c0131a7d 0x15bc0688367186e)))))) (q (q (q (q (q (w 0xe43de4afd8e46 0xb0412a8327015a 0x2da417381fd058a 0xa8440a87f51012) (w 0xb0212ac19d03ae 0x202412a81fd0466 0x9560eb82a10fea 0x95c12e87cf03f9)) (q (w 0x23decc9103ae 0xb9c00e8039015a 0x293c52b82c50bf2 0x1c7c3f787ed1616) (w 0x17a416d83cf0542 0x760ce81d70362 0x202412a80190589 0x6616d83cf0542))) (q (q (w 0x6c214846707cd 0x6443985f90bea 0x1ff4414801d0402 0x17a40eb86170e3e) (w 0x192c0d882a10f7a 0x1bc200dc19d1922 0xf9a00ec74f09ae 0x119c01cc83b1046)) (q (w 0x743dc8824815b 0x119c11a801b015a 0x21cc2fc85f50852 0xb6c1e7871f0032) (w 0x7f4648864b1a52 0x75c30b8201006e 0x2d6200cc19d0bd2 0xa4c36d401b8f3e)))) (q (q (q (w 0x11dc3bb401d8ce2 0x295c5298e90806f 0x7f63988cd6815b 0x41211ac3ff0c25) (w 0xa4e187825581ba 0x203a214c32111c5 0x33f2378c7510f42 0x1cc4388474f944e)) (q (w 0x1dda3dec7510f73 0x17923e7c67106ca 0x1ebc2638567032a 0x1fd60698d4c8fdb) (w 0x1494706480f89e2 0x20961fd84f49047 0x284a414c71b187d 0x249a41dc5810af6))) (q (q (w 0x20ee41d891d0af2 0x16da5b4cc4d0e71 0x36e441f4cd78d46 0x248406f8d8e99ef) (w 0x1b8438b89ab140e 0x36e45614cfb8e72 0x33f66dc8a149587 0x24aa5b2cb651311)) (q (w 0x253c2ef4d079b4e 0x34360f281d4929f 0x2fa268ec3171be1 0x1442884aa39546) (w 0x11c2884d25809a 0x197c56f4d298086 0x6742fc85f508ce 0x1ccc2078bfc88cf))))) (q (q (q (q (w 0x1bdc38584f49a57 0x30c60ce8c309a6b 0x1d25f5c19d17d5 0x6746074075833a) (w 0x60ce8000981f 0x22a3fec19d0ff9 0x6743e0408b833a 0x1fee0ce87fa8f83)) (q (w 0x8623dfc19d0f7d 0x67456f4219833a 0x2b7e29b85b0833b 0x34de26c83ef1ce9) (w 0x2eb40b983131565 0xddc2c087830dba 0x160472b87829567 0x2ace1bb8ab3057a))) (q (q (w 0x2acc40283130581 0x16045d687830dba 0xc4c1d542c186ee 0x5cc160881f100b) (w 0x14dc2da42c186ee 0x2ace28a848f103f 0x188a0fcc62f03f1 0x2eb62f581e50c62)) (q (w 0x34fe50381b112e1 0xb0445a88211009 0x8b20b9c17306ee 0x1c243aa82fb03ba) (w 0x1a2428442c18dfa 0x76a6a6c5e9100b 0x224a0edc7fb0fd6 0x286c0098009001e)))) (q (q (q (w 0x30466058c108fd7 0x234a6b0c51d16cd 0x359618283c506b6 0x23826c6cae911a1) (w 0x369628e8d958aca 0x369e29b84951d51 0x2a6c23d8be51b3e 0x32341ad872519a2)) (q (w 0x31ec68a88e9119e 0x23a46468d8d03ea 0x36361ad87a1119e 0x1e846cf8da71915) (w 0x1c946688a9b08f6 0x7dc6c64da786b6 0x36361ad87510f42 0x37ae23d855d1d51))) (q (q (w 0x22ec468830d0e81 0x23a41208681045a 0x35943a04e21919e 0x1e846f586a71c42) (w 0xd6c3928cd108f6 0x237c6d2873111aa 0x369c6c68a9b0e5e 0x5a46bc8d8e9acb)) (q (w 0x232c06f83d71192 0x3aa42cd85ad11c2 0x35943cb85750a6e 0x1cbc46a88df1b4a) (w 0x15243d08da70e62 0x1c946688a9b08f6 0xf5c4644d6586b6 0x15242bd8cfb02d2))))))) (q (q (q (q (q (q (w 0x23a4467838514b2 0xe2c54d8da509f2 0x36966b283911196 0x156c5ac859b1d51) (w 0x1e846d288e1182e 0x1c946688a9b08f6 0xe1452c8d8d06b6 0x363647488cf1aca)) (q (w 0x2d6429b85a71d51 0x363446f4da78e5e 0x2a6c23d87a11b4e 0x36361ad872519a2) (w 0x365654d8da51b29 0xb4438782ab14e5 0x1e343c78d9511be 0x1c9466882471b1a))) (q (q (w 0xe141c5839106b6 0x1e3647488cf1aca 0x138439b80e50a25 0xde23a803694e7) (w 0x367a162c1b10589 0x9c10744759296 0x1c2459a494b842a 0x2b9e57380f8966b)) (q (w 0x1c3438186370c45 0x2e6e0d48b9a9acb 0xdaa0e3c1c70c11 0x189a1b5c21b044a) (w 0x1ccc0f38d8d8832 0x2dac0ee8b769b2b 0x2c5c3cd4b7785ea 0x369e39a8e789b4b)))) (q (q (q (w 0x13bc6f5c0250879 0xc2c6544e2187e2 0x39e639a8bac9caf 0x188a748c0470835) (w 0x1443104e958c5a 0x10647204e9d8c46 0x195c39287729c83 0x75c5d44ebf8ca2)) (q (w 0x3b163a28a5e9753 0x1dca596c6891659 0x1c6451d899706b6 0x3b3632886570e2a) (w 0x672767c16b020d 0x374417c4ed38cc6 0x374417b4ed585ee 0x3a226e8c2a705b2))) (q (q (w 0xc6439d4ed78a4a 0x3b363898ecc9db3 0x195c26c87370e21 0x345c39582a70caa) (w 0xc3c29289971362 0x116422a844f0632 0xbfc1fe8bb2889f 0x89c6048ebe88ab)) (q (w 0x3a8430244599476 0x1cb46cf46558c0e 0x3a8601080f89767 0x289a75fc04d03dd) (w 0x313439d4a279be2 0x3b767118a3a9db7 0x3b7e01980b307b5 0x194432b87230ee1))))) (q (q (q (q (w 0x195e64e85028ca3 0x36ca64ec4d91ce9 0x3b862b2872309b2 0x28a771ce8f11d1) (w 0xa9c17b4ee5810a 0x8dc11c85f49dcf 0x8e618f873a846f 0x2792774c6fb05ed)) (q (w 0x1c9c3034eeb9c76 0x6d43f487fa9ddb 0x1fee29087408fd3 0x3bbe379870305a1) (w 0x1072722c0511c89 0x1d143b04ef180a2 0x1b9458f82349de7 0x12a42e48aa310be))) (q (q (w 0x83a77ac5790d12 0x2a8a77bc5f5035e 0x297a77cc58102de 0x22c44c486b70752) (w 0x2c7c43d8a5d1106 0x1d14344865b10ee 0x146e28d8ef48753 0x197632f865d0339)) (q (w 0x2fa232fca6b13ad 0xbc411a49d796ae 0x2fa44eb88af0dd6 0x107211ac3ff0d12) (w 0xc40e5404b8096 0x2d5e38a8ec894bf 0x1dfa77acc81132d 0x3aba2bec57d0d22)))) (q (q (q (w 0x3845e34efb8e2a 0x1ffa5e3c4dd055e 0x14ac74747ff8e46 0x23a4743897a9dfb) (w 0x15947358a269dff 0x3b744748321144f 0x14b429289fd141a 0x25ec1908a1b1dfe)) (q (w 0x25ec1908ca911d2 0xc7c713497b91d2 0x19462b286509dbb 0x1eb422c8ecd1de9) (w 0x1eb432844599392 0x289c4fe46519392 0x23a418f8ee30a5a 0x23a2328ca0d0ca2))) (q (q (w 0x23a429284591dba 0x28ec50d86511476 0x1946027841a88b3 0x11624fec74517d1) (w 0x113c39d4a0d987a 0x116438a88e9141a 0x11664748ca9089f 0x26c44cb8ac319c9)) (q (w 0xc7c18783191392 0x8ac1138a3b08b2 0x23a4227852b12f6 0x23a4227852b187a) (w 0x8ae1c483ca844f 0x1b5a227c0cf1781 0x1b9430a4459899a 0x852474c68917d2)))))) (q (q (q (q (q (w 0x18943a0497b8c6e 0x18524d8c51d132f 0x18aa12ec25904ba 0x11c28c49c98a16) (w 0x286e3908606941b 0x3a8a299c533111d 0x16c1024a2786b6 0xd6c3d68c88840b)) (q (w 0x1bc61c886f09477 0x28d23a4c7490ec1 0x2b0e17d87350e62 0x2f060d88341057d) (w 0x3a8e31984c70875 0x3b361ad87ad0799 0x234c476878d11dd 0x23a46338da29dc7))) (q (q (w 0x316e1138c5a98cf 0xbe277ac1ed0c4d 0x341637e87431a0a 0xe041c381a90459) (w 0x3bfe11382f905f6 0x1ad274fc6331d3d 0x28e2241c483090e 0x18aa243c64916f2)) (q (w 0x338446a4f018d32 0x17ac74d4f0391a6 0xbfa782c62d0d2a 0xd844cf4f078e62) (w 0x24dc58b4f0991f2 0x2a42785c2270716 0x233c47685ff0e42 0x1ba43af4f0d844e)))) (q (q (q (w 0x2a5654a89cc9e1f 0x3c463d487ab1381 0x32e6398838b1971 0xbda789c7ad1441) (w 0x270278ac1ab0352 0x273a78bc7a10f3e 0x3a52789cf171e26 0x3a5639685eb0d2a)) (q (w 0x3c5e398838b0f29 0x26a44e08ce5131d 0x1d4478b4f19943e 0x3c6e4ce8983130a) (w 0x3c6a78ec7050c09 0x3c6e4ce89850f42 0x1e4278fc62d0c09 0x17ac78f4f218e86))) (q (q (w 0xe1611383849e3f 0x23a116c2270459 0x89c545408f844e 0x2be61138af89517) (w 0x2dba44fc227113d 0x89c5c84b6f844e 0xd5611383549723 0x2d6a1a8c22706a1)) (q (w 0x89c42d4b5b844e 0x302e1138c0a90b7 0x30b2610c2271841 0x89c5f34c2d844e) (w 0x1876113861c97cf 0x3d258bc227162d 0x89c2ff40f5844e 0x2d761138b5c8bff))))) (q (q (q (q (w 0x313a61ac2271869 0x89c6374c4f844e 0x2f7e1138bde98df 0x225b5c22716d5) (w 0x89c63e4009844e 0x2f861138be098fb 0xa3a57fc22715fd 0x89c007428f844e)) (q (w 0x4e1138012801f 0x32624edc22713b5 0x89c6a04c99844e 0x2f961138be49a83) (w 0x3372635c22718d5 0x89c5d24cdd844e 0x67e113819e974b 0x162646c2271919))) (q (q (w 0x89c61c4059844e 0x2dfe1138b7e9873 0x32c2687c2271a1d 0x89c47a4cb1844e) (w 0x3ab61138eac91eb 0x2b426c1c2271b05 0x89c7554ad1844e 0x33c61138cf09d57)) (q (w 0x3692608c2271821 0x89c5cd4da5844e 0x11d611384749737 0xb025bbc22716ed) (w 0x1bc44c94227844e 0xb064898985133a 0x1bc6470818f1195 0x225a5f3c7af17cd)))) (q (q (q (w 0x39c17a4f238012 0x3c9e0ea88689e4b 0x3ca64678cd911a9 0x21a2795cf1b1335) (w 0x2112796c0090026 0x3aac0048f2f8026 0x2202798c4bd0962 0x3cce0048013001e)) (q (w 0x2872686c2a71a19 0x2ba79ac7a70f4a 0x3a2446b40af8216 0x3cde1ab83848217) (w 0xf1a79cc3cb079a 0xa04144885b070a 0x3c7914f399e72 0xa241c24f238026))) (q (q (w 0x181a79dc3c7079a 0x18ec79ec1bb0cda 0x3d0631d820e9e7f 0x18ec0dd866d0c11) (w 0x340d48f269e87 0x3c9e00881ab000e 0xb4c57c82a915a1 0x1c941ad8cb7059e)) (q (w 0x3d161a78ad095f3 0x20f2646cc8d15d1 0xf2a7a3c0090026 0x32327a4c38515a2) (w 0x1c941ad8cb70f42 0x22ec3aa8332991b 0xa0444c8ad115fe 0x1c941ad8ecd15ae)))))))))) (q (q (q (q (q (q (w 0xf1c1c08ad08667 0x2b4463f4899879a 0x31fe44c834f0bfe 0x2d74766c39f1b95) (w 0x2b3e3798ace9e97 0xcec17b81511d8d 0x1cc45bb822d055a 0x36ae31e8daa9d8f)) (q (w 0x3cba41ac6311069 0x22e2797c009001e 0x19a430448b98302 0x69c16a4f4d8c76) (w 0x17a42fc4f4f8356 0x2e5c11c88d28bf3 0x3d4e31f8dd89ea3 0x3d5618f830911a9))) (q (q (w 0x2a663ce8f4b1531 0x8527a5cf550e81 0x17ea7abc2990c7e 0x6fc41a45fb8cb6) (w 0x2c5c6b74f598e52 0x6a45ee82fa9eb7 0x2c5c1a88aec97bb 0xd747a443518736)) (q (w 0xd363d38f3b069a 0x2bb6141828d0459 0x235a79dc18f1229 0x3d2646a88ed1972) (w 0x3d7639481bf1731 0x3d7e1cc83930459 0x235a115cf450455 0xa247634f459dc6)))) (q (q (q (w 0x3b1e1c583c50502 0x16c27b0c4910f21 0x3d8e6458bb5092a 0x32ca5bbcb1716ed) (w 0x527b2c5a50b5a 0x560048013001e 0x111402786370841 0x174e2cd85d3087a)) (q (w 0x20da6d5c1bf1b55 0xabc44b48378e8e 0x131c31f86d89ecf 0x2be15280ae9ed3) (w 0x3d1a152c0430419 0x3c7964f47801e 0x3dae1c0822c9e5b 0x26ea7b6c2a71b4d))) (q (q (w 0x18dc7b7cda70e1a 0x235c78188ec9ee3 0x3dd60f28e969ee7 0x225a7bbc70d05ed) (w 0x3cec4d44f798162 0xcce3d683329e77 0xa5c31f8e991ed1 0x69c672895e9ef7)) (q (w 0x39c07088429efb 0x2d740ee839905ea 0x1c9449b8c4719a6 0x3e060f18f249eff) (w 0x2bca115c22b1131 0x30de392835b186e 0x774059833b0459 0x89c7c082f51086))))) (q (q (q (q (w 0x2e6464281b71ebe 0x3dfc39282a7126e 0x2d747af8b14844f 0x8aa113c22706ca) (w 0x85a115c7ad031e 0x6fc45d863d15a2 0x3e161448a8a9f07 0xd3c7c3cad101e9)) (q (w 0xe1c7b54f8986be 0x1c9465b83329ed7 0x85431d81d08667 0x3844484f8b841a) (w 0x2d747af8f81162a 0x1c946238cd3174e 0x232c15388cf11da 0x3a943298bac988f))) (q (q (w 0x3a2446a4bad8e6a 0x1ea425b85e09f1b 0x2dfe3d78b7e8bc3 0x44e7af81130459) (w 0x13fa347c68f0d6d 0x3dba52ac3ff14aa 0x1c8478e4f6f8c6a 0x3c766c4863b0cd2)) (q (w 0x74c0f28c5d11c9 0x252c0e8820e9f1f 0x2c465888f709f23 0x27127c9c49d0b91) (w 0x1ac27cac9cb1ede 0x2e941e44f978966 0x6fc3268a248793 0xa046054f99835e)))) (q (q (q (w 0x189a44cc8991842 0x194c311490d921a 0x3e761cd8eac9f37 0x194a7cfc8650d71) (w 0x369c6b282f504da 0x1e0a6b2c1e51ee2 0x313a7b8cb731166 0x3e861538ba71dfe)) (q (w 0x3bba7d1cebd10b5 0x3c275dc1b71d76 0x7745c542a5854a 0xa9c7d14fa58e22) (w 0x3e9e74882149f47 0x3d5a7d4c1bb1065 0x25dc2814f5780da 0xa0c0ef821492ef))) (q (q (w 0x3eb606e81029f57 0x362265fc061197d 0x1a246114faf8f52 0x19a431d86069847) (w 0x3ece33b822c9f63 0x16e2419c8330459 0x2c244194fb5889a 0x85c12f8b5d16fa)) (q (w 0x2e7c5e648338426 0x6fc58d883296fb 0x1a3e667868e9067 0xb3c15481b70459) (w 0xa2c65f4b9f85a6 0x32fe0b78d8e8517 0x1a3634681d90c29 0xf62667c6611da5)))))) (q (q (q (w 0x29967a78dab14ca 0x261265fc57b197d 0x3a9a6c7c8f706c2 0x112c3404dab902a) (w 0x22660ca88989da7 0x3bba7dbcf7d126d 0x2bb47d34fb9837e 0x3dbc156860f0922)) (q (w 0x2fa27b7c1e51b4e 0x1bfc3054fa789f6 0x1f741ed4fbb8de6 0x38407388449f7b) (w 0x1ae613986b89f7f 0x218a7e0c2bd0be9 0x124474846e58dca 0x3f0e26185e490c7))) (q (q (w 0xd327e2c4bf0db5 0x6a4107434d832a 0x12dc3584fc7834e 0x2ebe14a8bae9f93) (w 0x4aa7e5c3771b45 0x19dc560412b825a 0x3f3e7b583c49f9b 0x3b1a7e8c2970ce2)) (w 0x763cc7f0ea2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994134176776196),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,981897982155915292),(12,487333532955966191557898434356806246760452),(13,9408979023553500029150),(14,77380587593332631719485585),(16,15099961385),(17,792726454290980997),(27,1153060606586691772),(28,262470492037476336092465086468),(29,77380661380308928101482672),(31,130868802688602808906743815),(37,1035941177416278159),(44,9408924972108614082722),(57,110513066672275),(58,3166850113202627131669033295454382120826470417),(69,3189150858733424164177580376726053472253952017),(71,4422080338314117699579800034803847),(72,67102393539577835217404049),(86,1022566885453503851782761398294),(87,1072080858955935917306779172883),(100,968373436358566035),(121,117659959279767),(122,77379554359460933129224351),(124,11274756136),(128,1785050137593111554417577196421128),(133,105559022370869),(136,968380035039142047),(137,4503148070659668846165739286274198),(139,8080475631340185878675),(145,981889732597473426),(149,708130115659372115451963482134),(153,837758051981418645),(160,8117414155484147056661),(163,703178657696796512912113115156),(164,9445746393866908729503),(185,4685909879624235917343),(206,262470492037476332793191841836),(207,9408924951217087725728),(208,9335097462319832539309),(209,125908511432852),(210,1148557009375518910),(218,10773132750418941878276),(225,1148524020133961878),(227,8707908163811694452869),(229,810742502202318980),(230,1026915284316102788),(231,1026919682362613892),(232,1026919682631049348),(234,1148524020133937318),(237,262460819745340580137078677510),(247,819750800968704134),(248,1035923583082487942),(249,1035927981531652230),(251,9445872513900143747260),(252,9076870067985376272585),(253,9076653868811560345735),(254,9445881522747390484639),(255,138552827117654),(257,160950945523554994069216428040),(258,89462576903014138916315153),(268,1769972931565568044),(272,633898146676441616215547707565),(275,5131925054013992933205591578558528),(277,76472859994753809337565343),(278,102266259734690),(282,314473646385412919117136715849),(283,13134604253569890099245),(284,7785160729),(298,693273021577830176428195479560),(299,1612345298225864751),(302,1612345298024652847),(325,52292277418492987725455495),(327,869296994543485073),(329,84628054391824420939399176),(338,529891535785952985963042103442),(344,837769598330101906),(351,11363464596172608667668),(352,626464761902786407186028724254),(354,762606126775057607192803090452),(356,1724940787072729168),(358,1400679964164767782),(359,103366241058964),(364,1107989974220185750),(369,1098994319703179412),(370,1022566885453503855081363529753),(372,1785005566613209172068741805162504),(375,12655038458795221901406),(376,3449191),(377,8389320729),(378,104465886920854),(382,2892057),(404,130870721258093759498174490),(409,76472859994756558921998496),(411,9076897086833086128283),(412,12950091770787864870978),(422,9408852893622244491421),(424,631407152995754114171500994708),(426,1139514621251829917),(433,1031424932129906845),(436,1589840495638200382),(437,864795044384989340),(441,1144014365272825887),(450,1148524020670759074),(464,5192928283521508548468786924470430),(468,108505778346419773397311553),(484,633898145016045481903791554720),(487,1491011),(489,1139534415481462938),(490,9335178524913699397813),(491,140204712665245),(492,887298196832829572),(493,896305396087570564),(494,950348591616016516),(495,124804368744580),(497,13134644785966536564809),(498,68009752068147399820951688),(499,1459208065542299652),(502,8560226111637156855941),(509,1026932878649892996),(515,12027664488512367419431),(523,74357129229057803783684231),(525,963883583378350214),(526,1035941177416278150),(527,1035945575462789254),(528,1035945575865442438),(532,125351036919849),(535,9445881507354093740240),(538,8560104498502420471974),(547,15053020595190753755202),(549,923326993851793540),(551,125908846616709),(552,932334193106534532),(554,56829486785325218241885150123592974423),(555,986377388634980484),(556,77380144857966263972266129),(557,119860593524899),(560,4612235513113841639501),(563,3969690555134197860613838579173094094444806180),(564,703177750449056501326776868884),(565,126941195970631135958433804),(570,631425893670518123384773517474),(572,887303695062114436),(577,1657386792527716423),(579,14020660472952130461788),(593,126035128835749417312296977),(599,2271892346101135253292025345753104),(604,9445746397715132317841),(631,14765555860),(635,1153060608667254932),(641,103366404595866019574505497),(644,38387453520385336395939878),(648,122060220711062),(651,9408965501208202059959),(653,38387564200849228427763744),(657,172880557991349938983517529779463591723016),(665,124825870961239459784966194),(666,129661795582611912733114394),(669,134155116699796),(673,63778184421401),(699,119688342092277903713206338),(702,14093884496543895789647),(729,1144037465621446814),(731,1071984270166769830),(741,2535588435190149223542019976560672),(742,1400689311288770622),(745,42373706459990957543757139521574199432),(746,76473782561664169179316385),(748,125907571474579),(752,76473450434700800018735264),(758,15436906723),(763,14094316844858177626215),(764,13134604254669603110948),(765,107599010154200109897252900),(766,9408852908469007302810),(767,1139516821281816738),(772,1062977070777794724),(775,1071984270166614182),(780,1612398074918641702),(782,105015844151461),(786,11274821689),(788,125357748822163),(806,1603345246199783460),(808,963883583378350231),(809,1144046262788087982),(810,604186074354943536044875022504),(811,56830784584686029218096146327930085398),(814,2292182188181463838263381710028846),(815,7769009657598464752227842930434070),(830,1135039063399366860),(831,1135039063399366828),(832,1080994217999302828),(833,1135039063399170220),(834,1135037413527748780),(838,13208377720165357772847),(839,115465993148859566883962927),(852,1144046262788341966),(853,1144046262788341934),(854,1080995317645164718),(855,1144046262788145326),(856,1144045712428351662),(860,1657421977235603536),(861,13577312604388260708369),(882,1544802299536007238),(888,869283245211238424),(932,14020088509751603200059),(934,1720444884026376251),(935,1026940575633997924),(941,1144052860663316666),(955,1153060608667254972),(957,1148536116574019782),(966,1148557006153883672),(971,1153061708313116862),(972,14093884498192089202719),(988,77078245471472032650027186),(989,2576083914037667158376979762454536),(990,77078356151936474907336882),(991,1751958533056086060),(992,1842030525603495980),(993,138550545416244),(994,1032479775975929095683020595220),(995,103670074928321627548999702),(996,2089320948503085798942478038278166),(997,1544804499364626526),(998,1445717610041311280),(999,9445872508950931742893),(1000,14352044320389790793794),(1001,3547409),(1002,14499618272979467206722),(1005,1785012995462407642489164067422228),(1006,1107994922022486151),(1007,3514649),(1008,3547417),(1009,3547421),(1010,3547423),(1012,262460819671553603842240454660),(1013,1008926177124515936),(1014,1085491218744877213),(1016,968389382095954055),(1017,3481897),(1018,896315842521899142),(1019,14794766178158820032578),(1020,14942340130748496445506),(1021,5839069240),(1022,1819512527466643500),(1023,139102986625172),(1024,2548021),(1025,84931318742799567664070676),(1026,38387564200849778653249574),(1027,99437395542479395497361416),(1028,3547445),(1029,1153027620096827559),(1031,73752592509750147162587270),(1034,3547447),(1036,8855473082259450224692),(1039,9371954918371362455710),(1040,3547457),(1041,454911394811551769),(1042,604183656060496868531290407044),(1043,3252551),(1044,68726255444041),(1047,63777513340953),(1049,9335097462316812542088),(1050,9003051565391419875492),(1051,126035128804232467466305562),(1052,80273342496875),(1053,1144031963700273247),(1054,756685010740740136),(1055,1026900988382969956),(1056,900800198816596040),(1057,864771401797632064),(1058,1134987379439861884),(1059,1040453574143393993),(1060,38386973832971928157290518),(1061,1616862093402554430),(1062,2941271),(1063,1785067471473744751977227037753366),(1064,1153061706366836926),(1065,1143994578694602878),(1066,1080944183911415920),(1069,869298644079460514),(1070,963850593599782998),(1072,14056855885013754445856),(1073,1076477972109123721),(1074,3023201),(1075,3514721),(1076,819735405523927094),(1078,6641539505101927538740),(1079,3449189),(1080,3481957),(1082,589329584920792349826102902918),(1084,1135011022027219100),(1085,3481959),(1088,1035908187637710950),(1091,38388006967746293204910118),(1092,3481969),(1093,623995531359238162279860240532),(1095,15237560107816880586802),(1096,80273342496792),(1097,1008886589873487968),(1098,13134644792563942072388),(1099,810728206269186100),(1100,77379554359464781218594973),(1102,9076843046387410083975),(1103,1040435979809554582),(1108,9445746397715132653728),(1109,100067638190121),(1116,5756032705080064180249),(1117,1031430430090764457),(1126,869295345141858454),(1133,1153060609002791112),(1140,115465624213973144219402278),(1145,72544293883936524698296489),(1146,9335065917328345809041),(1150,609133602644441524198700105860),(1151,38387896215216009163317279),(1158,609136625549358436973267959942),(1159,711649014467035166),(1160,118210789040263),(1164,968374537145335958),(1172,1031445275041407124),(1173,13134604257418516668452),(1174,434201),(1176,77380661380308926490812592),(1178,74357498236005667703169159),(1180,881506399244252696448139075604),(1181,9445872510601273245907),(1182,9408979020803848028308),(1183,8560081978854747472005),(1185,1153060607592603709),(1187,6509994009),(1189,1044931881915957381),(1191,1153045214430617760),(1192,9335065921724982919302),(1193,96718751334932021088878623),(1195,1085493419378811016),(1196,8781695141208258961583),(1198,9445872500153832145056),(1200,139103322169492),(1203,140754468610253),(1205,8781695141207319584934),(1206,8892362091551219843205),(1211,2089330852023400122524770458976281),(1213,8523301082347280318600),(1220,14020088513050473963580),(1227,11275010113),(1232,1135039063399170237),(1233,8560329705973257527462),(1240,92365487005761),(1244,314470019017617729175188652064),(1245,8560329705973257527465),(1252,609138438938087863865838977175),(1256,532533),(1257,1085493418707771593),(1259,2576168111189302633407583976308806),(1260,77380144848956864486310063),(1261,1148541615004549255),(1262,134155183751315),(1263,77380587633871627382128813),(1264,8228180212511533465736),(1265,633901773896676373164203933900),(1266,609136020754357694537387278470),(1267,5192923329948036532075826305982661),(1268,9445872508401713160340),(1269,633902378027517763353822347440),(1270,2576175538829464527169595507990557),(1271,7785422921),(1272,9408969986663605567636),(1278,14093884498193834369118),(1286,74357129229057799958372487),(1293,9335115478367811158180),(1299,1139514621720789020),(1307,1080983771162443888),(1309,76472970819353782246613160),(1311,1144034165945630846),(1315,1008923977160794176),(1316,1720444885033271358),(1317,14093884498192558907423),(1318,1720444882952806462),(1319,3416421),(1320,287236245327382477558554165316),(1321,3383639),(1322,255044061096568095640163745800),(1323,3383607),(1324,1148557008569901229),(1325,14093884498192760234015),(1326,3416445),(1327,810742502202318997),(1328,450613),(1329,1153061708313116883),(1330,604183957590844873753484116100),(1331,1098993768873492613),(1332,10367493556174091599894),(1333,12617996333166656643094),(1334,1080943078694789144),(1335,11437260579666835972118),(1336,1153061709319864540),(1337,122060220588179),(1338,3383679),(1339,3137917),(1340,314474553190408551085338230815),(1341,1013428127551529110),(1342,8523251546600475107475),(1343,1098993771289411717),(1344,115462211281029),(1345,138002199650437),(1346,309521886338996907253506474064),(1347,8744567407048492089396),(1348,9445872512251077689564),(1349,869299742987010207),(1350,1612349146651205702),(1351,8389328952),(1352,9408979022452780179644),(1353,8389058613),(1354,633902377252547285096134901824),(1355,77380513828852892863684768),(1356,631425893485965129097560735903),(1357,1148557007965921461),(1358,8117382613242311344152),(1359,13023824702788267032598),(1360,314473646274705433077383626784),(1361,2576168111189302646921681460396064),(1362,9408979012007419617453),(1363,64987179143083960426365063),(1364,5906038837),(1365,73753182891143743537709225),(1366,68725987008568),(1367,240188780772721991280061104160),(1368,68308072331366739116097560),(1369,5152341173534926836467689682354326),(1370,968378385771675798),(1371,1040449725517078678),(1372,1720444885033402462),(1373,945889557857576023181557948438),(1374,1098999269451997385),(1375,1720444885033402430),(1376,9445881522748867313852),(1377,6752310062980900307046),(1378,999917328266420359),(1379,1148550411231920335),(1380,11437377676555749613590),(1381,9408979022453115945148),(1382,3121511),(1383,135802303979668),(1384,869296994543542434),(1385,53330005368857),(1386,120960038019220),(1387,9445818439364976648352),(1388,9445818456959310438560),(1389,3023207),(1390,9445872508951536042172),(1391,8265145769249180598430),(1392,77078356138432821710004386),(1393,968374537145360519),(1394,134153036538003),(1395,12080971833),(1396,9445818439365111021737),(1397,7933005284632488460420),(1398,1085469776657326242),(1399,6778716216),(1400,125908847050953),(1401,9445872513898734166197),(1402,1148522370866495638),(1403,869295344739147911),(1404,9408978994412616229012),(1405,1107989974219931795),(1406,140754468380829),(1407,633901773675207329297907171490),(1408,2576175533993503016825790451154975),(1409,5906030645),(1410,139102315061396),(1411,1044947826982305928),(1412,124807187701924),(1413,3416373),(1414,9076766473647195152519),(1415,112713432014995),(1416,69822882498114117493244036),(1417,5906112565),(1418,855784546259771542),(1419,1148522920622260386),(1420,124806717800596),(1421,127554691555464),(1422,9445872508951535780027),(1423,3383655),(1424,1108003719927218247),(1425,63777589254200074196631684),(1426,9076622340864584368191),(1427,9445872500154973159629),(1428,140204712927420),(1429,38387564232372776082063408),(1430,38388006967746293205024816),(1431,1040442026653720711),(1432,1144045712428294318),(1433,14093884498192089227295),(1434,1153060608667254963),(1435,9224371956933029240979),(1436,8560158544446727987336),(1437,7785340953),(1438,945889557857503962288917823510),(1439,8892235973167320187016),(1440,309521885637763895933809229853),(1441,3121509),(1442,14020097521897922011165),(1443,74357940935342691024781490),(1444,112713432014996),(1445,120960373399685),(1446,9335178535359395406012),(1447,1044961022799585444),(1448,13134969053386245947428),(1449,86867928686625),(1450,63777580441625),(1451,8389402649),(1452,9445881522749001547998),(1453,623995533130310267332200071364),(1454,1139514621721690274),(1455,8781690634858913120422),(1456,38388006895683748747452445),(1457,38387896287284599861264464),(1458,7708197100478817968404084289929252),(1459,103367843486943064869191750),(1460,16913301592),(1461,9408663734191759048854),(1462,99516138307731),(1463,609140250555727159211389534356),(1464,75566866777478066511241399),(1465,3514711),(1466,9445881518350417797303),(1467,9408663730893022838934),(1468,14020097521899197530204),(1469,42041825443638678169279933591151755396),(1470,7708197100478817968404084290191428),(1471,72846082535909921343668381),(1472,8855464076159572877366),(1473,309521886338924824917369618461),(1474,9003038032051945513128),(1475,9445818464106941382829),(1476,1108007568822427798),(1477,1148555905367113890),(1478,106389641527148872540094481),(1479,9445602263833211363488),(1480,633901471333153050184327233708),(1481,9445818464106941120593),(1482,114852565098911131373248581),(1483,7785160757),(1484,1098981675453816996),(1485,1040433780048076967),(1486,9003042535651304448173),(1487,73751411787511295856885908),(1488,38387896287285699708436528),(1489,2531609),(1490,1085473625552068770),(1491,1098977826827509908),(1492,767553956484439344097144332313),(1493,864776896871931929),(1494,76775645023141753464930473),(1495,58337607596429223751049361),(1496,869299192425062449),(1497,9408979019154983493822),(1498,9445881522749001547966),(1499,6715326459403781218327),(1500,1044961022799282309),(1501,77077913371520365246292130),(1502,103366375415972),(1503,66497856775239681491239059),(1504,762601591975068479025706147860),(1505,77078319244940828349309135),(1506,9224480056518695641235),(1507,100615985537171),(1508,8523260544995784310824),(1509,5192928280801167231442936556495010),(1510,114852565098911132782731356),(1511,135254830145686),(1512,134154848600212),(1513,75566940623001156840734867),(1514,3137893),(1515,572004985794191385),(1516,8892344063958369771656),(1517,9445818464106941358256),(1518,9076761955202617335966),(1519,77378373754332164943773841),(1520,77380661164111952100982929),(1521,8486403092793753395252),(1522,77078097884006443927306402),(1523,72846082535909922618753184),(1524,14093884496544566927454),(1525,2150128559605231334346751075393563),(1526,14130728433550205943844),(1527,1153060608667295932),(1528,9445818439364506919072),(1529,1724939137335443526),(1530,117658348609669),(1531,633897844481704544924962390160),(1532,13171538285660035973180),(1533,9076811512392852299974),(1534,1108009218089869510),(1535,1108003719121903763),(1536,118210789040275),(1537,135254360244374),(1538,77380587570812985120686244),(1539,9408979020254294057170),(1540,869298644079460476),(1541,869298643609600157),(1542,309521886228302928163606331430),(1543,314470321470415540720478142508),(1544,77379554359460933263442077),(1545,77380661380311127124476073),(1546,7785160759),(1547,77380587620358628872519861),(1548,38388006967746293205008422),(1549,14093884498192089145375),(1550,109958948118552),(1551,9334921796642577686697),(1552,77378373722804218773110941),(1553,13208440781556264263750),(1554,9445746396615486808224),(1555,9445872500153832251552),(1556,703177750965524787600768081940),(1557,626468994951359375908892221589),(1558,77380144655277888233537695),(1559,9445818456958974943392),(1560,389300641935207681905832873525591345864708),(1561,99517749076101),(1562,633902378211913112409670434975),(1563,9445872497404247711892),(1564,9335137974922383736992),(1565,1040435979809603759),(1566,1024088),(1567,7785341001),(1568,77380144857962415681773744),(1569,9408911461862038323366),(1570,1013430327111630998),(1571,55315034729913676808306712),(1572,1040432131183132807),(1573,2007128),(1574,16913301621),(1575,5152341179578412065252784804642964),(1576,314474553190408551085539557407),(1577,1031423832416747653),(1578,1108016912255041711),(1579,9445881522744773197999),(1580,1107986125795221654),(1581,76473819180408546650243222),(1582,1612349146651205670),(1583,1040435979809628310),(1584,9445818456959444811983),(1585,8560329696077853819015),(1586,1148541614467727510),(1587,945894395627069980082441085022),(1588,13577375657532561612848),(1589,815249400767201437),(1590,105565330546729),(1591,9408663735841026490518),(1592,1612345298226036774),(1593,14130629347210840129558),(1594,633902378470248625024578281678),(1595,15302295669),(1596,5192923331761572848966106965835986),(1597,77380587620352029118341288),(1598,77378373745326065200660625),(1599,77380587377132908953485472),(1600,63777580425241),(1601,7047444454062500708488),(1602,1098981675319574661),(1603,15385147566807594008612),(1604,77380587534779238151790760),(1605,9445881522749001416894),(1606,9408979020801700700329),(1607,1130538760830238870),(1608,13208364209366676987945),(1609,96718234826097957221507104),(1610,7932901679850289528979),(1611,134155184300228),(1612,633901773896662832675353378978),(1613,869299739899117598),(1614,139103322169540),(1615,9445872510600199241915),(1616,67102393472023290447011975),(1617,77380587633871626241056925),(1618,6510157877),(1619,7674777890300112208007),(1620,6510018585),(1621,1098999269451800733),(1622,1148536116574019785),(1623,114861087508179586625601596),(1624,77380661294713593589498018),(1625,981897982156210240),(1626,11437535302542707580966),(1627,134153036538019),(1628,1148557008100139191),(1629,1657454962584436816),(1630,13208440776058035019846),(1631,240188176162233725023967977494),(1632,693273021061321334668216442902),(1633,76774722469722402436710526),(1634,115758115495227372037423126),(1635,75566940623003906559590578),(1636,14020097521898996146236),(1637,623994323614019179415977984160),(1638,14020088509750529450013),(1639,2535581007852476998544656895000622),(1640,9408979022453853921468),(1641,1098981675453816980),(1642,9408979023553701462238),(1643,9408884439712303276198),(1644,77077913330981370322133154),(1645,9298127387684947132540),(1646,631425893670531660572136030370),(1647,869298644079050780),(1648,1139516820879220884),(1649,13134604257418516668484),(1650,1139516820879220900),(1651,9445881489759759950000),(1652,9482446177196128600118),(1653,77380587498735597255950484),(1654,1157565308946219072),(1655,9445881516150925017278),(1656,981897982156251301),(1657,1098999269787467924),(1658,120960708944029),(1659,1026900988382969944),(1660,108312969494662),(1661,4624919282981349399911396862001184),(1662,125359358738520),(1663,127008023060630),(1664,968378385771700374),(1665,9297974246605583335548),(1666,115461676862978686790393950),(1667,309520072655074539185241554980),(1668,76171329655755785660235924),(1669,77380661434359820882550991),(1670,9408879915220948394153),(1671,65894390187793823386845316),(1672,1044945627757215825),(1673,74357830281905344559374511),(1674,1148557009375109293),(1675,981902380337037398),(1676,9445602263833748308143),(1677,9445602263833748308127),(1678,6778429481),(1679,124826276771579287373799446),(1680,106115154485405),(1681,1860056473280430142),(1682,122060220457095),(1683,77380144655278989489987729),(1684,122060220211335),(1685,1040455223679312073),(1686,127008492937417),(1687,122060219670551),(1688,8892371093253386739848),(1689,9003038044147445563524),(1690,124809335308436),(1691,1139536614907371721),(1692,999917328266616967),(1693,74357129229057802106028178),(1694,2576175539736011340464119670374431),(1695,8412679160296561352741),(1696,73752887693690172526362772),(1697,633902378211985201893505482950),(1698,2941239),(1699,9445602263833278390417),(1700,99515802632220),(1701,693273020434118519865450110998),(1702,38387564200851427920691238),(1703,118210990350469),(1704,9076766473647598149791),(1705,8892375589155761168519),(1706,1044949476249747589),(1707,1098993770954137747),(1708,633902378359595187678180262094),(1709,7674750867053080666247),(1710,8523395679379461947524),(1711,12987449133546267705376),(1712,12618144956902162448454),(1713,1153061709319905485),(1714,76775645023126360302100630),(1715,73752629344685452112052388),(1716,7895918079571503816727),(1717,628946084324738670260160675976),(1718,1067478469435760772),(1719,9076653868811560542377),(1720,140202431144134),(1721,1076486768202145926),(1722,458805),(1723,905331838540906661),(1724,720979),(1725,7785422935),(1726,125908175888532),(1727,9445746389468392456351),(1728,1035950524204638342),(1729,77380661434355418943291554),(1730,76473782561672966145056988),(1731,139103322013844),(1732,9445872513900143747292),(1733,609136020865038158979241525385),(1734,74357498236005668642668679),(1735,9334903780586948034588),(1736,720949),(1737,6510272565),(1738,8560329705974398263431),(1739,855784546259615879),(1740,13208440776058035019814),(1741,2535588431865492539137347690135584),(1742,131404995559591),(1743,9408979023553499766974),(1744,74357424376962982666748038),(1745,14093884491596093440062),(1746,631424986976139917556459077794),(1747,1040432131183288470),(1748,8389402697),(1749,15975407323077493055510),(1750,73752887527039391577047172),(1751,76473782561666368001245357),(1752,1544804497485398078),(1753,134155184259205),(1754,73753367372096930460377261),(1755,1007704),(1756,827480),(1757,9002898420463094104198),(1758,8117472710526579810452),(1759,815243901531111464),(1760,6778707993),(1761,792726454291046533),(1762,1035925232349929606),(1763,9445818464107209556049),(1764,103366958029716727928528918),(1765,9445881516150320775343),(1766,240188176162233725023968010262),(1767,69520245214845237038596230),(1768,74357424264358147300638888),(1769,8389435480),(1770,5906030617),(1771,9003074085041039106244),(1772,77380144848956865694474416),(1773,9445818456959444811977),(1774,63777513332761),(1775,70126147096801536703266948),(1776,120959769223301),(1777,8191345278856656502932),(1778,68725382766617),(1779,8892375602350102446216),(1780,63778184429593),(1781,7674750867053080649861),(1782,5906112567),(1783,55531243315255),(1784,827448),(1785,8389140535),(1786,74357719601440902302261449),(1787,9408884439714182586569),(1788,1031427680908943508),(1789,9445881521099398504670),(1790,53332152950837),(1791,2007096),(1792,8302025743298712903840),(1793,63777513480248),(1794,9445881514501254799550),(1795,15100444713),(1796,7785062441),(1797,63777580441641),(1798,55531243233321),(1799,1040449725517054102),(1800,434217),(1801,9445872506202152771741),(1802,9335137994716412084412),(1803,7785078809),(1804,9445881516149314142367),(1805,1139548160517439645),(1806,7932955736241568268438),(1807,77380587633871627314798765),(1808,990906280721301637),(1809,1024056),(1810,8389058585),(1811,5838929945),(1812,5838921753),(1813,6510010393),(1814,139103322128532),(1815,2924853),(1816,1108003719927685270),(1817,11437260579116945760281),(1818,134154513129620),(1819,96716463925153882192478225),(1820,123708817047700),(1821,1108007568553951367),(1822,1080994217999245484),(1823,999917328669073543),(1824,74357461301979076927676551),(1825,76473561187228334476247204),(1826,1108003719927357575),(1827,9335137999112780685444),(1828,693273021061321329719944331281),(1829,6510272568),(1830,139102315454665),(1831,139102650998985),(1832,8892375592454497796232),(1833,6510157880),(1834,138003609215111),(1835,53330005270553),(1836,14093884491596093202487),(1837,96716463925156082222342169),(1838,1013428127148531847),(1839,93091568025198314727579668),(1840,68725382766633),(1841,63776573816857),(1842,77380144848956864553558185),(1843,4899405849),(1844,1148557009375502556),(1845,125908847091913),(1846,6778789975),(1847,125908846977172),(1848,1108001519562055830),(1849,6778708041),(1850,139103322128580),(1851,140204713017569),(1852,1071983720276615337),(1853,9371954918370355814558),(1854,5906112553),(1855,122060220588182),(1856,5906014249),(1857,1031424932129833108),(1858,1031424932129874068),(1859,5905915929),(1860,5906014233),(1861,8560194566646207381639),(1862,63777580326937),(1863,5906112537),(1864,963883583378350217),(1865,1144046262788145329),(1866,1148550411634647206),(1867,1040435979809603750),(1868,72241878047169870420320452),(1869,9408911461862038323398),(1870,9076870068535266394247),(1871,9408924972109151125670),(1872,15100870713),(1873,8892371098750475092164),(1874,1040457421293019305),(1875,11437508280944943357974),(1876,119860593524760),(1877,1013429776953188487),(1878,633901773896676362166604251298),(1879,63777580523545),(1880,9445872506202622533789),(1881,1099002018231066825),(1882,124809670926537),(1883,15200554017583746711632),(1884,12617996333166656684054),(1885,9113506819064171118728),(1886,9076667379610442653865),(1887,819750800968704151),(1888,7785226265),(1889,7784964121),(1890,14093884498193834369086),(1891,5192928284427317338857632328655010),(1892,7785422873),(1893,869295345141883030),(1894,9445881516150320652447),(1895,693273020434019437374643249160),(1896,100617462030469),(1897,594282856124284704547885072516),(1898,74357424264358147099312296),(1899,5838905369),(1900,7785062425),(1901,16913301560),(1902,5839003673),(1903,7342691439533838475398),(1904,139103322169477),(1905,869264005636980760),(1906,4219246329085289787507094672441476),(1907,1107989974220185766),(1908,1108020211259728038),(1909,74357424408490929508958408),(1910,1062977070778040484),(1911,135802303979684),(1912,1035941177416278183),(1913,14020097521899197530172),(1914,74357498236005667501957255),(1915,7221112276277194897574689233477730),(1916,2576168111189302646918382388240409),(1917,68725382848537),(1918,6510092313),(1919,9076667379610442629270),(1920,74357830277398994273820838),(1921,9334921777392600383512),(1922,1148550411634647238),(1923,9408695262138332397718),(1924,9334903781686459678748),(1925,1148522920622260288),(1926,77077470600116401433706520),(1927,14020088509751603462195),(1928,1157564208629153856),(1929,1157564200911634496),(1930,135252682399907),(1931,9445881521098123124919),(1932,67705896988974545163960372),(1933,76472749255711228795732020),(1934,77380587593330983257538729),(1935,9003096605238333579460),(1936,9445881518900173848699),(1937,981897982156111924),(1938,855784545655709831),(1939,140200685887542),(1940,77077913330981370186874904),(1941,67102024384000181699788852),(1942,981897982156128310),(1943,1135026966690889852),(1944,9298172442926567202940),(1945,1035947774888738918),(1946,1157565304919687264),(1947,9408708777335999340706),(1948,77380661164108104280064160),(1949,7121262956101197283358),(1950,73753367372096930460311721),(1951,9003096601389706879145),(1952,8892362064611037724836),(1953,1085493417432424617),(1954,567521727064997912),(1955,981897982156013608),(1956,9408839344883163906072),(1957,12214534209),(1958,9335137994714465509540),(1959,134152566628500),(1960,12080545857),(1961,77380144848953015792959657),(1962,12214345785),(1963,1085478022457639057),(1964,1040457421158785193),(1965,631423775725760307822977163426),(1966,1031427681043259561),(1967,860288145685758111),(1968,77380661420849020725223623),(1969,5192928284428498070106432943407262),(1970,9408843892471847182400),(1971,6752319077325906935860),(1972,77380144857960215047700649),(1973,869299743725289634),(1974,1040432131384615062),(1975,4888635188481643178647765411709078),(1976,1544804499364495422),(1977,5460794727359817613336),(1978,1040435979809603753),(1979,1108010315655078054),(1980,6641507992001781465140),(1981,42540184495352216030265569345459986601),(1982,869295345544487036),(1983,626455695070067496728996773952),(1984,855784545857036423),(1985,69218419633349396719222920),(1986,7121303497298836471967),(1987,633893309312749000191349375135),(1988,633901772974109457856224051359),(1989,596741507091464576815783280772),(1990,100061464150069),(1991,108205613125040442461429784),(1992,70126110063690805182537894),(1993,12987449133546267672608),(1994,490282290748621612846049706048),(1995,76775681952659249403863214),(1996,13134897024933561270379),(1997,5152341178370962201361576002699430),(1998,5192928284428645734132113135296674),(1999,1589832798251384880),(2000,628947897897714845561744703636),(2001,74356059200793093166407842),(2002,347128892969695174559856306809203296886946),(2003,945824577910317811873073520711),(2004,9335097462319832473769),(2005,8892375574860163776647),(2006,693273021577830176428665282580),(2007,9335178533710396661980),(2008,76473561187226685007012004),(2009,9335119980315284979874),(2010,9371950409822926119070),(2011,824258248550875200),(2012,1112515014659842217),(2013,1112516666678870180),(2014,74356280534697629862477956),(2015,9297983259302731743356),(2016,881448370804911217337765896213),(2017,9445818456959310471328),(2018,77380144848956864352297136),(2019,127555161366691),(2020,76775681952659250477670574),(2021,115457101755155197461012511),(2022,77380661434358720565313709),(2023,77378373745326066140283042),(2024,5192923329041231288720035847413922)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2741522,get4 s2741522 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2741522 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9fc7cf81871719 0x1b9427f427f895a 0x13fe34483ff13ae 0x1722372c7d70205) (w 0x256a432c6b510ca 0xf1a7e9c1a71f62 0x3e247c2c3cd1f0a 0x63c7c24f89831e)) (q (w 0x3f561308afe9f0b 0x29d428080d718cd 0xe12633ca53163e 0x3f663ca8fd794b2) (w 0x1d443c984951915 0xf2c1a7828e9fb7 0x62e1c4818b18fa 0x3f7617b880b1da9))) (q (q (w 0x24e615f89431271 0xe7c5ae8fcd1869 0x9a4356439f9916 0x30d633883849287) (w 0x29a7e6c7530ee9 0x19c45454fdf848a 0x2b027f0c773078a 0x1b627f1c1a5186a)) (q (w 0x7243054fe58d2e 0xa041e24fe787e6 0x33c425986da9fd3 0x18143a98ba507d6) (w 0xc5c07c4cf18c0e 0x390e3908e429fd7 0x8527f6c2ad1d2d 0x33c258dcb1b15a2)))) (q (q (q (w 0x1c840fb8b1d0e0a 0x1a8c5d94cf18cd2 0x3fbe35186229767 0x3ea45688b9b041d) (w 0x3fc62f588bb037e 0x23a658f8a7511d1 0x1d6098807700e9 0x16da7cdcf9b0c4d)) (q (w 0x3dac74b4ff38816 0x3fd615381e5183e 0x17fc1af83851765 0x33c631c8cf09767) (w 0x1b8c36f82cd05cd 0xe2c62b8dd0859b 0x3daa62bc2a70e62 0x33c450a4dd1983e))) (q (q (w 0x1c27fbca1d13ea 0x3c4204ff98086 0x3cea7fdc0130012 0x280a79dc0dd01b6) (w 0x24827feca2d19e2 0x3c527ffca150456 0x7747c850018712 0x2e8e5d182be9f23)) (q (w 0x2e92801c22b1225 0xc1472f5005963a 0x8b45cd8fee9cbf 0x12cc7f24fef8e5a) (w 0x2e6c35286229fcb 0x1d4c3aa8cb3045a 0x28fa352c9370dfa 0x8b251fc6950d2e))))) (q (q (q (q (w 0x344c3bb90078ce2 0x40263ba87050eaa 0x24126fac6971be9 0x15843bc500b82ee) (w 0x1d0c5d045618ea6 0x2e863bb87750cb2 0x176a5dac6ad1769 0x28da806c4b10b3a)) (q (w 0x403e0fe85a50b5a 0x15c633a85710ee1 0x40463b887050ca9 0x2ed2809c47113c5) (w 0x404c3b84bb59fb6 0x90e121860ca027 0x7e2017c02f08f1 0x1e7c68541f98e66))) (q (q (w 0x2de638a8b7888f3 0x3f4a685c7211f61 0x1ca47f34fb1835a 0x397e38c8e5e9fa7) (w 0x37d2689c7351a25 0x1c842b84df58c66 0xa4e29282928ae3 0x2ea26d2c7311b49)) (q (w 0x1c5c5e64ba98616 0x2f760d58bdc979b 0x2dfa2fdc71b0bf5 0x30c0574b7f832a) (w 0x30e65b8b9e815f 0x203a5b7cf4f16dd 0x33847bf480f8e56 0x3dfe2928eae973f)))) (q (q (q (w 0x333a532c72914c9 0x192432e4ccf8c92 0x3f463d58fd08cbb 0x3ffa7f3c6311fe1) (w 0x3d3c6274ff1929a 0x34163848d04989f 0x3dba763c7a11d8d 0x147c65f4f6f8c6a)) (q (w 0x1a9638286a4997f 0x22a00cc1b10031 0x1934233408b82ca 0xb4c38784f088cf) (w 0xd9c06887250ade 0x3ec63908fb08c9b 0xa2a199c35b0665 0x1eb47c4428b8312))) (q (q (w 0x3ffe2928c809f13 0x6265fc0db197d 0x17c12a40198602 0xc061fe843a84ab) (w 0x176a1cfc59f073d 0x401a80ac5930ab6 0x401e3ba87770eaa 0x405e259869f0db1)) (q (w 0x1b427e5c5891f95 0x124432850199d32 0x194673c8ea51ede 0x2467af80910225) (w 0x2a62089cd450c2d 0x614464459f8b3e 0x1bb4427417f82fe 0x3a52376c0dd12ee)))))) (q (q (q (q (q (w 0x30a132c1a504ca 0x2c5c0d2497796ba 0x164c2ef41a59a2a 0x1c3417c4d158ab6) (w 0x104c1ed4d458dfe 0x2bb41108fee9edf 0xbfc1b887848443 0x189c2db870d0d0e)) (q (w 0x2d9c28083fd01ae 0x15e439a8a5314ea 0x406e18f88d296cf 0x2bba80ec0e710a5) (w 0x1c944bb501f863e 0x2d7464f822c92ef 0x1a546214c9f8e4a 0x310e0d481ad12c6))) (q (q (w 0x3c009800907bd 0x1c1437b8774a043 0x40961368baca047 0x28da80dc3132035) (w 0x293c49c50278b22 0x40a0d8c1b11616 0x15ac7a3493994d2 0x3e7c2e44a698aba)) (q (w 0x32c26e8b049f3f 0x40ae1c58fdaa053 0x15d42bc857b0581 0xd840be88c88583) (w 0xe240c583c7116e 0x31f20c5c161119e 0x5c446488b706c2 0x5840c588cb02d2)))) (q (q (q (w 0x15bc709418b919e 0x40b65d98a909c27 0x13ba817c6990db1 0xfe45dc90318062) (w 0x17fc1de902ea067 0x131c56c86332012 0x40d63d685650e6a 0x1c8c3a889df14e1)) (q (w 0x3ae65298eb893bf 0xbea81bcaa912c9 0x8b281cc1ab0352 0x33c0a1503b83d6) (w 0x18bc5a7503d80f2 0x122c054503f8bd6 0x19d41fa860ca083 0x35427850438e46))) (q (q (w 0x1d4c26d8bc51b66 0x3f541e650458e46 0x2b9c7134fd5878e 0x1c64573873aa08f) (w 0x742823d04711a6 0x4126107894b048e 0x1112825c2610459 0x36cc7b7504d897a)) (q (w 0x1c3438782af1376 0xa5c7e886da9edf 0xd7c7c885fe9fa3 0x40d480482970ca2) (w 0x19463d685650e6a 0x188c4dd8c550ca5 0x1cd43ba90230e12 0x3a244c2500983ca))))) (q (q (q (q (w 0x414680d8e26a09f 0x2ee2827c525209e 0x1152829c5eb0382 0xdc434385b70c1e) (w 0x2d9c3738a4d0efe 0x29d452987350af2 0x2d9e8128e7888ab 0x1c243878c791669)) (q (w 0x415623683faa04b 0x18c482bcc770e71 0x2f768008bdca0b3 0x3ae2800c52520b1) (w 0x40c4ce87d70b12 0x244c2b280db205a 0x3e242928aa90e46 0x3ae63d68c7f02c2))) (q (q (w 0x3a5c4a580431ecd 0xecc1de8b1b162a 0x40b4804834f0bfe 0xc6439185650ca2) (w 0x13e43d68c7f1d72 0x2ecc7634eb983ca 0x35827c4c73517ba 0x39e41fe86870f96)) (q (w 0x1b743708c771d4a 0x263c160899d0e7a 0xe9c29286111552 0x13c7b347cb9d72) (w 0x414c7b582f51d2e 0x7942f58ea51f52 0x1f2c18c90571ac3 0x413c5ee90011f12)))) (q (q (q (w 0x149482384f90e6a 0x39343838d848f97 0x3a244c14bdd8cde 0x35d23e5c5250f96) (w 0x1f2c46b88d32036 0x3dbc1d982f69cf3 0x1eb42b2900918fe 0x238431b8eb9a06a)) (q (w 0x233c290851d11ba 0x3e2439181e50e6a 0x1c3474b4f6789f2 0xff434383710c56) (w 0x14042828abb149a 0x293639a8a5314ea 0x3d9c55dcd9111a5 0x79439a8eb89ecf))) (q (q (w 0x39e275cc6370e46 0x411c3e588d51ece 0x2b2652b8ac88f97 0x39e6187852501ba) (w 0x3527b3ce290f95 0x13bc38384dd1946 0xfbc3d6856515e2 0x3e2606588969edf)) (q (w 0x1e0a5dfc0cb177d 0xb12800c815116a 0x29843e542c58e3e 0x3aa238fcf6711a6) (w 0x1bc46bf8d15184e 0x1f2e3d685bb1196 0x3aa26bfc51d1605 0x34544a785e512ce))))))) (q (q (q (q (q (q (w 0x15942dd88cb0de2 0x1244007841a8bcb 0x2e6c1fa86270c46 0x1c1c3aa875309ea) (w 0x18c42f587230dfa 0x13bc4f384f692cf 0x13de2b78723160a 0xf624f3c4491f69)) (q (w 0xfd422d800f0026 0x79422a4b0587f2 0x34d44dd44558c6a 0x10cc21883e107fa) (w 0x26ee0ca8fd48867 0x263a68ad0511309 0x24bc16085892006 0x18c463b42c1874e))) (q (q (w 0x22f425587390866 0x159475c88f51316 0x1b44bd4433925e 0x12a445e898b052a) (w 0x10cc4c785c9171a 0x3f4526883110be 0x1df40608e2701ee 0x184416081e50a4a)) (q (w 0x3dc07d8e2681ef 0x3ee573874081ef 0x14944c1871f01ee 0x3de76b8999209e) (w 0x1b6c07ec85f1f25 0x5844c7904908aa 0xb0463f86511ac2 0x13e40f28635052e)))) (q (q (q (w 0x1eac391892f0c22 0x149482780f701f6 0x26ea07bced71306 0x3da07dc3610f5a) (w 0x39bc27b40f79c52 0x3745db42c18ade 0x112422685b08867 0x13de80d874088ab)) (q (w 0x3c8c2b5902d130a 0x1cb40fe8fdb0b4a 0xe7449787230a4a 0x7f676b80f7133a) (w 0x26740fe87a11a29 0x260a0feced701ee 0x7f676b81fd1c52 0x3452328c56b1e45))) (q (q (w 0x24bc2b28831a05a 0x3b5c07b899d0e46 0x1c8c497883092f7 0x3de76b80f7133a) (w 0x3dc2a48d79197d 0x244c4bd898f0a4a 0x194207bced703fa 0x3dc55d41fd8aba)) (q (w 0x1eb47a888d68ca3 0xfa47548df513d2 0x39bc380870b09b6 0x23842b28e2d1b0e) (w 0x1944290851d11ba 0x234c38f80c10e32 0x2c4c46b40f781ee 0x1c7e1ec8e748ca3))))) (q (q (q (q (w 0x39d2418cf6b113d 0x1cc4815489f87f6 0x18e46eb8d7c92f7 0x26ee391866907de) (w 0x278a526c1cd05ad 0xe2c22a8f630aba 0x1d4439187311972 0x157426d84ec9577)) (q (w 0x55458a4bb78e46 0x1cc463f8cb9176a 0x2ecc7f14cbf8722 0x109621288dc9767) (w 0x30d66688c350789 0x16945488ae10f2d 0x358c3918f4714d2 0x1d3a534c3911c32))) (q (q (w 0x1c8c54881f70aba 0x170a570cd630ea2 0x34562a4876f1b8e 0x15743b789eb0b61) (w 0x123c20d45b18f2e 0x6b4621862b0c66 0xb0a3b7c00d0352 0x294c2808a6b0dc2)) (q (w 0x40c3ec87d71616 0x1c0438782f68587 0x170c51f8b9293d7 0x170e2a4855d0ad6) (w 0x37ea51fc2971869 0x1df45d986950ede 0x234a3b7c72d0ea2 0xc3c5774a6b96aa)))) (q (q (q (w 0x19c46468a4c9727 0x6ac003892f19a2 0x1cfc1878ee2949b 0x16c44c18e6918ee) (w 0x8b41c2869d1b06 0xd7c1a7892f174a 0x25925d9c75d06b6 0x1d745438e0d147e)) (q (w 0x1c8c2dd8bb319a2 0x323463d4a3f89f2 0xe147b18a3f186b 0x2a442ae875103ee) (w 0x16ec5d98cd10ce2 0x36fa51fc72309f2 0x25345268c8d1c1a 0x1c8c51f800d125e))) (q (q (w 0x13e42dd8bb303ee 0x30d44c14a3f8ea2 0x29363a881f70e62 0x3d8c1c589330709) (w 0x15743388a3f149a 0x13e45d98a9119a2 0x3ff251fc5bb0e46 0x258c1868e0d0f92)) (q (w 0x1bf47804a4d81be 0x2bcc3e79023193e 0x37e45164bb386b6 0x40c39f80c10e2e) (w 0xdc418782e50fae 0x29344c08ae911de 0x30da526c0df06b6 0x217c08185c30182)))))) (q (q (q (q (q (w 0xdc418782e50fae 0xa5c31a8ae911de 0x1a6411642e586b6 0x401458e86d30342) (w 0x28b433485eb0c5a 0x28d417289811c1a 0xd6c4b180df149a 0x267457e890b02d2)) (q (w 0x1c5c5aa88d68343 0x170e1878f4485cb 0x1f244de4a4d8e7e 0x1b444b48639061a) (w 0x13e42d888510506 0x19a434e891701be 0x16c66b1855d1966 0x18e45298dc91379))) (q (q (w 0x98468a86d310be 0x270c54a86690b62 0x15ec2dd875d05ca 0x37c57e88fb02d2) (w 0x26145ae869d122e 0x2bba130c9cb126e 0x271413289c30b86 0x24dc3ae8b5d04c2)) (q (w 0x2932130c9851396 0x7dc4e187170eba 0x9864e582610ea2 0x3c8c11685a51d99) (w 0xd6c1af834f125e 0x21a2132c3911c32 0x32345348e0d18ae 0x3c8c22d80130012)))) (q (q (q (w 0x2a44570855d001e 0x358c3b78e1904ca 0x9961c8872309f2 0xb961ad85ef182d) (w 0x1cfa2d8c0dd0f19 0xc340eb85b1059a 0x296411688bb12fa 0x1a9c51882e51452)) (q (w 0x26cc3cb872d0d0e 0x28dc80785ad1fb6 0x256c54d855d0ad6 0x9961c882651332) (w 0x2ba4166ce0d1301 0xb42172c99d06b6 0x1c2416685ad836e 0x2a2c1c1838d1932))) (q (q (w 0xd6c4b1872305ca 0x359c30642cd933a 0xf1454581c505cb 0x7dc80287050e12) (w 0xb34516866915ba 0x26741ad89630e46 0x2a2c38485ac859b 0xd6c14b8ae91fc2)) (q (w 0xb3613282cc8b63 0x326465983971c31 0x170e023808e872f 0xe9610d821f0749) (w 0x11d61af838508e9 0x122c338823d0dad 0x37c06e88ca8da3 0xf7406a84f48edf))))) (q (q (q (q (w 0x116c0098009001e 0x1e363918675160a 0x328a084cba30211 0x1b923e4c7230ade) (w 0x201c21840ad815a 0x3c743a98b048863 0x1bac08946e59b12 0x1bb4377884f05ce)) (q (w 0x278c23b84ee8227 0x1bb63a8872314e2 0x27d2377c01301a9 0x2437748078a42) (w 0x293638384ec8ddf 0x27d215fce2f057d 0x404431c8a599c06 0x1b5c2598a5894d3))) (q (q (w 0x15742b587eb0d3e 0x2a467018ff694b3 0x1c647f5866914d1 0x2e9452c835f131e) (w 0x2524391834f0bfe 0x263c38c8feb0cd2 0x25247f587191522 0x29662f786b3131e)) (q (w 0x297e3068a5f09e9 0x1cc46c186d116b1 0x16446fd46d18d36 0x23145458d2694d3) (w 0x25240b18175123e 0x285c1ff84309523 0x1b5c06e862d093a 0x346434f89a90da6)))) (q (q (q (w 0x7144a48a91045a 0x238402f82e50642 0x1c243a9856b0fd6 0x2c7456e85210e0a) (w 0xd6c7fb81f7200a 0x24144a486b30e46 0x2a4633485ef15fa 0x28ea54ac52515dd)) (q (w 0x2bbc4a64a3b8aca 0x2e8e2ff900695c3 0x1faa61ac4b30885 0x8b261bc55d0ad6) (w 0x1d547d48aed13b2 0x276631d86690e0a 0x381262bcfff11dd 0x1af48244ca3871e))) (q (q (w 0x159439187531b0a 0x34560ba8e488d7b 0x29aa693c0c51cbd 0x1af2535cc771606) (w 0x376c7b485b904d2 0x14842f288dd028a 0xa5c27c8a6b0a4a 0x1df439185651746)) (q (w 0x2fd47fc8f8a8bcb 0x3e440ee8b150c7e 0xa5c11588f51ed6 0x14947c646bd8436) (w 0x1af42f2898311aa 0x13e439185651746 0x149429088dc8bcb 0x6ac1ad82d094d7)))))))) (q (q (q (q (q (q (q (w 0xc7c4c24d35834e 0x4dc3774d618632 0x358c565893d0b22 0xb0a377c5650e46) (w 0xb0e19e80c101b6 0x47400280cd1049 0x22422fec4db0bfa 0x3c00987171efe)) (q (w 0x17f4659874f0012 0x2bf43918d630b3e 0x15943e78c9f044a 0x148475788ee8bfb) (w 0x28b44e78a030e2e 0x3dfc47745fd8bfa 0x1a7451689cf0e2e 0x327c14185fd1ed2))) (q (q (w 0x42a2fec5650f9e 0x42e4c289bd0a42 0x1dd427882c3122d 0x1c8c3a984db202a) (w 0x2f7465942c38aca 0x235c2928d610586 0x2b646ed81610aea 0x1c8c4c2810b098e)) (q (w 0x148c7ca410b8aca 0x83402380550086 0x30406682cb1086 0x3b440ee83fb09ea) (w 0x36c0b18b55133e 0xb0e4e189bd0e2e 0x3d7c291cf811085 0x2e4c4cf8ed1104b)))) (q (q (q (w 0x245c2c985470236 0x1d4c26d87750586 0x23ec3598723089a 0x24dc64f828315fa) (w 0xb0e4e185650f9e 0x1cfc1878c55133d 0x361459a86d70dfa 0xb0c659866f0986)) (q (w 0x1c5c39188d714d6 0x24dc64f82831386 0x42e2b2810b0f9e 0x280c4ce83131c05) (w 0x31dc2b28ac7139e 0x126c2e1841e8587 0x17840cc826b0b87 0x11242cd859f0f2e))) (q (q (w 0x327c34f84b708a6 0x407c477459f8f9e 0x18d42cf8a2d139e 0x327c141869f0db2) (w 0x29ac3e784b709f2 0x55c20f849a8b3f 0x1e5c39683a10bc2 0x1d4423c869b0b36)) (q (w 0x34111822912c6 0x13e41618afd0b3e 0x6620abc4b70aca 0xa0c14c8aff06aa) (w 0x403424a89631ed2 0x55c56c8ddb158e 0x227a0abc5650e46 0xa662b287231b66))))) (q (q (q (q (w 0x114c22480950b85 0xb0e4ec86e4812b 0x2382089c0dd0225 0xd6c7dc43a18a4a) (w 0x167e7508aa888f3 0x264c5f181d70225 0x24bc4b28f1b205a 0x1c8c3ae859f1e8a)) (q (w 0x16441d3877d1d42 0x39dc3c684db15e2 0x29ac2b28a9b07ae 0x2a6c3c684db15e2) (w 0x44e73b856507ae 0x24ba2cfc6a71945 0x170e2ff8f0d1dae 0x2b2c3ae8a9b0b3e))) (q (q (w 0x3c234fc7230aca 0x2f1432085d30086 0x8ac3988f9116ee 0x3541348dc28ba7) (w 0x301c38084dd1b3e 0xe142ff8ad10dda 0xd3c1eb89df119e 0x1c8c2b28a9b1596)) (q (w 0x2a6c63b8b548d4f 0x32e2376c5250aca 0x2a6c4ef8c7f0ba6 0x39dc3a889e308ee) (w 0x2b2c1a78ad10bfe 0x1594391902d0bda 0x260c76b86a6869f 0x13e43768f27069e)))) (q (q (q (w 0xd3e35385651536 0x1d747718b031e91 0x11de535877d074e 0x1b84309884d0a05) (w 0x1e5c343873f0dbe 0x40b41c2899317c6 0x1c8c1878e89125e 0x3c6a281ca9b13be)) (q (w 0x1df41d385031d12 0x2bc453584771536 0xd3c3c684db0b22 0x159473b83d71536) (w 0x6fc38482d088ef 0xd3a281c35b15e6 0x2b2c54d859f0b86 0x170e2b287230eba))) (q (q (w 0x3522e9c4b10bb5 0x4dc16046a78162 0x1a045f74137984e 0x278c384835b0b5a) (w 0x176a160c7230aca 0x1c1c14c46ed897a 0x227e35886d6909b 0x2c143c6893b1ce9)) (q (w 0xf7249dc5650e46 0x15c4007893d88b6 0x39d4814844f0e0e 0x15c62b28b051276) (w 0x1cc414b847519cd 0x294c1fe86569277 0x74c3eb85b714ae 0xba606e82e9020e)))))) (q (q (q (q (q (w 0x35d232bc7cf193d 0x99451f4a579fd6 0x201e28e880684cb 0xb3441d81a1124d) (w 0x23820d0c6b309f2 0x3d9454c42cd9d0e 0x1acc54d893704c2 0x99251fcd630566)) (q (w 0x3b341cb42658d66 0x28fc130855d1eca 0x24dc6b187510d66 0x2cf2130c2b304ca) (w 0xdf406f87c70cbe 0x25d42148740872f 0x18cc7f244299b72 0x1f1e6f88a148cbf))) (q (q (w 0x10a6214851d0741 0x40da51fc3e90fd5 0x1b444cf4a9986b6 0x98456089371966) (w 0xacc28e872304ca 0x34640e2822c84c3 0x26dc58e900519ca 0x273c4b181a106b6)) (q (w 0x147433482b304c2 0x9861ad8ae68343 0x2672132cadd11ae 0xdc41b441a18342) (w 0x2e940b083c50b8a 0x3e4455892f1872 0x2e947e788d486d3 0xda41728cb7038a)))) (q (q (q (w 0x1c243a181a10af2 0x7dc58e8ac10e0a 0x1474334872304c2 0x15ac2ae8549061a) (w 0x3fac07c832104ca 0x14746bc8aae8343 0xc840d088d684c3 0x26c42148e4b01f2)) (q (w 0x10a45488a588343 0x1d02132c1a112e6 0xda631282e58742 0x6860d082651382) (w 0x1d02132cdb91385 0x1b4628e842981f2 0x22da455c1791f59 0x238a52cc8eb171a))) (q (q (w 0x1d0439c83210e2e 0x23240be88b69523 0x1b4428e8a9082fb 0x3e454c89689523) (w 0x289c6c74a998a3a 0x3fac1908f449553 0x1b46368875d1c96 0x2abe1ad8ae71c95)) (q (w 0x2fa4560c6e718cd 0x2c7619088d695ff 0x1b9c27f4b359c96 0x2abc59a4235846a) (w 0x7b474b44ff9532 0x180418082609533 0x1dcc2a484e9093a 0x1bf45d08f9f11ba))))) (q (q (q (q (w 0x23947ee8689046a 0x3dac1e282731532 0x33941538891038a 0x3dcc46a80cd01a6) (w 0xc344758ae7119e 0x392c7f580f90642 0x14740d087230eba 0x13fc36885791522)) (q (w 0x1c8c52687748343 0x13fe65b892e8603 0xc84186818b11a9 0x62e0d08e4b01f2) (w 0x26c40c58b3512d1 0x6860e988e88317 0xb92368cfeb0e75 0xc8447042e58316))) (q (q (w 0x62e0c5897305ca 0xb9634584031519 0x3e2201ce6d1385 0x16ec0c587ab163a) (w 0x3d12345ce4b0c4a 0x10fa4d8c75d0af2 0x14402288e901fa 0x127443240fd83a6)) (q (w 0xbd4021804f087e 0x1a2432c860101fa 0x1bf40fd8c5a81fb 0x2b0442f41fb854e) (w 0x1de42a485c51542 0x3f6344851d01fa 0x16bc22484b51dc9 0x39c0af833b0a82)))) (q (q (q (w 0x18c465828f011a 0x5840be81690786 0x23741f781fb01fa 0x3dac54c88e5046a) (w 0x33944648891038a 0xd6c06980cd054e 0x2354475864d0f42 0x235c4678f451ee6)) (q (w 0x13e43ae8a9115ce 0x26c4345851d0e46 0x189407c8321061a 0x16ec0c58e4b1fd6) (w 0x7ee3d58e6481fb 0x16be06f8d790a01 0x1722345cdb91451 0x27bc25486e1153e))) (q (q (w 0x1c6479149b18a3a 0x1b942ae856b0e72 0xa5c0fd86d3091a 0x7ee334863b0f56) (w 0x245a372ce851349 0x26aa526c9151972 0x37547a24a919b72 0x1df428e875d1afe)) (q (w 0x2a7e28e82db1e96 0x16ba2d8c7ab0b61 0x2ba446583711b62 0xd6c46787ab0b62) (w 0x3f9c40288e4955f 0x140447182df05c2 0x1ce436f86e10e2e 0x234c2bc88cf0a3a))))))) (q (q (q (q (q (q (w 0x3e0a16fc8eb060a 0x1c5c46e88e300da 0x172452c87390952 0x23ac16f8a5310be) (w 0x392c18288d3155e 0x235c46788ef0af2 0x2a7c07e851d0e46 0x3ada16fc51d1baa)) (q (w 0x23943bc88e90a92 0x74c0f3849d049a 0x23410680a90142 0x334384889100c2) (w 0x25dc0db85ad01a6 0x232c1e1838d1516 0x23240be8169052a 0xd6c557864d11d6))) (q (q (w 0x15e4725830511a6 0x1c8c46b88cf11de 0x58454f80fd0a3a 0x3d2c28e8dd505be) (w 0x24a2050c51d05b6 0x36e447142df81aa 0x234c1ad8f5d100b 0x235407e88d70a3a)) (q (w 0x24a628e8d910142 0x10fe31e83ef087d 0x20ca4bbcdfd1251 0x39b44714a538c7a) (w 0xd947ad8b5c94b3 0x296254fc731054e 0x3f44678a9f1eba 0x224252cc0a111aa)))) (q (q (q (w 0x295446e4aaf819a 0x20cc1f083ef00aa 0x238c0df863b1e9a 0x147439c86e10e2e) (w 0x23ac07e897711a6 0x1b8463987829067 0x29561b887390dba 0x3db40f28e9701ae)) (q (w 0x3f428e883311ca 0x23bc05088d5054e 0x20ce4bb88d314b2 0x22dc0368a531009) (w 0x8d434488dd04fe 0x2d9c402427f8a3a 0x9fc47281e51d2e 0x296447788330d66))) (q (q (w 0x14744bb88d3054e 0x24a405088d501fa 0x147458988d284ff 0x3e0455748339252) (w 0xe744198ed1188e 0x15e42bd88ef1196 0x235407e875d04fe 0x2c545da427f8142)) (q (w 0x36c48b8c9b0f42 0x20ce398877d01ae 0x9fc494c51d1d11 0xabc16f898a92ef) (w 0x315426d89b117ea 0x2b7c4198abb162a 0x32fc5da8f631332 0xe2c4bd893b1b3e))))) (q (q (q (q (w 0x24bc39887a107ae 0x25dc4c189851e36 0x3f42dd84f90efa 0xb7e07b827f0142) (w 0x3f428e81fb20ad 0x20ce53a8afe83f7 0x1b44eb83fd087d 0x22f436e86e118ee)) (q (w 0x17245c68739093a 0x146c4c5883310be 0x26744c281fb1332 0x147416f89771306) (w 0x264a0fdc0a101fa 0x9fc28e81fb1d12 0x9fc28e8e8f01ee 0x1d744948f2a83f7))) (q (q (w 0x15e42ba827f0142 0x9fc28e8e8f03f6 0x267c64689b283f7 0x13942f687bc85bf) (w 0x2a7c1698f5d0eea 0x33b416f82a71f6e 0xb7e3a887230eba 0x2a7c201cf5d0805)) (q (w 0x26aa3dec99f126e 0x1ce403287171f06 0x21a413083ff134a 0x34c06685491d8e) (w 0x3c9c57c8a9b06b6 0x28407e851d09f2 0x3a3c3de426183f6 0x28407e851d04c2)))) (q (q (q (w 0x252130c1fb04fe 0x9b43378f2d1eae 0x1f3c3bb87531016 0xa5c4998af31746) (w 0x7da04ac35b15d2 0x15ac67d8f2d13b2 0x127404a85490aba 0x10cc0cd83711092)) (q (w 0x2b5c57e8ae90b66 0x26cc674835b0b62 0x1d7449989b7133e 0x14742dd872309f2) (w 0x7ec13f80a101fa 0x37443d58ae8812b 0x89c48b47bd86b6 0x1d747db80d701b6))) (q (q (w 0x270c0df8f4081b7 0x2bb40ee8d7b0e2e 0x3edc3de835316ba 0x3edc3de84030eba) (w 0x89e07e81fb0eba 0x272c1ad8f5d0d15 0x25407e851d044e 0x2a4204ac1fb0c22)) (q (w 0x2e3445f806d1f06 0x26944cf89330a3a 0x36dc5f442278a36 0x26dc113885f14ea) (w 0x7ec05080fd0a3a 0x28b2113c261012a 0x1b8438b850105de 0xbbe28e8d7b0dba)))))) (q (q (q (q (q (w 0xbd43bc81e31da5 0x33417780d718b6 0x338460f8dd11eba 0x1acc130872306b6) (w 0x152407e81fb1da2 0x992177c51d0b8a 0x26f4460806d14a6 0x172425484ad05de)) (q (w 0x3f413080950a3a 0x7ec3ae82271f6e 0x1c5c7ae8a2c85df 0x20cc4e7873906b6) (w 0x25411382ef10be 0x9840fd80fd0a3a 0x25613f851d1d1e 0x326c6458479182d))) (q (q (w 0x148a113c7a106b6 0x3b445cf839d019a 0xb7c3598227133e 0x3344294227949a) (w 0x273c7688b9f15ee 0x15d4113883b136e 0x98631e8b4e844f 0x15e42bd8e8f044d)) (q (w 0x2840fd8611012a 0x147413f84f901fa 0xbbe070901c812b 0x3392201cf5f1f01) (w 0x3a3c4cf4479837e 0x14747f38a908a03 0x26b449981fb01fa 0x147428080950142)))) (q (q (q (w 0x272a280c0a104fe 0x2a7c16f8ec7034a 0x28c20d2c75d1f6e 0x36c7b682df8f7a) (w 0x36e3ae8fb701ae 0x1d747db82df1389 0x3a5c52a89ce85bf 0x36c16f81e51fea)) (q (w 0x28428e84f9034a 0xa9c07e809504fe 0x36e0fd875d1f6e 0x2f240db8f0b1d2d) (w 0x2a7c7638b99138a 0x1d747db82a703ea 0xb7e6dc8a22834b 0x14744e2835b1eba))) (q (q (w 0x146e07e81fb012a 0x3fd474b8b6704c9 0x1acc0d2851b03ca 0x13e43ae8fb701b6) (w 0x254050851d0e46 0x3a3c0fd82a701fa 0x36e280827f0a3a 0x3edc0d28ff5139d)) (q (w 0x3a3c391875d044e 0x140406d85790af6 0x28407e851d09f2 0x25604a81fb04fe) (w 0x21a41458a8b0785 0x15bc81e8bbf052a 0x23e47848915117e 0x28407e8933133e))))) (q (q (q (q (w 0x5bc0bc818502c2 0x28613f80950306 0x2aa206dcd610e81 0x2ebc45e41a59d12) (w 0x36c0d28e891226 0x6140b080fd0a3a 0x2540c1816f02f2 0x352206dc0a104fe)) (q (w 0x334c5d588f115ee 0x28406d8a270c9a 0x2540c2817902de 0x25607e872304fe) (w 0x1c42050caef1355 0x3fbc1a982a911e6 0x16c206dc7510e5a 0x3f649089c3129a))) (q (q (w 0x69632b8283205d 0x3d7a0fdc00907b9 0x2cc06a42279d76 0x2c6c1c08fec84ff) (w 0x40fc0df80f68517 0x146e6f889f68a03 0x63c3a990170b71 0x148e5798a9b050e)) (q (w 0x3c422bccea11be1 0x62e04a818b06d2 0xda65358ea10e81 0x90c52f457b8316) (w 0xfbc31c90188487 0x1c8c5ee45c58cd2 0x4054754468b8aca 0x21266f888e29067)))) (q (q (q (w 0x131c2e28e271d42 0x62c75087a90af6 0xb344b9418b89f2 0x44a2bdc095100e) (w 0xda42bd41138d3e 0x29d47d3861286d3 0x1b7c36e8689163e 0x72e01681ca8b8b)) (q (w 0x3e434fce2711a1 0x23ce04a88e09183 0x230447985251d0d 0x24ee47185791253) (w 0x25de22280470875 0x24a47508e271275 0x44e08988d69277 0x26c639d85c51105))) (q (q (w 0x3dba4ebcc690e82 0xff471088d707aa 0x2fa445782f10c26 0x1ad424e85db0aea) (w 0x1b7436f85c51106 0x23bc34487410e76 0x1c8c3b886590226 0x159457887071d42)) (q (w 0x1eb446b411391d6 0x44e7508e270226 0x2edc754859b0ba5 0x1c8c3b8867507de) (w 0x23bc2b28af10e0e 0x3a84475827b13ae 0x19640c588c10226 0x2bc438387230ee2))))))))) (q (q (q (q (q (q (q (q (w 0x24ec494856506d2 0x17164948ea11c4e 0x30ac32c89b118d1 0x35d447788d30e82) (w 0x39bc75088eb04f6 0x44c2b28af107de 0x24ec2e2879f1c4e 0x62c46089291d42)) (q (w 0x37c4511411386d2 0x3a8471388e48317 0x44e04a8113142e 0x1c042ff83b31add) (w 0x29ac39c45c58e1e 0x238c4ebc7171363 0x234c2f28c5693b3 0x376c29190170dde))) (q (q (w 0xa5c4ec863f15b2 0x233c46b87171746 0x1c8c27c8f1111c6 0x23cc2b28113012a) (w 0x179625386b48a47 0xcc6d985c50601 0x3e3a377cc7f0e46 0x341417d88af05e2)) (q (w 0x2c472689e30dfa 0x235437780d509ba 0xacc39d830501f6 0x1a244718717119e) (w 0x1594391902511d6 0x23bc3e5858913d2 0xc023e5c7ad069e 0x27a6160835b07d2)))) (q (q (q (w 0x1eb44eb87cb11a6 0x159429188e311ae 0x26a2291c11311e6 0x14943de87cb96aa) (w 0x3b5c4c74a279292 0x28544e08717144e 0x289e04a85230226 0x148a518cd35125d)) (q (w 0xc3c1cb4a4d9b82 0x3f44d58a2d0b12 0x29344c887bd1536 0x44c3918ed71462) (w 0x289c2b285230a4a 0x3f6291852504ca 0x289e292809519f9 0x16247f88dd51355))) (q (q (w 0x28a44fb8a2d046a 0x289c3d6834f1b82 0x148a1a7c525012a 0xc3c0814a27944e) (w 0x27a2526c52501ba 0x415c4f4c7ad0aca 0x1494089834f144e 0x149413280fd0a46)) (q (w 0x403441940fd8a46 0x17f21a7c68b098e 0x22d20abc7a902ae 0x37c451645239b56) (w 0x20ce06988908bfb 0x3f4513c3091091 0x1ea42b2834e94a7 0x6640ee8f56869f))))) (q (q (q (q (w 0x1cec80d864d0cae 0x36e45358ad9069e 0x238c46788d50e2e 0x3f41d381130f52) (w 0xd3e52988f30aca 0x2a7c1b5813713ad 0x277c58b89e3176a 0x1d443cf87311596)) (q (w 0x238c46788d511de 0x3f41d381130e46 0xd3c52988f30aca 0x76c1188c68826f) (w 0x43c086865d08ce 0x59c0a7814d04b6 0x101427e864d1192 0x1cec65e82e52036))) (q (q (w 0x1f9452782f11112 0x22d445688af1162 0xddc2c48fcb1a9a 0x23ac47388d903ea) (w 0xbea0a6c5e90e2e 0x39c0f18f81044e 0x311c066889100ca 0x1cec80d82a71da2)) (q (w 0x275c6dc814d1196 0x238c46788d50e2e 0x1d74529834f026e 0x2209bc0fd0226) (w 0x21020a6c4b3097e 0x327c7c08b1501c2 0x26944a0891b1da2 0x26944a0891b1ebe)))) (q (q (q (w 0x3f476e8136829f 0x15941618fae81fb 0x11da09bc6b31f62 0x1bbc73742278b86) (w 0x1eb439c8a6b1ede 0x298446788d711aa 0x159438c82b30e46 0x8c608980fd11e6)) (q (w 0x8c209bc7a9026d 0x16ba118c719172e 0x140a12dc5891ee2 0x1c2c13042c38f5a) (w 0x100c465426195e2 0x224447782350b12 0x3d740668365153e 0x37b446a8e851da2))) (q (q (w 0x235c1308a6b11ba 0x23ac46981bf0586 0x23cc2b28137119e 0x3f408987230462) (w 0x6fc6ea8f188463 0x14943ae8ed7131e 0x2a7c7ae434f812a 0x1494747834e86d7)) (q (w 0x3dbc0e08260869f 0x89c161899c8807 0x89e09b85650e46 0xdac202ce29133d) (w 0x89c49b8985139e 0x3b5c1a780951e26 0x89e08980fd0462 0x260c11a822b10d9)))))) (q (q (q (q (q (w 0x8ae51882c31332 0x3341b28825122d 0x3a147688f5d0b12 0x272c4c2899f046a) (w 0x1c8c714822b126e 0xd3c09b85650a4a 0x6fc130422b9dae 0x262a11ac985137a)) (q (w 0x8ac11a82c30806 0x15943918ed7044e 0x44c07e8231069e 0x89e2cd902681fb) (w 0x8ae73786e51315 0x3f61188edd01f9 0x3f416f423191ca 0x264a16fc2310a4a))) (q (q (w 0x159439182c31dae 0x3f450b82df0462 0x2712089c113012a 0x8c429281131d1e) (w 0x9f410240fd81fa 0x81625a843c8227 0x285438b8b3b11e5 0xdd473c4231812a)) (q (w 0xd3e750873a85bf 0x1c2c38086371269 0x100e07b80fc86d7 0x1c1c340803709e9) (w 0x33ac1ea8777048e 0x159439187ad06b6 0x1d0c1be825a848f 0xccc1ea86f111aa)))) (q (q (q (w 0x2a7446788d71fea 0x3f404a875d14d6 0x24ec20182310aca 0x8a4112865684b7) (w 0x42c25b81a488cf 0x18d42018565126e 0x8c43d480fd1276 0x12dc7488b1a8217)) (q (w 0x310c0d281571766 0x119c5cd863509f2 0x100c3e780fd1276 0x55e11887a90aca) (w 0x65c4a5804700e1 0xccc14b8b1b1766 0x2e6c0ab810b1462 0x18d43d487cf08ce))) (q (q (w 0x8c42b280fd0e46 0x42e49d84030566 0x100c118824704c9 0x55e085825b0a4a) (w 0x22fc02e84ab0201 0xff471489a51366 0x327c1e2826d0c56 0x1d5433d8b9b15a2)) (q (w 0x305c0b081971e76 0xf5416087772046 0x28c47fa835b0666 0x3f404a87230f5a) (w 0x100c15982310aca 0x30413285251276 0x96c292810b02ae 0x55e69a89368217))))) (q (q (q (q (w 0x18dc3d484c70349 0x1c5c59d88d6834b 0x55c0d289e91386 0x159407e87230216) (w 0x42e49d84030462 0x91e0f287351dcd 0x96e0858edd13b1 0x38b41b58f4f12a1)) (q (w 0x3a4c59742658e46 0x110c2db84b1180e 0x104c0f3806506d6 0x34c4678891034a) (w 0x18dc2b28265019a 0x24ec085825b1dba 0x42e11880fd0806 0x6963bc860305ad))) (q (q (w 0x3f44e08fe701ed 0x3de04a89490216 0x238206dc72301b5 0x201c2bd80f71d1e) (w 0xfe43064095812a 0x98c10840f78392 0x2e6c116889d0c1e 0xaac15488430423)) (q (w 0x6fc16a42318e06 0x1c4439a840484b7 0x235c118825b09ce 0x3ea482981570d4a) (w 0x410c2b282c31eb2 0x18c439185eb037e 0x42c04a83690806 0x3d543fd415781fa)))) (q (q (q (w 0xaa410883d88463 0x8c2108c7030556 0xda420181571d0a 0x1cd4388425b8216) (w 0x844303876b0462 0x18c47d481bf1eb2 0x3d747a542318bd6 0x414c12d84e70462)) (q (w 0x100c31887231eb2 0x148407e810b06d2 0x3a3c467423182ae 0x14840ab823104b7) (w 0x206c72d890082af 0xdd416f833d06ce 0x13e44b3822b034a 0x237418f90530422))) (q (q (w 0x159416182b3046a 0x181c4a080db1406 0x25409b8723037e 0x100c7ac86311f52) (w 0x3f408585eb06d2 0x9cc3ed41a582ae 0x1db40a7820f01ba 0x24040bb80c1067a)) (q (w 0x1f5c526414f81a2 0x53c7ae89a505be 0x210448081e702ee 0x69406080cd01a2) (w 0x36c18f8a0317ae 0x29ac4a088dd046a 0x3d64161860702ae 0x3ea420182b3037e))))))) (q (q (q (q (q (q (w 0xda4318813720a6 0x17ac39180950aca 0x24a204ac0fd0216 0x42c07e80950a02) (w 0x3aac209843a81b7 0x2bc45db80cd07ba 0x72406d85651b7a 0x181428086770806)) (q (w 0x40fc1f7862f034e 0x3f408585eb012a 0x16241cb40958e46 0x3f62cb850e81b7) (w 0x271c4bc8d0d1329 0x239c18f83210632 0x28bc51e89af0e82 0x4de0698c528217))) (q (q (w 0xa9c07280ed1072 0x27ec2cb8d2c829f 0x239c295852d1432 0x28f45058a2f0216) (w 0x55e77882f48217 0x26520d2c52b11cd 0x34e441c8d4f125a 0x29cc473852d13f6)) (q (w 0x282c0d28a190b2e 0x271a0d2ca3d135e 0x28e2108c5171d1e 0x24fa115c7511df6) (w 0xa24356806b0c7e 0x1e5c6588c551b3a 0x8c61c581d50f4e 0x1c24118822b138d)))) (q (q (q (w 0x18444aa84090422 0x1cdc71d88390a1e 0x28e2108c59714e6 0x1074248801b187a) (w 0x1cdc2878e3b0422 0x26bc26c85970c22 0x1c441b28b088423 0x13641538c6f038a)) (q (w 0x28e44ca8a250ea2 0x1c4c38a87190e2e 0x28e2115c73712aa 0x241c5cc8b8306ca) (w 0xd8c0e28371063e 0x31bc16c8729138e 0x8c632789550386 0x265418c822b0e7d))) (q (q (w 0x407c4e342318462 0x8d674489950386 0x2892132ce891329 0x1cdc11582350462) (w 0x53c4ca422b947a 0x30cc4bc414f9d12 0x20e457782a70642 0x289450580e501da)) (q (w 0x2864115814f04ca 0x28f450589af0422 0x20e2085c1a50216 0x53e00780090026) (w 0x143a085c10b11cd 0x39c428941a589b2 0x8ae2968e8e8423 0xd3a118c52d1879))))) (q (q (q (q (w 0x1be428742358c7e 0xb0e7118a3884cb 0xa9c5718ed11071 0xb0c18c8ea1132a) (w 0x26bc50588e714e6 0x81e10383c48587 0x33941ad87ad05ee 0x26544e382a71ba2)) (q (w 0x25547508319063e 0x3b8441c42df8e6e 0x282c73f80ed01ca 0x3272161c2c3135e) (w 0xd8e38b8a25160a 0x1cf42968e4f13f5 0xb7e16f814f06c6 0xd8e7508f991779))) (q (q (w 0x27ec26c872b1579 0xd8e1b1873d0a5a 0x15241b18ed91329 0x29743b08487067a) (w 0x1c5455c88ad149e 0x193c32482df1472 0x163c0a788e70c96 0x42c16185750b2a)) (q (w 0x2892085c9af1416 0x271c7d18f5d1b72 0x14ac190831f12f2 0x32a4505873712aa) (w 0x239a0a7ca1911ce 0x53c4ca8a19128e 0x37aa085c9af0216 0x15fc2e3414f8916)))) (q (q (q (w 0x188402881ee8587 0xd2c5d241ef8c46 0x3d65f88c2d01ea 0x2e419781350239) (w 0x236c267415182a2 0x404a16fc44d08a6 0x1d4c16f84c715e2 0xb7e39184db0ab6)) (q (w 0x156c2ef85db031a 0xd8e114811c831b 0x23521b3c7cd075d 0x260a1b4c319060a) (w 0xe5e1b488d3061e 0x474288800b0839 0x10721d7c32f02a2 0x1bcc77544039c76))) (q (q (w 0x8b21d7c3af0eea 0x107443a8d130352 0x2e242878e3b01de 0x1bcc33886c70d7e) (w 0x4d481187750eee 0x114c26f83d30232 0x2cdc0c685db0bbe 0xf1208cc55b0ea6)) (q (w 0x4743bb83810d96 0x38ec05c815101de 0xf4c1d787331712 0x176c3a9845309be) (w 0x156c2ef8195031a 0x1c8434084cd0332 0x4743ba8777043e 0x1ccc5c480b902a2)))))) (q (q (q (q (q (w 0x1d4c2268453075e 0x6342ad85db0bbe 0x133a09ac3d309be 0x114c09a81930232) (w 0x156c2ed85df089a 0x4d604a89be8233 0x26342a383530265 0x1d4c04a84db1c5a)) (q (w 0x1d4c39187750ab6 0x4642ad85df031a 0x36cc13f85468233 0xacc39184db1c5a) (w 0x1d4c16f81930232 0x4662ad85df0bb6 0x176c08c84c905bd 0x6b438841198ab6))) (q (q (w 0xc3c4cf41338356 0x441b14151863e 0x19c41af8776831b 0x9fe2c781188327) (w 0x150408c42df8f5a 0x17143ba43538f5a 0x1c8c2ea43638df2 0x1eb475083630a8e)) (q (w 0xd4e1a9855b0ea6 0x7421b1c6f31dd1 0xebe10a820d0c02 0x2fd41b187711ff2) (w 0xef42ff81dd162a 0x2bcc1a9835f0766 0xb7c3d687530ab6 0xd4e7508197031e)))) (q (q (q (w 0xf4e4678319125d 0x9c43548faf0d79 0x2fd41d780650132 0xef42ff81dd162a) (w 0x1dd43b8835f0766 0x114c37987310e6a 0x1eb43a9855b15e6 0x2660cb818f05be)) (q (w 0xabc1d7806501e1 0x77458a82f717ea 0xd7c1d983bd0bfe 0xebe57987750ee2) (w 0xf4c1a980990e46 0x1d4c2ad8af31d42 0xd4e0c782df0f5a 0xbdc07f829f1005))) (q (q (w 0xf4e41881eb01ae 0x14f457885ed2089 0x1c6402d83d30232 0x230c46f8971018a) (w 0x584579898d1206 0x63c1d78353032e 0xecc1af833d05be 0x1eb439187750bfe)) (q (w 0xebe04a87530ab6 0x281c69f82bf19c5 0x31473a8af107c2 0x240c46f8a090e32) (w 0xcf432c8095131a 0x1cd404c87750ee2 0x2bcc1d786f30e02 0xb7c3d687530ab6))))) (q (q (q (q (w 0x164478b409986a6 0x27cc38c8e62857f 0x156c579898d11be 0xd4c3d6875305be) (w 0x2544a24353812a 0xb7c1a98099075f 0x2bcc6ba898c8133 0x31fc75087530ab6)) (q (w 0x26416f89450f5a 0x1eb43a987c9012a 0xb7e2478e208133 0x2d321a9cad10789) (w 0xa7440582f70dfa 0x7147b583c5200a 0x3394153835b0f5a 0x28ec3ae8f7d11ea))) (q (q (w 0x33fc6b643d38e56 0xd7c0f88c9d17de 0x39477f82fb0436 0x2c00287ad0e6e) (w 0x23345d14405855e 0x80406b8a0f03a6 0x1f643f780ff0226 0x44e06281750362)) (q (w 0x159402d80fb1206 0x25c44618a071a7e 0x1eb4202898d11be 0x23d41e98ea1012a) (w 0x102428741b18e46 0x10167508dfe8403 0x136477080d51c59 0x34fc02d811288ef)))) (q (q (q (w 0x25c44618a071206 0x3ec23b898d11be 0x23d40d884050aca 0xf4c75080950f5a) (w 0xdc4a7845a81f7 0x11dc2b28361032a 0x1eb40088945193a 0x2541e980fb0227)) (q (w 0xd7c0e540fb8132 0x19d423f8777180a 0x6c63d684bd07d6 0x23f20e5c5950ba5) (w 0x15c42ca81a514e6 0xd7e39b84d91dc2 0x3a842e98e6313e5 0x38847b744058aca))) (q (q (w 0x1c8439f852d13e6 0x263446f87190aca 0x2641af848f0916 0x1c6475084050f5a) (w 0x2641af88df131a 0x1c1c12144058f5a 0x19d43b88bef0e0a 0xd7c2028b051a2e)) (q (w 0x44c07d87210aca 0x25404c87ad07a6 0x27cc2968c8081f7 0x159463f85c515e2) (w 0x11e44c687190f5a 0x1d547b583528487 0x90c5f787750cee 0x11e4089835f11be)))))))) (q (q (q (q (q (q (w 0x3ec04a80990f5a 0x281a121c7230aca 0xc6412183539be2 0x2544c6809511be) (w 0x37447f48c9e86bf 0x25141af835b183e 0x159407d80950f5a 0x1ef401b82c086bf)) (q (w 0x1eb43ae8f7d06b6 0xecc01b80128583 0x39453982f90b2a 0x226463f8477055e) (w 0x1cdc64e82c10226 0x2643d6824306be 0x17fa04cc0fb012a 0x85207dc3b3162a))) (q (q (w 0x1b5a089c94b00e2 0x91432a42438922 0x165410042c18c0e 0x29cc6aa83dc8403) (w 0x12c420482011a72 0x40ea1afc5950e6e 0xf4e2f5862b0352 0x22a20d8c5690361)) (q (w 0x16c76744058b2a 0xf646878ea288f3 0x4c0048a371e66 0x3c20e4487801e) (w 0xf6464e44ab8912 0x12e62ca84b889fb 0x992280c6f31511 0x1cbc07e42658de6)))) (q (q (q (w 0x14f62cc80ee81fb 0x3c2bdc5650395 0x15fe3d6827f0e3e 0x101453d818f01dd) (w 0x15fa2d7c00d08b6 0x9fc04c85af09b2 0x1bf4647457f8f5a 0x15fe727857e8b5f)) (q (w 0x1eb413f80130012 0x171600180ee8b87 0x15ee2e187ad0af5 0x1d9a2e1c6e31e1d) (w 0x18222e3c7650dba 0x3a6a2eac3ef0c7a 0xf62300c6a1082a 0x349a301c0ed01ca))) (q (q (w 0x27bc4e04649868e 0x1e3c357464b937a 0x19561c48ab48c9f 0x1a9678280511d29) (w 0x1af6582856309d9 0x1b1e37d870f1c69 0x1b960e48b191771 0x3e141ab834b1f0d)) (q (w 0x39405f46ef9d42 0x143a05fc4e1055e 0x143a270c7030e1e 0x206a38fc3db07ba) (w 0xd040b947659a46 0x1d9e1568ba482e7 0x8323b5ced50796 0x302c1e3476d8372))))) (q (q (q (q (w 0x2c407847cd832a 0x3e8c2d68f6a8f9f 0x30a3eccd01054e 0x6b431340c390b6) (w 0x2514399840f0352 0x169c2d08f228fb7 0x1fee04a898c8fdf 0x2d7a401c2971f8d)) (q (w 0x4ca412c1ad0352 0x1d44418c4d90e46 0x6a4006890c9073 0x30f44af486d835a) (w 0xce619c858c90eb 0x171a2c6c40f1049 0x22a627788258a92 0x22fe0d681a71dd9))) (q (q (w 0x17c61f085f11151 0x20e2454ca6110d1 0x19a430648398e5e 0x23360d681a70e42) (w 0x116a242c4850339 0x2d3a46dc5a30b52 0x23ce0d681a70c72 0x107247ac41d0349)) (q (w 0x158c61248fd8912 0x24365e6883e920f 0x24bc1ad872509fd 0x6ac6a482d4922f) (w 0x225a494c1a7001a 0x96c61e8fb7194a 0x21a40038011001a 0x96e00680070022)))) (q (q (q (w 0x1c12d8dd51121 0x29ba12dc00d0022 0x149c12d4935860a 0x24ee29588ce84b7) (w 0x16362c684951a59 0x33da4aacdb71541 0x5bc4aa85491cd6 0x24ec2ba88db121e)) (q (w 0x16344408689119e 0x1c008825b1282 0x3754434458d801a 0x233c2c6850f0e6e) (w 0x2504727893b0812 0x20e44b184d904b6 0x44003809510ba 0x298444b458d801a))) (q (q (w 0x1cdc3bc88691812 0x278c41886810f6a 0x116c2ae87531cd6 0x393c39188390b1a) (w 0x16ec111821d0d66 0x21743ae825b1282 0x340088007012a 0x1854203861284b7)) (q (w 0x163648b8936880f 0x1ce23dac31f0632 0x20ac1f348319276 0x257c38a883087cf) (w 0x165c5e7425b84b6 0x23f40c781489057 0x526289850f01de 0x13fc16a80d106d9)))))) (q (q (q (q (q (w 0x8a40d381ab043a 0x14b44204831925e 0x1594735874111b7 0x217439d8717129a) (w 0x340088007012a 0x96c4a488cf0f6a 0x259e2968e869277 0x163c4bcc5590bbd)) (q (w 0x1d6c1da83b3138b 0x3c9c39b81331e2a 0x1c008830f10d2 0x271e26c8229001a) (w 0x23d6229858f11e9 0x1cac46789c70e75 0x257c38a825b1292 0x874114893b06da))) (q (q (w 0x1c5459d8890938f 0x1c49d895f13af 0x271c4a2800d0022 0x13fe159872b09fe) (w 0x252449dc56719e9 0x21d212dc4ff04b6 0x96c4a280950a4a 0xc64467425b919e)) (q (w 0x96c44b87190e76 0x96e0068011000e 0x13fe2b1855908b5 0x1e5a43acd610e75) (w 0x10740a484910716 0x5263d385970e5e 0x13f2048c0eb0121 0x32a43f544fd84b6)))) (q (q (q (w 0x27662958ea8938f 0x22424efc9ef1081 0x14f43f549e39dfa 0x14f6295850f0a2a) (w 0x14ac4228e750fd5 0x115c3a089fb9c46 0xf74225845107b2 0x3aa418f8a1984b6)) (q (w 0x96c225845108ae 0x28be1878e66944b 0xf741ec89fb1ba9 0xc3c225845708a2) (w 0x224439b886904b6 0x28c639384f293f7 0x36e251cc3211951 0x28644484a3b8a56))) (q (q (w 0x13b251ecea11433 0xf6c1ec81a50b9e 0x1cac12d89fb07ba 0xbdc1038b988b9f) (w 0x3752103c2a71f46 0x1cac10388690a7a 0xf741ed8a3d0b9e 0x115c2288a251966)) (q (w 0x22441b8825b0896 0x16d438f420793f6 0x1df45128cb30222 0x112c228820713f6) (w 0x224229ec25b08ae 0x114410387eb1c56 0x21a412d84570896 0x24b444842078a7a))))) (q (q (q (w 0x81e10388970a7b 0x15d444087330e3d 0x226c53a8a491d8a 0x1d14103825b0ec6) (w 0x1cac27645cf8e2a 0x173c51ec54913f7 0xf6419e835b108a 0x11445128cb307ba)) (q (w 0x173e12d844b08ae 0x96c1ec83dd1479 0x3bbc0df890c947b 0x388c4568ea114ba) (w 0x143c39988811d8a 0x81c12d83dd07b6 0x28f442287450b9e 0x24367508e229103))) (q (w 0x1d3c394860d037e 0x29743af8bcd0cb2 0x22042ba8a49115a 0xf6422b83df147a) (w 0x81c12d844b08a2 0x81e42287150e8a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1823994134176776196),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,981897982155915292),(12,7261835529744121302002566739337220),(13,9408979023553500029150),(14,77380587593332631719485585),(16,15099961385),(17,792726454290980997),(23,108313439338637),(27,1153060606586691772),(28,262470492037476336092465086468),(29,77380661380308928101482672),(31,130868802688602808906743815),(37,1035941177416278159),(44,9408924972108614082722),(57,110513066672275),(58,3166850113202627106908418604445470220431294481),(69,389300641935232441916208542080267184160785),(71,4422080338314117699579800034803847),(72,4503227301542266204636248473313425),(74,2072663),(76,139103321989303),(80,1026920776504639542),(86,15620214017936376680060815445055422484),(87,130869245478019521155612691),(95,968374535534575763),(97,73751596254952032952402068),(100,968373436358566035),(109,4685869359321949069343),(121,117659959279767),(122,633898146196650609570183643295),(123,9003074083391570092165),(124,11274756136),(125,626455997522892336470261244054),(126,1148541614467727558),(128,1785050137593111554417577196421128),(132,1785000614852978234564148115701768),(133,7181353014),(136,968380035039142047),(137,70125077028004430244610182),(139,8080475631340185878675),(140,1153060607929073883),(145,981889732597473426),(149,708130115659372115451963482134),(153,1126035163149123747),(154,139102583783488),(155,125906229543045),(160,8117414155484147056661),(163,703178657696796512912113115156),(164,42373807876991038522765108234824073350),(166,1085487370991116421),(167,67405252300894482151415941),(168,105565330546713),(171,69520835587228885514117270),(185,4685909879623765975069),(190,702640713216827416),(191,85768417058849),(197,126459138850872),(198,89620802142363),(201,9445872508950931841197),(206,262470492037476332793191841836),(207,9408924951217087725728),(208,15237762775848433016926),(209,125908511432852),(210,135254830145734),(216,626466879183533538225990041768),(218,10773132750418941878276),(225,1148524020133961878),(227,8707908163811694452869),(229,9445746396616157946057),(230,1026915284316102788),(231,1026919682362613892),(232,1026919682631049348),(234,1148524020133937318),(237,262460819745340580137078677510),(247,609138438975003871658447847592),(248,1035923583082487942),(249,1035927981531652230),(251,9445872513900143747260),(252,1071983720276877513),(253,65894242622850079749456006),(254,1139532215585505332),(255,138552827117654),(256,9076811512392852299977),(257,160950945523554994069216428040),(258,7637857378905661513864),(259,5111724358124340551198634662682737),(264,9076798001592627814550),(268,1769972931565568044),(272,2854842513474000280329566383196065650500247714),(275,9408920465212465315952),(277,4899479577),(278,102266259734690),(280,8389206041),(282,1085495618402066548),(283,13134604253569890099245),(284,7785160729),(289,77380144848943670346965168),(291,1040435979809628329),(298,5679292592766211999118377204523028),(299,1612345298225864751),(301,1335409),(302,1612345298024652847),(304,1031445274437165220),(306,134705074331846),(319,1153060607929049303),(325,70126220802705890685010056),(327,869296994543485073),(329,10330568524683177787400),(332,9335079445721226248392),(338,529891535785952985963042103442),(344,837769598330101906),(351,77380661420837475651690679),(352,604186074354943536044874989709),(353,106389051208812818512216095),(354,93091014604860055328464916),(356,1724940787072729168),(358,123151745482793),(359,103366241058964),(364,1107989974220185750),(367,8228238763155584000133),(369,1098994319703179412),(370,13208377720165559361615),(372,323987365606065701964321156655131144691720),(375,9371770235597569949822),(376,3449191),(377,8389320729),(378,104465886920854),(382,2892057),(384,1153060607593316540),(404,130870721258093759498174490),(409,9335065917328211648672),(411,9076897086833086128283),(412,2150173131189928875084353894891550),(422,9408852893622244491421),(423,15100870772),(424,631407152995754114171500994708),(425,125358687567928),(426,1139514621251829917),(431,70125999540869394259697826),(433,134702926586022),(435,279807092827397355873333805088),(436,12214280245),(437,1040447525889581191),(441,1144014365272825887),(450,1148524020670759074),(459,12215287865),(463,42540468506038256928231207263385436319),(464,123151745491031),(466,1144019320927789214),(468,108505778346419773397311553),(471,16980295843),(484,633898145016045481903791554720),(487,1491011),(489,609138438938101360918879723692),(490,9335178524913699397813),(491,140204712665245),(492,887298196832829572),(493,896305396087570564),(494,950348591616016516),(495,124804368744580),(497,13134644785966536564809),(498,68009752068147399820951688),(499,1837510434241421316),(502,8560226111637156855941),(509,1026932878649892996),(513,609136020754357694537387278535),(514,9445746393866841956512),(515,886463599641378489965073776712),(523,74357129229057803783684231),(525,963883583378350214),(526,1035941177416278150),(527,1035945575462789254),(528,1035945575865442438),(530,900764460460318744),(532,11275010088),(535,9445881507354093740240),(536,1785050137593111662507816745353224),(537,819741999438700567),(538,8560104498502420471974),(543,8449545644995675234440),(547,15053020595190753755202),(549,923326993851793540),(551,125908846616709),(552,932334193106534532),(554,1008928926440464542),(555,986377388634980484),(556,77380144857966263972266129),(557,119860593524899),(560,4612235513113841639501),(563,9445872508950931792053),(564,703177750449056501326776868884),(565,126941195970631135958433804),(570,77078356160951919358484642),(571,9335065929422772338834),(572,693273020434064476669653205009),(577,1657386792527716423),(578,2150170653798176453410861072367660),(579,4564081967666118052877509807964262),(593,126035128835749417312296977),(597,8486484173537817460935),(599,2271892346101135253292025345753104),(604,9445746393866841620625),(624,122060220711091),(631,14765555860),(635,12080316481),(638,76472860093812657825546353),(639,123709890871459),(640,1153060609405583580),(641,633901773675247879287813349545),(644,38387453520385336395939878),(648,122060220711062),(651,9408965501208202059959),(653,125357747929144),(657,14130732915706537893910),(665,124825870961239459784966194),(666,129661795582611912733114394),(669,134155116699796),(670,80273342496821),(673,63778184421401),(688,9335151509363181977757),(696,77380587539285588571701428),(699,119688342092277903713206338),(700,15100870757),(701,9335065929424383320257),(702,14093884496543895789647),(703,76472860093842898354847876),(710,139099160182836),(719,9445881507353221144751),(726,9002857884217955950761),(727,138003139313814),(728,626471413245598849251845357727),(729,1144037465621446814),(731,1071984270166769830),(737,1711436585126035507),(738,819742003734659205),(739,1711436585126035516),(741,2535588435190149223542019976560672),(742,1400689311288770622),(743,532371345316069263339720532081),(745,9445746397716005118153),(746,1062975419631083684),(748,125907571474579),(752,76473450434700800018735264),(754,13577312605488510771217),(758,15436906723),(760,114853413662641073013882917),(763,14094316844858177626215),(764,13134604254669603110948),(765,13134644792563807584292),(766,139653278580792),(767,1139516821281816738),(768,9408884439714182652111),(769,7932987261437885997188),(772,1062977070777794724),(775,1071984270166614182),(780,1612398074918641702),(782,105015844151461),(786,11274821689),(788,125357748822163),(804,11363757329598631878681),(805,1008916280579620928),(806,16980025501),(807,8855513638300898812078),(808,105559022280728),(809,1144046262788087982),(810,7932969247040450322582),(811,77380587593326032837787810),(814,279807395833728110513388732462),(815,9445818460256972906672),(830,1135039063399366860),(831,1135039063399366828),(832,1080994217999302828),(833,1135039063399170220),(834,1135037413527748780),(837,1139543211977056457),(838,13208377720165357772847),(839,115465993148859566883962927),(847,92364815663144),(850,1148550411634647175),(851,810733704968315012),(852,1144046262788341966),(853,1144046262788341934),(854,1080995317645164718),(855,1144046262788145326),(856,1144045712428351662),(860,1657421977235603536),(861,13577312604388260708369),(862,73752924618707915652055245),(867,13758783636),(872,11275239477),(882,1044961019779252357),(886,9445746397716005101769),(887,77379554359463681237180473),(888,869283245211238424),(911,74357129229031411410845828),(932,14020088509751603200059),(934,1720444884026376251),(935,1026940575633997924),(941,1144052860663316666),(946,1445725307562344510),(947,8892199938873414262946),(949,348490022376541597985392620583243331420320),(950,6494033129601170997381),(951,86867257516055),(955,1153060608667254972),(957,1148536116574019782),(966,626469297182814283415147675804),(971,1153061708313116862),(972,14093884498192089202719),(986,139099160125465),(988,77078245471472032650027186),(989,2576083914037667158376979762454536),(990,76473450290564168848580770),(991,1751958533056086060),(992,1842030525603495980),(993,138550545416244),(994,1032479775975929095683020595220),(995,125359358738488),(996,1153060609606557853),(997,8264961063932178137113),(998,77379554359468629844836509),(999,963857191810539654),(1000,14352044320389790793794),(1001,3547409),(1002,14499618272979467206722),(1004,4990076942224366261622193570201750),(1005,1044962120633180246),(1006,1107994922022486151),(1007,3514649),(1008,3547417),(1009,3547421),(1010,3547423),(1012,262460819671553603842240454660),(1013,1008926177124515936),(1014,1085491218744877213),(1015,9408843898519966613556),(1016,968389382095954055),(1017,3481897),(1018,896315842521899142),(1019,14794766178158820032578),(1020,14942340130748496445506),(1021,139102583685172),(1022,1819512527466643500),(1023,139102986625172),(1024,2548021),(1025,1085495066498506915),(1026,15301541912),(1027,123158724812887),(1028,3547445),(1029,1153027620096827559),(1031,8117513257767505510534),(1034,3547447),(1036,8855473082259450224692),(1039,9371954918371362455710),(1040,3547457),(1041,454911394811551769),(1042,1711489362825150524),(1043,3252551),(1044,68726255444041),(1045,1148553160010948758),(1047,63777513340953),(1048,1135041259402190900),(1049,815233455969320984),(1050,9003051565391419875492),(1051,126035128804232467466305562),(1052,140204712845475),(1053,1144031963700273247),(1054,756685010740740136),(1055,1026900988382969956),(1056,900800198816596040),(1057,864771401797632064),(1058,1134987379439861884),(1059,1040453574143393993),(1060,15301279768),(1061,1616862093402554430),(1062,9335183030162929844424),(1063,1785067471473744751977227037753366),(1064,1153061706366836926),(1065,1143994578694602878),(1066,1080944183911415920),(1069,869298644079460514),(1070,963850593599782998),(1072,14056855885013754445856),(1073,1076477972109123721),(1074,279807698323468965197577322528),(1075,3514721),(1076,819735405523927094),(1078,9076843046386605293731),(1079,3449189),(1080,3481957),(1082,105565196812313),(1084,1135011022027219100),(1085,3481959),(1091,38388006967746293204910118),(1092,3481969),(1093,623995531359238162279860240532),(1095,15237560107816880586802),(1096,80273342496792),(1097,1008886589873487968),(1098,13134644792563942072388),(1099,810728206269186100),(1100,77379554359464781218594973),(1102,9076843046387410083975),(1103,5192925804921273132636621099106478),(1108,819735405523927093),(1109,5679314875989667099701045744574484),(1116,5756032705080064180249),(1117,1031430430090764457),(1119,129757943210147),(1120,11275001896),(1126,1139543212245418147),(1133,7379355228705554898969),(1140,15237582624166085640230),(1145,132506520723619),(1146,74357424422003927749820550),(1150,1035942826683719814),(1151,38387896215216009163317279),(1155,1153045213423935648),(1158,15100870781),(1159,711649014467035166),(1160,118210789040263),(1163,139101174259764),(1164,968374537145335958),(1172,134152566628380),(1173,13134604257418516668452),(1174,434201),(1176,77380661380308926490812592),(1178,1396149973036736534),(1180,1906764406487333341644869779767316),(1181,123709488013469),(1182,65894242622850078675615876),(1183,8560081978854747472005),(1185,1080995317645164711),(1187,6509994009),(1189,1044931881915957381),(1191,1153045214430617760),(1192,9335065921724982919302),(1193,96718751334932021088878623),(1194,38387453493361539474456608),(1195,1085493419378811016),(1196,8781695141208258961583),(1198,9445872500153832145056),(1200,139103322169492),(1203,4899282969),(1205,8781695141207319584934),(1206,8892362091551219843205),(1211,1044949476249731207),(1212,1153045214564933792),(1213,9445881522746383933623),(1220,14020088513050473963580),(1227,11275010113),(1232,1135039063399170237),(1233,8560329705973257527462),(1240,13422723159),(1244,314470019017617729175188652064),(1245,1139543212245459092),(1250,1153045214363574432),(1251,8265123243004034220057),(1252,609138438938087863865838977175),(1256,532533),(1257,1085493418707771593),(1259,657599221734547543),(1260,981897982155432025),(1261,1148541615004549255),(1262,134155183751315),(1263,7379355228705555120225),(1264,8228180212511533465736),(1265,657599221734318145),(1266,609136020754357694537387278470),(1267,1144036915261579422),(1268,626470203840308014891025211561),(1269,116011228913830),(1270,2576175538829464527169595507990557),(1271,7785422921),(1272,9408969986663605567636),(1277,120960373522613),(1278,14093884498193834369118),(1286,74357129229057799958372487),(1292,657599221734449208),(1293,9335115478367811158180),(1298,657599221734449217),(1299,125348688093208),(1303,4899397657),(1304,125908175847572),(1307,1080983771162443888),(1308,6509895705),(1309,6778789913),(1311,8265123243003834048608),(1315,1008923977160794176),(1316,1720444885033271358),(1317,14093884498192558907423),(1318,10330568524683647590420),(1319,3416421),(1320,287236245327382477558554165316),(1323,1376309),(1325,14093884498192760234015),(1326,3416445),(1328,450613),(1329,1153061708313116883),(1330,69218419579299602711494788),(1331,1098993768873492613),(1332,77380661420846272550281435),(1333,13422501975),(1334,1080943078694789144),(1336,1153061709319864540),(1337,122060220588179),(1338,3383679),(1339,3137917),(1340,314474553190408551085338230815),(1341,1013428127551529110),(1342,8523251546600475107475),(1343,1098993771289411717),(1344,115462211281029),(1345,138002199650437),(1346,309521886338996907253506474064),(1347,8744567407048492089396),(1349,869299742987010207),(1350,1612349146651205702),(1351,8389328952),(1352,125356540100662),(1353,8389058613),(1354,55531176132633),(1355,77380513828852892863684768),(1356,1040435979809603719),(1357,1148557007965921461),(1360,314473646274705433077383626784),(1361,2576168111189302646921681460396064),(1362,9408979012007419617453),(1363,64987179143083960426365063),(1365,73753182891143743537709225),(1366,68725987008568),(1368,68308072331366739116097560),(1369,5152341173534926836467689682354326),(1371,1040449725517078678),(1372,1720444885033402462),(1375,1720444885033402430),(1377,6752310062980900307046),(1378,999917328266420359),(1379,1148550411231920335),(1380,15237406955739917246486),(1382,3121511),(1383,135802303979668),(1384,869296994543542434),(1385,53330005368857),(1386,120960038019220),(1388,9445818456959310438560),(1389,3023207),(1390,9445872508951536042172),(1391,8265145769249180598430),(1392,125355265032248),(1393,968374537145360519),(1394,134153036538003),(1395,12080971833),(1396,9445818439365111021737),(1397,7933005284632488460420),(1399,6778716216),(1400,125908847050953),(1401,9445872513898734166197),(1402,1148522370866495638),(1403,869295344739147911),(1405,1107989974219931795),(1406,140754468380829),(1408,2576175533993503016825790451154975),(1409,5906030645),(1410,125908712800453),(1411,1044947826982305928),(1412,124807187701924),(1413,3416373),(1414,9076766473647195152519),(1415,112713432014995),(1416,69822882498114117493244036),(1417,5906112565),(1418,855784546259771542),(1419,1148522920622260386),(1423,3383655),(1424,1108003719927218247),(1425,63777589254200074196631684),(1426,9076622340864584368191),(1427,9445872500154973159629),(1428,140204712927420),(1429,38387564232372776082063408),(1430,38388006967746293205024816),(1432,1144045712428294318),(1433,14093884498192089227295),(1435,9224371956933029240979),(1436,8560158544446727987336),(1437,7785340953),(1439,8892235973167320187016),(1440,309521885637763895933809229853),(1441,3121509),(1442,14020097521897922011165),(1443,74357940935342691024781490),(1444,112713432014996),(1445,120960373399685),(1446,9335178535359395406012),(1447,1044961022799585444),(1448,13134969053386245947428),(1449,86867928686625),(1450,63777580441625),(1451,8389402649),(1452,9445881522749001547998),(1453,623995533130310267332200071364),(1454,1139514621721690274),(1456,38388006895683748747452445),(1457,38387896287284599861264464),(1458,7708197100478817968404084289929252),(1460,16913301592),(1461,9408663734191759048854),(1462,99516138307731),(1463,74357940741665912788271252),(1464,75566866777478066511241399),(1465,3514711),(1466,9445881518350417797303),(1467,9408663730893022838934),(1468,1711437685778645084),(1469,42041825443638678169279933591151755396),(1470,7708197100478817968404084290191428),(1471,8892344059559316570269),(1472,8855464076159572877366),(1474,9003038032051945513128),(1475,9445818464106941382829),(1476,1108007568822427798),(1477,1148555905367113890),(1479,9445602263833211363488),(1480,633901471333153050184327233708),(1481,55531243233305),(1482,114852565098911131373248581),(1483,7785160757),(1484,1098981675453816996),(1486,9003042535651304448173),(1490,1085473625552068770),(1491,1098977826827509908),(1492,93695551328666361425813529),(1494,76775645023141753464930473),(1496,869299192425062449),(1499,16980336836),(1500,1044961022799282309),(1501,77077913371520365246292130),(1504,762601591975068479025706147860),(1505,77078319244940828349309135),(1506,9224480056518695641235),(1507,100615985537171),(1509,5192928280801167231442936556495010),(1510,14020088513050473963612),(1511,135254830145686),(1512,134154848600212),(1513,75566940623001156840734867),(1514,3137893),(1516,8892344063958369771656),(1517,9445818464106941358256),(1519,77378373754332164943773841),(1520,77380661164111952100982929),(1522,77078097884006443927306402),(1523,72846082535909922618753184),(1524,14093884496544566927454),(1525,2150128559605231334346751075393563),(1526,14130728433550205943844),(1527,1153060608667295932),(1528,9445818439364506919072),(1529,1724939137335443526),(1530,117658348609669),(1531,633897844481704544924962390160),(1532,13171538285660035973180),(1533,9076811512392852299974),(1534,1108009218089869510),(1535,1108003719121903763),(1536,118210789040275),(1537,135254360244374),(1540,869298644079460476),(1541,869298643609600157),(1542,309521886228302928163606331430),(1543,314470321470415540720478142508),(1544,77379554359460933263442077),(1545,77380661380311127124476073),(1546,7785160759),(1548,38388006967746293205008422),(1549,14093884498192089145375),(1550,109958948118552),(1552,77378373722804218773110941),(1553,13208440781556264263750),(1555,9445872500153832251552),(1556,703177750965524787600768081940),(1557,626468994951359375908892221589),(1559,9445818456958974943392),(1560,389300641935207681905832873525591345864708),(1562,8892375592454497812616),(1563,1139533865859792992),(1564,9335137974922383736992),(1565,1040435979809603759),(1566,1024088),(1567,7785341001),(1568,77380144857962415681773744),(1570,1013430327111630998),(1572,1040432131183132807),(1573,2007128),(1574,16913301621),(1575,628947897897755379059177734292),(1576,314474553190408551085539557407),(1578,1108016912255041711),(1580,1107986125795221654),(1581,76473819180408546650243222),(1582,1612349146651205670),(1583,1040435979809628310),(1584,9445818456959444811983),(1585,8560329696077853819015),(1586,1148541614467727510),(1588,13577375657532561612848),(1589,815249400767201437),(1590,105565330546729),(1592,1612345298226036774),(1594,633902378470248625024578281678),(1595,15302295669),(1596,5192923331761572848966106965835986),(1597,77380587620352029118341288),(1598,77378373745326065200660625),(1599,77380587377132908953485472),(1601,7047444454062500708488),(1602,1098981675319574661),(1603,15385147566807594008612),(1604,77380587534779238151790760),(1608,13208364209366676987945),(1609,96718234826097957221507104),(1610,7932901679850289528979),(1611,134155184300228),(1612,633901773896662832675353378978),(1614,139103322169540),(1616,67102393472023290447011975),(1619,7674777890300112208007),(1620,6510018585),(1621,1098999269451800733),(1622,1148536116574019785),(1623,114861087508179586625601596),(1625,981897982156210240),(1626,11437535302542707580966),(1629,1657454962584436816),(1630,13208440776058035019846),(1632,693273021061321334668216442902),(1633,76774722469722402436710526),(1634,115758115495227372037423126),(1635,75566940623003906559590578),(1636,14020097521898996146236),(1637,623994323614019179415977984160),(1638,14020088509750529450013),(1639,309519165997544756919495245870),(1640,9408979022453853921468),(1641,1098981675453816980),(1642,9408979023553701462238),(1643,9408884439712303276198),(1644,77077913330981370322133154),(1645,9298127387684947132540),(1646,631425893670531660572136030370),(1647,869298644079050780),(1648,1139516820879220884),(1649,13134604257418516668484),(1650,1139516820879220900),(1651,9445881489759759950000),(1655,9445881516150925017278),(1656,633901773564567404400195633314),(1657,1098999269787467924),(1660,108312969494662),(1663,127008023060630),(1664,968378385771700374),(1665,9297974246605583335548),(1667,309520072655074539185241554980),(1668,76171329655755785660235924),(1669,9335137994716478775460),(1671,65894390187793823386845316),(1672,1044945627757215825),(1673,8892375605650314944687),(1674,693273021061321328070676889617),(1675,981902380337037398),(1676,9445602263833748308143),(1677,9445602263833748308127),(1678,6778429481),(1679,124826276771579287373799446),(1680,106115154485405),(1682,122060220457095),(1684,122060220211335),(1685,1040455223679312073),(1686,127008492937417),(1687,122060219670551),(1688,8892371093253386739848),(1689,9003038044147445563524),(1690,1139544859096817827),(1691,1139536614907371721),(1693,74357129229057802106028178),(1694,2576175539736011340464119670374431),(1696,73752887693690172526362772),(1697,633902378211985201893505482950),(1698,124807321936022),(1699,9445602263833278390417),(1700,99515802632220),(1701,693273020434118519865450110998),(1702,38387564200851427920691238),(1703,118210990350469),(1704,9076766473647598149791),(1705,8892375589155761168519),(1706,1044949476249747589),(1707,1098993770954137747),(1708,633902378359595187678180262094),(1709,7674750867053080666247),(1710,8523395679379461947524),(1711,12987449133546267705376),(1712,105565196328985),(1713,1153061709319905485),(1714,76775645023126360302100630),(1716,7895918079571503816727),(1717,628946084324738670260160675976),(1718,1067478469435760772),(1720,140202431144134),(1721,1076486768202145926),(1722,458805),(1723,905331838540906661),(1725,7785422935),(1726,125908175888532),(1728,1035950524204638342),(1729,77380661434355418943291554),(1733,609136020865038158979241525385),(1734,74357498236005668642668679),(1736,720949),(1737,6510272565),(1738,8560329705974398263431),(1739,855784546259615879),(1740,13208440776058035019814),(1741,2535588431865492539137347690135584),(1743,9408979023553499766974),(1744,74357424376962982666748038),(1745,14093884491596093440062),(1746,77078245444448234050519202),(1747,1040432131183288470),(1748,8389402697),(1750,73752887527039391577047172),(1751,76473782561666368001245357),(1753,134155184259205),(1754,73753367372096930460377261),(1755,1007704),(1756,827480),(1757,9002898420463094104198),(1760,6778707993),(1761,792726454291046533),(1762,1035925232349929606),(1765,9445881516150320775343),(1766,240188176162233725023968010262),(1767,69520245214845237038596230),(1769,8389435480),(1770,5906030617),(1772,77380144848956865694474416),(1773,9445818456959444811977),(1774,63777513332761),(1775,70126147096801536703266948),(1776,120959769223301),(1777,8191345278856656502932),(1778,68725382766617),(1779,8892375602350102446216),(1780,63778184429593),(1781,7674750867053080649861),(1782,5906112567),(1783,55531243315255),(1784,827448),(1785,8389140535),(1787,9408884439714182586569),(1789,9445881521099398504670),(1792,8302025743298712903840),(1795,15100444713),(1796,7785062441),(1797,63777580441641),(1798,55531243233321),(1799,1040449725517054102),(1800,434217),(1801,1153060608667033757),(1802,9335137994716412084412),(1803,7785078809),(1805,1139548160517439645),(1806,7932955736241568268438),(1807,77380587633871627314798765),(1808,990906280721301637),(1809,1024056),(1810,8389058585),(1811,5838929945),(1813,6510010393),(1814,139103322128532),(1816,1108003719927685270),(1817,11437260579116945760281),(1818,134154513129620),(1819,96716463925153882192478225),(1820,123708817047700),(1821,1108007568553951367),(1822,1080994217999245484),(1823,999917328669073543),(1824,74357461301979076927676551),(1825,9335137996365948010660),(1826,1108003719927357575),(1827,9335137999112780685444),(1831,139102650998985),(1832,8892375592454497796232),(1833,6510157880),(1834,138003609215111),(1835,53330005270553),(1836,14093884491596093202487),(1838,1013428127148531847),(1840,68725382766633),(1843,4899405849),(1845,125908847091913),(1847,125908846977172),(1849,6778708041),(1850,139103322128580),(1851,140204713017569),(1853,9371954918370355814558),(1854,5906112553),(1856,5906014249),(1857,1031424932129833108),(1858,1031424932129874068),(1859,5905915929),(1860,5906014233),(1861,8560194566646207381639),(1862,63777580326937),(1865,1144046262788145329),(1867,1040435979809603750),(1868,72241878047169870420320452),(1869,9408911461862038323398),(1870,9076870068535266394247),(1871,9408924972109151125670),(1872,15100870713),(1873,8892371098750475092164),(1874,1040457421293019305),(1875,11437508280944943357974),(1876,119860593524760),(1877,1013429776953188487),(1878,633901773896676362166604251298),(1880,9445872506202622533789),(1881,1099002018231066825),(1882,124809670926537),(1886,9076667379610442653865),(1887,819750800968704151),(1888,7785226265),(1889,7784964121),(1890,14093884498193834369086),(1892,7785422873),(1893,869295345141883030),(1896,100617462030469),(1898,74357424264358147099312296),(1899,5838905369),(1900,7785062425),(1901,16913301560),(1902,5839003673),(1903,7342691439533838475398),(1904,139103322169477),(1905,869264005636980760),(1911,135802303979684),(1912,1035941177416278183),(1913,14020097521899197530172),(1914,74357498236005667501957255),(1915,7221112276277194897574689233477730),(1916,2576168111189302646918382388240409),(1918,6510092313),(1919,9076667379610442629270),(1921,9334921777392600383512),(1922,1148550411634647238),(1923,9408695262138332397718),(1925,1148522920622260288),(1928,1157564208629153856),(1930,135252682399907),(1935,9003096605238333579460),(1936,9445881518900173848699),(1937,981897982156111924),(1938,855784545655709831),(1940,77077913330981370186874904),(1943,1135026966690889852),(1944,9298172442926567202940),(1946,1157565304919687264),(1947,9408708777335999340706),(1948,77380661164108104280064160),(1950,73753367372096930460311721),(1951,9003096601389706879145),(1953,1085493417432424617),(1955,981897982156013608),(1958,9335137994714465509540),(1959,134152566628500),(1960,12080545857),(1961,77380144848953015792959657),(1962,12214345785),(1966,1031427681043259561),(1967,860288145685758111),(1968,77380661420849020725223623),(1972,77380144857960215047700649),(1973,869299743725289634),(1974,1040432131384615062),(1977,5460794727359817613336),(1978,1040435979809603753),(1979,1108010315655078054),(1980,6641507992001781465140),(1981,42540184495352216030265569345459986601),(1984,855784545857036423),(1985,69218419633349396719222920),(1988,6641535013599545688116),(1991,108205613125040442461429784),(1992,574473093752453557095543177385),(1995,76775681952659249403863214),(1997,628947897750361596845895303334),(1998,5192928284428645734132113135296674),(2000,628947897897714845561744703636),(2001,74356059200793093166407842),(2002,347128892969695174559856306809203296886946),(2005,8892375574860163776647),(2007,9335178533710396661980),(2009,9335119980315284979874),(2013,1112516666678870180),(2014,74356280534697629862477956),(2015,9297983259302731743356),(2016,881448370804911217337765896213),(2017,9445818456959310471328),(2018,77380144848956864352297136),(2020,76775681952659250477670574),(2022,9445872510600199495868),(2024,42540427911504256113344858334688518306),(2025,8560320698774204096645),(2027,9408979014204631015586),(2028,5192928284428645743144262272819362),(2029,9445881522749001294014),(2030,5192905994554511962466671706652840),(2031,62870636653088118829883534),(2037,11274756149),(2041,8781695141206782714022),(2045,981897982156275784),(2048,1400689311288639550),(2050,633901773564567400001813487778),(2053,8264843959344669401113),(2057,633901773896676373164203933905),(2061,12080128057),(2064,124809201172684),(2065,1153060608063275196),(2068,16979828883),(2070,77078356151939224357576866),(2072,120959433744517),(2073,1044961022799741061),(2076,135252212474006),(2079,127008962584740),(2080,67405252188283597323616392),(2082,626472017155227952436745765020),(2084,71637415128336662732808358),(2085,860289795288826018),(2086,8560302672830822645896),(2089,1044962122512277637),(2090,1026935627428962436),(2091,15302295640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2741522 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x81c3f589d91879 0x115c228844b108a 0x20f2103c4fd04b6 0xc3c19088691eba) (w 0x173c6dc874f1122 0x112c10387eb13b2 0x81e12d845708a2 0x81c44b83191d51)) (q (w 0x112c22884571432 0x16b47d2420784b6 0xa9c7d181d50e56 0xc64434883d112e) (w 0xf741ef830f0642 0x81c42988910e5e 0x115c2288a251966 0x14ac3a0825b0896))) (q (q (w 0x214c2cb87eb1122 0x112c2288457040e 0xf741ed850f04b6 0x81c429872f04b6) (w 0x2544eb8844840f 0x115c1038d1709fb 0x173e12d844b08a2 0x1ce4010851d0fd5)) (q (w 0xa9c3dc48818e76 0x220638a88808f73 0x38ea4ebc5951c75 0x88474d49d98b1e) (w 0x18d438287570eb2 0x8863d18dfb0d2a 0x105438885450025 0x137419b4a198bd6)))) (q (q (q (w 0xe3c1b6433796da 0x8321b6c32b0436 0x1e7c08c4a2583c6 0x333c1a487608233) (w 0x29ac39f47618f82 0x28f438a88ec947b 0x1340ea4a3d812a 0x237a529c2a70386)) (q (w 0x36e45034a55863e 0x297e01a903094b3 0x1812537c3ef1bbd 0xa146054a898cd6) (w 0x29be5378d7c850b 0x262254ec5a31711 0x147c45546e98dd2 0x3bfc156822c9157))) (q (q (w 0x1d0429688ee953f 0x8b419a8e1c9553 0x344c1578bc503ca 0x2882557c73301ca) (w 0x29144778c9d0a56 0x280c1f7873b0e2a 0x2602554c7411552 0xc64190899d037e)) (q (w 0x12aa554c8ef1552 0x177c2f185590ac6 0x14dc2478b048957 0x1ccc26c8d5d0a2a) (w 0x188424a850e956b 0x3946614abb8e66 0x15b42af8008957b 0x2b2e19088ee9583))))) (q (q (q (q (w 0x2b5e399841517f5 0x2aa44c08acb0bf9 0x163c2ac8de29597 0x14b47444aed89b2) (w 0x23bc18785fc95f3 0x1cdc3ec4aff936e 0x2c6e3958d569633 0x8522fecaa90bf9)) (q (w 0x10640f385150086 0x3f0a554c7330c6a 0xc3c4774b1d8ac6 0x6f455e87d8965f) (w 0xc644e7899d0e56 0x26dc39b88ef063e 0x258c56585fd165e 0x1f6661e8a448bfb))) (q (q (w 0x17f45098525012a 0x2af626e8b1a8bfb 0x198e1a486630b8d 0x35ea017c245005d) (w 0x17f447742458e2a 0x2b2e2c78b888bfb 0xb1a294c5291981 0x21c440488a30dd2)) (q (w 0x196c38e892b10e6 0x1ba614b820e858f 0x23ba404c40f1d45 0x157c27848738a56) (w 0x137406684f09637 0x1bf42a34b2f8e56 0x2b2c2c780b3166b 0xf6a059c4d915da)))) (q (q (q (w 0xea576c031016a 0x2cc06a4b3d8f46 0x15642788db30d4e 0x3f12059c4df0e4e) (w 0x2ffc06a4b5f8ce6 0x3acc71084ef0de6 0x2d9e1f484d90ac6 0x2e0e4698ae71bd1)) (q (w 0x2e3622484530ae5 0x22268c48b09a1 0x3c8a5cdcd0f0812 0x2e7e29b848b08de) (w 0xbf62e482fd0a51 0x272294c3f51c71 0x212c648426f84de 0x292c53b8bcc8b93))) (q (q (w 0x2f54762484b8e8a 0x2e8e5fb87929743 0x1f542bb874b17d1 0x17222bbc82d104e) (w 0x21fc40a81d7196a 0x347c40d45c99922 0x3a4071871e8e97 0xc06a48279aba)) (q (w 0x2ebe3538d329757 0x1d8466785570ebd 0xce442c837f06f2 0xce63a284470fee) (w 0x1fde39b80eb179d 0x3c8a42cce231335 0x9fc4c585650396 0x244c02d87bb0a5a)))))) (q (q (q (q (q (w 0x5840cb818f117a 0x2644c18ea112ca 0x106448847bb91a6 0x103c65e89929767) (w 0x1d9c1e24bb587fa 0xe2407582108ecf 0x8462ba85811226 0x29d42bbc577080d)) (q (w 0x1a645c84bbd963e 0x45608a8f228d33 0xa16610828518f9 0x2efe14385ff2009) (w 0x3c8a5e4c51d0f85 0x1c4235ec7270d7a 0x2c405a85130a7e 0x2ad405d871097ab))) (q (q (w 0x2f5427884f30a72 0x17ac399872709b2 0x2f5e3358f1e956b 0x1ac0328f790a21) (w 0x2f7621d8441173e 0x3de25f1cde51305 0x2b2c4ec84f11b66 0x136456b86bd0ab2)) (q (w 0x2ad25fbc7330e4e 0x8941584ab5800a 0x18ac48887110d5e 0x38ec20c853f0fde) (w 0x113439984d91c8a 0x1fbe74389648563 0xc446988350a56 0xac444b83f909e6)))) (q (q (q (w 0x1c9c26c892f156a 0xac65fb898f0bd6 0x262c2938e8711a5 0x1814318862f12ca) (w 0x3c8c58284ed08f6 0x17ac39384d90562 0xbf2158cbf7131e 0x25944698ae702de)) (q (w 0x244c4c585270952 0x15d42d486310c5e 0x105406b850f1576 0x2fdc4c782b11c62) (w 0x26642f5873309b2 0xbf66ea89828563 0x36548298897155e 0xac4393862d1e7a))) (q (q (w 0x263a158c92f0bd6 0xac441ac52b17ee 0xac641a87ef11a6 0x1cdc28c47ef91a6) (w 0x1264137483581d6 0x18f45ee81a284df 0x2b9c39c8c7707de 0x234a24cc7fb0e82)) (q (w 0x263c24c8aaf8a56 0x234a24cc4890962 0x66c61c4ab58a5a 0xdf440c89830976) (w 0x1e0c3bf87ef130a 0x1b7463b856f11fe 0x170442f8a750e72 0x152424e892f0b02))))) (q (q (q (q (w 0x51424c898b156a 0x12ee3fd8565131e 0x12ec4ce872f0349 0x12ee5cf87fb0912) (w 0x20d44c18dd511a5 0x2ad425d891309b2 0x2e7c24484991316 0x106a24cc1fd0ff6)) (q (w 0x3c8a25dcf050d4a 0x37ea2e0c4b11a56 0x160458046a58f4a 0x12c455a898a906b) (w 0x263c23785591e46 0x12644cd8c3d155e 0x1224531877a8933 0x1b243bc485f891a))) (q (q (w 0x1eac2ff8cf08d93 0x168c2d48f2291ff 0x2aee0718896956b 0x7f2580c7ab177d) (w 0x2e7e3fd8e6b13a6 0x2efe3fd84991cd5 0x2f7634381f91031 0x3f6a5fbce6b0ff5)) (q (w 0x25525fdc72f1fae 0x3f625ffc58102d2 0x2fda602c7a10e5e 0x2e6c21d4bf78aba) (w 0x24bc5fb8e4f07de 0x26725fbcbbf0ff6 0x75c2028bfb0f76 0x6c44c1827f1e46)))) (q (q (q (w 0x1fec49780990f5a 0x25943178993130a 0x14420d8cbf70c7a 0x3523ddc5750d4e) (w 0x18540eb89831802 0x1eec3bf88af05e2 0x945c186dd0dbe 0x68c1f7856f087a)) (q (w 0x18f44b28bdd1cd6 0x263c5fb862f1326 0x1fec2048b9f0362 0x1e845fd41b1977e) (w 0x24bc0d8899d0eff 0x39aa0d8c9850ff6 0x6c60d887fb03fa 0x143c3ddc3fd0c25))) (q (q (w 0x189a375c4d30dd6 0x103c2f5862f04d2 0x1aa635486af0e66 0x263a4b2cd370ff5) (w 0x6c24b2c965155e 0x3d420d8c96509ee 0x1fea27bc1b118ee 0x26143fd857b1c9e)) (q (w 0x28ec46944f789ee 0x263c0d8857b9322 0x112473d41b189ee 0x169c3978cd489ef) (w 0x369c77849658d36 0x2460c48090955f 0x2f220c4c2490109 0x149c6dc4b838ff6))))))) (q (q (q (q (q (q (w 0x2efe2c4884a973f 0x2f262f184990bbd 0x2f925c1c4f91705 0x3be44894bdd8e5e) (w 0xac44c1899315ee 0x1d0436e8c77061e 0x262c25488d30e72 0x2bde4cc87fb0362)) (q (w 0x16ac07483911941 0x5bc0c18913117a 0x10647074bf782c2 0xabc07282fa980f) (w 0x103421f4c178e6e 0x32c27a443f80ca 0x307e39383ef09ba 0x1fec57187090f91))) (q (q (w 0xbd41dd8c3d1336 0x1fee0ca898f0a56 0xa6e14d87af08b1 0x260c0d88e251335) (w 0x13644c588d30fe2 0x165c3d38bc888b3 0x2b6e56d86b49843 0x263a612c0cf1f11)) (q (w 0x3c8c56b8c2d9d92 0xac463b853709b2 0x158c6164c3391a6 0x234c1588c771866) (w 0x14ac6258e348563 0x2a1c31d86d49867 0x1c5438b8c77052e 0x1d0439c8ae71ac2)))) (q (q (q (w 0x5bc4aa88190d12 0x2ad47918913092a 0x234c26c852b1866 0x14dc24c85490aea) (w 0x3c8a158c2b11326 0x263c2ca8a878ac6 0x262a158c5370562 0x3c8c1f48ab58462)) (q (w 0x13bc469858f0b2a 0xac427887231336 0x3a455d4c4389b2 0x1c4c6218c2c9577) (w 0x234c26c82b109e2 0x1cdc30185128563 0x31dc4c184f307f2 0x1d0439c830f0e26))) (q (q (w 0x14ac46984d9125e 0x30b615888d3131e 0x310e26c8e2d0f85 0x80439b8e171305) (w 0x3c8c621852d1316 0x266c38a88d30ab2 0x310e26c8c2d1c5a 0xfc42a380b908ad)) (q (w 0x262a623c4d91736 0x38ec6238c4b9d82 0x1bcc37a82650a26 0x1c5462184f109de) (w 0x24bc6168e2d1336 0xac615888d309b2 0x234c27783e91895 0x13641588e350e26))))) (q (q (q (q (w 0x158c619898e985b 0x234c26c82b1185a 0x30b65ab899a8563 0x234c2b1856b131e) (w 0x310e5ab88d29867 0xfd482b4c47931e 0x311c4cd872309da 0x234c26c898f0a56)) (q (w 0x74c6384c479866 0x22bc4c182fb05e2 0x314e4698a491c4a 0xdc41be82f91305) (w 0x15d42cc891318a6 0x1bec4c983fd0a26 0x12f45b3899b0de6 0x26440d88eb3156e))) (q (q (w 0x13642248c470d7a 0x234c0938c4b089a 0x112462386bd18ee 0x415a629c44d09b2) (w 0x13642248c470d7a 0x309422c852d089a 0x234c1588c5311ee 0x14b45aa8982988f)) (q (w 0x234c612845901da 0x2d9c28585dc98a7 0x1ce4296898b097a 0x31dc6298c3311a6) (w 0x113426c84490d7a 0x17ca62bc2b1188e 0x9d452787c107ce 0x30644438877067e)))) (q (q (q (w 0x264c5b38bb50bd2 0x14b40e981e51316 0x8bc14487391b86 0x11744ca89990cfe) (w 0x266c00b88f71322 0x260c57380b108ee 0x35840cb88bd061e 0x11fc32c8c5711a6)) (q (w 0x1a9c019802b1866 0x112435e8c7718a6 0xac4623844d09b2 0x85c31f8c4a84eb) (w 0x9452f8275052e 0x35845738c330d4e 0x1af463b8c5311a6 0x311c22684d90892))) (q (q (w 0x12f455a42758562 0xf9c13a873a87cf 0x31dc62984771336 0x112446984d90d7a) (w 0xac462380b1089a 0x36cc3918c2c84eb 0xc3c4c180ed112e 0x9d44c7852b0e82)) (q (w 0x13646198c470162 0x206213ac2b111a6 0x1ce463b87ef1e9a 0xc4276854912aa) (w 0xac426c86a70066 0x5e40938ae70a56 0x8445ab899b0e46 0xc3c4c187371ac2)))))) (q (q (q (q (q (w 0x2abc17d421191a6 0x3c8c0fe90450e1a 0x6c41088e310a2a 0x13640938b571336) (w 0x260c39b8ae704ea 0x2bda108c8d3061e 0x30f43fd899b1872 0x23dc61280ed03c6)) (q (w 0x358418789830422 0x14ac158892f15ce 0x2c5d5421191a6 0x13b476f854687cf) (w 0x14ac108874088ef 0x1654791421191a6 0x2643e1447f8b1e 0x1d046b0830f1306))) (q (q (w 0xcc6f5467f91a6 0x2e6c53d84b10d4e 0x3c8c33f852d1316 0x263c15888d3125e) (w 0xce09382750422 0x19fe2888e210d4d 0x3b1422f84a10671 0x22c42f986b513fa)) (q (w 0x22f45278a5d1106 0x65c43b8b1f10f6 0x1ecc40c865b197a 0x1df44ca89871332) (w 0x264c2f4899b131e 0xce43d788748673 0x17742ed867f07fa 0x11fc15888d309f2)))) (q (q (q (w 0x26442ac852f04ea 0x34ac09380b318ee 0x6c4108898f0066 0x2ed439b81a48673) (w 0x220c1878b1f1306 0x206432d86b50e76 0xce424e84c71332 0x234c0d88d2b1336)) (q (w 0x31dc4c8827508fe 0x263c09380330166 0x2cc63b8c4b0422 0x263c46981270066) (w 0x1cdc17e40338422 0x309422c8e3b0a5a 0x263c23f803311ee 0x136415882750422))) (q (q (w 0x24c08a403391a6 0x29a049c15f02ba 0x4ec0a181590932 0x2a2c147807d06ba) (w 0x244c47b80930706 0x6140b78179130a 0x325203ec92f02c2 0x1c5477940938236)) (q (w 0xd740488be28167 0x24bc2d588d30286 0xcc4ce83d71336 0x30844ce4091984a) (w 0x14ac04841158066 0x244c019899d17ee 0x58408a898f02de 0x2aec03e409191a6))))) (q (q (q (q (w 0x16ac048807f00f2 0x2fdc612816f1226 0x234c0b08115131e 0x5e447b8033133a) (w 0x4544c78183117a 0x133a03cc8d302c2 0x2b9c277822108da 0x17408084310182)) (q (w 0x24bc4c588fd0a5a 0x127424483fd11a6 0x1d5c6ac405d917a 0x17042638f2300fb) (w 0x12240cb805d097a 0x2f2471d80d70bb6 0x31942cb87a7034a 0xcc4ce872f09b2))) (q (q (w 0xe2c077405d80f2 0xfe467940798722 0x1e94677407f8e4e 0x4063ce8d628123) (w 0x1e54756826d16b1 0x456391879d0ea2 0x2a1a08dc1b110b1 0x263c02e813b8ab2)) (q (w 0x46c80d89850a56 0x267446984d9195a 0x14b44c5411b8066 0x32ba08dc8d30236) (w 0x1aba0a1ca4f14ba 0xc1c1d6415984da 0x180c67f415d86ea 0x1c2417b415f87e2)))) (q (q (q (w 0x412a0b7c7310f36 0x8340c1c32b047a 0x1cd42098ef48423 0x9d62718b468443) (w 0x714303824b05a1 0x256413682fe8563 0x334a17ec73503d6 0x2f462f432b8656)) (q (w 0x2f639480b70656 0xcc419a8a7d19a5 0x17ac39a80bd0e22 0x8b205ec729054e) (w 0xa9c2f581eb0562 0xac605e80110e52 0xac415380b105f5 0x92c16b432b8e6a))) (q (q (w 0xce639481c50c0e 0xcac19c8c550459 0x4405e82b10c46 0x2f615385eb0e6a) (w 0x96c4ad88f310d9 0xcae3948db48563 0x136c5828a89001d 0x13c17f83350e22)) (q (w 0x1ca4153861f0836 0x17ac689832b045a 0xcae34b87350562 0x217422b88811089) (w 0xe0e0f681c9107a 0xeb63058bb907b1 0x1a5c334866b0705 0x189c0f683ad1d4a)))))))) (q (q (q (q (q (q (q (w 0x17ac39480bd0656 0x33e430287350562 0xcac31381ed075a 0xac405e87290bd6) (w 0x7241d6432b8e6a 0x188c31081ed07b6 0xac405e87290bd6 0x173c42a43838e6a)) (q (w 0x1ca41d681c90837 0xce4273860a8863 0x1e2c58b8711038a 0x13c17e82ff0ca6) (w 0x17ac21881ed1346 0xac405e8729054e 0x10ea17ec3830e6a 0xfbc1ed86050d7e))) (q (q (w 0xbf419582211fa6 0x17ac39a82b10706 0x16d2158c0bd0e52 0x114478280eb1d46) (w 0x33fc696843108ae 0x3f4c20783ef0fb6 0x13e405e85eb0442 0x259c44842218562)) (q (w 0x6fc0e4883d1082 0x1ca42f580bd075a 0x83c41e42fd8442 0x188c36088cf12ce) (w 0x96c4ad88bf1282 0xbf400381a70352 0x88439a85eb017a 0x1cd420c8ef4817b)))) (q (q (q (w 0x17ac15880bd0443 0xac612d895a817b 0x19e433a8b170eb5 0x3c217ec44d066a) (w 0x3a5c3ee82fb0712 0x27ca195c2a70e6a 0xcd64b888df12ce 0xbfc02780e107b5)) (q (w 0xa9c0e481c51ebe 0xce65478a4085ff 0x2b9474b838710b5 0x265a195c2a70656) (w 0x2f4318862f14d6 0xeb61a188c88707 0x18c431783830669 0xbcc4e64335817a))) (q (q (w 0xcd446b8135137e 0xac430d87290656 0x22195c0bd0c5a 0x1fc07b853908f6) (w 0xbfc09043358e52 0xbf427a860d0ada 0x387450c854507ea 0xf6c0728b6d066e)) (q (w 0x13643fa8711066a 0x186c1958419082a 0x1ca415385eb0e6a 0x48605e862d0562) (w 0x81c42a42fd9802 0x1da423d89a0840f 0x1fc0e480f705ae 0x1e240ac407f8e52))))) (q (q (q (q (w 0x14643158e1d092a 0x56639a80ed03da 0x81a03fc0d300fd 0x1c440ac807f05fa) (w 0xa9c2f5873509b2 0x48405e862d0e52 0x29ac29689f280ff 0x237a103c74102b3)) (q (w 0xf4a17ec207147a 0x2e9c198822d18aa 0x18b415882a715ca 0x2f140668121017a) (w 0xbfe2f587350e52 0x1fc05e862f05f9 0x3dac42d8b9c80ff 0x189446b42fd8e52))) (q (q (w 0x9b417e83210657 0x106c0f68a990c56 0x17ac39a80f9026e 0x18b41588631054e) (w 0x2f617f8121017a 0x1fa090c16d11e1 0x3b4624407f817a 0x2e9c5b58c4e817b)) (q (w 0x2c1430241ed854e 0x157c1f342ff8e4e 0xcd626d84f309da 0x1cea19bc3131c45) (w 0x20ca1c1c71501f2 0x12fc22243d3819a 0x65c25c445987d2 0x1c008889088bf)))) (q (q (q (w 0x31944a4446d801a 0x1364236852b00f2 0x257a03cc00d0022 0xc3c41c846d951e) (w 0x251404a846c88ff 0x44448830f08fe 0xe14499800d000e 0x1494448446d8716)) (q (w 0x342368079128a 0x1e61c28011000e 0x13642ed8cad09fd 0x21742cb84c70f46) (w 0x4429585251292 0x96c4ad800d000e 0x256c4798ae088db 0x11b449b831f04b6))) (q (q (w 0x18e450d446d919e 0x256c0d681a70cd2 0x8ac4a041ad84b6 0x11b4733894084b7) (w 0x11b64678937063e 0x20aa23fc727198d 0x107428a44998e5e 0x128657187371b4e)) (q (w 0xac225cc8cd0561 0x1c9469a44cf91e6 0x139e3d0897a89c7 0x167a297c565186d) (w 0x200c15845458f4e 0x170639589288b3f 0x2b922f9c26d0c9d 0x16643fb46078e56)))))) (q (q (q (q (q (w 0x4662c881188c17 0x16b20d3c1a715d9 0x158c37645ad86ae 0x138e27187bc8c37) (w 0x1b9207bc72901ed 0x1d5c15f461f81a6 0x18860758654857f 0x28c226fc4df13b1)) (q (w 0x169c42f462589b2 0xbf61c382fc8c9f 0x140a329c7ab19e1 0xc445e045038e4a) (w 0x19e639988268cab 0x3e8200cc2a10031 0x86c7c8467f9e9e 0x95618582548d2f))) (q (q (w 0x121a07ac7af01e9 0x3d3c0f6448788b6 0xe7e392839e83db 0x2b2357c7ab1fa1) (w 0x59403a40ad81ba 0x5260a4841e80eb 0xe047b58ad10869 0x5962cf81e5048e)) (q (w 0x29a220fc3eb17ad 0x45a21ac7a30eae 0x11b458b4117855e 0x97c311446d80f2) (w 0x97e39687051716 0x1e5235ec4b70935 0x106a35fcf35070a 0x155c5bc46c18012)))) (q (q (q (w 0x1d1438a8ccf0ec2 0x155e3e88857088e 0x26e2372c55314f1 0x254a376c58106fa) (w 0x1ab46d2474b8e96 0xbda3b0c21f044a 0x1d145e647699ed6 0x1cbc2cb8e3a8f13)) (q (w 0x15642b18ffa8f17 0x1ef63d48bee8f3b 0x38da3e1c0cb13b9 0x254504417b82f6) (w 0xddc3b289528fa3 0xab479f822c8ecb 0xd5470d47db8e1a 0x1f7604a897e86ab))) (q (q (w 0x178a2c9c59312f1 0x100c13247ef8c9e 0xb1406380188807 0x21ec3f9880d1616) (w 0x378200cc2e71022 0xfe431240c78ace 0x14b45408a00858b 0x136c2ac8af085cf)) (q (w 0x1fde1be89248fe7 0x6fc45d8ad1041d 0x31340df899a8ff7 0x1ac49f48038e32) (w 0x20460e08216901b 0x1e2405c8791015 0x1e946098bcb0cda 0x9e41014819852e))))) (q (q (q (q (w 0x2e8c54b829c8407 0xe2c1e583c7047a 0xa7661f8a0084f3 0xea1e3ce0d1455) (w 0x30245cc403b8f4a 0x20ae1538918904f 0x3b2c42280431449 0x20e64018b4e9067)) (q (w 0xb5419e81af1a0d 0xa2a41ec65b05a6 0x2b443b6428b83ca 0x1a123b6c3811ed6) (w 0x2ca126c24d08fa 0x29745278667046e 0x7f43c68770846f 0x24bc6028bfb0b42))) (q (q (w 0x1e843a8872307ae 0x266c2bd8033133a 0x1e8c6ed40339886 0xf5e1fb84ee83fb) (w 0x100a1fbcc551da9 0x1ac1f644038df2 0x11f64338d5e87db 0x1c2c6ef8027169d)) (q (w 0x1ab45c5879a8af7 0x1ebc0c78ad88d5b 0x1e362928a8e8df3 0x24323edc6fb0fb5) (w 0x1c846d7485583ea 0xafe3d382be90af 0x21661168b8b16e1 0x2f3a42fc6fb0ef1)))) (q (q (q (w 0x21d639880eb0b56 0x234c292811b1319 0x190a08dd01b0e82 0xcc4c6488187de) (w 0xce08d89851706 0xbe21e4c7ab0791 0x20423edcecb0fb6 0x8c44cd481180d6)) (q (w 0x2614019898f0132 0x225e469898b0236 0x1e9c1a6828504f1 0x174100813a84f3) (w 0x46c4c2873709b2 0x17644b8033131e 0x266c38a8b3b11a5 0x263408d89850132))) (q (q (w 0xce019898f00ba 0x17614b86350075 0x1cec019c033072d 0x114c03e411b8e2a) (w 0x234c0198e6680fb 0x46c4cd81b11316 0x12e249804a8067 0x21208dc45b1735)) (q (w 0x9ac64180a908e6 0x4ee42d83570306 0x1c945808b851749 0x32220d8c29706b6) (w 0x1d145a0426b95ba 0x1e5c0c186d6850b 0x345c2cd869b096e 0x19a40fb855b0ad2))))))) (q (q (q (q (q (q (w 0x7de3a889451f5e 0x7ba1a6c19f0065 0x1cb434a85eb0c5a 0xe5e42d803283df) (w 0x11ce04c8b03134d 0x1b64247862b0c89 0x345c13684b70bc2 0x1d4c1438b8f0792)) (q (w 0x195c233866f0dfa 0x2b641ea8add2046 0xd6c4a2856517de 0x131c7bd43338666) (w 0xf561ad80328793 0x11945ca446788e6 0x16442cd8d1688cb 0x77406682a488e7))) (q (q (w 0x3b2c7688fbf0502 0x27344da88271d0a 0x3134395831f061e 0xa9638a88ed1006) (w 0x3b4441380cd1065 0x22ec568872b1d0a 0x3774476448f92be 0x181c6814493812a)) (q (w 0x257c395885b0186 0x25459d88ec896f 0x313431e87fa8ab7 0x156e04a895f0ab6) (w 0x149427c82a50e81 0x26d2152c09511da 0x2540df8493091e 0xa942ad829c891f)))) (q (q (q (w 0x313439f429d812a 0x79c0f084b6854b 0x74c42783ff1466 0x123c37186e1053a) (w 0x23b418780dd0a4a 0xc3c15243ff812a 0x124e04a88ed0a4a 0x204453280cd07bd)) (q (w 0xffc500863d1072 0xa040ef8493091e 0x2802247c29d012a 0x124c02283ff1f06) (w 0x2544af848f096e 0x78c25b43ff853a 0xa741ff89b503ba 0x3cc421e429d812a))) (q (q (w 0x3a1c4bf43ff8fe6 0x340a247c8ed0a4a 0xd45e84493819a 0x3b466d849305aa) (w 0xd650882a70e56 0xbec33f8e450925 0x136439b80350386 0x26d4153848f1422)) (q (w 0x2b243eb40358e56 0x156e06e88ab091f 0x23426483e51515 0x15450088c7124a) (w 0xa4c12a817502c6 0x156c50f848f149a 0xc2c4af80dd0a4a 0x3974492425586e2))))) (q (q (q (q (w 0x5e40b18a01143e 0x416082810300be 0x216c16881c5078d 0x7164af838d1516) (w 0x3640b1848f0205 0xdc418581c5124a 0x311479741c591da 0x28042088a7b1d66)) (q (w 0x714295852d143e 0x242412a8a1109b2 0x1cac06080d10926 0xfbc6d641c591da) (w 0x14b41738bd11402 0xa4e26c88ed0e56 0x154641802d0275 0x123c23c8107118e))) (q (q (w 0xd641b8830b12be 0x58c06c83b31812 0x2842016c8ed19be 0x249401685250526) (w 0xb4c16a8ba71516 0x23b44bf895f0e56 0x35dc1ff402d806a 0x156459a413b839a)) (q (w 0x10147978bfd0b1e 0xd2c1da83b3023a 0x3acc1d2813b05a2 0x14b450f8a010f16) (w 0x33416d872b0a56 0x1364021804f01a6 0x242412a8a1101d2 0x124c47680c101a2)))) (q (q (q (w 0x25fc01a802d038a 0x4ec24781048277 0x242412a80d71422 0x3040688493038a) (w 0x25fc01a830b005a 0x1d02016c37111da 0x3a082c8ed0616 0x284426f89d71d66)) (q (w 0x14b42928a1f1402 0x23b439581050a56 0x71617388ec8277 0x4ec12ac8450e82) (w 0xb4381870f0556 0xd4476897f0616 0x1c3c1558254805b 0x284209dc8ed0616))) (q (q (w 0x95647684d91046 0x28ac12a81c51c19 0x280209dc13b026e 0x211403981c59cce) (w 0xd4476830b0276 0x41401a413b92fe 0x275c007410592fe 0x13c4381855904ab)) (q (w 0x284426c8eb30526 0x14ac50f872b0a4a 0xa4e476852d1402 0x220212ac4df04a9) (w 0x2f7c221843d0f5e 0x16c46381970992 0x204c3ef80ff00aa 0x9543998a331752)))))) (q (q (q (q (q (w 0x58c1be82930182 0x24947598a4501b2 0x104426c80fd1212 0x2804508893b1cba) (w 0x14ac2968525143e 0xd4185895f0e56 0x4ec01688ed12fe 0x149406d402d820a)) (q (w 0x3f63d48b2680b7 0x27ca082c3310459 0x57c220413b812a 0xb9e603841a8527) (w 0xf5a185cc2317d1 0x14b446b43318ac6 0xf1e4f88032871b 0x1cac5978db31085))) (q (q (w 0xd6c0d883cc87af 0x1f62d0807c87cb 0xffe06780cb0835 0x6223cc0cf14fd) (w 0x3f24369401983ae 0x3e5c369455b8db6 0x9b435845698db6 0xa84181801884db)) (q (w 0x393c0e58a368033 0x17863d6827f0aca 0x9fc202895d146d 0x168459b8aea880b) (w 0x159c2ef46458eae 0xc145564657832a 0x1cbc2d08b888dc3 0x1cfe2b18ad48dc7)))) (q (q (q (w 0x10161ad87ad0809 0xcc2028e251481 0x25419c440591d6 0xc3c2028a0f0a4a) (w 0xce64ff8a6111d6 0x13bc2ba80c11271 0x10162b183e90c36 0x174c35f84e5174d)) (q (w 0x3cd42028227146e 0x283c29280db1486 0x1c3c26984d909b6 0x16ec15887010e0e) (w 0x248c06c8161061e 0x10ea06dc72b031e 0x20bc5074227881a 0x28dc38a8cad080b))) (q (q (w 0x3acc2b285591482 0x1e2c20244e58e56 0x2bc454d841b189a 0x101654084e5165e) (w 0x290202dc30f00b5 0x283c2f084e59c46 0x36c2028a4300b6 0xcc187818f1246)) (q (w 0x27fc530833911d6 0x36e5ab8a4080b7 0x16c50e8e2b11d5 0x1b748008ea680b7) (w 0xc3c2a1837d0b02 0x30f4520433981b2 0x150e7688032880b 0x36a2f0c05b1366))))) (q (q (q (q (w 0xa9c5718a0f012a 0x178420d40db8066 0x26cc50e88eb01b6 0xd6c20240db80b6) (w 0x23ac29580db0c0e 0x25f206dca1d0066 0x287447580db1472 0x36c4a388ea81b7)) (q (w 0x11421e40db943a 0x26427245e180a2 0x3b4072841a89cb 0x139627289b28d7f) (w 0x10123ebced70065 0x101604c88eb0a4a 0x283c35f872b1631 0xcc76882b1080a))) (q (q (w 0x23ac2728ea10632 0x16e02d89b301b6 0x20441f6880d0d09 0x36e14b863f1bb2) (w 0xfb626387af1d42 0x131c3d7809901b5 0xbd44058a9e81b7 0x10167b587371a02)) (q (w 0x21e41b7832d1da9 0xdbe3b38fdc865b 0x13964778a5d0165 0x1a123b3c3ed0e75) (w 0xa9c19647df88f6 0x376436b863307ee 0x131c3d78099077a 0x18cc2078d548ff7)))) (q (q (q (w 0xd7c35886d89007 0x16540d2480b898e 0x126a411c6b11662 0x1d9a24dc4090b2a) (w 0x1b5a3b3c099189a 0xe1c1d8824b1046 0x1cdc26387af1ed6 0xa1c1de876a8763)) (q (w 0x1fec10d88228ed7 0xf2c39b84c70dae 0x1ebc1d8876b0f5e 0xfda1d8cb7f0e6e) (w 0x165c28b87970e12 0x3a0a1fbc7370716 0xcb40e4896d004a 0xdbc1d8824b0ece))) (q (q (w 0x1c5bf87370132 0x36c263880307ee 0x18e43b341c98f5e 0xe041c38ba51016) (w 0x1c3d783f70392 0x726263880301b6 0x2d7a196c3471191 0xc643c643b18522)) (q (w 0x16e45dd84208ecf 0x186c2b186f91c42 0x131c3d78449089a 0x1dae0e48003000e) (w 0x108401286331bcd 0x242ac8e2109de 0x1fee1f88003098e 0x373a401c40b1d45))))))))) (q (q (q (q (q (q (q (q (w 0x310476d480b876e 0x178c0c78bf51016 0x131c3d78d810922 0x36c04c83ed0006) (w 0x36e1f887fb1006 0x355431c80991db5 0x131c04c83ed01b6 0x36e02d81c90ed6)) (q (w 0x726022804305e9 0x1f5a1f6c29d0fad 0xb6c3c683ed006a 0x388c47643ed8132) (w 0xfb61f680990ed7 0xfb404c8e231421 0x1a141f783c887db 0xa9c39585ad02ca))) (q (q (w 0xa5c7a9863f0132 0x102c75441658f5e 0xfbc3f9843b1d32 0x339c27288768faf) (w 0x4124471824b1f1e 0x23241a387d70d0a 0x594019831911da 0x167c44c84c70132)) (q (w 0x19647b486870c7e 0x1ebc75082971ea6 0x10ea0b2c05b07da 0x3b4072860307b6) (w 0x4c1ec843a87db 0xfb45658b9b001e 0x2e6a1afc73706be 0x1cdc0728c011596)))) (q (q (q (w 0x137c53d800e89cb 0x211226fc73701da 0xd7c272863f121a 0xd7e26f84c70132) (w 0x116c27f858f1bb5 0xd7c26fc4d90402 0x16c3d781650e6e 0x18fc2cf416581b6)) (q (w 0x13bc4fd80d486bf 0x13643f6856307d2 0x19cc44f47d78022 0xe047b58387174a) (w 0xfb420247fb8892 0x26431f88990762 0x1ac21f6c4c70f5e 0x19cc31986d707ee))) (q (q (w 0x101410d829116be 0x131c3d7809916fe 0xfb63eb83ed0892 0x3b41fbc0e50895) (w 0x3c21f6c7d707da 0x2c435385b914a6 0x186c2b1873f0df2 0x113422487af0fda)) (q (w 0x101666c803281e3 0x3da41d88b770d61 0xa5c31f8b111d96 0x2dd21d8c4490f5e) (w 0x3c1c75981f104d2 0xabc26e83b11776 0x70c06a83e70022 0x1cfc37c85b90716))))) (q (q (q (q (w 0x3c43f6861b0ac6 0x594224844d07da 0x36e02d87af01b6 0x2804078ca6b1879) (w 0x59606d89f30132 0x30bc58e89c51ff5 0x2d2c76c80328763 0x3fec2c78a731082)) (q (w 0x26450087150f3a 0xfb626c873704aa 0x3b442dcc92d0065 0x16545398841121a) (w 0x264500825507da 0xfb646e84d90e6e 0x1fec1e28fa30b71 0x79408945b9852e))) (q (q (w 0xa5c2dc8aa90c6a 0x176c2cb834f0e6e 0x23741f684c30ac6 0x59426c83b1032e) (w 0x1c544a0805b0f5e 0x36e04c80db1402 0xca089cd210065 0x138c01941659932)) (q (w 0x32a4190831912de 0x9aa1d8c9f511ba 0x9ae3d584e306b6 0x23741d88b571401) (w 0xec606d805b13ea 0x13643f88d4909e1 0x297c1ee43ed8e56 0x16e639584f1165e)))) (q (q (q (w 0xb6508829d0059 0xa9c5718ebd096d 0xb6c01a802d0e6e 0x19fa01ac03316ae) (w 0x1fc444883d301ca 0x1cdc39584d91a9e 0x1df4019824511be 0xd61d8803511da)) (q (w 0x3e8c4b98321151d 0xa9c64285251292 0x3e8c039429d8e56 0xa7444980b105a6) (w 0x23843958949054e 0xa9c4a48769009a 0x3946a7889280e7 0x1da40268073140a))) (q (q (w 0x224a039c949054e 0x203403282cf0162 0xa4431f8b39036e 0x3b0c4b9429186ae) (w 0x1c540398291053b 0xbcc470407391c2 0xcc0398737140a 0x1cdc59d8a0480e7)) (q (w 0x3bfc39585ac8523 0x1c54148829d054e 0xd450f88e100e6 0xcc1d880db00b6) (w 0x2ba402c8dc4806b 0x3944494073878a 0x1a14052845500d2 0x1b6436b8639049a)))))) (q (q (q (q (q (w 0x1a74133819b0996 0xd641ab885b077a 0x294c0ea815500e6 0x3cd40cf8cd90386) (w 0xa9c4a48a210716 0x115403483f68523 0x18e41268685014a 0x66c26586d90dae)) (q (w 0x67c66c81c302aa 0x2e941ab83590f4a 0x9a413381e90696 0x30f2034c1a910b6) (w 0x1a40aaca4510e6 0x3a344c040698522 0x18fc0de86e8833f 0x21cc17788ef033e))) (q (q (w 0x366a0cfc2a703aa 0x20ec4938dcd02d2 0x1cdc06b8a13033e 0x1da438a855305ea) (w 0x2914439890b1ed6 0xd5c03481d512c6 0xa44153833d06b2 0xec40aa829080d3)) (q (w 0x1ca0aac05b01b6 0x1e9452981d51e2a 0x1a40aa87310716 0xec406d805b006a) (w 0x1fea01ac033054e 0xe2c25f8b5f0c66 0x18c22886b080d3 0x1b5c00e843d0c66)))) (q (q (q (w 0x181c0cd8fbd0996 0x31ec0e6838b0ce2 0x346468d813909d2 0x9ac6428653078a) (w 0x339467083e50362 0x1eac39284e306b6 0xcc1538035122e 0x761d880db00b6)) (q (w 0xd60e7803114cd 0x1ce1f8802b09e5 0x281409ccca911bd 0x7c42288c1702ab) (w 0x5560768154833f 0x237c41d852b1541 0x5545e78a051426 0x1a1c3588495033e))) (q (q (w 0x1cc04184cb0dae 0xe243198035049e 0x2e947b58069070e 0x1d0c38386fd0702) (w 0x132c0cd403582c2 0xe2461c80350db6 0xe045d2838711fe 0x15bc04a87730a92)) (q (w 0x1eac7b586710eee 0xacc06d8feb0e46 0xd602d83b1003a 0x10e44d18eb10335) (w 0x15a4265828b03ca 0xd431f8c7f0d5e 0x36c7b58ba50ce2 0xe0402d87ab0762))))) (q (q (q (q (w 0x37c201ac3870712 0x6b41af894d1fd6 0x1a42ff803480d3 0x741d8805b070e) (w 0x1a60128450806b 0x2ba4039ca570039 0xd602d87ab006a 0x281a041c0951409)) (q (w 0x1a9c4dd4155812a 0x3ec0ee86971296 0xa1c039863f18fe 0xec401a83610bfe) (w 0x16c3d5801d0566 0xd41af86d0806b 0x7438c83b100b6 0x1ce0748c06806b))) (q (q (w 0x30ea07dc19504f1 0x1afc173419f870e 0x70e1c48f24835b 0x1c6c5278a5d16c9) (w 0x92c34241cd8cb6 0xaac06682d6839f 0x293c52e8b7c83d3 0x1e22133c65b0e36)) (q (w 0x3cdc5ef426b9686 0x136c58d427997c2 0x50c2f881cc8517 0x318a148ca5d0cb6) (w 0x3746b4429d913a 0x12c475581fa81bb 0x2449e41fb897a 0x34c52f82e285af)))) (q (q (q (w 0x8fc04242e39696 0x1b02042c0a90146 0x2d62051c013001e 0xb5a054c6a10b4e) (w 0x15ac051423f801e 0xb9e81682d78aba 0x351a177c4bd0145 0x3d84201434b852a)) (q (w 0x33221adc6f504ca 0x22e21afc9fd14ee 0x13740fd436182ee 0xfbc3f98af1088a) (w 0x1c6c2f48a508763 0x26b44d58b810d12 0xaec4c443bd9366 0x226c2528bbc87ef))) (q (q (w 0x1a2432d8bcd150a 0x15da201c7450bd2 0x100c2a785bd15b6 0x1d142f489fd0afa) (w 0x71a201c6890cb6 0x11dc27841c78482 0x9063a9855d0e46 0x13b21acc3590065)) (q (w 0x29dc3c44455960a 0x1bb2201c71b0806 0x12445ac44a58d12 0x12de39785a70ef6) (w 0x138e4b785270851 0xca214c52b0851 0x9e4019454f990a 0x3e434f897084f3))))))) (q (q (q (q (q (q (w 0x15de2958aee8ad3 0x19222dec63312d5 0x3d1a2f8ce331002 0x15943d681cb04fe) (w 0x25fc3ee89711c9e 0x38c28843838706 0xe0c21489728c37 0x12542f9438391a2)) (q (w 0x25cc77e88d08853 0x25fc6f889751a6e 0xe0c4b480f91c46 0x17ce49d80328707) (w 0x3f2068c0d10065 0x20f401946498986 0x19fe38e87c48ca7 0x2d12155c2ab0065))) (q (q (w 0x64a34bc9fd14ee 0x6dc01941938f56 0xb461688032836f 0xca16ac2d50065) (w 0xb4c01942d985b2 0xd5e1ab803285a7 0x352167c2cf0065 0x33401940d58566)) (q (w 0x34e0698032819b 0xca34fc7250065 0x1ca401946af8e56 0x6f60de80328d83) (w 0xca153c2a70065 0x6fc01942a98552 0x1b465418032837f 0xca0e8c2b303a1)))) (q (q (q (w 0xd9401942cb8596 0x1ba6552803286cb 0xca376cb390065 0x2dbc01947259732) (w 0x1cae5f880328e53 0xca3bdcba70065 0x2d7401947899116 0x1f1662c80328f3b)) (q (w 0x21e23ebcb090065 0x32401947dd8566 0x1fb668080328193 0xca3fdcce50065) (w 0x44401946298c52 0x200654080328223 0xca405ca9b0065 0x3524019480d98d6))) (q (q (w 0x209e6dd80329047 0xca419caf30065 0x30ac01948399696 0x20f65b680329077) (w 0xca427c2b31bbd 0x3a14019485b9a9e 0x2206741803290f3 0xca407c80f0065)) (q (w 0x1fd4019488b95fa 0x225e77780328feb 0xca44ecc5b0065 0x3e8c019489f9e52) (w 0x22e67b680329157 0xca45dcf5d0065 0x2f9c01948bd9e72 0xd461a88032917f))))) (q (q (q (q (w 0xca463cacf0065 0xe7c019464d8c9a 0x23367e98032873f 0xca281c5030065) (w 0x91c01945ad8b5a 0x16c62d88032848f 0xca2b8c2b30ae1 0x27a401940f781ee)) (q (w 0x187e30f803291a7 0xca377c6ef0065 0x30c01940f581ea 0xb0615982c08187) (w 0x1a9a2e0c5c10065 0x2cbc01946a78566 0x23ce4fd803291e3 0xca3dcc7b90065))) (q (q (w 0x2af401948f79b5a 0x181e303803291ff 0xca485c2b3175d 0xbf4019491394a6) (w 0x7b60f6803285fb 0xcd2218c4310065 0xf4c01943358566 0xf9e15983e687a7)) (q (w 0xca09bc1370065 0x20ac019407f80fe 0x15ee159857a9057 0xca1f2c3e50065) (w 0xb401943d787ae 0xfb61f68032805b 0xca0f4c1e90065 0x16e401944938926)))) (q (q (q (w 0x6c60d880328b73 0xca159c2b314dd 0xb8c01943338666 0xce655803285c7) (w 0xdae26e836b07b9 0x101e2f48689080d 0x246607380e110b9 0x237a0ffc09903fd)) (q (w 0x7fe06d81ff0a5a 0x3da459f82690185 0x27cc02a80c10d5e 0x345408381031a96) (w 0x30e14b87af128a 0x2a3c57483d51421 0x30c24783711d12 0x230c481891d01ba))) (q (q (w 0x5840cb8195031e 0x269c1878a0f0f5e 0x2a3c50840c383fe 0xc3c06183cd08ce) (w 0xa5c0ff89a70f5e 0x30e4b888df141e 0x40e2af856d0145 0x1eb44ae894f0145)) (q (w 0x238c38d873a84d3 0x2c4a888ed0bb2 0x6844724467919e 0x17ec6b282fb10d6) (w 0x232c1f080b90b12 0x2f1c27786f3027a 0x23242b387c3032a 0x238c19e82bb068e)))))) (q (q (q (q (q (w 0x254447688ef0bb2 0xabc75088eb0016 0x1cfc46784e511be 0x18dc0f28f9a827b) (w 0x3af467188e50343 0x13bc37986f707c2 0x13ec546458989e2 0x232a27dc35f0d12)) (q (w 0x3dd4070837114f2 0x152427d88e51aca 0x21dc43787390b12 0x4f466482911142) (w 0xda415784e511be 0x137439f84671d42 0x23b4471865b0e36 0x23ac467800b12a2))) (q (q (w 0x235a09ec8ef0bb2 0x1c6c09e8291972e 0x2c4a888ed11c6 0x17ea09ec5d9119e) (w 0x228443782d5035e 0xaac2a483e1179a 0x4f435788f111fe 0x1d142ec88e311d6)) (q (w 0x2c4a888ed11de 0x19fc40e413d919e 0x12c417744679926 0x1364393845485df) (w 0x10c43858d7c88ab 0x10ec22280470fea 0x3ecc1aa443191fe 0x1c7a1aac709055a)))) (q (q (q (w 0x3b8471680b11c76 0x12642cb872f09b2 0x154c4308b448963 0x19fe26c8cac8b13) (w 0x10ec1f3802507b5 0xec473784dd03f6 0xec63f98af107de 0x31344e1823911c5)) (q (w 0x39ac6ed87a90f5e 0x36c19b89c290c3 0x28ac4798a611356 0x163c3a7868b07d2) (w 0x136421188610b2a 0x235a345ce6b0d66 0x13641f488f3125a 0x218618c8e228e9f))) (q (q (w 0xc64558835f11c5 0x13e406d8e23062e 0x39ac1a382db0846 0x13641f488f31d6a) (w 0x37c21afca730aea 0x28ac47689238632 0x23cc7278e6b06be 0x23ba1afc4d907d2)) (q (w 0x39ac1af8a2d1246 0x1bd428b83e911e6 0x23221afc4d91d66 0x2c3c1af890910c2) (w 0x13641f488f31c9e 0x31c49688c886bf 0xfb421180db0b9e 0x23ba1f6c4d90fe2))))) (q (q (q (q (w 0x216c37a85171db2 0x313406d85cf1b66 0x13643f88e6b0846 0x2ff417749278132) (w 0x3b6447649299c42 0x39ac4228c4d10b6 0x24be04c84d90fe2 0x238c65e8acd1991)) (q (w 0x35d418b83191562 0x216c1fe86f7068e 0x1acc2e789291b66 0x1cdc735842301b6) (w 0x13e416d84d90fe2 0xfb6497892707da 0xfb4008835f09c9 0x1d3c3898b9686bf))) (q (q (w 0x4447884e51d66 0x23ca1f6c35f09b2 0x1d3c26c83e913a2 0x1d843d946f786be) (w 0x11140cc80a50d9a 0x177a3a7c5db0bba 0x13243b081990f66 0x89404e874f098e)) (q (w 0x151c012802b023a 0x2437a84ef0b1e 0x31c6d983f11dc2 0x8043f8860b000e) (w 0xfb41af84d90e6e 0xc7c711402b8dee 0x327426f83d8813b 0x224404e88450f52)))) (q (q (q (w 0x1cdc01588430836 0xfb41af84d90fe2 0x1acc051402b8dee 0x18446958225890e) (w 0x1cdc10086f70056 0xc3c0c5402b89b2 0x34ac0c5c9ad11ca 0x37c21afc02b1cd6)) (q (w 0x2b5c0c543ed861e 0x62e0158e6b09b2 0x13641f48a6111e5 0x892243c02b135a) (w 0x121c0c5c18b06be 0x10f4021841a844b 0x33fc20789290162 0x3acc37982251012))) (q (q (w 0x62c25e83e90e7e 0x356c601418b89b2 0xd7e1b4873a844b 0xac243c3691ae9) (w 0x12f61f484d911e6 0x144400884770025 0x36cc35380d514f6 0x12f426c86f30dfa)) (q (w 0x36cc389835e88ef 0x11dc5e786a706bf 0x39742ba802b09b2 0x1bde0a88df089bf) (w 0xf4c41f841b0df2 0x397426f885b11e2 0xf5a26fc02b1cd6 0xbc16843d7982a)))))))) (q (q (q (q (q (q (w 0x12436680a50312 0x34a438185111aa6 0xbe26382550822 0xbc434871707ad) (w 0x376c2ee87af0332 0x12f401584c70d16 0x216c35784df0aea 0x62647884d911e6)) (q (w 0x101a1ebcba11129 0x1a2e3ea8b1f105a 0x37c418783d711d9 0xfb447743d786fa) (w 0xf5c1f688ca8d9b 0x389447143d78d9a 0x16c1eb86cd9456 0x39621ebc4230afe))) (q (q (w 0xdf4184873b0a46 0x28b449089c31452 0xc3c7aa88d68a47 0xf5c2918df10e27) (w 0x106c208851101ae 0x1a2c43543d78aea 0x1d141de889508c2 0x37c40a8857f136a)) (q (w 0x24542c585850bd2 0x26dc4d589b311aa 0x106c3c583d70216 0x23cc47883e10312) (w 0x136421184f910b6 0x184401583cf1cd6 0x3ba085c4df0316 0xf9c23b8bcf0162)))) (q (q (q (w 0xac2ba84df0216 0x2b2c08d85148217 0x46e100825501de 0x63422d858f0a8d) (w 0x1bf407783d914f6 0x311400741898236 0x6620c6c41114f6 0x376c2ee87af005e)) (q (w 0x13b46d984bd098e 0x13240cc402f89b2 0xef63d985db0bbe 0xf5e471830f1355) (w 0x22b452785f90e76 0x1e143fb89b489bf 0x137e62684df13fa 0xb440d785fd0d12))) (q (q (w 0x38f43bc83bd00b6 0x108c08e821f065e 0x137c2fe411d87c2 0x16c1e082d1035e) (w 0x98c04781990afe 0x126c34386ab0436 0x28c17781cb1c02 0x124017811d0a8e)) (q (w 0x6240c6850d0086 0x36cc27680d507c2 0x1bcc37e87030e5e 0x39ac26c84230236) (w 0x12f40c586110056 0x11dc5c4402f8216 0x2c453d80130b1e 0x42e25e800b11e2))))) (q (q (q (q (w 0x376c3d48e230925 0xf4c20d8869061e 0x136437984771b66 0xbc2cc8e5d0056) (w 0x54439d411b8216 0x106c24986f90e36 0x216c1e98b7b107e 0x12f40158e6b0d5e)) (q (w 0x69426c82011cba 0xd7c06a411d8b32 0x42c017811b023a 0x17ca017c02b09b2) (w 0xbe015802f090e 0x13bc1f8802b1151 0x13c437982550d5e 0xae25e84d9005e))) (q (q (w 0x163c5c480b90a8d 0x1bd4100802b0026 0x12f401784f10de6 0x73c7a9402b89b2) (w 0x1c4c30387af052e 0xa5c7a9402f9d42 0xbc76d40b98f5e 0x29ec05881a3090e)) (q (w 0x4427285590026 0xbe01585650ac6 0x23da085c00b104d 0xdcc1d5411b8172) (w 0x229c4cf81511042 0xcf40e787630236 0x26d43a281630216 0x26dc47c88d5122a)))) (q (q (q (w 0x15242438c4d005e 0x139400285670aca 0x68c07184e10cfe 0x2e6c2ca826509e6) (w 0x4c53d80b10022 0x136401585630ab2 0x42e71288e4805f 0x26b408dc71b1c2d)) (q (w 0x385a08eca331446 0x9ac44a4189989a 0x26dc4d589b3136a 0x4741f081890317) (w 0x68c279802f027a 0x165456b80b104ca 0x4c5cd867f14f6 0x152426c801109ca))) (q (q (w 0xac2b185590aca 0x10f46948068805f 0x13641f78d7d00d3 0x1a62748068827b) (w 0x23aa0c4c05b1395 0x1cec182830f0ca6 0x63470b88ec831b 0x19fc0c58c4d0d9a)) (q (w 0xf84158813d09c2 0x62e26c826509e6 0x1a40c5811d11c9 0x2b5c1008737027a) (w 0x28c1778b9b0b2a 0x15942a484d90562 0xbc01585630ab2 0x28cc08589ac823b)))))) (q (q (q (q (q (w 0x1cdc56b802b0aca 0x1722085c4d90402 0x388c492897f06fa 0x388c4da413d8d9a) (w 0x6447b413d827a 0x4f44db8a2d1302 0x2f64750876b1d42 0x34001804300d2)) (q (w 0xbc015856501de 0x4744e9867f098e 0x16541328a7b01ae 0x80439b87030812) (w 0x114200cc10b09b2 0x99426c806914fe 0x389446740698812 0x3974034856512be))) (q (q (w 0xbc26385950032 0x1a4499811d0056 0xbc01580191cba 0x1cdc2ca811d098e) (w 0x257a00cc4d90402 0x24cc4a688cf0236 0x1a1c35e804900d2 0xbc01585650032)) (q (w 0x10242ca8a7b098e 0x80439b811d13a6 0x8d421d401989b2 0x3cbc1ed83d90e2a) (w 0x6400784ff0012 0x158c017811d098e 0x6601585650ab2 0xae34f83d505a5)))) (q (q (q (w 0x1fa2017c30d1be1 0x321c1338ccd003e 0x1e6a034c65b14ba 0x1e42077c7910776) (w 0x42e39787570b42 0x1ef47708e471939 0x1c3c289411b8032 0x166407587370c42)) (q (w 0x38c45658b04823b 0xb5209ec4d9193a 0x1fba0c5c6f30e06 0x18e4302418d8b2e) (w 0x339a0e5c3eb0cd6 0x1822100c2970f4a 0x20d210dc63d037e 0x534222421f82d2))) (q (q (w 0x9f459542358c72 0xdba131c689095a 0x1abc2d6426595d2 0x14ac2638a0484cf) (w 0x2812135c8df02b2 0x14ac5038a1103ee 0x1cec3a08df10e2a 0x237c4d3830f0f4a)) (q (w 0x25c20fbca0f137e 0x7fc50288df1472 0x22aa13ec1f7137e 0x281413e8201128e) (w 0x25140fb81ff0e62 0x7de46f8a0f137e 0x15ca07ac18f01e9 0x12d465341ff88de))))) (q (q (q (q (w 0x408433482fe8403 0x251c46f427d8ae6 0xd1c0be85ca85ff 0x23221afc719128e) (w 0x3a24476436f9d12 0xd7e1b7835f06e7 0x4221b7c2ff0a3a 0xd1c0ba85250632)) (q (w 0x287c48288c511c2 0x19640d7836f140a 0x18e43938aab169e 0x132c263849d00aa) (w 0x3b5c470410987de 0x82417d436f940a 0xd7c46a86590baa 0xdcc28e89470dc2))) (q (q (w 0x1bfc1b782ff0a3a 0x1a9c05a85110212 0x30401280d500de 0x136c29b855d1afa) (w 0x131c26584b304fa 0x110421d849d08de 0x2d62a4863907de 0x11fc39a83690e79)) (q (w 0x136c29c8d7d034e 0x108481f841f0ae6 0x13e404a851d171a 0x16ec38c80b50e4e) (w 0xa1415088d48213 0x26d20d3c369128e 0x2322104c8ed15a6 0x17f410481a7128e)))) (q (q (q (w 0x35435386e314e6 0x15cc01882ff0a6e 0x72c6be81af0cd2 0x1bfc3808fbb0c0a) (w 0x16ec31c83ef0e4e 0x204435387da834f 0x235c7a182971ed6 0x133c1898feb06d2)) (q (w 0x251c39d863907de 0x69c17f81a30e32 0x159404141098212 0x23843b38a04834f) (w 0x82608481a7143e 0x1ba142c7af0791 0x15ec0cb8d7d004a 0xfbc6c082850bc6))) (q (q (w 0x1ebc4ab84c70c72 0x942bd8d7c80df 0xa42142c3ef00d6 0x24b4009880300de) (w 0x1fcc2b1828507b6 0xfbc267820912ae 0x1be38c80b50c72 0x6405ac92d11c1)) (q (w 0x15ca037c10900de 0x1c2c03281cb12ae 0xcd46be89bb0566 0x1c9c037800307ce) (w 0x37c63907de 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1823994134176776196),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,981897982155915292),(12,15101255881),(13,9408979023553500029150),(14,869295340913229876),(16,15099961385),(17,792726454290980997),(21,1139516820543406132),(22,1135024766794563636),(23,6778445865),(25,1098999269451604020),(26,9372085506265330876488),(27,1153060606586691772),(28,262470492037476336092465086468),(29,77077913376038258994585776),(31,130868802688602808906743815),(37,126457260597391),(44,9408924972108614082722),(45,131954348261448),(46,9408924972109620846761),(52,4649875534353193507882238842895017371739947037),(55,8892362089352196751413),(57,1040449725516734599),(58,386578382959305066761281567924922548912145),(60,140200686117036),(62,77380661402831324217827543),(63,127008962437172),(65,139103255052384),(66,515044717463179285298995593348),(69,389300641935232441916208542080267184160785),(71,4422080338314117699579800034803847),(72,9408924972110560370878),(73,8080642276071874658451),(74,2072663),(76,139103321989303),(78,8389140505),(80,1026920776504639542),(81,131956026753228),(84,77380661434359820211380431),(86,1906764406486374106452736260382740),(87,130869245478019521155612691),(89,1711437685778645052),(90,15033172021),(92,8892393616748611903657),(94,1040449723704950919),(95,968374535534575763),(97,68009973429042745405259816),(99,123708548292741),(100,968361341596360756),(102,10000425012),(104,10537312308),(105,10000310324),(106,702643465285042229),(109,1013416031312281672),(110,963857185367072791),(119,77078245480485829779923105),(120,13422796887),(121,117659959279767),(122,8892344059557907259444),(123,1062975421308510260),(124,11274756136),(125,631423777828900811304695251101),(126,9335137992517187403981),(128,140204713058509),(129,131956228079773),(130,1130507421997170850),(133,1153061708313092311),(136,968380035038961716),(137,106115154288692),(138,77078356160951921304895650),(139,8080498149338322731155),(140,140204712927451),(141,1139543211977138364),(142,1013428126611857567),(144,5829873724570430832665),(145,981889732597473426),(149,708130115659372115451963482134),(153,1126035163149123747),(154,139102583783488),(155,125906027847732),(156,117654254436408),(157,139102583849032),(158,9335160512714548895894),(160,8117414155484147056661),(161,15385147566807593812028),(163,703178657696796512912113115156),(164,5172583969359073119696191598248070),(166,1085487370991116421),(167,67405252300894482151415941),(168,105565330546713),(170,139103523487844),(171,69520835587228885514117270),(172,117661166673945),(174,96718751334929271772938265),(175,8523364146487838040226),(178,633901773896662832674883518516),(183,9408911456361728368806),(185,4685909879623765975069),(189,96716463925153882192453649),(190,702640713216827416),(191,85768417058849),(193,105016045478050),(196,131948912115776),(197,135800693096500),(198,9445881507353758130336),(201,1139543211641413805),(206,262470492037476332793191841836),(207,1040437629077045423),(208,5152341178370925285341685477654697),(209,125908511432852),(210,135254830145734),(211,139103053725792),(214,72544072541029185182908548),(216,9335137974921981083700),(218,10773132750418941878276),(219,95119098552372),(222,92919806599220),(223,125905424130100),(225,869295344537821319),(226,1135017065582100505),(227,8560320682279919001733),(228,104465886683271),(229,9003096601389707141321),(230,15385147569556372815908),(231,1135037413527748797),(232,1026915284114505781),(234,1148524020133937318),(237,262460819745340580137078677510),(244,1098981674178469940),(246,74357940782199408342237236),(247,77077913371533558110601384),(248,1035923583082487942),(249,1035927981531652230),(251,1148535560240545856),(252,1071983720276877513),(253,68010121084113462272213138),(254,9408924968812025708745),(255,9298167940976811319452),(256,7637857377802727260295),(257,160950945523523467222154616840),(258,7637857378905661513864),(259,117661166403609),(264,57733181517058012800630920),(268,1769972931565568044),(269,8707894637619649519668),(271,314474552489432272435614572573),(272,8560329705974398378119),(274,74356870943110626052440199),(275,8560226112736668975239),(277,4899479577),(278,102266259734690),(280,8389206041),(282,72846230222462399590498437),(283,126035202730833545563750445),(284,7785160729),(287,981900731069595794),(288,76472749431397802812129414),(289,77380144848943670346965168),(290,8389402711),(291,1040435979809529908),(294,138554371768461),(298,9076811512392852275335),(299,1612345298225864751),(301,109962102054937),(302,1612345298024652847),(303,631425288912419899384035377314),(304,1031445274437165220),(305,314470925933356883127793164305),(306,5192905997880423038980255173238946),(307,869292596228595764),(308,626470203729605041796479942816),(309,1085485171966943318),(310,1144045712428351679),(311,131402243891334),(314,74357940935342691024519315),(316,77380661164097658315481140),(318,4888635187877549298316761127026844),(319,1153060607929049303),(322,8560320685026013388853),(325,134155116716180),(327,869296994543485073),(329,574474001627504476472174985352),(332,9335079445721226248392),(333,8892402629996791210129),(334,74357498236005668173193351),(338,138553766641720),(339,12282388532),(340,12550823988),(341,12013690932),(344,1966243),(351,1148541614736023735),(352,604186074354943536044069462069),(353,106389051208812818512216095),(354,125908510998661),(355,309519165776233357734404456468),(356,1724940787072729168),(357,103914923008052),(358,123151745482793),(359,103365100077108),(360,1098981675118133300),(361,1098981675118002228),(362,1098976176620339252),(363,139104328851662),(364,1107989974219931700),(367,8228238763155584000133),(369,134155183628340),(370,13208377720165559361615),(371,631425893596726664382102642850),(372,323987365606065701964321156655131144691720),(375,1080987620258488521),(376,3449191),(377,8389320729),(378,104465886920854),(382,8449478085502699847732),(384,1153060607593316540),(389,115465624213973144219402310),(404,130870721258093759498174490),(405,105564391022616),(406,702630265440608280),(408,123708816654469),(409,5192923329040788661440606227841076),(411,8389140533),(412,572010482681241625),(421,9445602263832808628369),(422,9408924951215812640820),(423,15100870772),(424,631407152995700067127346233396),(425,125358687567928),(426,76473007523668204052562077),(427,106115557072948),(428,106115556941876),(429,633902378212016725990781411528),(432,702640711069343769),(433,134702926586022),(434,139100905906228),(435,279807092827397355873333805088),(436,12214280245),(437,8523346132087449337988),(438,9408974489714014150812),(449,118210990243880),(450,1148524020670759074),(454,105559089553472),(459,869298643609600052),(463,5192928284428498092628275881041972),(464,123151745491031),(466,1144019320927789214),(468,108505778346419773397311553),(470,702630265709109272),(471,16980295843),(472,574473397533615120672556810293),(483,9408969986661927780404),(487,1491011),(489,81922609283096),(490,139101174472756),(491,125356540198969),(492,887298196832829572),(493,896305396087570564),(494,950348591616016516),(495,124804368744580),(497,13134644785966536564809),(498,77380587593311188155629620),(499,85771907293237),(502,6778445849),(507,940872213290266482357230280741),(509,1026932878649892996),(511,131951932645510),(513,172884213875445638384442215364310881337410),(514,77077913330981370321977396),(515,7261909813400476280563777573339208),(523,74357129229057803783684231),(525,131951194325124),(526,1035941177416278150),(528,1035945575865442438),(530,900764460460318744),(532,131957436178623),(535,9445881507354093740240),(536,594281345004065825439253545012),(537,819741999438700567),(538,1148550411634614491),(543,8449545648294411444359),(547,15053020595190753755202),(549,923326993851793540),(551,125908846616709),(552,932334193106534532),(554,1031445275578392782),(555,986377388634980484),(556,1085495067304075400),(557,119860593524899),(559,9445746393866841890961),(560,4612235513113841639501),(562,14020088513050675093573),(563,20771479574225137639820119225892339732),(564,703177750449056501326776868884),(565,126941195970631135958433804),(566,140200551833772),(569,9408852910117939150934),(570,77078356160951919358484642),(572,1098993771289485445),(574,15828247720897538654240),(577,1657386792527716423),(578,2150170653798176453410861072367660),(579,1490997),(583,10367466520280595619862),(585,1134989028707237940),(588,140202833797270),(592,532377693099202665149365559446),(593,126035128835749417312296977),(594,2576145825246059559571180382060575),(597,77379738971042148947386528),(599,2271892346101135253292025345753104),(600,1148557008301645986),(603,9445881522746920943823),(604,139103590449315),(605,77077913371533560258347208),(615,15369576611),(616,8855446084306689687696),(624,122060220711091),(625,109962437861416),(627,1148557007093506231),(631,14765555860),(635,1144037465621373086),(637,7261417112660377789407053335945276),(638,80273342496855),(640,1153060609405583580),(641,77380587539282838114607156),(644,38387453520385336395939878),(648,122060220711062),(651,9408965501208202059959),(653,125357747929144),(660,125909182554260),(663,139103053660256),(665,124825870961239459784966194),(666,129661795582611912733114394),(669,134155116699796),(670,80273342496821),(673,100616656429108),(674,1148541613930717359),(679,1098981675117879348),(683,4237314471934693842528054887920280583996391470),(685,5192925804921273141655916256821422),(688,9335151509363181977757),(692,14362673192),(696,77380587539285588571701301),(699,55531847221273),(700,15100870757),(702,14093884496543895789647),(708,314474552489441279634735104029),(710,139099160182836),(713,1153045214363123871),(719,127556302217379),(726,9002880400566489784372),(727,138003139313814),(728,626471413245598842654305804340),(729,1144037465621446814),(731,1071984270166769830),(732,8117310575441093902388),(734,8892402627247341117606),(736,10939170844),(737,1711436585126035507),(738,819742003734659205),(739,1711436585126035516),(742,1400689311288770622),(743,80273342496881),(745,9445746397716005118153),(746,1062975419631083684),(748,125907571474579),(752,936859236566360199),(754,13577312605488510771217),(758,15436906723),(760,37781219506949420338094105),(761,123709487816756),(763,14094316844858177626215),(764,13134604254669603110948),(765,13134644792563807584292),(766,17047003262),(767,1139516821281816738),(768,9408884439714182652111),(769,7932987261437885997188),(771,12617670708),(772,1062977070777794724),(773,123709488029855),(775,1071984270166614182),(780,1612398074918641702),(781,999917328065093779),(782,105015844151461),(783,127558717841460),(784,968380035039117471),(786,125908511391892),(788,125357748543540),(802,5172559208745083154613084496306308),(804,1139543211977195725),(805,1008916280579620928),(806,16979828788),(807,1153061706769506511),(808,105559022280728),(809,40545064506817418961390684971266179124),(810,93091014645392451370721300),(811,1153045214564720797),(814,279807395833728110513388732462),(815,9445818460256972906672),(817,14020088508101261893661),(828,8523395679379462021252),(830,1135039063399366860),(831,140202162643145),(832,1080994217999302828),(833,1135039063399170220),(834,1135037413527748780),(838,13208377720165357772847),(839,115465993148859566883962927),(843,314474553079777631738687561757),(844,5192920853160968421677524556570796),(847,16980549684),(850,9408965510005369061569),(851,702644564997996597),(852,76775645059170552631640265),(854,42374132432687432042625728914939805858),(855,2007092),(856,1144045712428351662),(860,1657421977235603536),(861,13577312604388260708369),(863,1080982120351064196),(864,16443547700),(867,13758783636),(868,636377653975247134263221035196),(872,138002199257140),(881,140202431144086),(882,2576175539736011317931827882352669),(884,9408979012007419551796),(885,108207937653510898394652755),(886,8560158540048412770356),(887,77379554359453235674554420),(888,869283245211238424),(891,105565330907161),(911,74357129229031411410845828),(914,1098981675453677620),(916,74357940741653817556369460),(917,9445818439363969941556),(932,14020088509751603200059),(933,2576098772038406225591369034096662),(934,1720444884026376251),(941,1144052860663316666),(946,314473645684265488836488069151),(948,74356059173768746019111074),(949,16911892504),(950,477902588124312915239213531269),(951,86867257516055),(955,1153060608667254972),(957,1098976177224319028),(959,77078356084376432981581986),(964,623995531359238160629116338228),(965,1148541614467727495),(966,68725315665945),(971,1153061708313116862),(972,14093884498192089202719),(974,1139514621251829812),(986,139099160125465),(988,77078245471472032650027060),(989,1612398075388420194),(991,1751958533056086060),(992,1842030525603495980),(993,134155183825043),(994,1107986125392363572),(995,125359358738488),(996,1153060609606557853),(997,8264961063932178137113),(998,77379554359468629844836509),(999,963857191810539654),(1000,139103657705574),(1001,3547409),(1002,14499618272979467206722),(1003,124807187562548),(1004,139654889193560),(1006,1135011021691519029),(1007,1135037413527888044),(1008,3547417),(1009,3547421),(1010,3547423),(1013,1008926177124515936),(1014,968378385771446324),(1016,968389382095954055),(1017,125909182669001),(1018,896305396288897076),(1020,14942340130748496445506),(1021,1139516820879081524),(1022,1819512527466643500),(1023,139102986625172),(1024,115462210887732),(1026,15301541912),(1027,123158724812887),(1029,1148557007965921332),(1030,801736402056486964),(1031,8117513257766230212660),(1034,3547447),(1036,77077913371533558848757922),(1039,9371954918371362455710),(1040,3547457),(1041,81922609283100),(1042,1711489362825150524),(1044,68726255444041),(1045,968374536339898420),(1047,63777513340953),(1048,1135041259402190900),(1049,9445872513898734166068),(1051,126035128804232467466305562),(1052,120960373006388),(1053,626468994951359375908891959348),(1054,84672462872628),(1055,1026900988382969956),(1056,900800198816596040),(1057,864771401797632064),(1058,1134987379439861884),(1059,1040453574143393993),(1060,15301279768),(1061,314474553079768622890031177759),(1062,9335183030162929844424),(1063,70126147096801535897665589),(1064,1153061706366836926),(1065,1143994578694602878),(1066,15100518441),(1067,9335178527112722612397),(1068,5172618633494152180603390147264674),(1069,118210989957172),(1070,963850593599782998),(1071,9335178530961013309619),(1072,8389042201),(1073,1076477972109123721),(1074,279807698323468965197577322528),(1075,3514721),(1076,819735405523927094),(1078,9076843046386605293731),(1079,3449189),(1080,3481957),(1081,139646433239129),(1082,140202162446495),(1084,1031424931324395572),(1085,3481959),(1088,1031424930988851252),(1091,38388006967746293204910118),(1092,3481969),(1093,140754468184116),(1095,15237560107816880586802),(1096,80273342496792),(1097,1008886589873487968),(1098,13134644792563942072388),(1099,135802303840308),(1100,77379554359464781218594973),(1102,76473819180403598176731188),(1103,77077913330981361664032792),(1116,1040432130579152948),(1117,1031427681043161140),(1118,77380661164101506740518964),(1119,72846082535909921343668276),(1120,11275001896),(1123,135802303709236),(1126,8560320698774203703348),(1129,626470203840308014891025113140),(1133,7379355228705554898969),(1140,15237582624166085640230),(1144,14765154356),(1145,120960373522484),(1146,74357424422003927749820550),(1150,1035942826683719814),(1151,13154541620),(1155,1153045213423935648),(1157,604183655691516924669258137653),(1158,15100870781),(1159,711649014467035166),(1160,118210789040263),(1161,1148524020133584948),(1163,139101174259764),(1164,7896030709700805820502),(1169,6778429465),(1173,13134604257418516668452),(1174,434201),(1176,77380661380308926490812592),(1178,1396149973036736534),(1185,1080995317645164711),(1187,6509994009),(1192,9335065921724982919302),(1200,139103322169492),(1202,1148557009375387855),(1203,4899282969),(1211,1044949476249731207),(1220,14020088513050473963580),(1240,13422723159),(1250,1153045214363574432),(1251,8265123243004034220057),(1252,609138438938087863865838977175),(1256,532533),(1261,1148541615004549255),(1263,7379355228705555120225),(1264,8228180212511533465736),(1265,657599221734318145),(1266,609136020754357694537387278470),(1267,1144036915261579422),(1269,116011228913830),(1270,2576175538829464527169595507990557),(1271,7785422921),(1278,14093884498193834369118),(1286,74357129229057799958372487),(1298,6752301057431852613767),(1299,125348688093208),(1303,4899397657),(1308,6509895705),(1309,6778789913),(1311,8265123243003834048608),(1315,1008923977160794176),(1316,1720444885033271358),(1317,14093884498192558907423),(1319,3416421),(1322,117653516066873),(1324,125358687584342),(1325,14093884498192760234015),(1326,3416445),(1328,450613),(1329,1153061708313116883),(1333,13422501975),(1334,1080943078694789144),(1336,1153061709319864540),(1337,122060220588179),(1338,3383679),(1339,3137917),(1349,869299742987010207),(1350,1612349146651205702),(1351,8389328952),(1352,125356540100662),(1353,8389058613),(1354,55531176132633),(1356,1040435979809603719),(1358,1108005919286091926),(1361,2576168111189302646921681460396064),(1363,64987179143083960426365063),(1366,68725987008568),(1369,5152341173534926836467689682354326),(1371,1040449725517078678),(1372,1720444885033402462),(1375,1720444885033402430),(1376,121509860581509),(1377,6752310062980900307046),(1378,999917328266420359),(1379,1148550411231920335),(1381,1108009218089869462),(1382,3121511),(1384,869296994543542434),(1387,1040455223410835663),(1390,9445872508951536042172),(1391,8265145769249180598430),(1393,968374537145360519),(1397,7933005284632488460420),(1399,6778716216),(1400,125908847050953),(1402,1148522370866495638),(1404,4899381273),(1405,1107989974219931795),(1407,139653279039614),(1408,9335137994714264248482),(1409,5906030645),(1411,1044947826982305928),(1413,3416373),(1414,9076766473647195152519),(1415,112713432014995),(1417,5906112565),(1418,855784546259771542),(1419,1148522920622260386),(1422,1153054010859167904),(1423,3383655),(1424,1108003719927218247),(1425,63777589254200074196631684),(1426,9076622340864584368191),(1428,140204712927420),(1429,38387564232372776082063408),(1430,38388006967746293205024816),(1433,14093884498192089227295),(1437,7785340953),(1438,77077913376038260135559344),(1439,8892235973167320187016),(1442,14020097521897922011165),(1444,112713432014996),(1446,9335178535359395406012),(1447,1044961022799585444),(1448,13134969053386245947428),(1449,86867928686625),(1450,63777580441625),(1451,8389402649),(1453,623995533130310267332200071364),(1456,38388006895683748747452445),(1457,38387896287284599861264464),(1460,16913301592),(1461,9408663734191759048854),(1465,3514711),(1475,9445818464106941382829),(1477,1148555905367113890),(1480,633901471333153050184327233708),(1481,55531243233305),(1483,7785160757),(1485,8043748802220925706402),(1487,6778789961),(1490,1085473625552068770),(1494,76775645023141753464930473),(1496,869299192425062449),(1497,127008022913159),(1499,16980336836),(1500,1044961022799282309),(1501,77077913371520365246292130),(1503,314474553079768621790184005663),(1505,77078319244940828349309135),(1506,9224480056518695641235),(1507,100615985537171),(1510,14020088513050473963612),(1511,135254830145686),(1512,134154848600212),(1513,75566940623001156840734867),(1514,609140252142318315476731732115),(1516,8892344063958369771656),(1517,9445818464106941358256),(1518,77077913330993465621053602),(1522,77078097884006443927306402),(1525,2150128559605231334346751075393563),(1526,14130728433550205943844),(1527,1153060608667295932),(1529,1724939137335443526),(1532,13171538285660035973180),(1535,38387453493360439693926429),(1536,118210789040275),(1537,135254360244374),(1538,631425893818038048723517841570),(1539,1040449725516660871),(1541,869298643609600157),(1542,309521886228302928163606331430),(1543,314470321470415540720478142508),(1544,77379554359460933263442077),(1545,77380661380311127124476073),(1546,7785160759),(1547,118209782268051),(1549,14093884498192089145375),(1550,109958948118552),(1551,1031445274437066899),(1555,9445872500153832251552),(1556,703177750965524787600768081940),(1559,9445818456958974943392),(1560,389300641935207681905832873525591345864708),(1562,8892375592454497812616),(1566,1024088),(1567,7785341001),(1568,77380144857962415681773744),(1574,16913301621),(1576,314474553190408551085539557407),(1582,1612349146651205670),(1584,9445818456959444811983),(1588,13577375657532561612848),(1590,105565330546729),(1592,1612345298226036774),(1594,633902378470248625024578281678),(1596,5192923331761572848966106965835986),(1598,77378373745326065200660625),(1609,96718234826097957221507104),(1610,7932901679850289528979),(1611,134155184300228),(1614,139103322169540),(1620,6510018585),(1629,1657454962584436816),(1630,13208440776058035019846),(1634,115758115495227372037423126),(1636,14020097521898996146236),(1637,623994323614019179415977984160),(1638,14020088509750529450013),(1640,9408979022453853921468),(1643,9408884439712303276198),(1645,9298127387684947132540),(1646,631425893670531660572136030370),(1649,13134604257418516668484),(1660,108312969494662),(1663,127008023060630),(1668,76171329655755785660235924),(1669,9335137994716478775460),(1672,1044945627757215825),(1675,981902380337037398),(1678,6778429481),(1682,122060220457095),(1684,122060220211335),(1686,127008492937417),(1687,122060219670551),(1688,8892371093253386739848),(1689,9003038044147445563524),(1693,74357129229057802106028178),(1694,2576175539736011340464119670374431),(1696,73752887693690172526362772),(1697,633902378211985201893505482950),(1698,124807321936022),(1702,38387564200851427920691238),(1704,9076766473647598149791),(1706,1044949476249747589),(1717,628946084324738670260160675976),(1718,1067478469435760772),(1720,140202431144134),(1721,1076486768202145926),(1722,458805),(1725,7785422935),(1726,125908175888532),(1729,77380661434355418943291554),(1733,609136020865038158979241525385),(1734,74357498236005668642668679),(1736,720949),(1737,6510272565),(1739,855784546259615879),(1740,13208440776058035019814),(1743,9408979023553499766974),(1744,74357424376962982666748038),(1745,14093884491596093440062),(1747,1040432131183288470),(1748,8389402697),(1753,134155184259205),(1755,1007704),(1756,827480),(1760,6778707993),(1761,792726454291046533),(1765,9445881516150320775343),(1769,8389435480),(1770,5906030617),(1773,9445818456959444811977),(1776,120959769223301),(1778,68725382766617),(1782,5906112567),(1783,55531243315255),(1784,827448),(1785,8389140535),(1787,9408884439714182586569),(1789,9445881521099398504670),(1795,15100444713),(1796,7785062441),(1797,63777580441641),(1798,55531243233321),(1800,434217),(1801,1153060608667033757),(1802,9335137994716412084412),(1805,1139548160517439645),(1806,7932955736241568268438),(1807,77380587633871627314798765),(1809,1024056),(1811,5838929945),(1813,6510010393),(1814,139103322128532),(1816,1108003719927685270),(1818,134154513129620),(1821,1108007568553951367),(1822,1080994217999245484),(1823,999917328669073543),(1824,74357461301979076927676551),(1825,9335137996365948010660),(1826,1108003719927357575),(1831,139102650998985),(1832,8892375592454497796232),(1833,6510157880),(1834,138003609215111),(1835,53330005270553),(1836,14093884491596093202487),(1840,68725382766633),(1843,4899405849),(1845,125908847091913),(1847,125908846977172),(1849,6778708041),(1850,139103322128580),(1851,140204713017569),(1854,5906112553),(1856,5906014249),(1859,5905915929),(1860,5906014233),(1861,8560194566646207381639),(1862,63777580326937),(1865,1144046262788145329),(1867,1040435979809603750),(1870,9076870068535266394247),(1871,9408924972109151125670),(1872,15100870713),(1875,11437508280944943357974),(1876,119860593524760),(1881,1099002018231066825),(1887,819750800968704151),(1888,7785226265),(1890,14093884498193834369086),(1902,5839003673),(1904,139103322169477),(1905,869264005636980760),(1912,1035941177416278183),(1915,7221112276277194897574689233477730),(1918,6510092313),(1919,9076667379610442629270),(1921,9334921777392600383512),(1922,1148550411634647238),(1923,9408695262138332397718),(1925,1148522920622260288),(1928,1157564208629153856),(1936,9445881518900173848699),(1938,855784545655709831),(1946,1157565304919687264),(1951,9003096601389706879145),(1962,12214345785),(1967,860288145685758111),(1972,77380144857960215047700649),(1973,869299743725289634),(1977,5460794727359817613336),(1979,1108010315655078054),(1984,855784545857036423),(1998,5192928284428645734132113135296674),(2005,8892375574860163776647),(2013,1112516666678870180),(2016,881448370804911217337765896213),(2022,9445872510600199495868),(2029,9445881522749001294014),(2031,62870636653088118829883534),(2037,11274756149),(2041,8781695141206782714022),(2053,8264843959344669401113),(2057,633901773896676373164203933905),(2068,16979828883),(2073,1044961022799741061),(2076,135252212474006),(2080,67405252188283597323616392),(2086,8560302672830822645896),(2090,1026935627428962436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2741522 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2c26e903301a9 0x1c9c03784ed09de 0x3a037c63907de 0xf740e580651ca2) (w 0x1f0c38584db109e 0x1c9c26784ed089e 0x426037863907de 0x213c1ee84b3087d)) (q (w 0xfbc26784dd047e 0x12cc11342098c72 0x251c4494227801e 0x8246be80cb1122) (w 0x15b42af82270ace 0xfbc31c806f0212 0x82414282348413 0xfbc03781090abe))) (q (q (w 0x2334228406f8c72 0xa2c385823f044e 0x133c0688b491afa 0x1bc47f86390e4e) (w 0x131c13e410987de 0x11441ee843b11e6 0x18e426783db0896 0x4241f7806f11fe)) (q (w 0x89c25f89768213 0x233438588008413 0xfbc1048108844f 0x42631c806f044e) (w 0x237c470824511d9 0x8d619080f88413 0x1494135427d8e82 0xa16104827d04d7)))) (q (q (q (w 0x38ec4bb8bb70fe6 0x18e411384570dfe 0x23cc29b88ff099e 0x42426d83ef00de) (w 0x10cc06e89a68523 0x86c365821481bb 0x25dc02380510522 0x23fc267822708ae)) (q (w 0xfbc31c806f0212 0x824135874080a3 0x14dc71d8bb70fe6 0x136c4bb86ff11e6) (w 0x18e4113810908ae 0xfbc03788ff099e 0x3e419082088437 0x14422080650436))) (q (q (w 0x2edc3f986ff1c76 0x115c26d88f30a6e 0x23fc26782270212 0x1461f7863900de) (w 0xa142088d290881 0x25dc0288b4f037e 0x2edc22b88f30a6e 0x89c08487f309b6)) (q (w 0xfbc267806f11fe 0x136c11f40518c72 0x72c3f5406f89ba 0x1c42084c7050eae) (w 0xb44e641cb8556 0x86e11a832a8413 0x802113c7150ebd 0x1afc3f6420180c6))))) (q (q (q (q (w 0x216c066841a847f 0x3e72135c0510346 0x14d2142c7510f0e 0x399c46842918a9a) (w 0x15a407c801912de 0x3e4271897281f3 0x23041c1897081f3 0xf40ed40f981f2)) (q (w 0x16142c58446807b 0x1b9c2fb86ea83b7 0x25446f42a18d12 0xe941e242b38032) (w 0xcae00285c485ff 0x3a8419ac09506a5 0xf5418083ef0032 0x3a1afc7ad0aca))) (q (q (w 0xf646ed8f69092a 0xd7c2c688d3052e 0x1d4c36883e907de 0xf5447888330602) (w 0xd7e2b287ad074e 0x641af83030669 0x1fcc2b842b38566 0x1f2416f80d48607)) (q (w 0x1c1c26e81fb0ba6 0x2bc43f98e6f0606 0x15941af82b3099e 0x25452c41fb8f5a) (w 0x1d4c1ea82688567 0x63c3d685651066 0x254199426994c2 0x1eb40c782690236)))) (q (q (q (w 0xa6208dca6107aa 0x2fbc0fd866f1c2a 0x1594419870707aa 0xc02134c7ad14c2) (w 0x1a7c28185ad1c7a 0x20cc38483d517de 0x9a43d68a610aca 0xdf424781068533)) (q (w 0x17c06e815902c6 0x237c5098903123a 0x2ca40fd82db13e6 0x29843d6888b07aa) (w 0x3e475080950236 0x9541ec405f8532 0x3274770803711e2 0x1c1c13482b100be))) (q (q (w 0x1eb42b288330dfa 0x28a02fca6107aa 0xdc42640dd8cea 0x1c8c2b283010eea) (w 0x281c52a8df0806f 0x148402f89bf020f 0x17b43dc411b8566 0x224443c83c709ba)) (q (w 0x91c17b81e307a6 0x150c3578731054e 0x289402182fa82c7 0xf4c0db828d03c6) (w 0x1abc0b18789162e 0x7ee39882a7119e 0x6dc448889d17a5 0x22ec392854f0bda)))))) (q (q (q (q (q (w 0x369c467869f0f3a 0x1cdc3e282a715c6 0x2b8c1e981ec84d3 0x86c1898737054e) (w 0xc4c35788d71eaa 0x150c448429991ae 0x83c0c182f48567 0x6fc31d83d303c6)) (q (w 0x3d5446788bb10f2 0x18fc4d842df8626 0x78c17a8183041e 0x1c5c46783d30596) (w 0xc4c10d82df11c6 0x235c14c88df1eaa 0x31442a480328603 0x233c3c48f5f1196))) (q (q (w 0xa9c3bd809511da 0x235c18986af1eaa 0x2244197883c8607 0xbd458a81e3045a) (w 0x1c0439888ef0606 0xcf418081ed0ef6 0x238c38b8543119e 0xa9c10d82df0d5e)) (q (w 0xc4c14c88df1eaa 0x2d44479430191ae 0x2ccc2a488ad149e 0xd0c7af88cb18a2) (w 0x78c46488ef05ea 0xf4c0688b2316d6 0xb4c30381af036e 0x1abc47683010e4a)))) (q (q (q (w 0x238c38b85e9012a 0xa6446f854305be 0x86c4678da711ca 0x235c7aa8313054e) (w 0x23845ec89b08533 0x232c47783770dca 0x13c02188c903f6 0xf4c06888ed01ce)) (q (w 0xc4c10d8f55012a 0xeb438b829911ae 0x23b446b831301a2 0x1abc169804f812a) (w 0x3d5445d88e3054e 0xb7e46b83130436 0x295457180e50565 0xc4c153821b05be))) (q (q (w 0xace14c88d71eaa 0x295460b8ae31121 0x233c3ce809503ba 0x3d541898543054e) (w 0x2b8c072889085bf 0x1cc41a882f68603 0x15242dc432f854e 0xcbc199c8ef18a2)) (q (w 0xb544718717119e 0xcca197c2a70d5e 0x1c5c19e88cf03f6 0xb5415982df11da) (w 0x238c18088df009e 0x38446582a70d5e 0x86c18985431122 0xcce14c88d71eaa))))) (q (q (q (q (w 0xccc40681dd065d 0x233c44880e11196 0xacc16f88ed067a 0x150c18088df009e) (w 0x86c18982a70532 0x38647188d71eaa 0x20347d5863f01e1 0x13c2197c2a7119e)) (q (w 0x23bc4f58c510a92 0x232c19781fb0f12 0x38407381e30086 0x23b418088df009e) (w 0x1c5c357854305be 0xc4c153821b11c6 0xcf414c88d71eaa 0x10c109404f8566))) (q (q (w 0x6fc31d83d303c6 0x3d5414c804f10f2 0x13e46b83130436 0x7b2070c21105ed) (w 0x7ee15387370602 0x13c458b81e313d5 0x13ec2a488ef0b72 0x21dc3bd88cf0ca6)) (q (w 0x238c16a81af039a 0x1abc169833d10f2 0x2c5c47741cd854e 0x2394123836b0606) (w 0x30fc39c88dd039a 0x1c5c47681fb11be 0x1dec471833d05be 0xa9c467887905a6)))) (q (q (q (w 0x150c357804f11d6 0x86c46b8f550626 0x332453b8b32839b 0x6dc070872483f7) (w 0x7ec4778b1701c3 0x39c02188e31196 0x91c45c807f0e6a 0x2b8c46f81e3119e)) (q (w 0x10c07041fb854e 0x1cc40b182fb162e 0x78c35782a7119e 0xea427d873881c3) (w 0x3a2a0b1c3430e2a 0x6fc61e8a6b0c7a 0x384477816311c6 0x23b41a181fb11ca))) (q (q (w 0x2b8c46488df012a 0x7341e980d103c6 0xa9c02788eb0d5e 0x235c7aa821b0626) (w 0x58e38a873b01c3 0x394a0e6c09511da 0x394c47041fb81c2 0x7ee0fd88dc8423)) (q (w 0x26447085811a99 0x21ec4588ec511da 0x237210dc68918ba 0x2544f788df0346) (w 0xbf404c88e10e32 0x191c1604247919e 0x2b8c05e813f1cd6 0x2244092870511be))))))) (q (q (q (q (q (q (w 0x32c70d8355012a 0x158446780cf0ade 0xe041dd87ab0e42 0xbf41c483870bfe) (w 0x91c4678f6b0cee 0x233c7b586771c26 0x25471888de824b 0x3aa430680310d4e)) (q (w 0x1c1c3a9856b09d2 0x1dcc3bb86fd0e0a 0x1a9a018c6770e42 0x2e6c718850f029e) (w 0xfbc7358bb705ae 0x237439b84d91c9e 0x1c6404a89ef11be 0x91c09280310f56))) (q (q (w 0x233c2ff8f6b05fa 0xc604c88e1070e 0x10f4012c02517a1 0x143c35f848b07e2) (w 0x27bc46e8b9b1c62 0x233c2b5855d05ae 0x237c26c87370e46 0x74c6a64125812a)) (q (w 0xf640af8c1711ca 0x233c3f884ed1b66 0x2e7c46e413f89b2 0x25446f8125027e) (w 0x1c5c47585810e46 0x238447780350d66 0x238c40285270132 0xdc404c88e10062)))) (q (q (q (w 0xc61c488cb0716 0xabc3638db301a9 0x226425086fb054e 0x3aa471185631d42) (w 0x1cdc4678acb1c62 0x22da092c01909b2 0x1f9446480671862 0x3a8445a88990eda)) (q (w 0x239c46c8e231492 0x8bc1c488cb06e2 0xe2c47788cf1ed6 0x4fe00b803111da) (w 0x6745f582a30651 0x1e042f4869307c6 0x2b5c53a886f11ca 0x3aa4453889b1142))) (q (q (w 0x13bc2a485590ec6 0x370c01483470662 0x2364568876d0a86 0x232c1c0837111ce) (w 0x233c7b5822f0712 0xe2c477871b0e8a 0x237426c803111da 0x23241a788e30032)) (q (w 0x15d42c585850cae 0x3b41768891027e 0x232c09280d701ca 0x23bc471871b0712) (w 0x49601888ed0716 0xcb209fc2a704cd 0x388c750813f1132 0x297473980db1312))))) (q (q (q (q (w 0x49446f8799115a 0x232c4678f6b06e2 0x23bc47187450712 0x49601888ed0716) (w 0x305c448806b0ed9 0x1864472414f919e 0x74c17681e50a2a 0x149c46e87f1029e)) (q (w 0x237c39b84d9187a 0x22bc17888e3048a 0x49447085811492 0x23b41b883891196) (w 0x91e1c588ef0062 0x216c26c87f11121 0x237446f83970c0e 0x388c293851d1fd6))) (q (q (w 0x49447082471b72 0xc44768387119e 0x1c6c6bd412591c6 0x682123c8e311da) (w 0x17d447285e70e6a 0x3a8409f82bb1256 0x36c32d89891c46 0x237412388e10f5e)) (q (w 0x238c38d87451ce6 0x293c52e88ef11da 0x23b44778799115a 0xbb45908616827f) (w 0x3fac178814f03a6 0x2924711801d115e 0x23843d885810d66 0x1cdc46e80190fe2)))) (q (q (q (w 0x3dac09f88df09b2 0x4941b88387119e 0xe24465803111da 0x23942f4838b11de) (w 0x3bdc750414f91c6 0x22b471181d3149e 0x1904762865b0436 0x36a447087af11d6)) (q (w 0x23942f4814f0846 0x4941b883b90e36 0x232c01888ed11c6 0x53e1c588ef0712) (w 0x8c198867d049d 0x305c0d681b91b86 0x1ebc1a784d903ca 0x238c38d8da911c2))) (q (q (w 0x1b0c21d402391da 0x1ec417686330b7a 0x6455b815f081e 0x13640a7802311ba) (w 0xed41dc813f11be 0x3dac1c38371024a 0xe24465838b119e 0x36a446e40238062)) (q (w 0x388a09fc051024b 0x53e09f8bad1fd6 0x24320d0cbad1219 0x53c47081a11e7e) (w 0x156a0a7c7270bd6 0x19b47118ea10c76 0x68646787af174a 0x18920d6cdb30d7d)))))) (q (q (q (q (q (w 0xbb435f83f91b86 0x362c778820c8437 0x136410d85151c62 0x86e53588df0e6e) (w 0x98432c8549044d 0x2b440dd821b0baa 0x388c52e8ea10e72 0x6844758ec5115a)) (q (w 0x53c472871d0e8a 0xc4476802305fa 0xe1c1c088cf1ed6 0x6861c588ef06e2) (w 0x22dc2ea84ad1975 0x1ec46d4834b11ba 0x160452488b11112 0x23ac34488ed11c2))) (q (q (w 0x86e0dd88e511de 0x22dc14781911995 0x23ac10d80f904c6 0x16045b088c9119e) (w 0x23bc47288ed11c2 0x2d844648c0b027e 0x53c0d088e10b02 0xe1c1b8802305fa)) (q (w 0x23bc4678f6b0702 0x23b41c488cb0716 0xc60b180238062 0x269a09fc8bb01f1) (w 0x1e020a7c05f0132 0x1e7c3b841638592 0x33143c141918ea2 0x1d040ac88de8343)))) (q (q (q (w 0x53c4df805114aa 0x89e0a6843c8437 0x26a210bc21701f1 0x38344d442479c16) (w 0x9861ac82ce849f 0x3342131c2fd047d 0x1a7c1ea880b08f6 0x6fe0df80f884cf)) (q (w 0xa1e3d782870799 0xf92147c2ab05a9 0x134421e42998f56 0x17e2151c50b09ee) (w 0x1c2416942b3949e 0x1444fa42c18dea 0xb7e2c085888593 0x171a180cc790ee1))) (q (q (w 0x3e2181c3470aa6 0x157400742138426 0x2cfc07c43298ad6 0x16424486d8865b) (w 0x1e9478286950976 0x11bc36b432f8c5a 0x1e43f5867b0326 0x1643978d9f12ca)) (q (w 0x1a543d2810b1292 0xcce29688e08327 0x169c30087050d49 0x18d423887eb066b) (w 0x252402c8c1300ba 0x17634a87a50216 0x1c1428c8ebf0c55 0x1a94531838f0716))))) (q (q (q (q (w 0x1a542d384150122 0x91a1a1c7a50e5a 0x3e4048834b8716 0xccc0c98a1f0e2a) (w 0xd0c3f58bbb13ea 0x1a543d2810b00ba 0x91c07c40919292 0x67c1cb42478e2a)) (q (w 0x66c1e5434f878a 0x1b5c26283c506ba 0x272478343518ce6 0x1c241a8885903d6) (w 0x91c37a87050e0e 0x64c50f872d0f26 0x2eec4fa833300b2 0x42c02e83430fd6))) (q (q (w 0x16ac4a486950f4a 0x27d4199834b0122 0x1c541a187eb1776 0x1740858a1f01f2) (w 0x25243d286950326 0x2465aa88e080bb 0x20c50f87150a42 0xe2c4d4805d140a)) (q (w 0x58418782e88327 0x1bb445e88e100aa 0x26a403c83711292 0x50448241eb8716) (w 0x28142f8816b015a 0x23841828083143e 0x14141fe8e9f03a6 0x7ac49a881316e6)))) (q (q (q (w 0x37c1b88e0d01f2 0xe2c4d48a05123e 0x17bc04181cf049a 0x132c46286950da6) (w 0x2b7c2ba86330076 0x1a942a0805d0722 0x1e9432f87eb0eae 0x64c4fa8bbb00b2)) (q (w 0x17450283a11292 0x285440c81ee815b 0x25241c7838b015a 0xcbc6fb8108815b) (w 0x1bd402e89490c5a 0x1cb405687930e0a 0x1faa06fc7a50d2a 0x1645ed803b10a2))) (q (q (w 0x2b43c987571292 0xee3d286950e5a 0x1c244a48e81069d 0x2814403872d0f26) (w 0x16407c824f01f2 0x1e9434a80ad1292 0x18cc40380df142a 0x18d402e8a050076)) (q (w 0xc9c3a6403b8076 0x16a42d187ea80b3 0x393c1208b9a80bb 0x387a056c41109b2) (w 0x25415240df8ce2 0x59c46541098a4a 0x484464414182ee 0x5b447041218282)))))))) (q (q (q (q (q (q (q (w 0x23820a0cb53123e 0x237a0b3c17f2016 0x5b40a081cd0be6 0x24920a2c3a7028a) (w 0x1e3448e416b8c9a 0x232c0b5831f0be6 0x39c6cb4145828a 0x13d40c5839919f2)) (q (w 0x3442e0880d178e 0x1bcc09382a70ace 0x73446f416b8e02 0x5ae0b5814482db) (w 0xb5439480e70b71 0x159c35780d10b82 0x5ac0a28127054e 0x22dc0c288c4828b))) (q (q (w 0x6040c388e082d7 0x40e43e2880c82ff 0x504153873701d6 0xbcc50f4141828a) (w 0x5b40c28a050106 0x5060a28141074e 0x1abc053861d0e49 0x56c2ce80150102)) (q (w 0x3d7c073800b0246 0x2e0468393001a 0xbec44b823b1fbd 0x2c2268085008a) (w 0x3d7c0738003054e 0x2402005c08d001a 0x29a00ac4c90456 0x54005823d0492)))) (q (q (q (w 0x5840bb8361011a 0x4840068f5f02ce 0x182c0b6400b8282 0x4840b383a70016) (w 0x389c481400b8282 0x1cdc750816d02ee 0x39c00582d91f02 0x5040b38121074e)) (q (w 0x5604a89028017 0x5439b80eb05b1 0x504090809d1212 0x208c3c4408182ee) (w 0x20430580150d5e 0x4841d382a702ee 0x56005814102ce 0x9a42a7867903e1))) (q (q (w 0xc4476869f0f3a 0x166441587c505b2 0x233c0b6873701d6 0x4841d382a7002a) (w 0x2e005814102ce 0x27d200ace23143d 0x143c38f80ad1dc2 0x280a040c4d91c76)) (q (w 0x14ac2968a210032 0x16d440f8fcc810b 0x39e04a89a6811b 0x4862d085a70145) (w 0x8d418f859f1085 0x390c54788448247 0x106c09188410a5a 0x641ec8cf907be))))) (q (q (q (q (w 0x399a091c3d9119e 0x48c467863b1d42 0x64420841b07b2 0x26402f88688247) (w 0x51611888908283 0x21020adc7a3085d 0x1bda0a2c019028a 0x233c2cc83a305ee)) (q (w 0x1ea4280814101fa 0x158c0ad814512be 0x20fc1fd90551ada 0x6ac20d80190246) (w 0xf6411482230352 0x254414884481fb 0x3f442e83e91082 0x233a091c3f5107e))) (q (q (w 0x106c31d80f912ce 0x259c07c414587b2 0x21040a283d90b3e 0x5161ec84cf119e) (w 0xfec34280b90af1 0x106c0a08145107e 0x2e609183d9043a 0x3f442e831f0f19)) (q (w 0xf6405c8937119e 0x2e404a895e8173 0x2e61ec80fd10ba 0x1cdc0ea875b0265) (w 0xc6449986af1062 0x8a40d481ab061e 0x28ec44940fd89b2 0xf64467883f0172)))) (q (q (q (w 0xf6426789de8247 0x4ce05c88930246 0x257c685827d119d 0x210429381330e2a) (w 0x2e44498123099e 0xf7c20d8cf907b2 0x327465488928173 0x2e446789370636)) (q (w 0x48e42280f9075e 0x10ec2048e4f08b5 0x224c3d484c704fe 0x106c31f87b50aee) (w 0x96c05c84b9107e 0x233c42289370246 0x1632091c845075e 0x224c1d388cf128e))) (q (q (w 0x48e42281230282 0x25442e872f19b9 0x48c3a880df070a 0x211420d87ab0e46) (w 0x16c451c80f881bf 0x21a439b871e8267 0x4cc48785b50672 0x115c228841b128e)) (q (w 0x50444987230246 0x25442e80df10a6 0x115c2288ea9108a 0x211206fc1230896) (w 0x278c4494123812a 0x2e406f8843193a 0x37e091885d108a 0xbba091c63f01f1)))))) (q (q (q (q (q (w 0x1abc0f44133898e 0x5162cb84728283 0x24620adc5a91c7d 0x166402e416d81d6) (w 0x5ae0bf816a80bb 0x6c203ec72f00f9 0x1abc019417f922e 0x2a639680a88067)) (q (w 0x23d20c0c6af05c5 0x1d4460241858032 0x64e1538768830f 0x2f520d4c79f073d) (w 0x1c5c11b40b7816e 0xe61e880388357 0x1d2a0d8c6f306b5 0xc4423341cd8612))) (q (q (w 0x7ae391830083d3 0xb020f7c71b0ca5 0x1c2437a877b020a 0x7c614480f8820b) (w 0x3e210ec28d01f1 0x6dc07c41b98372 0x88e14080f8836f 0x3e2114c29501f1)) (q (w 0x18ec07c422b852e 0x8de31880f8846b 0x3e211dc63d01f1 0x18dc07c423d8c6a) (w 0x91e14180f88483 0x3e2105c20b01f1 0x19c07c406d80da 0x18603080f880cf)))) (q (q (q (w 0x3e2032c06501f1 0x77407c41bd837a 0x77e0ef80f883bb 0x3e20f0c1e101f1) (w 0x79407c41e783ce 0x6ee0dd80f883cb 0x3e20e0c1c101f1 0x78c07c406b80d6)) (q (w 0x83e10780f883c7 0x3e2106c20d01f1 0x7d432140f9842a 0x85615185b283eb) (w 0xb62034c71b00d1 0x4cc21d424d85fa 0x96e11580f8849f 0x21a2134c1e50c4d))) (q (q (w 0xc641878843003a 0x271a13ec5cf063e 0x112c2288457049e 0x106c091889104fa) (w 0x93e05c83db1082 0x9f64498b5701bd 0x9a2132c38b04c9 0x6446d42698e6a)) (q (w 0x79417a42819122 0x692144c3890507 0x136439785970292 0x8ac1e541498032) (w 0x1c7c2e888be851b 0x1c44276853901fa 0x2e420d86af09b2 0x210c06f875d07be))))) (q (q (q (q (w 0x21a41538737063e 0x1d0429e8891061e 0x2e6448827d0502 0x1cd4134886d07b5) (w 0x106c11e80b907be 0x2e427e885c81bf 0xc6418f820881fb 0x9c60b80b88413)) (q (w 0x3a5c0dc8f6a804f 0x1a4454640b98426 0x874123822c84fb 0xa0624f82c2848f) (w 0x29a0eac1e503a9 0x982055c0ab0082 0x254476426181a2 0xd8c4f581ac852b))) (q (q (w 0x70410741ad85ea 0x6b60f281ac852f 0xa8e2ac85631d51 0x238426c81ad15ae) (w 0x235435988ed0062 0x149c2968305062e 0xa962ac80a2835b 0xbd2160c7bb0a21)) (q (w 0x55a161c1e301da 0x1cdc26c8c031c62 0xb661c689bc82af 0x3f2171c09911a9) (w 0x1aa4246829d1aaa 0x1ccc0fc862f0bd6 0x2c427741f9881e 0x1ac3f588930a6e)))) (q (q (q (w 0x110425f84b300ca 0x35c43f5429d8876 0xbbe02887c685d3 0x23ca17ec38b0795) (w 0x149450284d91246 0x14b44fa8051142a 0x23fc44943018a56 0x13ac05f431190b6)) (q (w 0x2e6c29f85410e22 0x224c60185ed055e 0xfa4301815f0a26 0x1fc439b894907e2) (w 0x2b046f040bf89b2 0x2d2414587ea862f 0x2184145c6af01a2 0x27d42928a050cfe))) (q (q (w 0x157c32243278a5a 0xcbe33f83171ae2 0x1fac1938e4f143d 0x28144fa867f065e) (w 0xc9e4a485250a5a 0xcce36786c50215 0x1442193c32711c1 0x25245cd87eb0b4e)) (q (w 0x347450a43438dc6 0x104c0f385b68697 0x7ce72281f2869f 0x8dc2f581c11771) (w 0x904207829286a3 0x8fe1c5823e8527 0xfa447981ff0879 0x13646b887eb1c9e))))))) (q (q (q (q (q (q (w 0x17b413a43558cfe 0x14bc1558d09081e 0x203c57587f504d6 0x1abc40083550822) (w 0x19fc26c872f1292 0xd6e4fa80b506ab 0x35c180847b0685 0x2a3443f87e101fe)) (q (w 0x10e436d86d90d0e 0x5d402a83fd086e 0x2854091806d118a 0x31429689f500a2) (w 0x238418c8327120a 0x143c51f829c81ff 0x13643978d711806 0xc420bac1230cfe))) (q (q (w 0x285c0ba843701fe 0x287479a803b0456 0x238429689f500ca 0xfa421b82e881ff) (w 0x1afc57d41758cfe 0xc4453089a90716 0x3f407f86b302ea 0x27d41ad806b00ca)) (q (w 0x1cbc47083270a5a 0xc546ba40ff9382 0x10440218c02853b 0xa74180c31105d3) (w 0xd5214ec72f02ea 0x27d214ec29d125a 0x3fc14e83158a5a 0x238207fc8e1064e)))) (q (q (q (w 0x5d4188429d862a 0xc9c05a835500ca 0x5d41804315853a 0xd2a0bac72f06aa) (w 0x7a450f430180a2 0x1442a4852f143a 0xc0450e41e99cd6 0x1954585881d1926)) (q (w 0x3141a081e9142a 0x19fc18a831b02ea 0x241407f8177053a 0x2812062c8e1064e) (w 0x31647080c50a4a 0x3b1434783790079 0x221445686130c2a 0x3fe3a2868910ee))) (q (q (w 0x7a615b82b5058d 0x13a4100815b0335 0x1bf446388330652 0xf5430380fd0c9a) (w 0x12cc04742b590b6 0x2340cd83a508a6 0xad404082e9161a 0x393c30383c501fa)) (q (w 0x19341ea829902fe 0x136435780c51292 0x26a2040c9f510b6 0x14450a801d07da) (w 0x270429689f5143a 0x14440718892811f 0x1734753417f958a 0xdf406c873b0dba))))) (q (q (q (q (w 0x14ec51f40d9861e 0x10243fa82ab192a 0x2b140bf88930622 0x5fe42d86af1292) (w 0x5fc02e8e4f0029 0x281418780d9123e 0x1a2429689f50a4a 0xc420bfc0c51442)) (q (w 0x1fc413180bf817e 0x23c359817f1352 0x28144fa84d910b6 0x27044a485250a5a) (w 0x7435986be811f 0x207c10282148533 0xc4447980730086 0x103c67f84d9018a))) (q (q (w 0xfbc3e342059a5a 0x202102c6b3040a 0xc3c1028a1d1e22 0x216c67f82991352) (w 0x27d42928a051382 0x540478a170a5a 0x33fc14c89a9061e 0x149450289c110b6)) (q (w 0x23c50b852d13ea 0xa844474081925a 0x1ad2047cb1f14ea 0x21ac4418895085a) (w 0xab405c42158cb6 0x7c411181d1045a 0x9040f280f90426 0x20604088e08173)))) (q (q (q (w 0x25243f58b9b1869 0x5fc1778a1c83a3 0x238414e8081063e 0x1fc413580be82ff) (w 0x1b2404640bf89b2 0x744259855d0ea6 0x7343198d31067a 0x17406b8a1d123e)) (q (w 0x211c67f82050aea 0x2884727817f142e 0x1364357831f018a 0x149450280bf1352) (w 0x2040b3829d11c2 0x204470831f002a 0x3440d187c6802b 0xc7c2928a05002a))) (q (q (w 0x564708081053a 0x5202ec9e10a1d 0x13646d04015816a 0x59e0238c02811b) (w 0x59a012c0290049 0x305404040298086 0x29841358a150e2e 0x26a44e880be82cf)) (q (w 0x59e14e808102ce 0x75c462816b0405 0x14b44fa806500c6 0x26a4184837511c2) (w 0x301c0238a171222 0x288426c81670086 0x5402a8081018a 0x541d08a04802b)))))) (q (q (q (q (q (w 0x18e10e821680ab 0x287c38a80550e71 0x20e27c80818106 0x3e20b3c1bf1101) (w 0x83a0b5c1e5047a 0x12120bfc2f70306 0x1e045468ab904ba 0x7363a285e9181e)) (q (w 0x1c7433381b30be9 0x1c741a2866717f2 0x74624482428367 0x7720ebc72f08e9) (w 0xd5c1cb81931d1a 0x1c5402a8949016a 0x23843e588e10e5e 0x2d650f871500aa))) (q (q (w 0x24638a80550121 0x252401d872f04c9 0x287c05a80911352 0xe5c0ee81928077) (w 0x1e3c0d8409186ae 0x1b6c34a8123078a 0x1ddc237822b0dae 0x2d633781d719a2)) (q (w 0xb0a0ebc1b700f1 0x78c12d42038716 0x1b62102c0650246 0xb42121c69b0c9e) (w 0x1c241ab825d836e 0x169c0778bdd0362 0xa661a6872f0d36 0x75e1e281d7059d)))) (q (q (q (w 0x5940ef80290419 0x34c38482a901fa 0x50444b82cf05a2 0x506115872307aa) (w 0x59634f83d50ee5 0x1e451c870f04b9 0x1a7c3978fdb096e 0x374538425d87aa)) (q (w 0x1dfc0c382d70b42 0x139c16b81ea81bb 0x61e06e84d90ea2 0x2a639180a905cd) (w 0x269214ec59518c1 0x143a150c05f0132 0x87436d42b583a2 0x279210ec2350cda))) (q (q (w 0xade39785970f16 0x1a5459e8b8704bd 0x9e60cb827884bf 0x1c603881bb0419) (w 0x12ac2a2810501dd 0xadc3c584910fea 0x165c39784d9034a 0x1e5c24882b681df)) (q (w 0x4162cb84d9034a 0x1fd42788e350549 0x3c00480fc854b 0x19cc36b40098026) (w 0x354363400f8986 0x2c740044013855e 0x832163cc2f138a 0x167400441c98392))))) (q (q (q (q (w 0x156409942e78b26 0x22174c5e30bbe 0x241c174859b0b22 0xc060db872485df) (w 0x382184c1bd05a9 0xc563a083118632 0xc9e0f180ed1055 0xc0634f83650601)) (q (w 0x1d04194c31f01c1 0x3e40df86408683 0x35cc2874343841a 0x1e543cb87071caa) (w 0x14c4299434b8e5e 0x99c12e800886ab 0xb8c476425d8f42 0xd6e0f8807885c7))) (q (q (w 0x9963d2809104c9 0x1e721aecb131381 0x1afc17b854f03ba 0xa9c1808b6b08da) (w 0x18a180c69f0e5e 0x5443a04063836e 0xbb40c1820c86bf 0xf2c11187cc8307)) (q (w 0x16940cd42ed832a 0x1b6462080090996 0x1a746e58b9117b6 0x24c41a6839706da) (w 0xd5c1ac83d50f4a 0x18042618008869b 0x165c6fd870504be 0x2212fc4350f46)))) (q (q (q (w 0x1a543d2810b066a 0x75438485168217 0xd863968d42866b 0x1a5411e8bdb0215) (w 0x642085c22b0f4a 0x235a0c8c7210cea 0x178a1b5ce7d1d0e 0x4646138133028a)) (q (w 0x1e9401d41198f3e 0x48405681a48077 0x486158872f1c9e 0x235a1b6c0e9082d) (w 0x10f21b7c34106be 0x7fc575841b00ca 0x216c47988ff0206 0x28c1f482b109b2))) (q (q (w 0xa7e14f83548147 0x1c5438c83011399 0xdbc15883410c96 0x1f418a80a28563) (w 0xac4090867f0f6e 0xac62ae800880fb 0x1cbc0808965022a 0x45454788ec822b)) (q (w 0xd7c03e88cf009e 0x3bc402685188683 0x38e07180fc86ab 0x44003800d01f9) (w 0x1afc1538308800f 0x6c61e88ec801b 0x1f415b81a50922 0x31d2008c4d90e5e))))))))) (q (q (q (q (q (q (q (q (w 0x1e4356436f8f42 0xdce00381f10446 0x107477880470685 0x364461e8ee2808f) (w 0x3ba008c77d0022 0x8fa077c0070f4e 0xd0e15380910a9e 0xd7a1bbce890021)) (q (w 0xddc35787f5001a 0x1f424c878b034a 0x1c00884d90e5e 0xe0e6ea89b48703) (w 0xe16008838106de 0x114c6ea825d1369 0xe041bb8011070a 0x1e8425b836e8023))) (q (q (w 0x4450f425d89b2 0xe041bb825d01de 0x1cbc1a14011987a 0x1abc008825d800e) (w 0x72a008c38106ee 0x9ac57587570bda 0x28e357885b0146 0x48471d850f1b22)) (q (w 0x1cbc00880190cfe 0x2372008c00709b2 0x440e5c52b0a4e 0x242c1db80708687) (w 0x195c00281f31716 0xd2c3c8818d08be 0x1e9c0a485450362 0x124428989d105b2)))) (q (q (q (w 0x13642878e3b083a 0x441a180c50e5e 0xc446ba4005800e 0x14539814900e3) (w 0x4471d8343018a 0x52002c72f09b2 0x37cc46a41498396 0x388c500418d91da)) (q (w 0xca40c6852d03e7 0x52400d80ef05b2 0x1435787f5001a 0x38ec289841d0922) (w 0x1cbc26c80110a1e 0x2a4c46a4005800e 0x54295812111da 0x6e00880050032))) (q (q (w 0x1ac11d81c1042d 0x1a1c0e9816e81df 0x226c58f8a8d18e2 0x3bc471865b0606) (w 0xc4464807106e6 0x23ac47688e5062e 0xff4289801b0d7e 0x19fc39784d90a1e)) (q (w 0x6400a852b0242 0x4840518011000a 0x143c00280190cfe 0x1c26c872f1c76) (w 0x461898e52800b 0x6e00387a10151 0x37a00ac52b0029 0x14647838419055e))))) (q (q (q (q (w 0x28e0f2872f0d7e 0x238446e801111ad 0x1d02008c0051a5a 0xc4400880a9802a) (w 0x6e4012820c8023 0x1c34351885903e2 0x754051816f06c6 0x34b426c80110716)) (q (w 0x1c243800503ca 0x28e1a888488023 0x121c00883350629 0x14b428d4121800a) (w 0xc441a880a30242 0x4424c83350d7e 0x4624380051a5a 0x1469681fb11c1))) (q (q (w 0x3b8c09288e08147 0x14696877d0146 0x541af40a38022 0x2802092c0a30243) (w 0xe0a0b7c9a51bca 0x54002801b187a 0x3200dc1250146 0x305c41580df01a6)) (q (w 0x3635781e5064e 0x1e2c0d28ad70549 0x1c35784d90e5e 0x37e0f38d8c8147) (w 0x4400680a30035 0x2e6a002c0051a5a 0xc5c1978aeb161e 0xd02006c0070cfe)))) (q (q (q (w 0x1408a88ed002a 0x52439c4011800e 0x3422008c0110e2a 0x203c155801b84ea) (w 0x17b457587f5001a 0x14442d8e3b0a1e 0x1abc08a84d90e5e 0x121c00880a3800e)) (q (w 0xd541064011800a 0x3f43c880610d36 0xb440cd80d30e12 0x1cac30381d704c2) (w 0x1e945f28357036e 0x136439780110456 0x121c00280a30d5e 0xd5c1e24061800e))) (q (q (w 0x8ac3d28be50722 0x1439780610022 0x23b2008c007090e 0x72c39c40618242) (w 0x42c03081218e2a 0x140088d2d022a 0x37944704125800e 0x18409280c51352)) (q (w 0x44002810b022a 0x72c6c84011800e 0x31401d835c80c3 0x1c002811500c2) (w 0x1863d282fc8077 0x4564e8894711ad 0x4960628e8911c1 0xccc0cd8061022a)))))) (q (q (q (q (q (w 0x1ac22284cb029a 0x29cc29e800d07e2 0x48c43a8e3b0a1e 0x1426c872f0076) (w 0x6f466d403b8022 0x1abc24981ed05aa 0x146208ac327054e 0x1abc26c81ed0fea)) (q (w 0x34c1844149800e 0xc9c0a480e501fa 0xec20286af054e 0x1c002872f0022) (w 0x8d4195890a8023 0x159c3ac82470486 0x1a6c56381530f22 0x136415b81b1020a))) (q (q (w 0xb1c39784990032 0x97a01dc0070f46 0x2920a4c007047a 0x664485807b00ce) (w 0xe741c58247043a 0x126401d8395162e 0x1e8c08281b1058e 0x6943c588fd0096)) (q (w 0xadc56385670e5e 0x1c00c84d90292 0xa643fa83c68077 0x2b1c3c885670076) (w 0x6940a482b70d36 0x443d180190f16 0x1c26c872f000a 0x12008ce11000b)))) (q (q (q (w 0x3b8a01dc1cb06d6 0xec002877d1472 0x395c476403b8022 0x28c35f80ad136a) (w 0x34b45e7885b0a1e 0x1426c872f0076 0x235201dc0070022 0x72c002803b1cc2)) (q (w 0x12e0e580051d0e 0x6a033ce870009 0x1fd440782ab0bda 0x143c575826b001a) (w 0x1cbc696885b1c76 0x6e00386af09b2 0xec008875d03f6 0x4dc6e988e280f7))) (q (q (w 0xb6c03d889f047e 0x6c02581cb054e 0x12e008803b0eba 0x6c02581cb00cd) (w 0x6e008803b0eba 0x6c06282cd0009 0x25844b3876a8037 0x1401080110fea)) (q (w 0x6c0d284d90f16 0x12c2008c0070e5e 0x440f9403b800e 0xec00c80050042) (w 0x3740f540058036 0x1e8405a875105ae 0xc4c182899f136a 0x169c2d0800909b2))))) (q (q (q (q (w 0x466ba8007000a 0x6e00387a1030d 0x168400481010622 0xc6447680050b4e) (w 0x1afc0098e1c8097 0x13c46d98bb307fe 0x84400a807d03ca 0x4042b5801b050a)) (q (w 0x242cb84d90e46 0x1c00285a70b42 0x165c7298a1e8027 0x440258013000a) (w 0x4e0a880e08023 0x1400dc5970151 0x165c13380130422 0x142d385a10012))) (q (q (w 0x23b41878e528097 0x165c0258a1f136a 0xc02025c011000a 0x169c2d080090202) (w 0x992033c007000a 0x19c08a825d0216 0x1cbc00886af0096 0xfdc2fa4011800e)) (q (w 0x42025ca4f14ba 0x2bec29e40679b52 0xffc277407b8d7e 0x31439c407d8206) (w 0x142cb80110e2a 0x149c740801180ce 0x259c070821080cf 0x28e00880050b2e)))) (q (q (q (w 0x28c3be8da91dc5 0x149c0088e8700ce 0x142cb88e100cf 0x19c06280111d0e) (w 0x2372008c0050b2e 0x2352033c8ed1c9e 0x19c00440a394c2 0x142d385a1014b)) (q (w 0x7fc22240ad8022 0xe205ace6b0476 0x17d414082bd1852 0x1f8c4378867112a) (w 0xc0c45388a1114a 0x2d4471865b0bd2 0xd1c2a9829311ca 0x1ec464801700d6))) (q (q (w 0xda4101838b00fa 0x1c6422e85970e5e 0x232c473805b0eba 0x2b446e83e90b56) (w 0x1684004801100e2 0x1cec00380050b4e 0x184051407d8e32 0x10ec036800d0336)) (q (w 0x48c1f484bf08b2 0x1c403e822b11ba 0x168400485ab0b2e 0x384400880050b4e) (w 0x1304006843c80c3 0xfa445b88c900da 0x232c46e817102d2 0x16ac0308e110012))))))) (q (q (q (q (q (q (w 0x4400285a70b42 0x2bac0ff8224801b 0x23fc47980d107a6 0x216c72783e91c6a) (w 0x1cbc00686af11ba 0x1684004859709b2 0x1c00880050b4e 0x3418c801a801b)) (q (w 0xc7c0544061800a 0x440068597137a 0x99c0b7406d800a 0x1684004806d04ba) (w 0x1abc2cb80150b4e 0x44002800d00c2 0x746f289a480e3 0x1acc0808a0100da))) (q (q (w 0x169c2d0800900e2 0x340308597002a 0x6a036c0050022 0x14006806d0642) (w 0x2bac11280fc801b 0x23cc47f80d103fe 0x216c72783e91c6a 0x1cbc03086af001a)) (q (w 0x1684004859709b2 0x3600380050b4e 0x6e0028597024a 0x27d400d828b02e9) (w 0x165c2d38011001a 0xe241614005800a 0x460dd8216801b 0x2da00dc70910bd)))) (q (q (q (w 0x393c73580090bda 0xf9c06a808d1c62 0xbe2030c4d90d4e 0x1c7af822d055a) (w 0x1c62d1800880db 0x192413f829d0011 0x1a240b1407d8f52 0x1c244a187928147)) (q (w 0x182054caf505ea 0x1ffc2768db302be 0x1c39b872309b2 0x2b63998e4080c3) (w 0x115205ac4972081 0xa5a05bc58f0b2a 0x188c20a80fd1d26 0x7941348221182e))) (q (q (w 0x3ea062c7370bd6 0x109c54640d5800e 0x118c03a84ae81bb 0x4bc098857d021e) (w 0x2d843f18a7506fe 0x1604453889b0b12 0x3ee1a38b450e8a 0x4062b6855f0011)) (q (w 0xfc42298409044d 0x1a0a081c31700d6 0x8ec0778609038e 0x42e0f4808e820b) (w 0x2a2a08ac0070459 0x1c1cb4125800e 0x4c6003879c825f 0x25420a4c00718f9))))) (q (q (q (q (w 0x1c228414d800e 0x57e003880c82a7 0x360a0b1c0071735 0x1c608416f800e) (w 0x5d60038f6a82e3 0x1bba0c3c0070351 0x1c301418d800e 0x6c600386788353)) (q (w 0x64a0dcc0071601 0x1c07a4193800e 0x6ee00383b081eb 0x2baa0e3c0070861) (w 0x1c12641d5800e 0x7a6003826283af 0xd320f5c00705d9 0x1c0c141f3800e))) (q (q (w 0x7ee00382928307 0x93a05cc0070171 0x1c0a041ff800e 0x80e00382788283) (w 0x5fa048c0070121 0x9410b4007800e 0x9611a87270382 0x2ac053826f0535)) (q (w 0xe240ba82490496 0x13340cb81490796 0x2dc03e40a78f5e 0x5a416f407d8aca) (w 0x4611d80108157 0x3600680eb0119 0x220a4c15b02a5 0x165405b81538ac6)))) (q (q (q (w 0x15d45f989fc82eb 0x1a2428a851307fa 0x84600f803882ff 0x79411e8f7704d1) (w 0x7c408a421d8e6a 0x89e3d382ee844b 0x8b62c1810f106d 0x41211fc6a11fe5)) (q (w 0x8ec1f981c1209a 0x2edc1008008820b 0x3f40f181c28403 0x19407e41c3978e) (w 0x147c02a424380d6 0x280c0288a2c848f 0x237402888e28493 0x10ec4bb84208497))) (q (q (w 0x93e2938054849b 0x1d0212ec0eb0511 0x93c6c8425f849e 0x9963e88a3284c7) (w 0x1852133c14f137d 0xbda01ec613007a 0x99c508426983ba 0x17c04c89b684cf)) (q (w 0x35639880d484df 0x23b2112c2230449 0x30f413ac2e300be 0x2be43288af904c6) (w 0x3b840d4813c84f3 0x6b209ec737193a 0x35d418883690132 0x237c475826311ca)))))) (q (q (q (q (q (w 0x6a657c82790a42 0x29d418581471d89 0x229c44d87e3163e 0xff446483470ec6) (w 0x36cc0d280cf0a92 0x1c643938175058a 0x14477874509b2 0x17a40858214819f)) (q (w 0x1a2438c80cf11c6 0x1447782750e8a 0x55c35f811d1196 0xc4401182c3030a) (w 0x23ac6ba83690e6e 0x98c0d486110846 0x2be413c852111be 0x17a40478214819f))) (q (q (w 0x30415c82c511c6 0x1d140ab86bf019e 0xda413a80230e6e 0x18443448d750622) (w 0x237c00288ef0352 0x98c38c82790a42 0x382457c88eb0846 0x7dc509408f8e32)) (q (w 0x269c00289b6819f 0x88438680bc8217 0x8ac12d820f004e 0x2842013c1e5047a) (w 0x26fa05eca45000a 0x288208ec9cf000a 0xb1a0a3ca05000a 0x26d20d2c7af032a)))) (q (q (q (w 0x9c24340e781ce 0x2be447288df11ae 0x93a0d4c9d1011e 0x218c30741ad92c2) (w 0x8c0b58e97043a 0x8ac11e88d503ca 0x239427c8b0311ae 0x1484211808f15f2)) (q (w 0x6a42908b130352 0x235c13a826282d7 0x303c55c41a995f2 0x1d8c332854d03b6) (w 0xd1c3a287190166 0x135c1f181cc83b7 0x22840578b1f10de 0x17a40ed88a71136))) (q (q (w 0x135c607803c839b 0x22bc05784a305e2 0x17a40e688b5115a 0xa7c03a40af8f82) (w 0x9f41f182f7181e 0x2c7c43781d3007a 0x226c45087e3007e 0x21c20085e9114e)) (q (w 0xbc413e403d80ae 0x19942a688af033a 0xf4059876303b6 0x1f0405780010802) (w 0xd1c3a287190ffa 0x4a4215809e8003 0x52c3b18a8d04ae 0x1f943e98a5d05e2))))) (q (q (q (q (w 0x2afc45a88ad115e 0x1c64349837f0112 0xad201ec3470e8a 0xfe00481cf0b2a) (w 0x3c00083250229 0x112419886b10182 0x94471803d007e 0x3f40b087dd002e)) (q (w 0x232414683c5116e 0x29c46580d701ca 0x13640d281850f5e 0x3644127800d02ae) (w 0x235401187370586 0x8ac0d4875d14c2 0x2364047842311ae 0x23bc0b5861111ce))) (q (q (w 0x2e5c57c88df000a 0xabc77f40018e32 0x6ca006c73701ca 0x94471400f8bd2) (w 0xb0c00680fd001e 0x1d1453088d50046 0x23c46b822b0352 0x237c00288ef02d6)) (q (w 0x2e5c000822f15f2 0x638c8c3f0e32 0x2006c56b0561 0x26451540019c22) (w 0x19742f24017942a 0x99c5024025833a 0x141378a20807b 0x281a01fc0bd007a)))) (q (q (q (w 0x3f202bca2d000a 0x99203ac351183e 0x2842043c9f90032 0x284a044ca010032) (w 0x21c02a4085810a 0x6402a40878a56 0x40a40ff408f8a56 0x1c8c26c84790fe2)) (q (w 0x26f415089f4813f 0x2be04a803c814f 0x283a01fc03f0239 0x4f44fb40c18436) (w 0x241c173411d934a 0x16a4038412985d2 0x27cc0028a0280e3 0x39408b81628297))) (q (q (w 0x63c09441179802 0x281406189be8253 0x26f406d89a48187 0x11943328ce282af) (w 0x6160ab89f482d7 0x26fa0d2c019134d 0x6a60d280db0032 0x7f45e1855902a5)) (q (w 0x1520a9c12300a2 0x6446e41b38a56 0x73e000892d039b 0x2a74121845902c5) (w 0x3ac39b82af1806 0x1c6439d83690c42 0x449688dd0246 0x24b419b88d711d6)))))))) (q (q (q (q (q (q (w 0x1cec32c8fc083b7 0x239436a85e901f6 0x235455c80270d0e 0x12741be8a7510de) (w 0x5a45b0889b1142 0x1c645a285530156 0x8ac09188e711b2 0x232c2c0833711ae)) (q (w 0x23bc0e788e103b6 0x446e824b000a 0x45a013c92d11d6 0x1fc407e80cb161e) (w 0x23240818d7506d2 0x446e84d9004e 0x24b446f892d11d6 0x235c01a8486804f))) (q (q (w 0x23b4000800513a2 0x9e49688df004e 0x16a40ad861b01f9 0x157400683f102c6) (w 0x1c8c26c87ff09e6 0x35440bf80a4806b 0x4447185e9153a 0x90c0ee806d03e2)) (q (w 0x1c3c15782f511ca 0x3ac39b802304ba 0x35d418883690c42 0x14477800111ba) (w 0x46013892d11be 0x24b446f80010399 0x340b1805c80db 0x23b40338061176e)))) (q (q (q (w 0xfc40fd88e50d2e 0x1ec035858109b2 0xb0c01386b30e6e 0x23840b988d70046) (w 0x4446588c900da 0xda446f800511de 0x449688dd1aea 0x17a402580fe80bb)) (q (w 0x2e432d88e5001e 0x264082874511c6 0x23bc473871904ea 0xc1400888cb000a) (w 0x1acc39b807b00d6 0xc4401182c3004e 0x23746ba836911be 0x2e2007c001125a))) (q (q (w 0x12e0028241018a 0x196c20185bf16c5 0x23b2030c745187a 0x239c46c8061013e) (w 0x237c00288ef11ba 0x31a4474888280db 0x84c139865903a6 0xfcc0e080ef0c12)) (q (w 0x239403688e30476 0x3c47085810096 0x1cdc161807b00d6 0x35d418883690046) (w 0x1acc02e80111196 0x237c00288ef004e 0x3e000892d11ba 0x158c4bb80750375))))) (q (q (q (q (w 0x1fcc3938b5b0266 0x3c04a85eb07de 0x449688dd0482 0x90c05d82f68023) (w 0x2e4141873503ca 0x1acc01888dd0022 0xc44000836901b6 0x24b400782951aea)) (q (w 0x2cc56684fa8023 0x228c41240278cb6 0x24438859b0ba6 0x1c641f083e919c6) (w 0xf9c3e780a88097 0x15243ca84ef0b36 0xc44c485c70e86 0x63c35980d50e62))) (q (q (w 0xafc3d3804b044e 0xc441b480db0cb6 0x13e400888e51aea 0x24b446e800f052a) (w 0x1554234404b8002 0x1d1c087829080bb 0x17401c84d50b06 0x22542fa801f057a)) (q (w 0x1f8c58f886f05ca 0x229c44d88a1114a 0x23240b086f10096 0x9c47780d5044e) (w 0x1acc46e88e70e32 0x196c00888e50bd2 0x41b488e101b6 0x3c14a8d750622)))) (q (q (q (w 0x3fc465404b925a 0x35452781c311de 0xd1446485f5018e 0x239c38c83470576) (w 0x17a435988dd060a 0x36c32d801111ca 0x35d4188800106d2 0x176496800f052a)) (q (w 0x1c6402e804b0e71 0x3512025c92d11c2 0x90c5ad85d90162 0x4cc12684450892) (w 0x8ec1f787f30e4e 0x1acc008804b11c6 0x446e88e101b6 0xc4188875d09f2))) (q (q (w 0x3c14a8d7506d2 0x38440078d93125a 0x3e2c781748003 0xd2008cd7b0101) (w 0x3bf447640359c9e 0x284400c81c48097 0x287c1d3832911da 0x12e4768edd0096)) (q (w 0x5202ec28f01f9 0x2844476852d0112 0x1ae4768e270e82 0x26d439287370121) (w 0xc84104830f037e 0x23b402589cd00d6 0x1102025c0010d82 0x9ac11d841100ca)))))) (q (q (w 0x502035c00107de 0x1f412f406d8f56 0x25446f806b11ba 0x3a9c697861280eb) (w 0x22d4457881505e2 0x1a2439d8e590dbe 0xdd412a873311ca 0xf4c46b83f5016e)) (w 0x6b402f8e750aca 0x1447784d9049e 0x4475809511be 0x7b8e82)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(2,2089175),(3,609136623999638260204197675048),(4,14631420108),(5,100609676443681),(6,16980353230),(7,125909182701783),(8,123159664558167),(9,12886392889),(10,123159731445785),(11,8412584592953274302560),(12,15101255881),(13,1139540462862303411),(14,869295340913229876),(16,15099961385),(17,106115691372568),(18,4103490942438518049779729581559632812898091025),(19,314474553079777633937375551548),(20,135254359744647),(21,1139516820543406132),(22,1135024766794563636),(23,6778445865),(24,105015642398744),(25,120960373202996),(26,1139528916714905748),(27,9445872501804441862332),(28,32039854985043498058162180),(29,140204712927447),(30,963838496421363776),(31,567521729212760128),(35,594280739692569760836153147432),(37,16913309820),(39,132504036515864),(40,16175112393),(42,15033172057),(43,125352782102614),(44,1720444884026368059),(45,131954348261448),(46,9002749779682004074548),(47,139103321989175),(48,172884213875445638384442215365410392965186),(49,8892375573758436868136),(50,110510113611816),(51,968386628148592664),(52,567611759503734255397161606097245829398557),(53,125908511432744),(54,76473450389648857067061288),(55,14161658060),(56,122609976574111),(57,1040449725516734599),(58,9335137994705069211672),(60,140200686117036),(61,76473413559145126485745688),(62,1139543212245655767),(63,127008962437172),(65,15033172055),(66,1143983580558049305),(67,8486060776341253980185),(69,389300641935232441916208542080267184160785),(70,9076834030390317596806),(71,118210989596697),(72,9076667382909312073768),(73,8080642276071874658451),(74,2072663),(78,8389140505),(80,1026920776504639542),(81,38387896287284599861149758),(83,1139520663330553920),(86,8523395679382683246727),(87,1139528361791193152),(90,8228180198765087563912),(91,1031448024693047511),(94,138546921832534),(95,8265109729454964080692),(96,9335083949321121300566),(97,64681663852449120297418792),(100,968361341596360756),(102,10000425012),(103,963839597006733376),(104,10537312308),(105,10000310324),(108,572017629506822169),(109,1013416031312281672),(110,108202919603131820167209029),(111,74357498236005668642414632),(112,12885368856),(113,968361341193601156),(115,117659959001142),(120,13422796887),(121,117659959279767),(122,1085491218207727668),(123,1062975421308510260),(124,1044931881714384936),(126,9798992004),(128,14832746653),(131,125358687567937),(132,125350164496409),(133,100064014549046),(136,968380035038961716),(137,106115154288692),(138,12483674284),(140,9408979012006144376918),(141,9335079445721493610551),(142,76472860093842342357303350),(144,13422796897),(145,132506789158952),(146,106115691282591),(148,1153045213155434655),(149,708130115659372115451963482134),(151,106115557081140),(152,139100905914420),(153,123709689569481),(154,139102583783488),(155,125906027847732),(156,117654254436408),(157,139102583849032),(158,1139536614907371703),(159,1031427681042202664),(161,15385147566807593812028),(162,1148541615004549206),(163,123153758814294),(164,968387730009636996),(165,109959619199048),(166,1139534414272954502),(167,1139534415145738326),(168,105565330546713),(169,77078319244936979655761960),(170,139103523487844),(171,8301935614672255844406),(172,117661166673945),(173,118211392823431),(174,96718751334929271772938265),(175,97868213100596),(178,9445872513899807907892),(179,1031424929914322984),(181,940942028867070232280397815885),(182,824246153117728854),(183,9445881522748464226476),(184,9445746381770133455005),(189,96716463925153882192453649),(190,702640713216827416),(192,14765039668),(193,57733181580107307199561768),(194,7379202085423476637750),(195,77078356160945324435955764),(196,131948912115776),(197,135800693096500),(198,9445746381768991645748),(200,9408979014206778736845),(201,9076667379610039926836),(206,262470492037476332793191841836),(207,1040437629077045423),(208,314473645684251962642765398038),(209,125908511432852),(210,1013420429291470902),(211,139103053725792),(212,68009493448890964414824502),(213,15385156583352697634861),(216,1040453574142976132),(217,15033114649),(218,10773132750418941878276),(219,95118829191208),(220,1139543212245393585),(222,90718635196456),(223,125905154768936),(227,72544109497566629081940020),(228,57430728732750668383707176),(229,13422567513),(232,9445818463005751959728),(234,968384434159108228),(235,9076829514694921470004),(238,100617059360808),(239,96218475716648),(240,127005338427432),(241,100616522227752),(242,127005875298344),(243,127004801294376),(244,72543998754043544495751220),(245,9445746381771072839720),(246,74357940782199408342237236),(247,4949348694679860699544089774489652),(248,106114751766568),(249,631422266376370301448219918388),(250,1080992019110461481),(252,76775645023141755612635282),(256,9334971346135089815687),(257,9445881507352281227316),(258,8892235973168259457064),(259,117661166403609),(260,1135024762163503129),(261,128104984256552),(262,792724804889280552),(263,1044931881714614312),(264,32039854985043498058162213),(265,1044926384022028328),(267,1044931881580167208),(268,1769972931565568044),(269,9335137994716412035158),(271,314474552489432272435614572573),(273,106114751782952),(274,106115355779112),(275,1148541613528064160),(276,106114751537192),(277,132504104607784),(278,1032479775090480891390486372381),(280,8389206041),(282,132506789388328),(283,128108608659496),(284,7785160729),(285,128108474212392),(286,132506789404712),(287,9408884439712907468966),(288,128108608430120),(289,110510717607976),(290,8389402711),(291,123151275712537),(292,1144046804959789128),(293,132497862623256),(295,15033114697),(298,9076811512392852275335),(304,106113879220276),(306,126458199507046),(308,9076653868811560542248),(309,1031442525657808948),(310,1144045712428351679),(314,123708011151384),(323,8892344059559652221088),(330,8322211864),(334,9445818456959310553295),(337,123709890871320),(339,12282388532),(340,12550823988),(341,12013690932),(345,15385107031662168408100),(352,108207052178234428816679010),(354,125908510998661),(355,1153054010859249824),(356,1085493419310841928),(357,103914923008052),(359,103365100077108),(360,1098981675118133300),(361,1098981675118002228),(362,1098976176620339252),(364,109964048408640),(370,13208377720165559361615),(375,1153061707440529568),(376,3449191),(377,8389320729),(378,104465886920854),(383,633902074024950218950148726942),(403,968374534258720808),(404,12885434425),(405,100066162565253),(406,8892235973167118614568),(412,572010482681241625),(423,8781695141206379520040),(425,125358687567928),(427,106115557072948),(428,106115556941876),(429,1148524020670799912),(432,77380661366798129219485894),(434,139100905906228),(435,279807092827397355873333805088),(438,74357129229057803783757959),(483,9408969986661927780404),(487,1491011),(489,81922609283096),(490,139101174472756),(491,125356540198969),(502,6778445849),(515,7261909813400476280563777573339208),(530,900764460460318744),(532,131957436178623),(547,15053020595190753755202),(556,1085495067304075400),(560,4612235513113841639501),(565,126941195970631135958433804),(566,140200551833772),(574,15828247720897538654240),(577,1657386792527716423),(594,2576145825246059559571180382060575),(624,122060220711091),(644,38387453520385336395939878),(648,122060220711062),(660,125909182554260),(666,129661795582611912733114394),(674,1148541613930717359),(679,1098981675117879348),(683,4237314471934693842528054887920280583996391470),(727,138003139313814),(737,1711436585126035507),(745,9445746397716005118153),(752,936859236566360199),(758,15436906723),(761,123709487816756),(764,13134604254669603110948),(765,13134644792563807584292),(766,17047003262),(771,12617670708),(783,127558717841460),(788,125357748543540),(806,16979828788),(814,279807395833728110513388732462),(817,14020088508101261893661),(832,1080994217999302828),(834,1135037413527748780),(838,13208377720165357772847),(839,115465993148859566883962927),(844,5192920853160968421677524556570796),(855,2007092),(860,1657421977235603536),(861,13577312604388260708369),(864,16443547700),(884,9408979012007419551796),(888,869283245211238424),(891,105565330907161),(914,1098981675453677620),(932,14020088509751603200059),(934,1720444884026376251),(946,314473645684265488836488069151),(951,86867257516055),(955,1153060608667254972),(971,1153061708313116862),(991,1751958533056086060),(992,1842030525603495980),(995,125359358738488),(1002,14499618272979467206722),(1003,124807187562548),(1004,139654889193560),(1007,1135037413527888044),(1010,3547423),(1016,968389382095954055),(1017,125909182669001),(1020,14942340130748496445506),(1021,1139516820879081524),(1022,1819512527466643500),(1026,15301541912),(1034,3547447),(1040,3547457),(1047,63777513340953),(1049,9445872513898734166068),(1052,120960373006388),(1053,626468994951359375908891959348),(1060,15301279768),(1061,314474553079768622890031177759),(1066,15100518441),(1067,9335178527112722612397),(1069,118210989957172),(1074,279807698323468965197577322528),(1079,3449189),(1080,3481957),(1081,139646433239129),(1085,3481959),(1091,38388006967746293204910118),(1092,3481969),(1096,80273342496792),(1098,13134644792563942072388),(1099,135802303840308),(1123,135802303709236),(1144,14765154356),(1145,120960373522484),(1151,13154541620),(1161,1148524020133584948),(1173,13134604257418516668452),(1203,4899282969),(1211,1044949476249731207),(1220,14020088513050473963580),(1261,1148541615004549255),(1264,8228180212511533465736),(1267,1144036915261579422),(1270,2576175538829464527169595507990557),(1278,14093884498193834369118),(1286,74357129229057799958372487),(1299,125348688093208),(1303,4899397657),(1308,6509895705),(1315,1008923977160794176),(1317,14093884498192558907423),(1319,3416421),(1322,117653516066873),(1324,125358687584342),(1325,14093884498192760234015),(1326,3416445),(1329,1153061708313116883),(1333,13422501975),(1334,1080943078694789144),(1337,122060220588179),(1338,3383679),(1352,125356540100662),(1354,55531176132633),(1356,1040435979809603719),(1361,2576168111189302646921681460396064),(1363,64987179143083960426365063),(1366,68725987008568),(1369,5152341173534926836467689682354326),(1377,6752310062980900307046),(1378,999917328266420359),(1387,1040455223410835663),(1390,9445872508951536042172),(1399,6778716216),(1400,125908847050953),(1407,139653279039614),(1411,1044947826982305928),(1423,3383655),(1426,9076622340864584368191),(1428,140204712927420),(1429,38387564232372776082063408),(1430,38388006967746293205024816),(1437,7785340953),(1446,9335178535359395406012),(1447,1044961022799585444),(1450,63777580441625),(1460,16913301592),(1465,3514711),(1481,55531243233305),(1496,869299192425062449),(1503,314474553079768621790184005663),(1506,9224480056518695641235),(1510,14020088513050473963612),(1526,14130728433550205943844),(1535,38387453493360439693926429),(1537,135254360244374),(1539,1040449725516660871),(1542,309521886228302928163606331430),(1546,7785160759),(1549,14093884498192089145375),(1550,109958948118552),(1566,1024088),(1567,7785341001),(1574,16913301621),(1588,13577375657532561612848),(1590,105565330546729),(1611,134155184300228),(1630,13208440776058035019846),(1636,14020097521898996146236),(1638,14020088509750529450013),(1643,9408884439712303276198),(1668,76171329655755785660235924),(1672,1044945627757215825),(1675,981902380337037398),(1682,122060220457095),(1684,122060220211335),(1686,127008492937417),(1689,9003038044147445563524),(1693,74357129229057802106028178),(1694,2576175539736011340464119670374431),(1696,73752887693690172526362772),(1717,628946084324738670260160675976),(1718,1067478469435760772),(1725,7785422935),(1740,13208440776058035019814),(1745,14093884491596093440062),(1755,1007704),(1756,827480),(1760,6778707993),(1769,8389435480),(1770,5906030617),(1773,9445818456959444811977),(1782,5906112567),(1783,55531243315255),(1784,827448),(1795,15100444713),(1809,1024056),(1811,5838929945),(1813,6510010393),(1814,139103322128532),(1821,1108007568553951367),(1822,1080994217999245484),(1831,139102650998985),(1833,6510157880),(1834,138003609215111),(1835,53330005270553),(1836,14093884491596093202487),(1843,4899405849),(1845,125908847091913),(1847,125908846977172),(1849,6778708041),(1850,139103322128580),(1851,140204713017569),(1854,5906112553),(1867,1040435979809603750),(1870,9076870068535266394247),(1876,119860593524760),(1881,1099002018231066825),(1888,7785226265),(1890,14093884498193834369086),(1904,139103322169477),(1905,869264005636980760),(1918,6510092313),(1921,9334921777392600383512),(1925,1148522920622260288),(1936,9445881518900173848699),(1938,855784545655709831),(1977,5460794727359817613336),(2013,1112516666678870180),(2057,633901773896676373164203933905),(2090,1026935627428962436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2741522 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1ea040c23701bd 0x237c03588dd00ea 0x59a03ac04b012a 0x1d446a832707a6) (w 0x4025809511be 0x3bf403689bc80eb 0x1d40df807d0592 0x226000806b0096)) (q (w 0x22bc07482f10581 0x1cec72c891b0dbe 0x1ccc043868901b2 0xfd405b80fd04aa) (w 0x29c7708565019a 0x14ac00a8e2d1cea 0x12c04a814b09b2 0x21e3a0800113fe))) (q (q (w 0x22603580750112 0x22204cc2230229 0x2692044c0751cce 0x33407e409f9cce) (w 0xa9c1938167026e 0x22404f80a58002 0x1d02044c07500d6 0x1c2c73a809f8366)) (q (w 0x4ec1f7823b169e 0x12c0448075037e 0x1d603a8e670002 0xfbc11d8fbb000d) (w 0x409f82a7037e 0xdf42c08b2a800f 0x239446584ad0d12 0x7e40ad8a6d116e)))) (q (q (q (w 0x2384066800d0402 0x39ac1f7826b11d6 0x92c03380190346 0x12c2f788ef11ba) (w 0x1462044c001000a 0x7442d4836d01c6 0x1bf4382800d01ee 0x6e41ea816515ba)) (q (w 0x246c77e89bd0f56 0x14412482c90672 0x13642f7807d0cd2 0x27a028c001000a) (w 0x14404380a98032 0x14603a804b0112 0x237446a87f104d5 0x32043c00109b2))) (q (q (w 0x33406980fd02b6 0x47404f40898002 0x14404380a90bde 0x34c0f440518096) (w 0x6e41ea83c48153 0x446a80230f56 0x2c672980508157 0x4f403e807b11a9)) (q (w 0x14402580b111c2 0x4e4028c0511cce 0x99203dc04b012a 0x396409981c70c5e) (w 0x4ec53a83ef0fe6 0x86c0ae8e671036 0x240c0bb80c104f6 0xf450280750c9a))))) (q (q (q (q (w 0x25402888df00f6 0x176a03ec0010096 0x19640a28367093a 0x1e7c73b8191067a) (w 0x5dc03e8a131652 0x69c46f864d1206 0x2814060803d04f6 0x144025809500f6)) (q (w 0x81a03ec00100ea 0x2c600080d11cde 0x10f40bd80431649 0x223420688c31042) (w 0x17846348d170402 0x1c0407e86590cea 0x4cc47f80d31076 0xfbc3f98e6f15e2))) (q (q (w 0x415380c104f6 0x46410081988167 0x284c07e8675030e 0x23fc069883b0e02) (w 0xfbc7378af10166 0x9940588903040e 0x53c03e80e700fe 0x1ec502803d034e)) (q (w 0x25403a805111be 0x1b2028c0010096 0x264023406d8002 0x3a428c836d10ae) (w 0x2a8c46585750112 0x235444b84d9094a 0x1c2416783d3014a 0xf5436082d10552)))) (q (q (q (w 0x6fc03688eb0952 0x4472806b11ba 0x22442b8124808f 0x5a411488cb0786) (w 0x1934464816102fa 0x6fc1688709059e 0x1d600083d50d82 0x144778db7008d)) (q (w 0x20403a806b0396 0xb3c3eb889707a6 0x11e00083d5037e 0x235405580a91e05) (w 0x9d44708047061a 0x4028804b01c2 0x15d40218a0c808f 0x88c0ef8865041a))) (q (q (w 0x215c00d81150cb2 0xb441548709112e 0x40df86c107aa 0x2245ff891480eb) (w 0x42c26c80750a92 0x3f432688f9012a 0xf5430382cf01a6 0x26cc03589a50952)) (q (w 0x405281bf00da 0x26b411b8e9c80eb 0x5e403a86870d12 0x1c2407e8b4d1352) (w 0x225c16889b301a6 0x1b430382cf0fae 0x54447c852d07aa 0x1ac05289a50216)))))) (q (q (q (q (q (w 0x11c190830f037e 0x14432680950d82 0x39a023c0010096 0xc3c09a81bf0ff6) (w 0x11c46f8a550642 0x4025809500a2 0x71a025ce23008f 0xfbc11d87f30266)) (q (w 0xf4c02e40518002 0xaac12a889080bb 0x62c16a82c50a52 0x1b600084d90d82) (w 0x225c1068223025d 0x471d8d291a4a 0x1b41e9800f00eb 0x1364035812111c2))) (q (q (w 0x3e00081bf008e 0x83c10b804500b9 0x1b0411a822b0c3e 0x3072022c001037e) (w 0x11412288e100a2 0xc34009800f11be 0xb6c023804b0e2a 0x13542a6822c801f)) (q (w 0xaac06682d4808b 0x176000826080a3 0x80a028c00100a1 0x12a036c0010f4e) (w 0x2352007c00f061e 0x78c003407b814a 0x23540b388dd07a6 0x1ec46f8c3f0002)))) (q (q (q (w 0x237a03dc0470e2a 0x84025407d810e 0x1d0403d807d049e 0x394076889080fb) (w 0x1cdc46b813703ae 0x1f446a831d054e 0x4007807b11be 0x12c010801080fb)) (q (w 0x3c03d807d09f2 0x2fa008c0470e2a 0x269203dc0010032 0x1c544d3806b1d82) (w 0x11c38a8b3b008e 0x56439c406b8642 0x4dc07e81e3000e 0x3c03582a7014a))) (q (q (w 0x6fc02880470e2a 0x1b0402580110642 0x16043b240078002 0x3240a48100801f) (w 0x4600084d90066 0x11e00085670065 0x110a025c553043d 0x4168406b83aa)) (q (w 0x1fe00082d480fb 0xd5a040c00105a5 0x416740878002 0x26600080d08113) (w 0x34a052c0010199 0x415540a98002 0x2c600081b48157 0x1aba059c0010645))))) (q (q (q (q (w 0x415340b78002 0x2ee00082a88173 0xf5205fc0010595 0x41b240c18002) (w 0x31e00086e8818b 0x4ba064c0010e49 0x409840cb8002 0x34600083c6819b)) (q (w 0x18a2069c0010ff5 0x40af40d58002 0x37e000854e81b3 0x20e2071c0011065) (w 0x442d40e78002 0x3de000889681df 0x3dca07dc0011dc5 0x446340ff8002))) (q (q (w 0x40e000818c8203 0x23c2082c0010be5 0x447941178002 0x48600088fe8233) (w 0x244a097c0010c0d 0x40f641318002 0x4d600083d28267 0x7ba09bc0010325)) (q (w 0x401641398002 0x76000801c805b 0xca089c0010225 0x432640338002) (w 0x4460008110827b 0xd6209fc0010301 0x407a41418002 0x1a6000806881eb)))) (q (q (q (w 0xaa0a2c0010315 0x40de402b8002 0x2e000800a8293 0x7ca0a5c001036d) (w 0x4031414f8002 0x576000832680c7 0x202000c0010121 0x29c50040918282)) (q (w 0x7ac1ad83cc814f 0x57e3d38141032a 0x1d320b0c083028d 0x289c46b416386f2) (w 0x41a0b2c00711aa 0x1546f74107800e 0x59e50a89a91382 0x3f20b9caef1241))) (q (q (w 0x1c40bac0ef158a 0xd601a8e4f014a 0x540a88e2b0141 0x2bba038c165000e) (w 0x269c50383070366 0x1c6003816500e2 0x1c5c18780150e79 0x1c44e1899f137e)) (q (w 0x1c0b3800702ca 0x3945598a72802b 0x1fc409a80fd09e2 0x1c5c39e81cb01de) (w 0x1df405b873711c6 0x3f2038c00709b2 0x28605b812f01be 0x5cc39e86dd001d))))))) (q (q (q (q (q (q (w 0x6cc0ae80a1067a 0x2c05c80711472 0x2122005c329000e 0x3f2007c0070652) (w 0x4cc038c0a50152 0x2dc0078a3902ba 0x2e00580eb0e6e 0x2dc054814900fd)) (q (w 0x41c0058014801f 0x29407281328017 0x2e40ae800f01fa 0x2bba052c737016e) (w 0x2c50a80550652 0x28e446b400b800e 0x2c4e089bf014a 0x1bdc46b400b802a))) (q (q (w 0x52c08a40159386 0x3ae09188ea81bf 0x232c07c85751096 0x440148e3b0a92) (w 0x23b426c81cb0066 0x88c0ef8c3d027a 0x23b407e80bb022a 0x52409780810202)) (q (w 0x50409e88d50296 0x238c089809900ba 0x1a02008c007016e 0x30407187790f56) (w 0x27840064033800e 0x3dc0a5803309d2 0x300c28885af0202 0x4bc0ea8243016e)))) (q (q (q (w 0x9c202ec0ef0182 0x16d408a84950446 0xcc3a987551caa 0x7c40a5820c8103) (w 0x67413b86ba81c7 0x94445b88890cba 0x2d4458810d0902 0x1e0c0d085b5022a)) (q (w 0x39543bb83bb0772 0x2043a187530eaa 0x15242a585510066 0x239c47188d90efa) (w 0x232c0b485810182 0xf0a05ac00701c6 0x45410082230336 0x3954080833b09d2))) (q (q (w 0x75426c8d3b09c2 0x3f402e804d01c6 0x157408f824301de 0x3de01a80c1025e) (w 0x2ec10582710229 0x10f4274802b0112 0x3dc24584950886 0xd405b8081001a)) (q (w 0x134071804903aa 0x90c07780fd00ba 0x10f2015c0c1025e 0x368c27488b308fa) (w 0x395447281010ef2 0x136405b8d2d1a76 0x4bc07780fd03aa 0x20601a88cb0b02))))) (q (q (q (q (w 0x6bc47282b31159 0x1d0c03e862b0f06 0xcc00d83e10e0a 0x238c38b80b709da) (w 0x2fb200dc0070182 0x2242f48da3035e 0x9041f084e911ca 0x342458443087a)) (q (w 0x20428684290036 0x38c34080b50056 0x134024832d00b6 0xdf40b4805d01ae) (w 0x75407e88cb0b02 0x19c07780350486 0x2dc3be824f0396 0x2324471871709b2))) (q (q (w 0x23b4060812f0022 0x2012006c00711aa 0x524044401b800e 0x4bc09a80fd0057) (w 0x574006801a8067 0x3647680c10066 0xcf4097824300d5 0x23ac52e81230ec6)) (q (w 0x12c42588ad093a 0x154c3a2858114b6 0x3ac583401b81de 0x168c472800900c2) (w 0x5d4039815b0aea 0x4bc019824303aa 0x3bc26c88e711b2 0x34240558092806b)))) (q (q (q (w 0x136405b813501fa 0x77c04b8aa68093 0x32c024806501d2 0x1d7400888e3006a) (w 0x72c077824f001a 0x40504035800e 0x12605c873702ba 0x72c01a801b1195)) (q (w 0x4446488e30e2e 0x1c02488d5001a 0x1c47187170e72 0x3f4054802a801b) (w 0x340d98dd48023 0x6cc0248a910016 0x36003800b001a 0x6e05b80990121))) (q (q (w 0x26a2008c12f0021 0x15447080491726 0x1c005800d142a 0x28e401788e2801b) (w 0x72c69e402b800e 0x3fc19e80ef0aa6 0x39409a80a101fa 0xbe4464816901da)) (q (w 0x44401181131196 0xac46a80b90e6e 0xe9c51c88e30e2e 0x2e003800d0016) (w 0x2c50a80551b71 0x1ae407c400b800e 0x9041a781e70d0e 0x6cc52c400d80ca)))))) (q (q (q (q (q (w 0x2e003800b11be 0xae1a4833f0f81 0x2a017c2450015 0xd60058245052a) (w 0x2bba025c1e31e49 0x2540038a2b0412 0xd4026c24709f2 0x2732017c02f0016)) (q (w 0x291c6dc4035812a 0x55451540559386 0xbc041405b800e 0x644fb400b8016) (w 0x238c017c0070a5a 0x270a02ec0070016 0x174005805f1bda 0x47202ec007140e))) (q (q (w 0x16ec03d80a512ce 0x5c47180071356 0x1744d5800b0b76 0x1760038a2b140e) (w 0x17602e84f900b5 0x1c47140619c46 0xbc61e805c80cf 0x1c0058a0700ce)) (q (w 0x26ac61f80da80d7 0x18418f830f1386 0x174005871500ce 0x5aa02ec00700d6) (w 0x41446f40618e2e 0x1ae6f8805c80cf 0x23ea039c08705fd 0x64053407b820a)))) (q (q (q (w 0x2944cf40818b76 0x24621181a88107 0x6540a0828702e1 0x532049c22b0f5e) (w 0x15646a0409780e2 0x6c456b807101ce 0x136405b8599015a 0x24c1944099800e)) (q (w 0x24c03d800b0042 0x1ee0058021024e 0x235a049c3a701c1 0x29e00588ed00be) (w 0x41546b6826d0dad 0x2dc3be8c97053a 0x2ae003800b0032 0xbc42fc80dd1b71))) (q (q (w 0x1e0445688af149e 0x1b5c03a8687035e 0x2ac3ef85d10bae 0x8411587170c22) (w 0x2c3d782c709b2 0x3e2055c0070006 0x1ccc11e81e70052 0xcc1e280ab11ca)) (q (w 0x84027822b0f5e 0xa6005801911ba 0x6ac28482e10115 0x22b422e86870fca) (w 0x292c7548271116a 0x15d42ca858f0082 0x2fc0ef8075041a 0x23640108d3301fa))))) (q (q (q (q (w 0x136405b837d11ce 0x32c005801901aa 0x232020c0070bd2 0xcac0a480a9028a) (w 0x8430880410006 0xe00580191196 0xc472823d0d31 0x22dc01480cb0766)) (q (w 0x1d143ae82c7032e 0x8ac03988cb06fa 0x13c00587af0042 0x29c46480070efa) (w 0x41e2400391aa 0x13c01187af0456 0x8404980030e6e 0xe02e807b0016))) (q (q (w 0x16ec0488ec10309 0x2c18f805d0e2e 0x1ac001806b061e 0x38418780828007) (w 0x1ac07a80210652 0x562001c0030016 0x237c061830f0122 0x842dd800314aa)) (q (w 0x26ca001c00b00d6 0xc7c18789cb0092 0x2c035802111d6 0xd2001c003141e) (w 0x13e42dd80af005a 0x1a144f38dda8053 0x131c09186db0fbe 0x106003800b0efa)))) (q (q (q (w 0x81402080870021 0x8ac00580f50f5e 0x1d61d38328809f 0x1cc020407b80d6) (w 0x1df43d780f50456 0xa543ae80130016 0x3c4005802109f2 0xa2009c00b0052)) (q (w 0x1ec009800b05e6 0x235a009c00300d6 0x39cc0ab4041809e 0xb6c01084f90082) (w 0x1ec014875d0026 0x174005800300d6 0x14946e9805c8027 0xc01480130006))) (q (q (w 0x622009c07b0016 0x4c001807b1ce6 0x46c4f9400380ba 0x1c4244013800e) (w 0xbc3a0404180ea 0xd4c0208df10016 0xbe020831f000e 0x270c00b805f1355)) (q (w 0x5e00385bb1456 0x13e3df87e70161 0x1eb406081a5006d 0xde003899f136a) (w 0x2c0178df1002d 0x17e6cc800280bb 0x13a02ece2300b9 0x108c040404f803e)))))))) (q (q (q (q (q (q (q (w 0x36e2035c00b005e 0x2c00b806b05b2 0xbc01b406b805e 0x1ac0058275061e) (w 0x84035804900ba 0xb6201bc00b00ba 0x1c5400587390032 0xf5a035c02f006e)) (q (w 0x1bc45d84073800e 0xb741be8c0d110e 0x1d1400585bb06e2 0x2a03dc0030d12) (w 0x32f421280818032 0x22bc52782f1112a 0x1ec0518ec5115a 0x1ac3a2805d061e))) (q (q (w 0x20e00180370cb6 0x6944d2852d1b71 0x1cc005808311aa 0x35c095408380ba) (w 0x22b460387e50286 0x292c1f080fd116a 0xdf464b813f1096 0x34ec46582a30aea)) (q (w 0x35404c88c915ae 0x2c05b806709b2 0x1ccc01b80030cb6 0xc3c4728081000e) (w 0x19e02e80730106 0x235401b808f1879 0x8c44d2408180ce 0xdc03388d50102)))) (q (q (q (w 0x1a3c02c804e806f 0x220c45888951256 0x2c7c43d8233149e 0x303402f888710ee) (w 0x196c38a87450d12 0x12401b404f8006 0x2c02e802100d6 0x29740308556806f)) (q (w 0x9643a289d5149e 0x16142c5868902c6 0xdc417a816d123a 0x282c02781d31d8a) (w 0x8405c800f140e 0x237c02e830f134e 0x16ec01b803d13fa 0x1c001802f0016))) (q (q (w 0x20b423087d48093 0x21dc44284070d6a 0x24742c585850092 0x27f41b882f502da) (w 0x3c3a2865b1d8a 0x269c39c852d0172 0x237c38d89d5061e 0x13c0e985e90d12)) (q (w 0xf450380031416 0x8401785bb006e 0x126003800b00ba 0x33240d7833d00f9) (w 0x22b45278a5d1256 0x281c32d871b0092 0x2dc2dd803d0006 0xc3c4d380b90016))))) (q (q (q (q (w 0xdc01788df00ba 0x52c0644049800e 0x79439a80cb026e 0x2e40248a09033e) (w 0x8418780b7134e 0x26fc46f800b00ba 0xa54017c02f006e 0x13e402d87170472)) (q (w 0xbc0058029005e 0x1266f8805a806f 0x1d402cce23006d 0x17e0f28e9680bb) (w 0x11a030c05d11ad 0x2efa00dc01b0e1e 0xbc00189ed025a 0xc03d8b2c808f))) (q (q (w 0xd3a033c059006e 0x19c47284131ad6 0xf0c13982230416 0x1acc3be814b024a) (w 0x16401080650006 0x13c47240678016 0x89410681d303ce 0x1bc4033807d0176)) (q (w 0x6c46480471196 0x39cc03088dd00ca 0xdc01785bb11aa 0xcf400880b700e6) (w 0x6e02c800b0042 0xdc38a8b3b005d 0x79c0338212808f 0x17446b801100ca)))) (q (q (q (w 0x2c02c80210482 0x17ec1f0812080c3 0x83c07c81af0486 0x18406583bf03c2) (w 0x239437881030482 0x306c46588d714d6 0x226c4508a7510de 0x6c39c8cc9004e)) (q (w 0xbc2dd804711aa 0x2c01080370e2a 0xc02e805900e6 0x26bc18788e68037) (w 0x238a00dc0590036 0xdc38a802f1676 0x94c5964047800e 0x232c472837f009e))) (q (q (w 0x4410c804b1532 0x2e419e833f0692 0x205c4738003008e 0x232401182db0166) (w 0x16401088d70226 0x17400d800b006e 0x9c02f88e48097 0x235c01187390096)) (q (w 0x8401b8715005e 0x2e402e800b00b2 0x2cec00180470036 0xe01b8715005e) (w 0x3052000c0010021 0x1c02b8095189a 0x2e00389ab0006 0xc46f800511dd)))))) (q (q (q (q (q (w 0xca46f8800a8037 0x25400d400b874e 0x3445e2402391da 0x36409a802781fa) (w 0x1cc417b81dd03c6 0x3c05b803111de 0x8c017c0030172 0x2c30885ed074e)) (q (w 0xc7c0244037800e 0x2c1d380a5006e 0x2e41cd8268808f 0x1c401340498e62) (w 0x11a013c731016e 0xde01b831f1c46 0x11b40a581830191 0x78c17d82f70086))) (q (q (w 0x2dc00780d9004e 0x9e02487310172 0xbe00385ed005d 0xbc0f280311d2d) (w 0x28d2011c0b90046 0x1c00185ed004e 0xc7c0428740805f 0x28b438b882f0006)) (q (w 0x2c1d38023063e 0x1c2011c0070006 0x1f403f81830086 0x8c23680b70296) (w 0xbc0f28ac31d2e 0x2c05c8037074e 0x10c0c1400b8006 0x2dc028807d01fa)))) (q (q (q (w 0x84449540238172 0xbe32d889505ca 0xc6001800715fd 0x78c11183870391) (w 0x32402880fd0196 0x273c2fe80b7001e 0xc01880b90016 0x19403180788063)) (q (w 0x53c0198037878a 0x8ac3d288dd0246 0x53c01b80108087 0x4611587a50246) (w 0x142dd800b00a9 0x6a01bc0070062 0x11e001810b1c56 0xb46dc80731559))) (q (q (w 0xdc02380950a3a 0x116201bc031000a 0x174400481170486 0x48c177859b0b22) (w 0x27044de87a302a6 0x5645aa40098016 0x240088043134a 0x25462680370312)) (q (w 0x2c0188005019e 0x33a004c0070006 0xc40058005187e 0x25462680090006) (w 0xc40058005019e 0x1a2004c003000e 0x52008ca5d0cc6 0x58200ac0070016))))) (q (q (q (q (w 0x10e001803102be 0x11e001803702c1 0x32014c0290079 0x3f412184131a22) (w 0x36120813f022e 0x15c08583ed0035 0x11aa01ec0070006 0x19842aa8077094e)) (q (w 0x238c039882e8093 0x42025c0070e2a 0x293c017868d0aaa 0x120c283404f8bd2) (w 0x46401c84d30b0e 0xe61f085490aaa 0x170c0ec837b05d5 0x2dcc44180390022))) (q (q (w 0x21fc43e8b1f102a 0x2254495801f009e 0x11452e8a4f0cb6 0x2f343508f208023) (w 0x1cb42a482a30ba2 0x14c66b809a803f 0x3f40f38413047e 0x7c09f81170486)) (q (w 0x297400888e50482 0x463b788dd11ce 0x1e4c4ed87011d65 0x1e435b86870f2e) (w 0x1d0c3fe822f04ee 0xac45189890e92 0x111c3fc80fd10e2 0x155409f8117005e)))) (q (q (q (w 0x1e9c05b85490a9a 0x7e172865b0e2a 0x4644ed85d300dd 0x225401783e108ba) (w 0xf8453181188057 0x1a1c22e804913b6 0x198c6668025033a 0xac438886f1146)) (q (w 0x14d4452402585ca 0x1d1c0878583179a 0x9407e402b89aa 0x37a012c13f022e) (w 0x13a409c80890176 0xcc032840d087a 0x175c15185450196 0x1a3400f802b004a))) (q (q (w 0x1c543d380b70bd2 0x89c03688b711ce 0x102c1b0401f91ba 0x3415185d10d42) (w 0x221400f88e50482 0x1bc4079801110ee 0x237446482270252 0x1c543d38005079e)) (q (w 0x36036803d0096 0x12c00685251725 0x2cec46a400d807a 0xa438a803d001a) (w 0x2c00a8043008e 0xc40028009006e 0x36057802c8013 0xc0858a2f0035))))))) (q (q (q (q (q (w 0x540068715187e 0xc400580050012 0x52c0114009806e 0x79474b82fb1e16) (w 0x2e400787310016 0x9c09880008017 0x24398800b0bda 0x23ba000c0070062)) (q (w 0x1402d40098006 0x3ec6368df08017 0xc00080090016 0xc34556801a8017) (w 0xc00081610016 0x384556400b91aa 0x58400d8295003a 0x2122005c0030016))) (q (q (w 0x1c000800b0042 0x2c51c80008017 0x284c6e08a2c801b 0x1c0018a030032) (w 0xc005800d1442 0xc8400687c6801f 0x3600380010016 0x400c802106a5)) (q (w 0x840844011800e 0x2c00380010022 0x141034011801a 0x3c00680210022) (w 0x39f2005c0010016 0x395c477400d90e6 0x40018a21136e 0x4001800c801f)))) (q (q (q (w 0x273c06987d8801b 0x2884439800f001a 0x39f2006c0030bfa 0x3e000800b049e) (w 0x27a008c9670001 0x33a00ac0010642 0x238c00680051ce6 0x1c001800b001e)) (q (w 0x39cc00d400d802a 0x3e003800b11c6 0x2c00080211ccd 0x27a005c00d001e) (w 0x25da006c0010636 0x1d4406390131c7a 0x1e7c2b28e77012e 0x102007c007016e))) (q (q (w 0x2ca405e400d801a 0x37c200ac0031426 0x400c805b0636 0xec04a80128037) (w 0x6c5018a01134a 0x1a8c0b740138006 0x3c06280cd03ea 0x284c05e80150f3e)) (q (w 0xc00380010032 0x4c18d86b31c4e 0x4006800b0082 0x280401d813a8017) (w 0xc006800b1406 0x2c04e80408017 0x2c00880408017 0x1c5c6bd81608017))))) (q (q (q (w 0x238c004800511be 0x1c5c70380070006 0x16003800111c6 0xc0a38e570215) (w 0x26002804d0002 0xc0028a39028d 0x4c4050400d8002 0xb406980c10bfa)) (q (w 0x2e400684f9006a 0x26001800b0012 0x91c004875d16d1 0x1e0038005001a) (w 0x2c00b8a95007d 0x1c01085bb000a 0x1a001c0030002 0x800310aa))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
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
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h52 h59 h60 h64 h76 h92 h106 h108 h188
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2741522 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3563,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1013 u52 52),Z4112,(R Z1013 u52 52),(R Z1013 u52 52)⟩,Z1775,Z2580⟩,⟨⟨Z289,Z3823,Z289,Z289⟩,Z1213,Z1958,Z2802⟩,⟨⟨Z587,Z3949,Z587,Z587⟩,Z1396,(R Z2193 u59 59),(R u121 Z2937 121)⟩,⟨⟨Z794,Z4033,Z794,Z794⟩,Z1580,Z2392,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨Z61,Z3619,Z61,Z61⟩,⟨(R u85 Z1064 85),Z4140,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1817,Z2641⟩,⟨⟨Z400,Z3876,Z400,Z400⟩,(R u57 Z1239 57),Z2021,Z2849⟩,⟨⟨(R Z668 u69 69),Z3973,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u60 Z1414 60),(R u60 Z2231 60),(R u121 Z2977 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4051,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1600,Z2420,Z3294⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3670,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1106 85),Z4163,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R Z1868 u108 108),(R Z2694 u124 124)⟩,⟨⟨Z459,Z3903,Z459,Z459⟩,Z1310,Z2050,Z2889⟩,⟨⟨Z722,Z3994,Z722,Z722⟩,Z1512,(R u101 Z2317 101),(R (R (R u60 (R (R Z3077 u52 52) u59 59) 60) u64 64) u188 188)⟩,⟨⟨Z925,Z4070,Z925,Z925⟩,Z1648,(R Z2456 u64 64),Z3328⟩⟩,⟨⟨⟨Z173,Z3759,Z173,Z173⟩,(R u85 Z1157 85),(R u37 Z1907 37),Z2767⟩,⟨⟨Z550,(R Z3931 u76 76),Z550,Z550⟩,Z1349,(R u121 Z2106 121),(R u57 Z2917 57)⟩,⟨⟨Z777,Z4015,Z777,Z777⟩,Z1542,Z2365,(R Z3180 u64 64)⟩,⟨⟨Z969,Z4089,Z969,Z969⟩,Z1712,Z2485,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1018,Z4126,Z1018,Z1018⟩,Z1796,Z2590⟩,⟨⟨Z308,Z3829,Z308,Z308⟩,Z1219,(R u101 Z1985 101),Z2811⟩,⟨⟨Z591,Z3959,Z591,Z591⟩,(R u60 Z1401 60),Z2207,(R u121 Z2941 121)⟩,⟨⟨Z805,Z4037,Z805,Z805⟩,Z1585,Z2401,Z3251⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1069 85),Z4144,(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z1822,Z2645⟩,⟨⟨Z404,Z3880,Z404,Z404⟩,(R u121 Z1268 121),Z2028,Z2853⟩,⟨⟨Z680,Z3981,Z680,Z680⟩,Z1470,Z2241,(R u121 Z2981 121)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4056,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1608,Z2426,Z3304⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1110 85),(R u101 Z1889 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z491,(R Z3918 u76 76),Z491,Z491⟩,Z1314,Z2055,Z2899⟩,⟨⟨Z740,Z4000,Z740,Z740⟩,Z1520,Z2329,(R u57 Z3112 57)⟩,⟨⟨Z929,Z4074,Z929,Z929⟩,Z1656,(R Z2460 u64 64),Z3335⟩⟩,⟨⟨⟨Z180,Z3763,Z180,Z180⟩,(R u85 Z1168 85),(R u37 Z1912 37),Z2790⟩,⟨⟨Z556,(R Z3935 u76 76),Z556,Z556⟩,(R Z1366 u59 59),(R u106 Z2161 106),(R u57 Z2925 57)⟩,⟨⟨Z781,Z4019,Z781,Z781⟩,Z1546,Z2369,Z3192⟩,⟨⟨Z979,Z4096,Z979,Z979⟩,(R u106 Z1749 106),(R u57 Z2490 57),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3577,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,Z4131,Z1038,Z1038⟩,Z1800,Z2594⟩,⟨⟨Z334,Z3841,Z334,Z334⟩,Z1223,(R u101 Z1996 101),Z2823⟩,⟨⟨Z645,Z3963,Z645,Z645⟩,Z1405,(R Z2218 u108 108),(R u121 Z2945 121)⟩,⟨⟨Z817,Z4042,Z817,Z817⟩,Z1589,Z2411,Z3258⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3652,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1077 21),Z4150,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R Z1843 u52 52),Z2677⟩,⟨⟨(R u65 Z434 65),Z3884,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1282,Z2042,Z2858⟩,⟨⟨Z697,Z3985,Z697,Z697⟩,(R u85 Z1482 85),(R u37 Z2281 37),(R u121 Z3038 121)⟩,⟨⟨Z898,Z4060,Z898,Z898⟩,Z1634,Z2430,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R u101 Z1894 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u106 Z504 106),(R Z3922 u76 76),(R u106 Z504 106),(R u106 Z504 106)⟩,(R Z1336 u92 92),Z2061,Z2906⟩,⟨⟨Z751,Z4004,Z751,Z751⟩,Z1532,Z2344,(R u121 Z3132 121)⟩,⟨⟨Z934,Z4079,Z934,Z934⟩,(R u37 (R u1 Z1666 1) 37),Z2465,Z3349⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3780,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1180,(R u101 Z1934 101),Z2794⟩,⟨⟨(R Z560 u76 76),Z3940,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1386,(R (R u106 Z2166 106) u108 108),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z786,Z4024,Z786,Z786⟩,Z1553,Z2375,Z3205⟩,⟨⟨Z985,Z4102,Z985,Z985⟩,(R u106 Z1753 106),Z2560,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3596,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4135,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1811,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z348 u69 69),Z3868,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1227,(R u101 Z2000 101),Z2839⟩,⟨⟨Z654,Z3968,Z654,Z654⟩,(R u60 Z1410 60),Z2222,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R Z824 u76 76),Z4046,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1596,Z2415,Z3262⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3663,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 Z1085 21),Z4158,(R u21 Z1085 21),(R u21 Z1085 21)⟩,Z1851,Z2685⟩,⟨⟨(R u65 Z443 65),Z3896,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1291,Z2046,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z710,Z3990,Z710,Z710⟩,(R u85 Z1493 85),(R u101 Z2310 101),(R (R (R u60 (R (R Z3073 u52 52) u59 59) 60) u64 64) u188 188)⟩,⟨⟨Z921,Z4065,Z921,Z921⟩,Z1641,Z2434,Z3317⟩⟩,⟨⟨⟨Z153,Z3746,Z153,Z153⟩,(R u21 Z1140 21),(R u101 Z1901 101),Z2753⟩,⟨⟨Z518,(R Z3926 u76 76),Z518,Z518⟩,(R Z1340 u92 92),(R u121 (R u106 Z2093 106) 121),Z2910⟩,⟨⟨Z764,Z4009,Z764,Z764⟩,Z1538,(R u106 Z2356 106),(R u121 Z3144 121)⟩,⟨⟨Z954,Z4085,Z954,Z954⟩,(R u101 (R u65 Z1692 65) 101),Z2477,Z3433⟩⟩,⟨⟨⟨Z284,Z3787,Z284,Z284⟩,Z1199,(R u101 Z1938 101),Z2798⟩,⟨⟨Z575,Z3945,Z575,Z575⟩,(R Z1390 u92 92),Z2170,(R u121 Z2933 121)⟩,⟨⟨Z790,Z4028,Z790,Z790⟩,Z1569,Z2388,Z3209⟩,⟨⟨Z994,Z4107,Z994,Z994⟩,(R u106 Z1758 106),(R Z2565 u52 52),Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1014 u52 52),Z4113,(R Z1014 u52 52),(R Z1014 u52 52)⟩,Z1782,Z2586⟩,⟨⟨(R Z295 u69 69),Z3826,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1215,(R u37 Z1959 37),Z2803⟩,⟨⟨Z588,Z3951,Z588,Z588⟩,Z1397,(R Z2194 u59 59),(R u121 Z2938 121)⟩,⟨⟨Z795,Z4034,Z795,Z795⟩,Z1582,Z2395,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1065 85),Z4141,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1818,Z2642⟩,⟨⟨Z401,Z3877,Z401,Z401⟩,(R u57 Z1242 57),Z2024,Z2850⟩,⟨⟨(R Z669 u69 69),Z3977,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1415,Z2232,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4052,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1603,Z2421,Z3298⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1107 85),Z4164,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R Z1869 u108 108),(R Z2695 u124 124)⟩,⟨⟨Z465,Z3908,Z465,Z465⟩,Z1311,Z2051,Z2893⟩,⟨⟨Z723,Z3997,Z723,Z723⟩,Z1516,(R u101 Z2320 101),Z3105⟩,⟨⟨Z926,Z4071,Z926,Z926⟩,(R Z1653 u92 92),Z2457,Z3329⟩⟩,⟨⟨⟨Z174,Z3760,Z174,Z174⟩,(R u85 Z1159 85),(R u37 Z1909 37),Z2768⟩,⟨⟨Z551,(R Z3932 u76 76),Z551,Z551⟩,(R Z1363 u59 59),(R u121 Z2109 121),(R u57 Z2918 57)⟩,⟨⟨Z778,Z4016,Z778,Z778⟩,Z1543,(R u106 Z2366 106),(R Z3181 u64 64)⟩,⟨⟨Z970,Z4090,Z970,Z970⟩,Z1724,(R Z2486 u108 108),Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1028,Z4127,Z1028,Z1028⟩,Z1797,Z2591⟩,⟨⟨Z309,Z3830,Z309,Z309⟩,Z1220,(R u101 Z1986 101),Z2812⟩,⟨⟨Z619,Z3960,Z619,Z619⟩,Z1402,Z2214,(R u121 Z2942 121)⟩,⟨⟨Z811,Z4038,Z811,Z811⟩,Z1586,Z2402,Z3252⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1073 85),Z4146,(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z1827,Z2646⟩,⟨⟨Z405,Z3881,Z405,Z405⟩,(R u121 Z1271 121),Z2030,Z2854⟩,⟨⟨Z681,Z3982,Z681,Z681⟩,(R u85 Z1475 85),(R u60 Z2242 60),(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4057,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R Z1629 u64 64),Z2427,Z3305⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1111 85),(R u101 Z1890 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u106 Z492 106),(R Z3919 u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,Z1331,Z2056,Z2901⟩,⟨⟨Z745,Z4001,Z745,Z745⟩,Z1527,Z2333,(R u57 Z3117 57)⟩,⟨⟨Z930,Z4075,Z930,Z930⟩,(R Z1657 u92 92),(R Z2461 u64 64),Z3337⟩⟩,⟨⟨⟨Z183,Z3775,Z183,Z183⟩,(R u85 Z1169 85),Z1931,Z2791⟩,⟨⟨Z557,(R Z3936 u76 76),Z557,Z557⟩,(R Z1367 u59 59),(R u106 Z2163 106),(R u57 Z2926 57)⟩,⟨⟨Z782,Z4020,Z782,Z782⟩,Z1547,(R u106 Z2372 106),Z3193⟩,⟨⟨Z980,Z4099,Z980,Z980⟩,Z1750,(R u121 Z2516 121),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3578,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1039 u92 92),Z4132,(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z1801,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z335,Z3854,Z335,Z335⟩,Z1224,(R u101 Z1997 101),Z2824⟩,⟨⟨Z647,Z3964,Z647,Z647⟩,(R u60 Z1407 60),(R Z2219 u108 108),Z2946⟩,⟨⟨Z818,Z4043,Z818,Z818⟩,Z1591,Z2412,Z3259⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1078 21),Z4152,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R Z1844 u52 52),Z2679⟩,⟨⟨(R u65 Z437 65),Z3885,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1288,Z2043,Z2859⟩,⟨⟨Z698,Z3986,Z698,Z698⟩,(R u85 Z1487 85),(R u37 Z2284 37),(R u121 Z3039 121)⟩,⟨⟨Z901,Z4061,Z901,Z901⟩,Z1635,Z2431,(R Z3312 u124 124)⟩⟩,⟨⟨⟨Z139,Z3735,Z139,Z139⟩,(R u21 Z1130 21),(R u101 Z1895 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u106 Z505 106),(R Z3923 u76 76),(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1337 u92 92),Z2064,Z2907⟩,⟨⟨Z756,Z4006,Z756,Z756⟩,Z1533,Z2345,(R u121 Z3137 121)⟩,⟨⟨Z936,Z4080,Z936,Z936⟩,(R u37 (R u1 Z1672 1) 37),Z2470,Z3399⟩⟩,⟨⟨⟨Z258,Z3783,Z258,Z258⟩,Z1182,(R u101 Z1935 101),Z2795⟩,⟨⟨(R Z561 u76 76),Z3942,(R Z561 u76 76),(R Z561 u76 76)⟩,Z1387,(R (R u106 Z2167 106) u108 108),(R u121 Z2930 121)⟩,⟨⟨Z787,Z4025,Z787,Z787⟩,Z1559,Z2379,Z3206⟩,⟨⟨Z988,Z4104,Z988,Z988⟩,Z1754,(R Z2562 u52 52),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3614,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1060 85),Z4136,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1813,Z2630⟩,⟨⟨(R Z350 u69 69),Z3873,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1228,Z2009,Z2840⟩,⟨⟨Z657,Z3969,Z657,Z657⟩,Z1411,Z2228,(R u57 Z2951 57)⟩,⟨⟨(R Z825 u76 76),Z4048,(R Z825 u76 76),(R Z825 u76 76)⟩,Z1597,Z2416,Z3263⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3665,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1103 85),Z4159,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R Z1865 u108 108),Z2686⟩,⟨⟨(R u65 Z446 65),Z3898,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1299,Z2047,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z718,Z3991,Z718,Z718⟩,Z1496,(R u101 Z2311 101),(R (R (R u60 (R (R Z3074 u52 52) u59 59) 60) u64 64) u188 188)⟩,⟨⟨Z922,Z4066,Z922,Z922⟩,Z1642,Z2435,Z3318⟩⟩,⟨⟨⟨Z158,Z3752,Z158,Z158⟩,(R u21 Z1141 21),(R u101 (R Z1904 u69 69) 101),Z2764⟩,⟨⟨Z519,(R Z3927 u76 76),Z519,Z519⟩,Z1341,(R u121 (R u106 Z2096 106) 121),Z2911⟩,⟨⟨Z772,Z4010,Z772,Z772⟩,Z1539,Z2358,Z3155⟩,⟨⟨Z957,Z4086,Z957,Z957⟩,(R u101 (R u65 Z1698 65) 101),(R Z2482 u108 108),Z3434⟩⟩,⟨⟨⟨Z285,Z3789,Z285,Z285⟩,Z1200,(R u101 Z1939 101),Z2799⟩,⟨⟨Z577,Z3946,Z577,Z577⟩,(R Z1391 u92 92),Z2175,(R u121 Z2934 121)⟩,⟨⟨Z791,Z4029,Z791,Z791⟩,Z1570,Z2389,Z3210⟩,⟨⟨Z1000,Z4108,Z1000,Z1000⟩,Z1761,(R Z2567 u52 52),Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1015 u52 52),Z4124,(R Z1015 u52 52),(R Z1015 u52 52)⟩,Z1785,Z2588⟩,⟨⟨(R Z298 u69 69),Z3827,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1216,(R u37 Z1969 37),Z2804⟩,⟨⟨Z589,Z3952,Z589,Z589⟩,(R u60 Z1398 60),(R Z2195 u59 59),(R u121 Z2939 121)⟩,⟨⟨Z796,Z4035,Z796,Z796⟩,Z1583,Z2398,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1066 85),Z4142,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1819,Z2643⟩,⟨⟨Z402,Z3878,Z402,Z402⟩,(R u57 Z1245 57),Z2025,Z2851⟩,⟨⟨(R Z670 u69 69),Z3979,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1447,(R u60 Z2233 60),(R u121 Z2979 121)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4053,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1605,Z2424,Z3299⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3674,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1108 85),Z4167,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R Z1870 u108 108),(R Z2697 u124 124)⟩,⟨⟨Z471,Z3909,Z471,Z471⟩,Z1312,Z2053,Z2895⟩,⟨⟨Z724,Z3998,Z724,Z724⟩,Z1518,(R u101 Z2322 101),(R u57 Z3106 57)⟩,⟨⟨Z927,Z4072,Z927,Z927⟩,(R Z1654 u92 92),(R Z2458 u64 64),Z3331⟩⟩,⟨⟨⟨Z177,Z3761,Z177,Z177⟩,(R u85 Z1166 85),(R u37 Z1910 37),Z2770⟩,⟨⟨Z554,(R Z3933 u76 76),Z554,Z554⟩,(R Z1364 u59 59),(R u106 Z2150 106),(R u57 Z2923 57)⟩,⟨⟨Z779,Z4017,Z779,Z779⟩,Z1544,(R u106 Z2367 106),(R Z3182 u64 64)⟩,⟨⟨Z971,Z4092,Z971,Z971⟩,Z1731,(R Z2487 u108 108),Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1036 u92 92),Z4128,(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z1798,Z2592⟩,⟨⟨Z331,Z3832,Z331,Z331⟩,Z1221,(R u101 Z1987 101),Z2813⟩,⟨⟨Z621,Z3961,Z621,Z621⟩,(R u60 Z1403 60),Z2215,(R u121 Z2943 121)⟩,⟨⟨Z812,Z4040,Z812,Z812⟩,Z1587,Z2404,Z3255⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4147,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,Z1829,Z2674⟩,⟨⟨(R u1 Z408 1),Z3882,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1274 121),Z2031,Z2855⟩,⟨⟨Z687,Z3983,Z687,Z687⟩,(R u85 Z1478 85),(R u60 Z2243 60),(R u121 Z3036 121)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4058,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R Z1631 u64 64),Z2428,Z3306⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3721,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1112 85),(R u101 Z1891 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u106 Z495 106),(R Z3920 u76 76),(R u106 Z495 106),(R u106 Z495 106)⟩,Z1334,Z2057,Z2903⟩,⟨⟨Z747,Z4002,Z747,Z747⟩,Z1529,Z2339,(R u57 Z3118 57)⟩,⟨⟨Z932,Z4077,Z932,Z932⟩,(R Z1658 u92 92),Z2463,Z3339⟩⟩,⟨⟨⟨Z186,Z3776,Z186,Z186⟩,(R u85 Z1170 85),(R u101 Z1932 101),Z2792⟩,⟨⟨Z558,(R Z3938 u76 76),Z558,Z558⟩,Z1384,(R (R u106 Z2164 106) u108 108),(R u57 Z2927 57)⟩,⟨⟨Z783,Z4021,Z783,Z783⟩,Z1550,(R u106 Z2373 106),Z3199⟩,⟨⟨Z982,Z4100,Z982,Z982⟩,Z1751,Z2537,Z3508⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3579,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1040 u92 92),Z4133,(R Z1040 u92 92),(R Z1040 u92 92)⟩,Z1808,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z336,Z3861,Z336,Z336⟩,Z1225,(R u101 Z1998 101),Z2837⟩,⟨⟨Z648,Z3965,Z648,Z648⟩,Z1408,(R Z2220 u108 108),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z819,Z4044,Z819,Z819⟩,Z1592,Z2413,Z3260⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3658,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1080 21),Z4153,(R u21 Z1080 21),(R u21 Z1080 21)⟩,Z1847,Z2680⟩,⟨⟨(R u65 Z440 65),Z3886,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1289,Z2044,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z700,Z3987,Z700,Z700⟩,(R u85 Z1488 85),Z2299,(R u121 Z3040 121)⟩,⟨⟨Z904,Z4063,Z904,Z904⟩,Z1636,Z2432,(R Z3315 u124 124)⟩⟩,⟨⟨⟨Z141,Z3739,Z141,Z141⟩,(R u21 Z1131 21),(R u101 Z1896 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z506 u76 76),(R Z3924 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,(R Z1338 u92 92),(R u57 Z2076 57),Z2908⟩,⟨⟨Z757,Z4007,Z757,Z757⟩,Z1536,Z2349,(R u121 Z3138 121)⟩,⟨⟨Z943,Z4083,Z943,Z943⟩,(R u37 (R u1 Z1677 1) 37),Z2471,Z3410⟩⟩,⟨⟨⟨Z261,Z3784,Z261,Z261⟩,Z1192,(R u101 Z1936 101),Z2796⟩,⟨⟨(R Z563 u76 76),Z3943,(R Z563 u76 76),(R Z563 u76 76)⟩,(R Z1388 u92 92),(R u106 Z2168 106),(R u121 Z2931 121)⟩,⟨⟨Z788,Z4026,Z788,Z788⟩,Z1560,Z2382,Z3207⟩,⟨⟨Z989,Z4105,Z989,Z989⟩,(R u106 Z1755 106),(R Z2563 u52 52),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3615,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1061 85),Z4137,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1814,Z2636⟩,⟨⟨(R Z352 u69 69),Z3874,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1231,Z2011,Z2841⟩,⟨⟨(R Z665 u69 69),Z3971,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u60 Z1412 60),(R u60 Z2229 60),(R u57 Z2953 57)⟩,⟨⟨Z830,Z4049,Z830,Z830⟩,Z1598,Z2417,Z3292⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3666,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1104 85),Z4160,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R Z1866 u108 108),Z2689⟩,⟨⟨(R u65 Z447 65),Z3901,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1302,Z2048,Z2886⟩,⟨⟨Z720,Z3992,Z720,Z720⟩,Z1500,(R u101 Z2313 101),(R (R (R u60 (R Z3075 u59 59) 60) u64 64) u188 188)⟩,⟨⟨Z923,Z4067,Z923,Z923⟩,Z1646,Z2437,Z3321⟩⟩,⟨⟨⟨Z159,Z3756,Z159,Z159⟩,(R u21 Z1144 21),Z1905,Z2765⟩,⟨⟨Z522,(R Z3928 u76 76),Z522,Z522⟩,Z1346,(R u121 (R u106 Z2100 106) 121),(R u57 Z2915 57)⟩,⟨⟨Z773,Z4013,Z773,Z773⟩,Z1540,(R u106 Z2361 106),Z3158⟩,⟨⟨Z967,Z4087,Z967,Z967⟩,(R u101 (R u65 Z1703 65) 101),(R Z2483 u108 108),Z3436⟩⟩,⟨⟨⟨Z287,Z3791,Z287,Z287⟩,Z1201,(R u101 Z1941 101),Z2800⟩,⟨⟨Z579,Z3947,Z579,Z579⟩,(R Z1392 u92 92),Z2179,(R u121 Z2935 121)⟩,⟨⟨Z792,Z4030,Z792,Z792⟩,Z1572,Z2390,Z3211⟩,⟨⟨(R Z1011 u52 52),Z4109,(R Z1011 u52 52),(R Z1011 u52 52)⟩,Z1765,Z2573,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3569,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1016,Z4125,Z1016,Z1016⟩,Z1787,Z2589⟩,⟨⟨Z305,Z3828,Z305,Z305⟩,Z1217,(R u37 Z1970 37),Z2806⟩,⟨⟨Z590,Z3955,Z590,Z590⟩,Z1400,(R Z2196 u59 59),(R u121 Z2940 121)⟩,⟨⟨Z797,Z4036,Z797,Z797⟩,Z1584,Z2400,Z3247⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1068 85),Z4143,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1820,Z2644⟩,⟨⟨Z403,Z3879,Z403,Z403⟩,(R u121 Z1265 121),Z2027,Z2852⟩,⟨⟨Z671,Z3980,Z671,Z671⟩,(R u21 Z1449 21),(R u60 Z2240 60),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4055,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1606,Z2425,Z3300⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3689,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),(R u37 (R Z1888 u5 5) 37),(R Z2698 u124 124)⟩,⟨⟨Z473,Z3916,Z473,Z473⟩,Z1313,Z2054,Z2897⟩,⟨⟨Z734,Z3999,Z734,Z734⟩,Z1519,Z2325,(R u57 Z3111 57)⟩,⟨⟨Z928,Z4073,Z928,Z928⟩,(R Z1655 u92 92),(R Z2459 u64 64),Z3333⟩⟩,⟨⟨⟨Z179,Z3762,Z179,Z179⟩,(R u85 Z1167 85),(R u37 Z1911 37),Z2771⟩,⟨⟨Z555,(R Z3934 u76 76),Z555,Z555⟩,(R Z1365 u59 59),(R u106 Z2152 106),(R u57 Z2924 57)⟩,⟨⟨Z780,Z4018,Z780,Z780⟩,Z1545,(R u106 Z2368 106),(R Z3184 u64 64)⟩,⟨⟨Z972,Z4093,Z972,Z972⟩,(R Z1734 u42 42),Z2488,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1037 u92 92),Z4129,(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z1799,Z2593⟩,⟨⟨Z333,Z3833,Z333,Z333⟩,Z1222,(R u101 Z1995 101),Z2815⟩,⟨⟨Z622,Z3962,Z622,Z622⟩,(R u60 Z1404 60),(R Z2217 u108 108),(R u121 Z2944 121)⟩,⟨⟨Z813,Z4041,Z813,Z813⟩,Z1588,Z2409,Z3257⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,Z4148,Z1076,Z1076⟩,(R Z1842 u52 52),Z2676⟩,⟨⟨Z429,Z3883,Z429,Z429⟩,(R u121 Z1277 121),Z2034,Z2856⟩,⟨⟨Z694,Z3984,Z694,Z694⟩,(R u85 Z1481 85),Z2276,(R u121 Z3037 121)⟩,⟨⟨Z883,Z4059,Z883,Z883⟩,(R Z1632 u64 64),Z2429,Z3310⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1128,(R u101 Z1892 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u106 Z503 106),(R Z3921 u76 76),(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z1335 u92 92),Z2060,Z2905⟩,⟨⟨Z749,Z4003,Z749,Z749⟩,Z1530,Z2343,(R u57 Z3124 57)⟩,⟨⟨Z933,Z4078,Z933,Z933⟩,Z1659,Z2464,Z3341⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3778,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1171 85),(R u101 Z1933 101),Z2793⟩,⟨⟨(R Z559 u76 76),(R Z3939 u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,Z1385,(R (R u106 Z2165 106) u108 108),(R u57 Z2928 57)⟩,⟨⟨Z784,Z4022,Z784,Z784⟩,Z1551,(R u106 Z2374 106),Z3204⟩,⟨⟨Z983,Z4101,Z983,Z983⟩,(R u106 Z1752 106),Z2541,Z3509⟩⟩⟩,⟨⟨⟨⟨Z35,Z3582,Z35,Z35⟩,⟨(R Z1041 u92 92),Z4134,(R Z1041 u92 92),(R Z1041 u92 92)⟩,Z1809,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z343,Z3866,Z343,Z343⟩,Z1226,(R u101 Z1999 101),Z2838⟩,⟨⟨Z651,Z3966,Z651,Z651⟩,(R u60 Z1409 60),(R Z2221 u108 108),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z823,Z4045,Z823,Z823⟩,Z1595,Z2414,Z3261⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1081 21),Z4155,(R u21 Z1081 21),(R u21 Z1081 21)⟩,Z1848,Z2683⟩,⟨⟨(R u65 Z441 65),(R Z3895 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1290,Z2045,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z709,Z3988,Z709,Z709⟩,(R u85 Z1490 85),(R u101 Z2304 101),(R u121 Z3041 121)⟩,⟨⟨Z920,Z4064,Z920,Z920⟩,Z1640,Z2433,(R Z3316 u124 124)⟩⟩,⟨⟨⟨Z148,Z3742,Z148,Z148⟩,(R u21 Z1133 21),(R u101 Z1898 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z512,(R Z3925 u76 76),Z512,Z512⟩,Z1339,(R u57 Z2083 57),Z2909⟩,⟨⟨Z758,Z4008,Z758,Z758⟩,Z1537,(R Z2351 u42 42),(R u121 Z3143 121)⟩,⟨⟨Z945,Z4084,Z945,Z945⟩,(R u37 (R u1 Z1678 1) 37),Z2476,Z3432⟩⟩,⟨⟨⟨Z262,Z3786,Z262,Z262⟩,Z1198,(R u101 Z1937 101),Z2797⟩,⟨⟨Z568,Z3944,Z568,Z568⟩,(R Z1389 u92 92),(R (R u106 Z2169 106) u108 108),(R u121 Z2932 121)⟩,⟨⟨Z789,Z4027,Z789,Z789⟩,Z1563,Z2385,Z3208⟩,⟨⟨Z991,Z4106,Z991,Z991⟩,(R u106 Z1756 106),(R Z2564 u52 52),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3616,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1062 85),Z4139,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1815,Z2639⟩,⟨⟨Z374,Z3875,Z374,Z374⟩,Z1235,Z2019,Z2842⟩,⟨⟨(R Z666 u69 69),Z3972,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u60 Z1413 60),Z2230,(R u57 Z2955 57)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4050,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1599,Z2418,Z3293⟩⟩,⟨⟨⟨Z113,Z3668,Z113,Z113⟩,⟨(R u85 Z1105 85),Z4161,(R u85 Z1105 85),(R u85 Z1105 85)⟩,Z1867,Z2692⟩,⟨⟨Z455,Z3902,Z455,Z455⟩,Z1309,Z2049,Z2888⟩,⟨⟨Z721,Z3993,Z721,Z721⟩,Z1510,(R u101 Z2316 101),(R (R u60 (R (R Z3076 u52 52) u59 59) 60) u188 188)⟩,⟨⟨Z924,Z4069,Z924,Z924⟩,Z1647,Z2446,Z3325⟩⟩,⟨⟨⟨Z161,Z3758,Z161,Z161⟩,(R u85 Z1156 85),(R u37 Z1906 37),Z2766⟩,⟨⟨Z531,(R Z3930 u76 76),Z531,Z531⟩,Z1347,(R u121 Z2102 121),(R u57 Z2916 57)⟩,⟨⟨Z775,Z4014,Z775,Z775⟩,Z1541,(R u106 Z2362 106),(R Z3179 u64 64)⟩,⟨⟨Z968,Z4088,Z968,Z968⟩,(R u101 (R u65 Z1704 65) 101),(R Z2484 u108 108),Z3437⟩⟩,⟨⟨⟨Z288,Z3792,Z288,Z288⟩,Z1202,Z1957,Z2801⟩,⟨⟨Z586,Z3948,Z586,Z586⟩,Z1393,(R Z2191 u59 59),(R u121 Z2936 121)⟩,⟨⟨Z793,Z4032,Z793,Z793⟩,Z1573,Z2391,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z1012 u52 52),Z4110,(R Z1012 u52 52),(R Z1012 u52 52)⟩,Z1773,Z2577,Z3525⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
