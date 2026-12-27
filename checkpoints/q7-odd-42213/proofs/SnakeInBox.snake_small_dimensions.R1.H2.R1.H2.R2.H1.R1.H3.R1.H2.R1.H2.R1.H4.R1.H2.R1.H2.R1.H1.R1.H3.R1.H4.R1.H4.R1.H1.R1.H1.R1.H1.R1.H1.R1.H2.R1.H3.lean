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
private def s2506352 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 96716463925156082222497824) (lf 139104127590573) (lf 12215148598)) (node (lf 8191210140077751713934) (lf 1679555) (lf 8389566565) (lf 109964048269376)) (node (lf 1044931881915941000) (lf 12617996333166656897094) (lf 141303419248833) (lf 1044931881915941000)) (node (lf 11437260579666835947558) (lf 12986944727638820388896) (lf 3539303) (lf 11437260579666835947558))) (node (node (lf 92918464454791) (lf 1153027620096835744) (lf 140203773452495) (lf 1925155)) (node (lf 15101075617) (lf 5436465223) (lf 7785349176) (lf 15302418532)) (node (lf 12684992677) (lf 8255152219) (lf 3195179) (lf 12684992677)) (node (lf 4362543145) (lf 13134604253569890156580) (lf 3473789) (lf 4362543145))) (node (node (lf 114910844690577) (lf 56630151028807) (lf 9445818463007429755056) (lf 15771959336)) (node (lf 55528894275589) (lf 62128917192781) (lf 14020088513050675216444) (lf 123159664394326)) (node (lf 35737416572945) (lf 16980353229) (lf 3440961) (lf 35737416572945)) (node (lf 105565801365676) (lf 9076870068535266394278) (lf 109960827043856) (lf 105565801365676))) (node (node (lf 1319049) (lf 12101460473106039095364) (lf 2007219) (lf 17046683700)) (node (lf 100617059360903) (lf 132505178546321) (lf 140203773386943) (lf 131956831289446)) (node (lf 8855234388183685070992) (lf 140202833862815) (lf 3375457) (lf 8855234388183685070992)) (node (lf 106115691307167) (lf 1080992019110461608) (lf 10603626526) (lf 106115691307167)))) (node (node (node (lf 10134560903) (lf 11806208975238511067168) (lf 1957999) (lf 1335363)) (node (lf 53328528793629) (lf 1925327) (lf 2072821) (lf 126456722931776)) (node (lf 1417379) (lf 122609976533143) (lf 3350935) (lf 1417379)) (node (lf 855784546461073558) (lf 141302345474209) (lf 3457393) (lf 855784546461073558))) (node (node (lf 13490069641) (lf 1614019) (lf 9372022478413690945710) (lf 16107462768)) (node (lf 303139) (lf 16040730831) (lf 8389615707) (lf 16107724912)) (node (lf 4228259887) (lf 9224371956933029675162) (lf 3375413) (lf 4228259887)) (node (lf 12685107379) (lf 9003074085041039229124) (lf 3408255) (lf 12685107379))) (node (node (lf 47832447049751) (lf 118211393167559) (lf 958515) (lf 12885426228)) (node (lf 125355869642914) (lf 62127843385361) (lf 9445872513900345131228) (lf 131955757547606)) (node (lf 97318524493969) (lf 53332690001951) (lf 3227975) (lf 97318524493969)) (node (lf 35738356211743) (lf 9076870067985174806694) (lf 1335324) (lf 35738356211743))) (node (node (lf 12483543195) (lf 128106595147973) (lf 2023603) (lf 109963377180726)) (node (lf 8486322024707295297670) (lf 8855378520966094717072) (lf 9445881521099197104318) (lf 17046683755)) (node (lf 3557187603) (lf 140202699579599) (lf 3490145) (lf 3557187603)) (node (lf 140200551866551) (lf 1958123) (lf 109961766567966) (lf 140200551866551)))) (node (node (node (lf 13355835527) (lf 106115691323553) (lf 69826572574767) (lf 14362001443)) (node (lf 53330676293661) (lf 5436448781) (lf 17114783927) (lf 138551351017536)) (node (lf 1532079) (lf 1108003719927611542) (lf 3547567) (lf 1532079)) (node (lf 1107989974220062870) (lf 1153045214564843680) (lf 3252619) (lf 1107989974220062870))) (node (node (lf 42333143965709) (lf 1613893) (lf 1657386792661942320) (lf 17046986878)) (node (lf 1351843) (lf 13893165199) (lf 17114833147) (lf 123158724870216)) (node (lf 16040468655) (lf 68725987057693) (lf 3506485) (lf 16040468655)) (node (lf 35738221977645) (lf 9003074083391570215076) (lf 9663905808) (lf 35738221977645))) (node (node (lf 14429708439) (lf 127007083520135) (lf 811091) (lf 14362001460)) (node (lf 56628540137479) (lf 132505178595529) (lf 9335178535360133824700) (lf 126458870415456)) (node (lf 106114751766697) (lf 123710025195735) (lf 3293515) (lf 106114751766697)) (node (lf 69823216672799) (lf 132506789404873) (lf 1597468) (lf 69823216672799))) (node (node (lf 10478164998020239958042) (lf 1044949476249747652) (lf 1859795) (lf 126456051843126)) (node (lf 10920724715757726105608) (lf 14698602707) (lf 141304359002337) (lf 139654889193596)) (node (lf 11363464596172608782372) (lf 8265145767599913156766) (lf 3424613) (lf 11363464596172608782372)) (node (lf 140200551833759) (lf 68727060930661) (lf 10604077086) (lf 140200551833759)))) (node (node (node (lf 7305658333200028598407) (lf 869299194305052832) (lf 132507192058031) (lf 15301640227)) (node (lf 106113677910161) (lf 15906513101) (lf 7852466233) (lf 14362001475)) (node (lf 3288703013) (lf 5973401673) (lf 3408159) (lf 3288703013)) (node (lf 4362543159) (lf 8634112179769926238370) (lf 3375485) (lf 4362543159))) (node (node (lf 96217938927759) (lf 15369576645) (lf 9445818464107210014896) (lf 13087604776)) (node (lf 1351717) (lf 1712209) (lf 17114816699) (lf 15772221512)) (node (lf 16040452239) (lf 16980353243) (lf 3522871) (lf 16040452239)) (node (lf 33538661785629) (lf 1612349146651181094) (lf 9664102416) (lf 33538661785629))) (node (node (lf 118209782145159) (lf 7896134315035445444742) (lf 2023669) (lf 876596)) (node (lf 127005338443943) (lf 132506252353741) (lf 1720444884832075838) (lf 138553498501216)) (node (lf 132504104607917) (lf 140202833862871) (lf 3424599) (lf 132504104607917)) (node (lf 140200686117051) (lf 132506789388457) (lf 876572) (lf 140200686117051))) (node (node (lf 86441664369572614550765582) (lf 1044949476249747592) (lf 2007157) (lf 138550679928886)) (node (lf 792726454291169416) (lf 48934106587207) (lf 141304358772929) (lf 792726454291169416)) (node (lf 11363716799950764785700) (lf 12986944728738600517712) (lf 3408231) (lf 11363716799950764785700)) (node (lf 9371806279240076607646) (lf 139104396091597) (lf 11275624488) (lf 9371806279240076607646))))) (node (node (node (node (lf 1335431) (lf 11806208975238779568176) (lf 8855504637150434525356) (lf 12885426211)) (node (lf 1318945) (lf 1794253) (lf 8389566517) (lf 117660629778496)) (node (lf 385069) (lf 12617996333166656897046) (lf 1157564759124345024) (lf 385069)) (node (lf 11437260579666835947542) (lf 123710025212113) (lf 3375473) (lf 11437260579666835947542))) (node (node (lf 11342520455) (lf 1597507) (lf 140203773255855) (lf 1335403)) (node (lf 123708011454609) (lf 7449747535) (lf 720952) (lf 15436636262)) (node (lf 15906218149) (lf 14967087323) (lf 3244331) (lf 15906218149)) (node (lf 11511056563710617616424) (lf 130307766132933) (lf 3539325) (lf 11511056563710617616424))) (node (node (lf 7674638256168252850312) (lf 56630687899719) (lf 1007733) (lf 138549740404776)) (node (lf 125905692598437) (lf 53331750395921) (lf 14020088513050138345532) (lf 126458199326806)) (node (lf 62125695639569) (lf 1135030266232520908) (lf 3522881) (lf 62125695639569)) (node (lf 138551150198956) (lf 8781695141208057757862) (lf 117657408552976) (lf 138551150198956))) (node (node (lf 10738647176) (lf 12101460469257547055112) (lf 2056439) (lf 105565330604086)) (node (lf 127005875364007) (lf 132506252353681) (lf 9445881521099734106334) (lf 138553901154406)) (node (lf 8855301943827497320592) (lf 140202699612375) (lf 3408225) (lf 8855301943827497320592)) (node (lf 140200686117039) (lf 909419) (lf 100066161770526) (lf 140200686117039)))) (node (node (node (lf 11208302727) (lf 11806208974138999439392) (lf 69826572574823) (lf 1597603)) (node (lf 53328528793617) (lf 1794243) (lf 2007269) (lf 12885778496)) (node (lf 1532077) (lf 1108007568553951430) (lf 3416479) (lf 1532077)) (node (lf 1107989974220161190) (lf 1153045214564942032) (lf 3482023) (lf 1107989974220161190))) (node (node (lf 13490266249) (lf 1630403) (lf 1974385) (lf 16912449571)) (node (lf 319523) (lf 14027448463) (lf 8389615675) (lf 16913031292)) (node (lf 3288719375) (lf 1810525) (lf 3391797) (lf 3288719375)) (node (lf 12685107355) (lf 9003074085041039229092) (lf 3441023) (lf 12685107355))) (node (node (lf 47832446984199) (lf 113812943986823) (lf 1007715) (lf 548916)) (node (lf 1368103) (lf 62128917192721) (lf 9445872513900345131196) (lf 138552827412566)) (node (lf 132503030849705) (lf 69825498701903) (lf 3424585) (lf 132503030849705)) (node (lf 69823350956087) (lf 132506789404901) (lf 426012) (lf 69823350956087))) (node (node (lf 14631256219) (lf 128107132035269) (lf 2056419) (lf 117659958689846)) (node (lf 1384489) (lf 8855446076609906966672) (lf 9445881518900173848766) (lf 17047576702)) (node (lf 12550856883) (lf 122609976598687) (lf 3514795) (lf 12550856883)) (node (lf 140200551866527) (lf 1925347) (lf 117658348077086) (lf 140200551866527)))) (node (node (node (lf 11208417415) (lf 141300197744817) (lf 69826438291535) (lf 14362632278)) (node (lf 10805829777) (lf 5167947789) (lf 16577781975) (lf 139650862661696)) (node (lf 1532067) (lf 1108007568553853078) (lf 3383707) (lf 1532067)) (node (lf 9076653868811560468630) (lf 1153045214430625952) (lf 3449251) (lf 9076653868811560468630))) (node (node (lf 13691388045) (lf 11953832472922519257092) (lf 1657386792527724592) (lf 11274715176)) (node (lf 1368227) (lf 16040845519) (lf 16980599003) (lf 125357748158536)) (node (lf 12819226791) (lf 68725718491165) (lf 3522869) (lf 12819226791)) (node (lf 35738221977629) (lf 9003074085041038983332) (lf 86871082516496) (lf 35738221977629))) (node (node (lf 12282159239) (lf 127008023109831) (lf 811059) (lf 15033172020)) (node (lf 88859811084653856798556166) (lf 132506252353743) (lf 9445872510601273245884) (lf 15033262176)) (node (lf 97318390276241) (lf 140202833862875) (lf 3342667) (lf 97318390276241)) (node (lf 69823216607263) (lf 132506789404841) (lf 13422362652) (lf 69823216607263))) (node (node (lf 10478164998020239958028) (lf 936859236700815496) (lf 1859763) (lf 12214689846)) (node (lf 92919941079177) (lf 1810629) (lf 141304359002305) (lf 92919941079177)) (node (lf 93091568025198314593337380) (lf 9371954918371161129118) (lf 3457381) (lf 93091568025198314593337380)) (node (lf 140200551768223) (lf 62129722662957) (lf 131951999451166) (lf 140200551768223)))) (node (node (node (lf 1122313) (lf 1153027620231151792) (lf 140203907735759) (lf 15302156388)) (node (lf 123708011454623) (lf 14832738501) (lf 950360) (lf 14362894422)) (node (lf 11879686309) (lf 6510288969) (lf 3522847) (lf 11879686309)) (node (lf 3825655849) (lf 1876069) (lf 3391869) (lf 3825655849))) (node (node (lf 113810124972175) (lf 15369609413) (lf 8892402629997261095088) (lf 109962437656616)) (node (lf 29140078370853) (lf 62128917192783) (lf 2072701) (lf 131954818023496)) (node (lf 1450033) (lf 15101305037) (lf 3309881) (lf 1450033)) (node (lf 68723570810909) (lf 1612345298024710182) (lf 100065222246416) (lf 68723570810909))) (node (node (lf 1319063) (lf 8486430125394151096454) (lf 2056437) (lf 1925172)) (node (lf 100616656707719) (lf 123709085556881) (lf 1720444884831944766) (lf 139653010145376)) (node (lf 106114751733905) (lf 123710025162911) (lf 3473751) (lf 106114751733905)) (node (lf 106115691372719) (lf 128108474212521) (lf 17046683676) (lf 106115691372719))) (node (node (lf 122608365609119) (lf 1044949476249731208) (lf 1024117) (lf 139650191573046)) (node (lf 1044931881915957412) (lf 52232775721031) (lf 141304224686305) (lf 1044931881915957412)) (node (lf 11363716799950966136868) (lf 12986944728738600517664) (lf 3424615) (lf 11363716799950966136868)) (node (lf 1581121) (lf 139104396091565) (lf 426019) (lf 1581121))))) (node (node (node (node (lf 1597575) (lf 11806208975238779568160) (lf 9298240007368015970476) (lf 12886237248)) (node (lf 18144022470673) (lf 1695939) (lf 7852564533) (lf 123158187999296)) (node (lf 10994736881380318609442) (lf 12617996333166656798742) (lf 1157564758318907584) (lf 10994736881380318609442)) (node (lf 11437233557518980268054) (lf 141302345490593) (lf 3408241) (lf 11437233557518980268054))) (node (node (lf 13490004103) (lf 565315) (lf 8855513644349823500462) (lf 1925283)) (node (lf 1008911880453079184) (lf 14027448519) (lf 2056315) (lf 1597547)) (node (lf 15906349229) (lf 14832853147) (lf 3309867) (lf 15906349229)) (node (lf 1531963) (lf 128108474179749) (lf 3359103) (lf 1531963))) (node (node (lf 1237015) (lf 56630687948871) (lf 958563) (lf 139649252048936)) (node (lf 94569275629730) (lf 62128917192777) (lf 14020088509751603462204) (lf 14362173526)) (node (lf 62126769446929) (lf 1826911) (lf 3547567) (lf 62126769446929)) (node (lf 1564735) (lf 9076843046387410583718) (lf 10603446300) (lf 1564735))) (node (node (lf 32437673631771) (lf 12101460473106039095304) (lf 2023651) (lf 12214362166)) (node (lf 127005875298439) (lf 8855446076609906966728) (lf 9445881521099734106302) (lf 139653412798566)) (node (lf 3691421747) (lf 122610245099679) (lf 3440993) (lf 3691421747)) (node (lf 140200686117023) (lf 1007723) (lf 105563719991326) (lf 140200686117023)))) (node (node (node (lf 13355786375) (lf 106115691421873) (lf 62129856897103) (lf 13422362659)) (node (lf 35736342732817) (lf 1053962173398220994) (lf 17114783975) (lf 15772155968)) (node (lf 1925293) (lf 999917328870719638) (lf 3449251) (lf 1925293)) (node (lf 1107989974220161174) (lf 1013431976714698912) (lf 3359091) (lf 1107989974220161174))) (node (node (lf 900812294115631238) (lf 1728707) (lf 1657386792662171728) (lf 16912769148)) (node (lf 417827) (lf 14966972615) (lf 8523833435) (lf 17047249022)) (node (lf 11879702695) (lf 68725718605853) (lf 3424565) (lf 11879702695)) (node (lf 1548349) (lf 8707908163813707907236) (lf 3473791) (lf 1548349))) (node (node (lf 10671546503) (lf 127008023060679) (lf 1007699) (lf 1597492)) (node (lf 56628540153895) (lf 101553901283135817486237712) (lf 9445872513900345000124) (lf 139652339056726)) (node (lf 106114751783057) (lf 69825498701855) (lf 3162443) (lf 106114751783057)) (node (lf 69823350956079) (lf 128108608659657) (lf 12214255644) (lf 69823350956079))) (node (node (lf 51131384569883) (lf 114912455598217) (lf 2056403) (lf 123157516910646)) (node (lf 26940786663461) (lf 1761491) (lf 9408965512754617893054) (lf 138554572243056)) (node (lf 33538930286643) (lf 140202699579551) (lf 3375461) (lf 33538930286643)) (node (lf 105015642808479) (lf 2056427) (lf 123155906297886) (lf 105015642808479)))) (node (node (node (lf 13355901063) (lf 141300197744801) (lf 140203907735783) (lf 15033172003)) (node (lf 12953329823) (lf 14027432133) (lf 16577781943) (lf 13422362691)) (node (lf 1053944579064430754) (lf 53332287348809) (lf 3522833) (lf 1053944579064430754)) (node (lf 35737953558581) (lf 6913040483) (lf 3187075) (lf 35737953558581))) (node (node (lf 25840603766799) (lf 13758963909) (lf 132507192107217) (lf 100066832859176)) (node (lf 1466531) (lf 14966972559) (lf 16980598971) (lf 126457259802696)) (node (lf 16040452263) (lf 15101305051) (lf 3359031) (lf 16040452263)) (node (lf 68723839311925) (lf 1892455) (lf 9663963152) (lf 68723839311925))) (node (node (lf 14429642887) (lf 118211393151111) (lf 679987) (lf 15301640244)) (node (lf 100617059377319) (lf 123709085556937) (lf 2089087) (lf 15772418144)) (node (lf 132503030833321) (lf 123710025195679) (lf 3178833) (lf 132503030833321)) (node (lf 106115691405495) (lf 128108608430249) (lf 14362001436) (lf 106115691405495))) (node (node (lf 1302559) (lf 8560226109437932765320) (lf 1728691) (lf 15772074038)) (node (lf 128104447402149) (lf 134155184259268) (lf 141304358904033) (lf 128104447402149)) (node (lf 11363716799950966136882) (lf 9371950412022486253726) (lf 3539301) (lf 11363716799950966136882)) (node (lf 7084410014100092207262) (lf 139104396091621) (lf 139648580960286) (lf 7084410014100092207262)))) (node (node (node (lf 40134926016521) (lf 1153027620231151776) (lf 140203907735727) (lf 15435874339)) (node (lf 12953329809) (lf 15906480325) (lf 950328) (lf 15033172035)) (node (lf 12685025453) (lf 1794139) (lf 3211559) (lf 12685025453)) (node (lf 4362543157) (lf 13134604257418382426180) (lf 3416479) (lf 4362543157))) (node (node (lf 927837191354318991) (lf 1026932878649893058) (lf 9445818464107209818288) (lf 117659019165736)) (node (lf 29139809902597) (lf 53331750412305) (lf 14020088513050675347548) (lf 138551887888456)) (node (lf 26941189333009) (lf 16980386013) (lf 3375425) (lf 26941189333009)) (node (lf 139101174472891) (lf 128108608413863) (lf 105562780467216) (lf 139101174472891))) (node (node (lf 1237129) (lf 8486466157489704943750) (lf 2007267) (lf 16107044916)) (node (lf 127005875314855) (lf 132506252353737) (lf 1720444884026638398) (lf 126459138850916)) (node (lf 132504104607913) (lf 140202833862863) (lf 3490135) (lf 132504104607913)) (node (lf 106115691372703) (lf 132506789159081) (lf 10603487262) (lf 106115691372703))) (node (node (lf 8191075032088930599054) (lf 12175328519692063703106) (lf 958565) (lf 12885450816)) (node (lf 1044928033423917192) (lf 52232775720983) (lf 141304224686273) (lf 1044928033423917192)) (node (lf 1499191) (lf 12986944728738600452128) (lf 3457383) (lf 1499191)) (node (lf 35738356228145) (lf 132507057627309) (lf 1335348) (lf 35738356228145))))) (node (node (node (node (lf 13020446854) (lf 11806208975238779502624) (lf 9298226494919463764140) (lf 1597475)) (node (lf 35736342749213) (lf 1794255) (lf 16980549861) (lf 125357211287616)) (node (lf 1433773) (lf 135804653068487) (lf 3227907) (lf 1433773)) (node (lf 135802505322647) (lf 141302345474257) (lf 3441009) (lf 135802505322647))) (node (node (lf 11342585993) (lf 581699) (lf 9372026984762365821102) (lf 16107044899)) (node (lf 1335331) (lf 14966989007) (lf 8523849851) (lf 1925315)) (node (lf 8707709976289488437388) (lf 16846151899) (lf 3326251) (lf 8707709976289488437388)) (node (lf 12819341499) (lf 130307497435301) (lf 3383707) (lf 12819341499))) (node (node (lf 47830836371463) (lf 98530627489893313900199942) (lf 958547) (lf 12214255668)) (node (lf 125355601207458) (lf 53331750363153) (lf 139104127525053) (lf 15772336214)) (node (lf 106114751783081) (lf 69825498701911) (lf 3227973) (lf 106114751783081)) (node (lf 69823350956091) (lf 9076870068535266164902) (lf 286748) (lf 69823350956091))) (node (node (lf 50029859676187) (lf 12101460473106039078920) (lf 2023635) (lf 13087719478)) (node (lf 8486285992611741450374) (lf 8265082710607389065360) (lf 9445881521099733975230) (lf 16108052592)) (node (lf 3959857203) (lf 140202699612319) (lf 3473761) (lf 3959857203)) (node (lf 105015911309471) (lf 1941739) (lf 13087522846) (lf 105015911309471)))) (node (node (node (lf 11208351879) (lf 106115691421857) (lf 62129856897071) (lf 13423108168)) (node (lf 53328528777233) (lf 6241787981) (lf 17114783959) (lf 131954281152576)) (node (lf 1433763) (lf 1108007568553951382) (lf 3514795) (lf 1433763)) (node (lf 1107986125593821334) (lf 1153045214564941984) (lf 3391859) (lf 1107986125593821334))) (node (node (lf 24740957921293) (lf 1859779) (lf 1657386792662171696) (lf 17046683683)) (node (lf 811043) (lf 16040714439) (lf 8523833403) (lf 117661166649416)) (node (lf 12819243183) (lf 53332555702301) (lf 3473717) (lf 12819243183)) (node (lf 68723570860085) (lf 9003056068993060733092) (lf 3539327) (lf 68723570860085))) (node (node (lf 12282224791) (lf 118210990497927) (lf 1007667) (lf 13422362676)) (node (lf 56628540203047) (lf 123709085573321) (lf 9445872513899808129212) (lf 125359358771296)) (node (lf 132504104607919) (lf 69825364418591) (lf 3244363) (lf 132504104607919)) (node (lf 69823350956063) (lf 128108608659625) (lf 12885426204) (lf 69823350956063))) (node (node (lf 51131384602653) (lf 128106595131529) (lf 2056371) (lf 125356540198966)) (node (lf 31338833174537) (lf 1794259) (lf 141304359002353) (lf 139654083887216)) (node (lf 31339638579237) (lf 140202699514015) (lf 3391845) (lf 31339638579237)) (node (lf 140200551833775) (lf 1941613) (lf 126454441230366) (lf 140200551833775)))) (node (node (node (lf 13356032135) (lf 141300197728433) (lf 132507192058063) (lf 15033720928)) (node (lf 15100813471) (lf 14832771277) (lf 16577650871) (lf 13423370312)) (node (lf 1417261) (lf 6510288983) (lf 3522845) (lf 1417261)) (node (lf 3825655861) (lf 15504023779) (lf 3219847) (lf 3825655861))) (node (node (lf 43432789811215) (lf 125907840344261) (lf 9445818464107210014928) (lf 105564391079976)) (node (lf 1859747) (lf 16040714383) (lf 17114816731) (lf 13422649416)) (node (lf 16040583343) (lf 139103322218715) (lf 3506487) (lf 16040583343)) (node (lf 68723839311901) (lf 1612349146651181126) (lf 10939924496) (lf 68723839311901))) (node (node (lf 14429905047) (lf 127008023044231) (lf 13651140117477859147826) (lf 15435874356)) (node (lf 96218610196615) (lf 132505178579145) (lf 1720444884832075870) (lf 131956428636256)) (node (lf 106114751766673) (lf 123710025162959) (lf 3359063) (lf 106114751766673)) (node (lf 106115691405471) (lf 132506789388489) (lf 15033171996) (lf 106115691405471))) (node (node (lf 86441664369572614550798358) (lf 1044945627757707400) (lf 9224480056518695862450) (lf 131953610063926)) (node (lf 128104984289417) (lf 1761367) (lf 141304358904001) (lf 128104984289417)) (node (lf 11363716797751741530148) (lf 1843297) (lf 3359079) (lf 11363716797751741530148)) (node (lf 9371810785588751483038) (lf 132507057823917) (lf 11274616867) (lf 9371810785588751483038)))) (node (node (node (lf 9731907719) (lf 1153027620231053472) (lf 132507191861423) (lf 15436374118)) (node (lf 15100813457) (lf 15906611405) (lf 7785349176) (lf 15033983072)) (node (lf 15906250925) (lf 6241869907) (lf 3375401) (lf 15906250925)) (node (lf 3825639465) (lf 13134604257418382426148) (lf 3441021) (lf 3825639465))) (node (node (lf 82209907429036952849072136) (lf 1630279) (lf 9445818464106941382832) (lf 123156577386536)) (node (lf 55528894308389) (lf 62127843434513) (lf 14020088513050675347516) (lf 139651399532616)) (node (lf 62126769446957) (lf 139103322218701) (lf 3408193) (lf 62126769446957)) (node (lf 139101174472877) (lf 9076870068535266394310) (lf 13087408144) (lf 139101174472877))) (node (node (lf 10805764233) (lf 1646665) (lf 2007251) (lf 16912449588)) (node (lf 127004935774343) (lf 123709085524113) (lf 141304358756543) (lf 139653278580836)) (node (lf 132503030800529) (lf 123710025097375) (lf 3318163) (lf 132503030800529)) (node (lf 140200686117047) (lf 1080992019110461640) (lf 10940039198) (lf 140200686117047))) (node (node (lf 8191210140627843072142) (lf 1695949) (lf 958517) (lf 13087801408)) (node (lf 1044931881915957384) (lf 48934106488855) (lf 141304224555201) (lf 1044931881915957384)) (node (lf 34638441930775) (lf 12986944728738332016672) (lf 3506535) (lf 34638441930775)) (node (lf 35738222010417) (lf 139104127590605) (lf 12214255651) (lf 35738222010417))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bce04381c90409 0x1bd612183150601 0x1bde33583170cd9 0x64237cc01f000d) (w 0x136a0c4c18908d2 0x1bee0e88191894e 0x7660ec81e30229 0x1a37ec44d09b5)) (q (w 0x13e41c946ff804a 0x15be2ce856e8e03 0x116c26747038b0a 0xda418544cf89a6) (w 0x169c2ab44d3891e 0x14d62d385348e0b 0x158c383c59d0b35 0xeb422e83b28ac7))) (q (q (w 0x11a423983c0875b 0x117620584d88767 0x132417a83f50479 0x1c2617784890966) (w 0x14dc26d844f0305 0x1574286850f0b56 0xd54146450d8ab2 0x1154181450f86be)) (q (w 0x1240b2818288ab 0x122425884c88e17 0x1c3e247830e8e1b 0x169c2d2471180a2) (w 0x136c38ac5990e27 0x1c5e253834f0982 0xc3618684670625 0x1612189c3570492)))) (q (q (q (w 0x1c6621684bd0e0e 0x197432f83f50ca9 0x1c7623184c88e37 0x45238fc09700c5) (w 0x18a0ebc1d703c2 0xe541db41e1812a 0x1c8e23d849e8e43 0x1c9625884f30999)) (q (w 0x1c32393c59d0a7d 0x1a4c347868707ea 0x2542f647298d22 0x1332395c0630142) (w 0x169c2b0472d8962 0xdfc398c5a50e5f 0x144c2c684568e67 0x163618b837e8a27))) (q (q (w 0x14b239ac4f9071d 0xdb4387452d8b26 0x19442f0866105da 0x1ce6222849c8e6f) (w 0x1792395c72b0d09 0x18c39580a1012e 0x1cee12780188e57 0x156e2be858b0ab5)) (q (w 0x127a294c5350a51 0x7c40c4473d88fe 0x12440f8818c8e7f 0x1d0e1fa83a88e83) (w 0x127a3a2c3db0751 0x1cbc2ab4747862e 0xf12397c3010aaf 0x1d26126849301ba))))) (q (q (q (q (w 0x14aa2b4c56b0ad1 0x5c410087278e4e 0x1d3612683108e97 0x135a3a7c35b061d) (w 0x8d417a4751889a 0x1d5625884ca8ea7 0x1cb23abc5a70a79 0x14d429e472d89e2)) (q (w 0x1504296817a8a6b 0x14b63a582010892 0x127a2a0c1510229 0xb741c9474b832e) (w 0x5ec22481708eb3 0x5ee2d3858282e3 0x16323adc3f5099d 0x1c0c219458d8e5e))) (q (q (w 0x14942af85508e07 0x63a292c10504fa 0x57410d475d81b6 0x1d8612780068ebf) (w 0x87a03fc09500fd 0x149a3b1c09503ca 0xc42284c1050a12 0x12440c6452788be)) (q (w 0x1d9e00b80fc8ecb 0x4523b4c0db0311 0xdb4388476b896a 0x1c4623f874a86db) (w 0x1db613b829504f1 0x14aa3b7c11b0229 0x67424f452b8b3a 0x3540c4477188fe)))) (q (q (q (w 0x7a60f481148ee7 0x19223abc7570b49 0x1d823bac6530142 0x28434147618456) (w 0x2cc07e47778d82 0xfbc26747798162 0x1df61ad830c8ef7 0x63a2bbc5a70aed)) (q (w 0x622d3c46708ea 0x14b23bfc24f0196 0x12440c7452d8366 0x14b60ce852c8f03) (w 0xd8604b83610721 0x10c40bdc17b0b49 0x13622d2c40b09ba 0xabc214478382f6))) (q (q (w 0x1e1e08d81628f0b 0xab4191829b0519 0x1e1a14dc3910726 0x62407f80fd03de) (w 0x1e2623084c88f0f 0x11023c5c15d043d 0xc0a3c6c3fb02aa 0x179c003478f8dfa)) (q (w 0x125c0c745e78bbe 0x1e4605980b50c02 0xc123c9c053000d 0x57407f4795862e) (w 0x1e4c33d479787ba 0xcc426047998d5a 0x1e76047837c8f37 0x15623cfc239075d)))))) (q (q (q (q (q (w 0x156618085ab0b26 0x15943d0c5930a95 0x138a3d2c2650f47 0x164428347a78962) (w 0x1012000c0010a46 0x141e1d483af0246 0x142e285859b0981 0xea2260c5630981)) (q (w 0x5940c0459b87fe 0x1cc426d4181832a 0x14dc2b5855c8f53 0x15760b581148a6f) (w 0xe020c0c1cb0301 0x1cbc1bd456b8ac6 0xa941fe828c8e5f 0x1eae115843f0872))) (q (q (w 0x10da260c4c106f5 0x101c21fc43f023e 0x12e408a4437886e 0x61629b81848f5b) (w 0x63229bc2cb06fd 0x1ebe05980e30aba 0x45229cc5110a71 0x144429947b181b2)) (q (w 0x600081048a23 0xe72291c5230209 0x153c13e45338896 0x16262c585888a9f) (w 0xe0421987b38ace 0x1ede20083aa8f6b 0x1eb23dcc1df09c9 0x12c427243ed87da)))) (q (q (q (w 0x13b60f884ec8f5b 0x1eee182855706fd 0x13023dec0270085 0x130624181bb0112) (w 0xc3a3dfc3f10979 0x6ec2e747c185da 0x1ef60af87bc8f87 0x1f1626b817b085d)) (q (w 0xe7a3e3c52902e9 0x1e0c217445388a6 0xe601c80428f07 0x1492021c40b09ad) (w 0xf82032c06500ce 0xf86139827705ba 0x7da3e4c5930b55 0xc2a3e5c1070216))) (q (q (w 0xd4418547cd86ae 0xbb418847cf85e2 0x1f4e11d82f48fa3 0x1f5600a8017031d) (w 0xeea3ebc2af084d 0x164c2c347d988a2 0x39e09980e68b0f 0x39a3edc00b00c5)) (q (w 0xc440c7818d0faa 0xd3c37d40e780ae 0x1f7e22583b68fbb 0xcfc3f0c2d50725) (w 0x15c62c985708fc7 0x17823e4c7c90af5 0x143e326865b0a1e 0x1e422bec58b0af9))))) (q (q (q (q (w 0x39e07387e580ae 0x1f9e16983570721 0x12fa3f4c03500c9 0x8fc1e447eb87e2) (w 0xef40c747ed8812 0xb21dec0570622 0xb6031818f0016 0x152a2b9c58b0ae5)) (q (w 0x56408a454b8b0e 0x87411081d503b6 0x162e23d849a8b0f 0x4523f7c3190935) (w 0xcf426747f183aa 0x12440ef818a8fe7 0x1f6e00987da8feb 0x1dba3fbc3f50995))) (q (q (w 0x124c1e4476f825e 0x1fe614c83928793 0x1c4039802f00c9 0x12341e0402f810a) (w 0x1fee1a8830c80cb 0xe5c1e584930789 0x116c22c87b88ffb 0x1ffe072818e8f73)) (q (w 0x200633b80490be5 0x9920f4c1ef03d1 0xb2420584310a96 0x152e1ca83b884cb) (w 0x622401c3590e1d 0x10ba402c0cb038a 0x66c33148078816 0x90c13248098342)))) (q (q (q (w 0x150e2a2854284cb 0x622405c5af040e 0xe541dd480d825a 0x133a408c243101f) (w 0xfb427248138246 0x26c0eb821e87db 0x15ee2c9857a8137 0x6222c9c17d0fc9)) (q (w 0x76c10f812d0f26 0x13fc0df81bd022a 0x6841bb87750c92 0x4b60cf865b0c9a) (w 0x193c3f2c3190b15 0x205e3268792902b 0x205c03186ff1029 0x1a40dc64d1033))) (q (q (w 0x1dd440d481d8016 0x4b432f81a106ee 0x6f408a412d833e 0x34003481b837e) (w 0x207e24b84750622 0x18c40f881d031d 0x2076328849700ae 0x6841bb8775025a)) (q (w 0x197a096c19f0c9a 0x1184265881f8b16 0x193c016831908de 0x47c3c980630dfe) (w 0x7540ed811502ae 0x19240758221043a 0x19340d083770eea 0xb6096819f0cb6))))))) (q (q (q (q (q (q (w 0xb427f88190cbd 0x6841bb87750c92 0x132a016c19f0c9a 0x162c08a865f023e) (w 0x88410e81d503b6 0x1bfc32747938cb6 0x1e4c0c3831900c6 0x118c22c864d043a)) (q (w 0x50c18c8264830f 0x1be437f85b90c9e 0x197440b80630036 0x198432b81870a02) (w 0x19240168491092a 0x19340d083770eea 0x193440e812d033e 0xddc0cf81a10eea))) (q (q (w 0x206c09887ac805b 0x76c406821e825b 0x61e12183008263 0x146a132c1dd0311) (w 0x66c323451b8a8a 0xe8c26446f9833e 0xb601686f88747 0xb6016819f0bf9)) (q (w 0x13a6274846309d5 0x972214c3e90851 0xfa4212425d8456 0x96e115825a884b) (w 0x9621ccc22f0731 0x8a411e42598456 0x3a605980e8847b 0x100a213c3e9084d)))) (q (q (q (w 0xf9c202440387ce 0xf9e1f38406880b 0x31a062c0b10189 0x2c406440c78162) (w 0x101e1f487848193 0x1f5a275c0b10edd 0x2ac06943e987d2 0x89e113824681a7)) (q (w 0x1e62119c2250465 0x122c3cf42478c62 0x1dbe24387b68dff 0x1eba14dc2290535) (w 0x4343d54785892a 0x1c261458708821b 0xef2260c3310981 0x85c09643bd8926))) (q (q (w 0x39e0be80e6825b 0x9f2082c5210209 0x154413e42178a9a 0x9f62a9827c8a43) (w 0x115e2ce858f08ad 0x145228bc5450a2d 0x165410b45158a8a 0x4162cb8104842f)) (q (w 0x15222a2c5910a8d 0x157c29045478b22 0x152635380068a43 0x1a142c285000d) (w 0x8a4003422d845a 0x153630380068453 0x1a2a8c6a5000d 0x8ac00342238446))))) (q (q (q (q (w 0x8be11780068457 0x1a140c281000d 0x18e4003428b8516 0x157e35080068aa7) (w 0x1a2c7c697000d 0x1aac00345918cfe 0x165e35680068b2b 0x1a2cec6a9000d)) (q (w 0x199c00346078d36 0x199e35180068c73 0x1a33fc69f000d 0x16fc003464d8c9a) (w 0x1e2e880068b7f 0xa322e8c60b0519 0x18942e84005800a 0x15263128548851b))) (q (q (w 0x15321ccc0b70731 0x188c2a8454d814e 0x88e30482228aa3 0x154a117c0b7045d) (w 0x186c2af45538bf2 0x163e307858e8abf 0x16522c8c6050b21 0x18c42cb45958c5a)) (q (w 0x1676314859c8b2f 0x18e22e8c6130c0d 0x187c33346078c02 0x182e30b867e8c13) (w 0x16fa311c5fd0c99 0x172400345b78b6e 0x16fe3c28188800f 0x4b2312c2830e11)))) (q (q (q (w 0x125c073412d841a 0x836029859081cf 0x72438585350401 0x5a40b380008403) (w 0x60b88175017a 0xb741eb823904f5 0x59e0298228817b 0x14442b8845302e5)) (q (w 0xfc425f85a30b3e 0x1faa0b4c483017e 0x12541e244538902 0x14e40c1453581ba) (w 0x1f740cb85398b5e 0x18e6024816503a2 0x19361a9835d0009 0x100c333c1250999))) (q (q (w 0x19fe09781628807 0x1dc229806d0979 0x16bc2d4851b0e0e 0x129c1a781d10fba) (w 0x46c064406d87e2 0x1a5e0cb849c897b 0x127234dc1e90ec9 0xf7413c469f833a)) (q (w 0x67432346a185ba 0x90c32b46a38332 0x102c32b46a58c9e 0x72433d46a78cba) (w 0x66424e46a9839e 0x59c11582768d57 0x6dc2e546ad80a6 0x36c1164709836a)))))) (q (q (q (q (q (w 0x100c26447858b4e 0xd74169838a8807 0x11f423f86548f27 0xbd414e84028f33) (w 0x122438684b10f3f 0x120403647ab867a 0x1dc3f4807880db 0x80201bc079006e)) (q (w 0x1c2a03bc1b3032a 0x7240ca81650f8e 0x80602985528393 0xe7a385c0530c45) (w 0x5cc225852f0ae6 0xfc405f848502d2 0x4b40f1821e82e7 0x55c3f8412d9036))) (q (q (w 0x78e110821d029a 0x534297c1db043d 0x8723d7c1e31036 0x113c0b9412d825a) (w 0x47c3b5416982d2 0x139a08fc4cf099a 0x53408a41738962 0xb0413e415782ae)) (q (w 0x11b4188427d8576 0xb06066854a8577 0x16ec33a860102ad 0x1ede24781728ed7) (w 0x9ca3bdc32b0ef5 0x92426947c78496 0x1f5e1a0875289a7 0x165a3eec0050b21)))) (q (q (q (w 0x5ca375c6eb000a 0xfbc21647e989e6 0xe5420583b68fd7 0x2bc1cf86188fe3) (w 0xfc41ce480d8152 0x20662538452902f 0x155240ec4f30ea9 0xc2a10bc2cd042e)) (q (w 0x5ca166c493049a 0xe541ce455583e2 0x71c25784da873b 0x13bc279868e838f) (w 0x1a4c27e86ee895f 0x13dc37844af895e 0x12be25786ed0d22 0x1e6094812b00f1))) (q (q (w 0xefa094c41509d1 0x4ae20a83d1049a 0x1d32299c533097d 0x71426d46ed85da) (w 0x208605882288ddf 0x1f72411c3450619 0x8fc41147dd8d1a 0x106407183c09047)) (q (w 0x1b1c00285d08833 0xdfc3d18266904b 0x93c02c831084cf 0x1e941c047a3892e) (w 0x1e963e484dc8703 0x7641f642c18582 0xfb627b8159029e 0xb32413c71309b5))))) (q (q (q (q (w 0x71410d42cd85da 0x12d42654829835a 0x20b61fd84ca9057 0x642417c0051041) (w 0x53c08a48318e26 0x142ce414f82b2 0xfac1cc41598dce 0x1e9c09b84248733)) (q (w 0x2413943eb8f6e 0xdec39884d68dcf 0x10de20d84368e63 0x1ede1fc83410e19) (w 0xeda419c29d0479 0x4aa150c2a30542 0xc2412c412b891e 0x126a151c015055a))) (q (q (w 0xc5c24d4309888e 0x20de1678390906b 0x1c6620584a70e31 0x1f1620584a70f89) (w 0x114a41cc42509c9 0x7fc217483b8e0e 0x1b20ffc3f108a6 0xab412e406d8092)) (q (w 0xfc42538782907b 0x18c01285528f07 0x18cc0cb86350402 0x20fe24887ac8403) (w 0x28431b819d0c65 0x1322100c2011083 0x206c10e484387ea 0x211602781dd0262)))) (q (q (q (w 0x4b60ef84910259 0x18c188800d0aa5 0x211e24b805705da 0xdd4141862505d1) (w 0xe4c1c782a7108e 0x53c2974849867a 0x212e2c381bd1036 0x1ebc422812d1091)) (q (w 0x67431b80a109fe 0x8042fc86410c66 0x18d40cb86328c6f 0x1ffa31bc6370c83) (w 0x10541f647ff892a 0x1443a743ed891a 0x18dc2c586428e9f 0x18f4100863b0632))) (q (q (w 0x80442386408403 0x158c1be42019082 0x155e2ab83028ac7 0x154a31bc8350c79) (w 0xc6c31e863b0f46 0x15c187463d862e 0x11fc31e849a8c83 0x18f417686368c7b)) (q (w 0x11fc24d463788fe 0x1302321c3170c7b 0x622260c34d094e 0x142c2d440e181c2) (w 0xcc40dd8191094e 0xa4e14980728a17 0x18fc0cb86370c69 0x13cc09642018402)))))))) (q (q (q (q (q (q (q (w 0x210627987ac8c6f 0xc42423c4fd1095 0x136a424c0570b4e 0x1c14389830302fe) (w 0x2136012822c82ff 0xc3c427c2ad04b5 0x13403148518622 0x215600f809310a7)) (q (w 0x162a42bc40b09b9 0x80431948598636 0x15ae2b584c48403 0x1c4c24d844309b5) (w 0x110c413485b8ac2 0x1bd63ec86f4904f 0x126a3ecc4430935 0xe5c1d5485d88fa))) (q (q (w 0x2186159842490bf 0xeda431c7a906f5 0x120440b48658ab6 0x5ec2164817872a) (w 0xbd20bdc40b0086 0x55c10c486785da 0x8e417a40998132 0xe3415c843082af)) (q (w 0x21ae16e844090d3 0x1f42051c0a30f5d 0xe541cf47af80b2 0x21be16e839090db) (w 0xe2a438c41d09d1 0x11fc34b487385ba 0x128a43bc64b10eb 0x11f424e48798332)))) (q (q (q (w 0x21f623d86aa90f7 0x1aaa1b6c2ed06d9 0xb3c1c646ab88fa 0xc6424f487f86ae) (w 0x106c1ae84e89103 0x221624983109107 0x13a23a6c4930e99 0x132a443c41b06de)) (q (w 0x100424384b1037e 0x222e23d849c9113 0xc42446c5110ae9 0xdca447c30f055a) (w 0xeda448c311055a 0x5418748938f92 0x95418648958616 0x225e159842684ab))) (q (q (w 0x132244cc0130621 0x3fa44dc23d053a 0xc5c251489d8046 0x1f5e24487d6913f) (w 0x110c24f48a185da 0x8660eb82189147 0x9da452c31b0945 0x121c42148a784a2)) (q (w 0x28427f838e9087 0x22ae23f849c9153 0x12723fcc7f9099d 0x6640e5845d0886) (w 0x22be0b28174915b 0x1102458c05500c5 0xbb40ab48b382ba 0x3ec099821e916b))))) (q (q (q (q (w 0x20ae1fa882a8267 0x1fda12ac05504a9 0x12dc19447f7890e 0xaa4274432986a6) (w 0x21dc33248b7854e 0xbd423684c88ccb 0x21de24482950532 0xdd245cc19710f5)) (q (w 0x72c0c148bb812e 0x51416484308307 0x22fe39984dc917b 0x812460c41f0871) (w 0xa9c13948c38122 0x231602a830d004a 0x1d2a463c31b0935 0x1e8c11148c98636))) (q (q (w 0x2336178830e9197 0x233e24b80570f81 0x9ea468c31b0c79 0x9403148d385ba) (w 0xbb446548d580a6 0x67c24e48cb8d2a 0x1d6a46cc47f11af 0x13bc26448db89f6)) (q (w 0x237624384b107ea 0x1fba46fc1df0311 0x1a7c33e48e188fa 0x122417a467d8142) (w 0x13c438648e3867a 0x3740c748e5867a 0x11fc33e806291cf 0x23a633280570c96)))) (q (q (q (w 0x125c005800d1091 0x199411188e90017 0x11fc33e88d491d3 0xc6434a82230cca) (w 0x88e32588e90d32 0xc5c18d88cb0d31 0x88e33282230d3a 0x126a332c28306e5)) (q (w 0x67c25142238446 0x1a6638283008cfb 0x88e325847f0445 0x13b234ec02b00c5) (w 0xb4c21b44ed8922 0x8b221bc4f504fe 0x124c186830f04ae 0x15060a385409197))) (q (q (w 0x962474c4950315 0x23ae1e083c30926 0x14d2376c4930dd9 0xb5400248ed872e) (w 0x7a441f48ef859e 0x4940d38114907f 0x22d2092c4cd0992 0x6ec3cd48b58916)) (q (w 0x22c1bf479b894e 0x15c18648f1858e 0x23b61e788ec91e7 0x10923a9c33b0ea5) (w 0x127a09cc139056e 0xc1215bc303088e 0xc1612188110ab6 0x39a2adc0570621)))))) (q (q (q (q (q (w 0x102c1dc43bd877a 0x1d7602c875c9023 0x23d623d81a10939 0x63a479c35911e5) (w 0x153247bc0db00a6 0x21c10248f980a6 0x1d463a88302840b 0x8fc126880f0c39)) (q (w 0x2c031480f8156 0x23f6002854c91f7 0x1eb247fc0950439 0x16d2480c415091a) (w 0x4ec0ad84310596 0x5fe0bf85609207 0x20423d2c7a50771 0x23aa408c0af0156))) (q (q (w 0x862475c3c3054a 0xcc41bc4219812a 0x5e40dd85c686f3 0x17ec24180a9015a) (w 0x241e0ef878a920b 0x24262fd84830939 0x77c0c480db0a99 0xac47c80629217)) (q (w 0xc6430a860d0142 0x17fc301849b062e 0x67c0cb819d0bee 0x23e62fd84831212) (w 0x206a484c8ab0bf5 0x52401c441d883a 0x243615383928073 0x180c00280a11152)))) (q (q (q (w 0x171c47181b3053a 0x133423684b30a9a 0x17ec31081ad0fe6 0x100a14ec33d0912) (w 0xdd417784b302ae 0x212c43b82a705d2 0x22a44228393025a 0x188405380a10146)) (q (w 0x4b627f833d0912 0x18bc24881df1081 0x2ac1dc88110812 0x1fb43a840ab815e) (w 0x62c02284730f2a 0xd1c24a83170312 0x4b43218614815f 0x65c2ff819d0c06))) (q (q (w 0x23e431585fb1212 0x22742a6412d85ee 0x1d460ae83d301ba 0x1dea3cac62111f9) (w 0x5e4406837d035a 0x15fc288856f0ad2 0x2a405685810af2 0x21221bec5fb08fe)) (q (w 0x2ac407861d01ba 0x20c24b839b06fa 0x185404e85b50596 0x15c01580630142) (w 0x1d221bec12d0c22 0x20a426e457f872e 0x160c2d681791206 0x16042bb857d0a22))))) (q (q (q (q (w 0x15fc30e80ab0816 0x2a4056837d0c32 0x7842ee834d08fe 0xac03180a10c2a) (w 0x184402b890b0c5e 0x17dc0ce8603025a 0x17ec0cb85ff033e 0x76c21340ab9212)) (q (w 0x63c0c482530766 0x15c24b80dd1092 0x185414e8178884f 0x1604288849b0636) (w 0x18bc213861d1022 0x17fc30180571216 0x67c0cb819d0bee 0x189c055860d1212))) (q (q (w 0x4b430880a9015a 0x10a2054c5fb08fe 0xfec21c84410552 0x29c0ed81d5022a) (w 0x35440d40ab8c42 0x1d44055821b0312 0x180c02b890b02ba 0x65c0ce85f70bfe)) (q (w 0x17ec31080a7033e 0x2a4484812d0c22 0x2ae31e85fa8153 0x18341ed837d0c31) (w 0x17dc23f849b0636 0x2a40ce8603033e 0x17ec48481970bfe 0xcfc3fc40ad8c4e)))) (q (q (q (w 0x4c43ca881b053b 0x18541ab80a106a2 0x18840538345015a 0x17fc02b819d0c06) (w 0x18442fd8909032e 0x1e1418740ad825a 0x184402b8497014e 0x2b43e0437d825a)) (q (w 0x65c2ff849700ae 0x17ec09686111212 0x4b44678610815b 0x17fc0cb8908884f) (w 0x109e2fd84270aff 0x65c2fb837d0bfd 0x2aa2c0c5fb033e 0x17dc1ee860d0636))) (q (q (w 0x2a42fd8909033e 0x180a054c62b015a 0xb641c980a10d3e 0xd5c1a88795067e) (w 0x2b421380a90c2a 0x11fc09686110c56 0x67445540a98bf6 0x1e52213c5fb015b)) (q (w 0x1e522dac33b066a 0xe3c1c9835105b2 0x16d409686110fce 0x18442c080a106ae) (w 0x109c3018909025a 0x16063d1854c884f 0x185418d860d05da 0x24240cb85ff084e))))))) (q (q (q (q (q (q (w 0x4b430885fb0156 0x65c2c085fe8157 0x17ec096861105da 0x171c2b48378884f) (w 0xb1405489050a62 0xd14213860d0636 0x2ac31382ed061e 0x65c2ff8057092e)) (q (w 0x2a609686110bf6 0x1272055c29f0809 0x2a62fd847f0152 0x18c3ca800b0501) (w 0xdf4050835706a2 0x17dc2ff860300ae 0x24240cf8197033a 0x4b430885fb014e))) (q (q (w 0x10a053c0a90c2a 0x15c44740a98f92 0xde610a8188853f 0x3406d837d80c6) (w 0xbb402b83110a9a 0x29c0968611092e 0x180a053c5fb0afe 0x29e2fd80a7015a)) (q (w 0x17ec05388d90bed 0x4b62798888814f 0x1e4a202c4ef1201 0x122c0ab442789ea) (w 0x153614b88768a63 0x1eba2b4c4871055 0x125c3ae457f892e 0x16d619c86248b03)))) (q (q (q (w 0x212203bc08700ed 0xa2421b45c7892e 0x10de241879a8513 0x1eaa257c4af0e51) (w 0x123c1f545dd89e2 0x4ce0a3813287d7 0x14ca051c4ff0145 0x11941e345338902)) (q (w 0x68410043c38786 0x142e241850a878f 0x125c18887910f09 0x153c2a282328bef) (w 0x151627887a68467 0x12140bb888d0741 0x153e248855482ef 0x3f22aac243076d))) (q (q (w 0x165a2fdc02301b6 0x1ac04045ff80aa 0x180e24087ee80d7 0x18361a683490d99) (w 0x18342f583470be9 0x184646386be8c1b 0x157a30ac8c70d79 0x23c2e2461990ba)) (q (w 0x22c2d845c58b66 0x1aba2d8c5c50112 0xe3a2e2c3170636 0x67c43d461d921a) (w 0x189639980428c43 0x189e00980170619 0x18ae004800d0619 0x18be249824d0f9d))))) (q (q (q (q (w 0x1aa635481990a19 0x2017c0a7005d 0x29c01b4001814e 0x14260538508806f) (w 0x412291c0a70a45 0x29c2924105814e 0x8c06d80fe814f 0x1ca619183728a4b)) (q (w 0xf02399c3391121 0x1d261cb80dd079e 0x46e091811b0875 0x1d461ca840b0f49) (w 0x182a3aec02700c5 0x21023c8c6d5000a 0x11bc3c4441d883a 0x1e4e05083928f13))) (q (q (w 0x11cc23483d50781 0x1e5605987b088d3 0x154313862b0e75 0x119c02b818c8f37) (w 0x96c18647a588ea 0x4440e047ab9196 0x3542ae47af820e 0x239a2aec1890d36)) (q (w 0x12543a447b1892a 0x1f3e34b86748f83 0x63a3f6c00d04b1 0x14c2a447f380ae) (w 0x2036455865a8ff3 0x10ba407c48d09c9 0x3141d5481187e2 0x20ae01682009053)))) (q (q (q (w 0x82424f88270a79 0x127e17688e28413 0x1c7a187c5a7061d 0x62229ec02b009e) (w 0x1c9c1014827809e 0x1c9e24583aa8407 0x128a37ac2430de9 0x5c44c48418632)) (q (w 0x1c142bb86f4908b 0x212600b825a8deb 0x1552425c40f014d 0x18942b0844b0aee) (w 0xd1c20582c506fe 0x115429c4315862a 0x14e62ac804288ab 0x16ac228857b0aa9))) (q (q (w 0x90c20580430a72 0x21de00f806288a3 0xd2e1a5841309ad 0x12fa209c2df0719) (w 0x9620d7c4ab035e 0x129c0214259802a 0x34c082851c9113 0x1f7c22e40d38822)) (q (w 0x104606480f8820b 0x1522069c0d309b9 0x20ac3fc80630046 0x1a3405081970cea) (w 0x1b54406865b033a 0x10c22583b88a3b 0x190c28e46758816 0xf1c251468d8cb6)))))) (q (q (q (q (q (w 0x1e8c2a446d5862e 0x126c18d86b905da 0x1f3c34686c70a3a 0x1f228ec65b08fe) (w 0x121c1d5407d8022 0xc8619085128a93 0x9c2076c0ed0a95 0x215a2a5c3d105ba)) (q (w 0x63232dc675100a 0x1a3623184a50dde 0x7540ed80b30229 0x1ae628e818d031e) (w 0x16ce04b809f0b65 0x1812363c1dd0439 0x12443d6883f03be 0x18140f446ef8a3a))) (q (q (w 0xec23e7c51d03be 0x1972263c487098e 0x198432a865f11ba 0x13ec27e86848fbf) (w 0x12440ef87e88ff3 0x201627f86da8fd3 0x203605a80b30315 0x223627984f10d09)) (q (w 0x201644688050d25 0x2236331854f0bc9 0x2ee05d81b902e1 0x5c624881df09cd) (w 0x6e632984fb0cb9 0x191c32484b102e1 0x11ac1d448918cc2 0x192427988909133)))) (q (q (q (w 0x100406248918cc2 0x76628e81d89197 0xa6a08ac51d0229 0x14740eb429b8a3a) (w 0x16fe28e85be83af 0x13aa283c51d0a0d 0x14740f444eb8a3a 0x161e28e858683d3)) (q (w 0x206a04dc51d0135 0x147434d481b8a3a 0x78e28e81e28d37 0x1208fc51d023d) (w 0x147432640058a3a 0x53e28e814e8c9b 0x211a1f6c51d07d9 0x147431b48478a3a))) (q (q (w 0x26628e80988c6f 0x492051c51d0145 0x147441f41258a3a 0x150628e8540907f) (w 0x862473c51d11dd 0x147441742198a3a 0x1e5628e8794905f 0x157220ec51d0839)) (q (w 0x1fd4303451d8a3a 0x23be00286088abb 0x23e601583dd11a5 0x76247ec0050c45) (w 0x240610e822102a2 0xf6406183f70759 0xc059855c875b 0x7c428e43f7816a))))) (q (q (q (q (w 0x11bc273455d809e 0x124402781f10e82 0x24160de85409207 0x178404a87631202) (w 0x87a3b1c4f30bfa 0x6f40ec89098a82 0x2842798901037e 0x86406181009203)) (q (w 0x8740ea85408433 0x1504297490b8442 0x14be48581bd1036 0x452438c1f310e1) (w 0xac07c41f383e6 0x243e0028594921b 0x132a350c02b0d41 0x102427449118802))) (q (q (w 0x21ae1ee886a9227 0x245611f88ed0d49 0x4523b4c0530ed1 0x18da48bc14b02aa) (w 0xa1c035463787ee 0x173a035c139084a 0x79c08a41398142 0xabc27141e783da)) (q (w 0x1eb4159837083db 0x7a428e437182e6 0x14761ee827689c7 0x11bc06e836f1071) (w 0x7c43a0873f1206 0x1e04300436f8922 0x181a2e7c0b50166 0x75408a4781800a)))) (q (q (q (w 0x1ec423985349073 0x75a48cc3d51207 0x23fe47f822102a2 0x6fc0de85410135) (w 0x20e204dc4ff11fe 0x8c07c483983b6 0xf64064491b81ae 0x209a48ec0f901fe)) (q (w 0xac38f491f83ce 0x23b41f487489243 0x26c3314749892a 0x26e04b809a9247) (w 0x248e04b86011245 0x2262481c3d31205 0x210c1ec83f5090e 0x2cc13285e69133))) (q (q (w 0xae41bf42658006 0x249e1688428924b 0x10c20f7c1ef0249 0x4dc1f447b38f66) (w 0x24643d884690312 0x1fb407f446981ba 0x2466061876e8fdb 0x24a60a580d701fd)) (q (w 0x10f2495c2e30725 0x13ec421492d883e 0xfd41ec83aa925f 0x1a841ee87669263) (w 0x8c2cb47678056 0xe4c45d838a9267 0x132413f82830532 0x5142dc48bb8806))))))))) (q (q (q (q (q (q (q (q (w 0x1f600a807c926b 0x1086210848d0a89 0xcfe19b833f11f9 0xecc15789170fd9) (w 0x3743d8890302d6 0x9ec152825c8a8b 0x13430347ed84ee 0x24de3ea822a9207)) (q (w 0x23e2225c44b10c9 0x219616e86a10536 0xdbe271810706dd 0x110249cc2d90725) (w 0x14c2c7493b85ae 0x1ee406a8860927b 0x118422d87f502e2 0x2c405980fa82e3))) (q (q (w 0xfa61f485348f73 0x14923fac1c5104d 0x452109c7690426 0x60a0a9c1530292) (w 0x24220c1c165032a 0x23fc0df81bd03ae 0x73c42b41d7812a 0x30c239893090c3)) (q (w 0x13c2ae836f0e82 0x112c180436f890e 0x90e20582430a72 0x112e05889310c51) (w 0x47a0c2c1850605 0x4b40ec411f825e 0x5ca273c4e7025b 0x14e625884e50566)))) (q (q (q (w 0x312000c0bb0001 0x25436340bb8242 0xea446583ae8abb 0xb4422046c7890e) (w 0x12cc0a78237105e 0x8023a0c3ab0752 0x17c2a2482f833e 0x1ee406e80ff0056)) (q (w 0x232e0b588e880bf 0x23fe3bc854101fd 0x1fdc2b4846b0e81 0xdc23a0c3f5090e) (w 0x4b439281730646 0x1de20b9c487091a 0x23fa246c60f0056 0x1e5601587798f2a))) (q (q (w 0x19d62bb87130ce9 0x242604a804f0261 0xc60398031005d 0x1b3c3a0c3d70e81) (w 0x163a498c6d70d62 0x69c474493f800a 0x22ba474c9170352 0x8dc2cd48af832e)) (q (w 0x166e1fd8114846f 0x11ac25a8419099e 0x47421c4941899a 0x7ac0f9494387f6) (w 0x7ce1e5885e83d7 0x16fa212c4250f59 0x11ac41441e783ce 0x1c2c03147ad8992))))) (q (q (q (q (w 0x251614c840290bf 0x702212c5390849 0x25142644947834e 0x212e206884a928b) (w 0x5940e5820302e9 0x240e02789028407 0x112a209c09f0825 0x11fc457444b816e)) (q (w 0x106624a8418915f 0x1efa187c497061d 0x13dc48347bf88fa 0x18de0be8636920f) (w 0x17da3cac3d50f29 0x248c31a45f782fa 0x212e1f1884a8c6b 0x1512346c46f0d19))) (q (q (w 0x654101454587a6 0x1aa60be86a88407 0x112a01bc085006d 0x1354354444b890e) (w 0x133c25a859a8d53 0xd3c430459b899a 0x12cc19b88ba9247 0x151415782589293)) (q (w 0x1d0a12cc7c111da 0x9413c454587ae 0x23b617982728e87 0xec4137816700c5) (w 0x1004265846b0ede 0x8740ea883909d6 0x239a137c4870442 0x69c0fa44cb86a6)))) (q (q (q (w 0xe3a0fac7af084a 0x20a21aac33706aa 0x1dbe1cb81f30242 0x2192128c2510455) (w 0x1054032494b812e 0x19605980b70c62 0x188a3a4c1370e91 0x8c114494d809a)) (q (w 0x254611c86c6929f 0x14e23d9c7b306fd 0xd1c346495383be 0x12c4333870c8d1b) (w 0x2cc0c746678912 0x13bc36d4955816a 0xf3437f495789f6 0x8ec1d84959872e))) (q (q (w 0x8824adc48907fe 0xf0208fc21d023e 0x8ac29a43e987d2 0x43c1f44535845e) (w 0xfa606e8495016e 0x1e223a4c7490f81 0x1f0623784750f3e 0x64a4aec2950479)) (q (w 0x4fc101495f82d6 0x71c069413f8362 0x60c0c0804b05fa 0xc5c388404b8396) (w 0xa34002822881a7 0x158449241818476 0x6c63cc88348307 0x80e19c834111f9)))))) (q (q (q (q (q (w 0x22a4349834f0bc9 0x21c10442fd868a 0x1272492c34f039e 0x1f2c0e049618f32) (w 0x8c26884ff0e3e 0x1d2411488331176 0x624237816b11c6 0x255423487b10b4e)) (q (w 0x37419e84950912 0x194c415870b0e3f 0x1d2617b84a30c7a 0xada08fc4ff023d) (w 0xade1a780490d52 0x4ca354c511115d 0x132447183cf074e 0xdd425982ef1292))) (q (q (w 0x22a408f861d1036 0x18d405084ff1067 0x1a8c0cb86010cc6 0x1be419e82010912) (w 0x18d40cb866c8c6b 0x13fc04d883292ab 0xcf435186490eea 0x8044aa85fd0ca6)) (q (w 0xbdc3a484a30df2 0x1429a47498912 0x18742da82d9051a 0x13ec19e88650726) (w 0x23a402f483387a6 0xf4c06e88331282 0x125427d833d0912 0x8b411488e29067)))) (q (q (q (w 0x250600288e9851a 0xe4c30e85b505b2 0x255627d833d0eb2 0x65c33186051065) (w 0x20ac4aa80a1033a 0x258e3a482f70e7a 0x211a4b2c8390b7d 0xf4c0ae866d00be)) (q (w 0x67441781970d0a 0xbdc4b186170e7a 0x20cc319405f8e92 0xadc49286470282) (w 0x27c2dc85fd05ee 0x25542e580970bc2 0x20ac41986a28283 0x194c4aa87750282))) (q (q (w 0x1d2402f85fd0cc2 0x8f4471405f85ee 0xade24381f28283 0x3823a4c82f0945) (w 0x254a070c81b041e 0x943e349258922 0x100e19c840292a7 0x122419c82ef05e9)) (q (w 0x1cfe027873e92cf 0x24724b4c02b0f2d 0x1dba4a7c2f5129e 0x6123b7c3f50796) (w 0x3342508449088e 0xd9c43841858336 0x6f42fe88fd022a 0xd9e0f28887037e))))) (q (q (q (q (w 0xd9c392833911f9 0x79424487b7110e 0x42c0fc41e58cba 0x76420e41f9820e) (w 0x6a423b4367837e 0x237433383990382 0x10141b8833905de 0x10f20d4c4b10912)) (q (w 0x133208ec3fb023a 0x12241b883390352 0xa9c08e41a98962 0x32c0228304823b) (w 0x6020c5c18b031a 0xc1642188990966 0x1ac21ccc0a112a9 0x220435844058632))) (q (q (w 0x11263d683d7083b 0x107c21e82d10839 0x107619c83410f22 0x112220fc8811261) (w 0x194c23f882f07ea 0x206c0a7841d037e 0xfd430b8489037a 0x107c329847f105e)) (q (w 0x194c30b882f08fe 0xec220ec39b0856 0x53c49640c5818a 0x1e9a20fc1bd1036) (w 0x106c248883f023a 0x17b409d8076823b 0x106c45b8887087a 0x1126388866c80ef)))) (q (q (q (w 0x1e422cdc81b0b35 0xc143d3c3390682 0x245c46081148f5b 0xfd423584b51232) (w 0x230440d44b587b2 0x1e64250483f82ba 0x193411544a1832e 0xbbc0d5832890e3)) (q (w 0x199c47e81ab8382 0x122433087b70e5a 0x1edc35f4887867a 0x72244cc5b5127e) (w 0x1a4c2ed85f50366 0x1a8447c823510e2 0x22644398955012e 0x1e6419e84a10632))) (q (q (w 0x138c3c044a1910e 0xe2a2edc7b70cce 0x1bac2fac37505b2 0x25c2da805b0bb6) (w 0x9722edc33d12aa 0x21c433d88330bf6 0x23e43c682350192 0xb741ee88730d42)) (q (w 0xcf417b84a10bb6 0x16d42fa87dc8943 0xbdc19e8955012e 0x1d9c11545db89aa) (w 0x1e342fac6a10192 0x176c3b3c2dd07ba 0x67444045db8c0a 0x109c34986bf0cc2))))))) (q (q (q (q (q (q (w 0x1a823c0c799067a 0xcf43c08873055a 0x1334236894e8f03 0x41c0a587af01aa) (w 0x4940c548718912 0x504233846d08ea 0x198c419868910e2 0x255404b82fd0e96)) (q (w 0x135419e848905ee 0x1a0418c847d0c0a 0x1e0413f86490d0e 0xbf625a83048317) (w 0xc644b382390d61 0x20bc1ff87910e7a 0x1b6c3d386530e1a 0x19b43888652896b))) (q (q (w 0x254c305473d924a 0x1cf418c86b10472 0x185c09684b5116e 0x182a25ac6850db6) (w 0x51c4b383a71236 0x1c941ff881b0f22 0x185c24487a70e1a 0x12d625a86850db6)) (q (w 0x1b6c34289250891 0x1c9605087008893 0x604146822d11c5 0x22a41a9864d0e7b) (w 0x20ce47283ff067a 0x122419e81ab0e59 0x1411482f48357 0x2524236854d051a)))) (q (q (q (w 0x122405088bb0726 0x28430e4871867a 0x22da44cc33d110f 0x22ee1ae838b128e) (w 0x122439288331289 0x3e2392c4b1067a 0x3240fa80df02c6 0x119c116809f0f5e)) (q (w 0xd842ee839300c2 0x12c44a286670e5a 0x17f2030c33d0912 0x1842ef86050392) (w 0xd8439681ad02fa 0xcf424484b1128a 0x1d942e7806082c7 0x1e6402d8163128e))) (q (q (w 0x199c39687c10726 0xcf424484b1128a 0xcf4443887080c3 0x7261cc868882c7) (w 0x10f20a0c46d0281 0x15340a041f58852 0x50619e8489128a 0x122425983a312cd)) (q (w 0xe8e146822c86c3 0x199c4a387af0849 0x109619e84890e5a 0x10822e7c0a1108d) (w 0x284432442186ba 0x1ebe41788aa8ecb 0x211a202c3170809 0x101442e47c1813a))))) (q (q (q (q (w 0x143422a878e9067 0x195222ac1d10092 0x1b3a286c85d0e92 0x143418b878f90f6) (w 0x21c6417865290cb 0x1436286831710ca 0x23f2432c3c70939 0x1ae220fc5fd083e)) (q (w 0x31437c85fd02ce 0x19241008489037e 0x1d6c3c4846308d6 0xe02062c3f51086) (w 0x16e432786a5003a 0x211c3e082d10106 0x1be42fe876f11fa 0xc5c1fa841f0572))) (q (q (w 0x1ea20b3c201105e 0x20c10d837b038a 0x1be42fe8847029e 0x129433083470402) (w 0x59c3fb85690eaa 0xcac18b83f50912 0x20bc06283410672 0xc5c184872e818b)) (q (w 0x20bc062864882cf 0x31636a850d113e 0xe06062841d0a19 0xf1c20ec8ab0ca5) (w 0x31606283810d0a 0x206c0ec842309d1 0x8042514381837e 0x1f3c29c441f862e)))) (q (q (q (w 0x1c2c0c444238922 0x1be409686ef026a 0x199c0de83f7022a 0x20bc0cd86610c92) (w 0x4d60d8841f113e 0xe062fe838111f9 0x1be447e82b30ddd 0x198432481bf0702)) (q (w 0xce41a0889f105e 0x131a09ac41f026a 0xce40028181045e 0xc5c3a443818682) (w 0xd240c286e0894b 0x17cc40081730cee 0x1a3c0ac81e5124a 0x107c18b82f70c52))) (q (q (w 0x6c43aa83ff018a 0x122425884cd0672 0x1daa0b9c4a5026a 0x1ed408884910596) (w 0x25409d816106e2 0x4b410e821b013a 0xbdc44f819b07ee 0x1d5420083ef062e)) (q (w 0x12c426683390656 0x4d420f81730912 0x128a088c0c50362 0x4443ee84231012) (w 0x1d541ff8401062e 0x122425884cd0672 0x4460d88135083e 0x66c10e83f70259)))))) (q (q (q (q (q (w 0x6c409a841f113e 0x129432481110106 0x44425286608223 0x53404e821e8223) (w 0x1a9c07180ae826b 0x15843d987050e26 0x16e429b82cb0286 0x17f441c881b026a)) (q (w 0x227c41786f90cba 0x6fc20f8347062e 0x206c09a85b8815f 0x172c2fe8839011e) (w 0x2bc44f882f0df2 0x314088841f037e 0x227c4178648815f 0x1144226824281c7))) (q (q (w 0x2be05780e2826b 0x71434689110b7d 0x1c4c18184db008a 0x111c32b85610e0a) (w 0x231c18a837f0886 0x5361a38317058a 0xe5c1e683ef0751 0x1ecc2c486a70866)) (q (w 0x14dc16581430ace 0x8e4137809d0b72 0x1be42fe814d0c9e 0x19741a383170912) (w 0x31444f882f0402 0x31605781110362 0x20c0f1855d0b61 0x20bc10085fd0df2)))) (q (q (q (w 0x38c05780c5113e 0x32c33a40af8daa 0x38e24a83be818b 0x2be05787af0ca5) (w 0x262088c82f0939 0x91439040998216 0x2642df4143881a 0x1bf40c3409983ba)) (q (w 0x2bc27e8648829b 0x227c41783c706ee 0x5ce3cc88c682c3 0x16e404e802910bd) (w 0xd1c44840298a6e 0x3943114185868a 0x136c02281c50312 0x158438287130606))) (q (q (w 0x231c1bf8443088e 0xf1c0cd8185062e 0x584417865d058a 0x61e44f82010df2) (w 0x13c0f381bf0131 0x23c04485b90bc2 0x195c0c385cb0bfa 0x1be40c28317026a)) (q (w 0x13cc33081610cba 0xf1c1bb80af0c92 0x227c100819b105e 0xe5c1e680e28133) (w 0xc0432b8409047e 0x110c223804309ae 0x158438287130936 0x20c46a862281c7))))) (q (q (q (q (w 0x26432780e30052 0x192432e84f30cc2 0x6c40b083170df2 0xf1c100819b030a) (w 0xddc057889f105e 0x2cc4b4860e8053 0x178c48180628133 0x173433480890056)) (q (w 0x23542c840af8106 0x22ca071c6810cc6 0xec214416189fa 0x24c01387bd0072) (w 0x36440d40398876 0x195a01dc21901fe 0x9ea049c64704b2 0x36611c802b07b6))) (q (q (w 0xc5c02483090605 0x197427e81d6830b 0x126a0c3c5e10bfa 0x6742e541bf8f32) (w 0x60c0b041e38122 0xfd40c286490e0a 0x65c014831707b2 0xdfa0c1c89f0332)) (q (w 0x231c16284470aae 0x1240c1865d062e 0x12644f81970362 0x60e21581870c91) (w 0x110c223817f06fd 0x1d8c46382c50cc2 0x65c0148317030e 0x65c0cc80490c92)))) (q (q (q (w 0x11fc47e4049913e 0xc1419c83410936 0x5740b084390552 0x5fe1fa83d909fa) (w 0xc5c0bf863d0c91 0x19720bfc1b10052 0x1a620c2c3170c7a 0xdfc3238561122a)) (q (w 0x231c162844708fe 0x97c0148317030a 0x5fe0bf80490362 0x53638287130299) (w 0x110c223855909b5 0xcac3ef81cf0936 0x10ac351891502ce 0xe6c12f83170976))) (q (q (w 0x24543514185833a 0x1c1418081e5833a 0xb14223837f0ac2 0x6140f3c65d118e) (w 0xa418b817f033a 0x6160d8825f113e 0x1bd40a680cb0fe9 0x16e40af8038829b)) (q (w 0x15841bf82b9058e 0xcac46e87df029a 0x794049825902ce 0xfd422586a30bc2) (w 0xbdc25d842b07b2 0x6741cd825f062e 0x6140bf819d03ce 0x227c01483170092)))))))) (q (q (q (q (q (q (q (w 0x172a01cc1b104be 0x61c34740498112 0x9c0ad803a8127 0x23c2e5403b879e) (w 0x4d432b803b0b72 0x19242fe87630cc2 0x1240c180930bc2 0xe401483170c86)) (q (w 0x227c01c81e30362 0xae411f858c8073 0xac1ed80d904ee 0x111c3cc864f0472) (w 0xa418b81970936 0x1f5a01dc039113e 0x1eec47e80450f0a 0x123411f82a50c8e))) (q (q (w 0xf6c15c896704ee 0xac0d880d90472 0xe401483170c9e 0xee18b863d0076) (w 0x188c044804d0bc1 0x193c01580630b96 0x179a024c083032e 0x2bc46a80070112)) (q (w 0x20c01580631206 0x24c31e864e8127 0x227c01c803b0092 0x198201cc029062e) (w 0x21e4324403b8ec6 0xa418b80d30076 0xee01c8349068e 0x1262f187e90bc9)))) (q (q (q (w 0x24e27983f703ad 0x13bc2f0854f0c8d 0x1243b885e0815f 0xe41a48345062e) (w 0x1dc444640498076 0x2be18b84ef015e 0x1dcc06e816b00d5 0x13c2768827031a)) (q (w 0x190c32381f10922 0x12c40248093015e 0xe41a483450052 0x11fc33040298076) (w 0xa4024c8350077 0x8da014c039068e 0x8e413a403988e2 0xf6c37f406b87b6))) (q (q (w 0x1b940cb84548127 0x2be33886570bde 0xac11c825104ed 0x59e4ac80b1029b) (w 0x97400280390fad 0x3644b38277054a 0xe611c84890056 0x604002822f0751)) (q (w 0x10e42da854d0552 0x12240ae84fd02c2 0x4844a3416187ea 0x1d540d4811d0702) (w 0x124427788dd06de 0x10ac22583f50912 0x5fe48f80a4823b 0x60e47f81d51195))))) (q (q (q (q (w 0x21ea0c2c0290f1d 0x19f432941879056 0x6a601484050c7e 0x193a0d8c82b1081) (w 0x6c641581b11156 0xffc45d81ab0fb9 0x1224472872d0cce 0x28c05741d7867a)) (q (w 0x153417488ef06aa 0x221c1c78393068a 0xc6430f833d0142 0x6c40d440af8d6a) (w 0x177423384248363 0x22ac31941e389e2 0xa420e41e58402 0x61c0f3c02910e2))) (q (q (w 0x7c4455865483e3 0x9c20f8c1e71056 0x1342100c27b001a 0x141ff895b0176) (w 0x9447382730496 0x8e44b384890c46 0xcf4298847108da 0x79c0f8882b1156)) (q (w 0x101424d40bb8362 0xa441986ce83cf 0x85440980f88433 0x235441c8211041e) (w 0x19b430580db0ed2 0x11f430b849d032e 0xa434286530d9e 0xaac139421d8056)))) (q (q (q (w 0x16c06d824b0032 0x19b429782f30c16 0x194c30b878f032e 0x8de01487a70056) (w 0x182c3b4821511a9 0x8dc24e81970cda 0x11f43298219043a 0x2ec01486cf0d0a)) (q (w 0x62c2ed84a0842b 0xe6430280290ff2 0x1fe41cc86050ece 0x85405d818b8052) (w 0x58c0a087008433 0x50619e84ff0142 0x50434388e10d01 0x50610a821905ee))) (q (q (w 0x13fc443872502c5 0x19fc2084163867a 0x36c3b487cb043b 0x198c04b809f0b22) (w 0x97c43d819701c6 0xbdc0b186870056 0x5040b181e30c92 0x86410a80bb05ee)) (q (w 0x5063f7866881c7 0x1a7a102c1b30409 0xa4367865308fa 0x1e04250421981c6) (w 0x21ec36f423789f6 0x9160cc88aa8487 0x91612286ab0ca9 0x946439883d0d41)))))) (q (q (q (q (q (w 0x96624e819d0c9d 0x17d2137c6b308fa 0xb74128878d0006 0x9bc27d833d07ba) (w 0x2ec17b81bf0632 0x18a0dfc21901c6 0x2b433042519266 0x86407181fb03c6)) (q (w 0x14f42f341e3837e 0x67435187690c9e 0x11f40e281cf093a 0x872137c85d0632) (w 0x62434e87cb013e 0x1a8c327802b0e16 0x67432e87510196 0x7ec03a834f093a))) (q (q (w 0x87618c847d09aa 0x1a8c327853d0bc1 0x9bc10e849d033a 0x87623e885d0632) (w 0x78c10e80ad0ca9 0x86407180bb037e 0xc1441f84ae81c7 0xe6c25d833d11b6)) (q (w 0x10ac22583f507b2 0x1eb441f881c837f 0x12240df86850db6 0x112c4ab83f507b2) (w 0x1dc33641bf8856 0x1b6c3d6811d0bae 0x7ec4ab83f505ee 0xbf44974077837e)))) (q (q (q (w 0x476215844b067a 0x1d5420d8943128d 0x47436d87ad00ee 0xfd44ab81bf03f6) (w 0x101203bc48907b2 0x12d422488b701b2 0x6fe01488050db6 0x75c0f1c8990e49)) (q (w 0x47c482821e83af 0x75c34980a10c62 0x1dc24481bf067a 0x1b6a0dfc029100a) (w 0x86630b8685025a 0x259c09983a70991 0xdd440d84b306c2 0x28444388a9023e))) (q (q (w 0x75c34986310136 0x20140df8219067a 0xa403b848905ee 0x26e1ed803880ef) (w 0x22ec0d580050e79 0xcf4244872d09e2 0x4ce472840107fe 0x2ec17b809b03cd)) (q (w 0x14ba0d5c47f01c6 0x19a430784ff0142 0x26c24d83190d02 0x21d405d80e305ee) (w 0x4720d5c1ab08fe 0x1a7c0d5411d89f6 0xa432981ab88fe 0x20140eb8660837f))))) (q (q (q (q (w 0x15520ebc11d0052 0x22a432441e78f92 0x193c18c8135068a 0xcf40d581d70cba) (w 0x38c04d81bf023a 0x126a0ebc2f70176 0xc642bb8555088a 0x7f443442198816)) (q (w 0x160c45e84a30b66 0xd3c1a2840b0432 0x117209ac319026a 0x126c221844503ce) (w 0xc6432e840b026a 0x7ec09986610c9e 0xbdc0d5809b03ae 0x38c0df811d067a))) (q (q (w 0x1dc432940e38176 0x13fc04d80ae826b 0x1a240e481631202 0xa436880bb05ee) (w 0x182057c0e30c3e 0x1a7c057406189e2 0x195c07186dd08fa 0x1dc405741ab81c6)) (q (w 0x6ac04d86b50632 0x195c07182f70176 0x674329409b81c6 0x2be0148215030a) (w 0x11a205dc82b0939 0x38e01583d50d5a 0x38c0c2c6350939 0x1844b183190d02)))) (q (q (q (w 0x62c0b186050c92 0x26c3cc802905ee 0xa320b1c1f1015e 0x10843db82370b6a) (w 0x26c26a806109e2 0x19411b418b815e 0x2bc04d84d500c2 0x196122816280c3)) (q (w 0x62c02f831904b1 0x7c404d87990052 0x7020c5c16303f6 0x12cc2fa84cd0226) (w 0x1a8415683750f1a 0x13ec439894b05ba 0x38a0d5c33d0912 0x191a071c3d507d2))) (q (q (w 0x1840d580e3030a 0x7ec032818b07aa 0xbdc3cc81f102c6 0x1da030c0af0136) (w 0x26c329805f09aa 0x4d2032c02900c2 0x10140d480650052 0xa4099805e80cb)) (q (w 0x78a03bc0610136 0xa402f807709e6 0x1840d8811d0136 0x9c3bc402980ca) (w 0x47c2a682e9037a 0x13fc05088870726 0x12a02fc33d0912 0x4fc45785af0a52))))))) (q (q (q (q (q (q (w 0x1c7a025c47f0d52 0x6cc0258669127a 0x1a0409986bf0ba6 0x183c32786bb00be) (w 0xbdc01483190d6e 0x19408e80eb076a 0x1841cb83cf1232 0x2542014c1b10136)) (q (w 0x26c1e68167072e 0x1d32014c02900c2 0x43408a404b80ae 0x12dc25c8419077e) (w 0x10541f6880f08d6 0x154202fc1df09ee 0xc6c35b82ed0f46 0x19633986c500c3))) (q (q (w 0x23cc24b87d50aa1 0x19cc02b880308ea 0x1ba436280650da6 0x1de23f865880cb) (w 0x126a04dc2ed0615 0x196032807780ee 0x15c031800b0aa1 0x8143ab84d8815f)) (q (w 0x25c2f885d9039e 0x1a2c0ce83e307ca 0x1b4a057c0af0142 0x1dc32c80af00c2) (w 0xf7405d40618ce6 0x2be22f830a80ef 0x18603280610d89 0xba2032c4f107d5)))) (q (q (q (w 0x43614182870b6a 0x43416e85311289 0x122417783370966 0x47e44a825a821b) (w 0xe2c1c7809f0219 0x2dc23b410d866e 0xd4408640b5816a 0x184a099c4ff021b)) (q (w 0x22ac32841358052 0x184c27f852f1056 0x4ce01480a10266 0x20da09fc56f0739) (w 0x1d842a5416386ae 0x140ac88ef0452 0x6162c9861282b3 0x23a20c5c4970ab5))) (q (q (w 0x23543f1833d0c3a 0x6a6050813309fe 0x2424098805706e9 0xe4c174829d1036) (w 0x4cc27f838f0c3a 0x173c0d480a10c6e 0xa40c240a38146 0x96a051c33d0146)) (q (w 0x127a098c2a5000a 0xb6c002828d0452 0x25542a682e88267 0xe3c30e83510266) (w 0x28427f833d0f26 0x61622c871c8267 0x2502057c459015d 0x4cc3f18163021a))))) (q (q (q (q (w 0xaea099c0a109fe 0x149c264416388c6 0x13120d4c163030a 0x1a120d5c4c30886) (w 0x193a0d8c681118e 0xd6405241bd918e 0x18c187807b03ee 0x4bc2a0815301ee)) (q (w 0x63c0b585930312 0xf207bc057092e 0x3dc2fd412f856a 0x125c0c7816b09d6) (w 0x8aa07bc0570312 0xe7a07bc0f70b26 0x16ac2b7857b01da 0x222420587c50b52))) (q (q (w 0x3b61f88481072a 0x6040a9c33b05e9 0x7062fd8534837f 0x30c108804102fd) (w 0x1da42fd852511aa 0x36413b87ed002e 0xac1ed8239029a 0x2cc05b83c4829b)) (q (w 0x5fe3098493049a 0x7261b4836311f9 0x1ee20ebc0290ca1 0x151c29141e382ba) (w 0x102c30441e7844e 0x42404c87950c52 0x7c612f81130006 0x81605b80b30791)))) (q (q (q (w 0xada10ac47f0bf9 0x122405a421987ea 0x164c30340b585da 0x66624e80030332) (w 0x81210ec19d0bf9 0x222c3164227849a 0xc2c8821d0052 0x2dc0588726843b)) (q (w 0x9163f7858e846f 0x15c467884f0621 0x98212cc2ed092e 0x1642120c2a10482) (w 0x11fc00185d10332 0xa320ccc21d0bfa 0x1bfa10ec36306d2 0x98605b80b107ae))) (q (q (w 0xcd419d82cf0519 0x1f82137c38f0722 0xd4c14682758676 0x9be27c826f06ba) (w 0x157c07c813b0f05 0x24c01581f10c52 0x714445882f0132 0x2dc05980b1101a)) (q (w 0xa431683f70c62 0x181c0cc85930c26 0x2432049c25f0006 0x3b43e285f90276) (w 0x3b605980b107e2 0xd3c2ef890304c9 0x1ebc04c862901da 0x184c12f80290c5a)))))) (q (q (q (q (q (w 0x18c400186070b26 0xec204cc19907ee 0x98411c81570156 0x116423380990c36) (w 0x2dc05881090126 0x181c2c986130052 0x184c23f82450006 0xc43a86070b26)) (q (w 0x28413740938bfa 0xc6c10a849a8133 0x5a40dd85c88157 0x154c2af8607032e) (w 0x1e544ac804b0c46 0x24c2e8861f05da 0xc08483170332 0x2ac30781130162))) (q (q (w 0x87444b404b8c5a 0x187c11a8227059a 0xc18b80930ba2 0xacc16640ed821e) (w 0x2284146810f844e 0x174404989670c3e 0x10ac025802901da 0x12e055860f0006)) (q (w 0x1822076c7d90e61 0x2ac307810f0126 0x43e00180290ba2 0x44e30388750c45) (w 0xa3425980b5092e 0x2ac30788a1021e 0x2ae00180290ba2 0x18b423d804b0935)))) (q (q (q (w 0xcd41c7404b8156 0x1f942c740ab86a2 0x181c30f80e3016b 0x18b441581970126) (w 0x10ac24e80030052 0x188c23f804b0c2e 0x9bc05a40e38006 0xcec19a828c816b)) (q (w 0x185c05080b4821f 0xc014862d0096 0x157a025c0e30332 0x181a05ac5530c42) (w 0x188c23f85930d2e 0x12e001804b0ba2 0x163a071c0510ef9 0x11fc3114157918e))) (q (q (w 0x20ac4454169893a 0x62e0c5860683e3 0x8ac0b48623032e 0x89e025821d845a) (w 0x122c1ed80290a0d 0x13e40b84245845e 0x129c1a7817a82e3 0x14f42f381710b2e)) (q (w 0x67418b87dd0f22 0x21d4303849d0936 0x9dc15c83d50c12 0x16541f8802b04e6) (w 0x157c24282f50912 0x8ac114842b048a 0x24fc1138825045a 0x12c14082850516))))) (q (q (q (q (w 0xd0a0b8c8d90aa6 0xa2c11388250052 0x5c40258281050a 0x10b40ef891282f7) (w 0x165c0ce85890fba 0x1c6424e86070b42 0x157c1f888750356 0xae41c1838707b6)) (q (w 0x6ec015827304ee 0x238c2ca80070906 0x8b4115822902f6 0xcac46c8553127e) (w 0xa2c140828502e2 0xac13b41718096 0x8a40b8860907aa 0xa14145893f0456))) (q (q (w 0x23642a9804b0502 0x162c2ca41718c46 0x5c40bdc0290632 0xa141408227104a) (w 0x23da122c04b0516 0x2252132c46108b2 0xd4444a426f86ae 0xa860508734853b)) (q (w 0x11c42328895045d 0xaae02985d08553 0x1742156c19d0ca1 0x1ce41dd42b58046) (w 0x114a15bc51f0aee 0xd9437542bb889e 0x6040a986ea859b 0x122c176835706a2)))) (q (q (q (w 0xee01d849c82a7 0x165c0cb87a30cf5 0xb6e01d82ed0cc2 0x233c0a988d10db5) (w 0x19ec0cb803a82a7 0xb6c35f866102a6 0xabc159830c8077 0x124c12987cc82a7)) (q (w 0xb6e01d80c6855f 0x46a0bbc39502ed 0x90a174c107080e 0xcec49c403b8076) (w 0xbf60cb86608487 0x165a180c0a104a1 0xc6c35f83038f46 0x1a4c18086db0c7a))) (q (q (w 0xbb402b8661033a 0xb6c01d82fd0cf6 0xa444586f08077 0xc0623d888085b7) (w 0xc1601d82db0d99 0xc26182819d0cc1 0x1b6a185c47b1069 0x91c12840498092)) (q (w 0x1b3402480a105fa 0xc1418486930076 0xec02486cc848f 0x1b3441582da8093) (w 0xee01d82470092 0x1260db808d0415 0x2332046c0bf02ed 0xaec0bc40bf86a2)))))))))) (q (q (w 0x15d42b985110b42 0x5de1f8848310da 0x152a0bcc15d01f5 0xbb418141b7849a) (w 0x29416882cc8417 0x93c31387430eda 0xf742ff85970d3a 0x4040ae815f0056)) (q (w 0x57e1ee802b01fa 0xc8c16882d70dd5 0x1b7a123c2f504e6 0x91c1188239011a) (w 0x594186831108b2 0x19ec2cb8661049e 0x17fc3a686e50416 0x8d85da))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,419247152002633912475250924964772682375174),(2,119860593524871),(3,1097756),(5,118209782030471),(20,2072663),(22,15099961385),(23,386578382959305069783817540949021254983697),(24,386578382959305066761281567925472439017489),(27,389300641935232441916208542080267184160785),(28,76473118415829319271653545),(29,17047003262),(33,14093884496544566927454),(36,96718677547953526690521105),(37,1335409),(47,631423777865825845540898136226),(48,7181353014),(50,631425893449107672498691563726),(53,8449545644995675234440),(54,2576175538829464527169595507990557),(59,1085495618402066548),(60,86441664311034065799340054),(62,8191250673024489439367),(63,8191223667919399600270),(70,628946385670610211051986681897),(73,1335399),(76,1148541613528064163),(77,135254830145734),(81,139103321989303),(83,262470492037476332793191841836),(84,13245334269153927553118),(85,1153045214363574432),(86,532533),(87,134705074331846),(90,125355600953397),(93,15100870772),(94,1085493419378811016),(95,1108009218089869462),(98,15237762775848433016926),(99,15302197413),(100,15302230181),(105,53332152868917),(108,125908041670825),(112,626455997522892332621903347847),(113,123709488152735),(115,8486470663287281696936),(116,1035927981531652230),(118,38387453493361539474456608),(123,7932996268638147518630),(130,945894393560868001294238400574),(134,1153060607929049303),(135,123709890871459),(136,11275239477),(137,1491078),(138,102266259734690),(141,8892402627796626940069),(142,1139543212245655721),(143,609136020754357694537387278535),(146,633901773896676362166604251298),(148,9445881516150925017278),(149,9408924972110828986569),(150,9408979014204631015586),(151,1004398385019617423),(152,8486484173537817460935),(153,139103322169537),(154,16980295843),(156,123705863176220),(159,15385107034411081965636),(160,900819988817567798),(161,13208377720165559361615),(166,69219268278163375589236898),(167,1085473625552068770),(169,131406069620886),(171,109960156315745),(172,4564081967666118052877509807964262),(175,628946386002714690510556266622),(176,76473450466229844358733993),(177,138003139313814),(179,1044962122512539817),(180,1097784),(184,8993513544),(185,15301615689),(187,37783101291044111051563044),(188,8892375584755768672420),(189,8993300553),(191,1044962120633180246),(192,125908712800453),(193,70126220802705890685010056),(194,1153060609405583580),(195,15100870757),(196,104465886920854),(197,968389381894225974),(200,1720444885033271358),(204,1573027),(212,77380587570808036982833302),(213,1711436585126035516),(215,14020088509751603191861),(216,1008916280579620928),(219,8892371098751414640836),(220,1157564199972110388),(222,109958948200500),(223,73752924618707915652055245),(224,8560329682331811217570),(227,1720444882952659003),(228,1148540514956050484),(235,16980295732),(236,1148524020670759074),(240,106113543618696),(241,1085495066498506915),(242,1376296),(243,2150148367250544283765036835766278),(244,1148522920622260386),(245,1148522919883980959),(246,77380661420849020725223623),(247,5192928284428645734132113135296674),(248,15100870781),(249,9003096605238333579428),(250,5192925804921273132636621099106478),(252,1144019320927789214),(255,7708226811039982178460665895198777),(256,1044949476249731207),(257,139103053660212),(258,1071983719337214115),(260,314465182982167258647262265376),(261,1144032516342472830),(262,105565398425664),(265,9482671395115413872775),(266,1335413),(267,2271892346101135253292025345753104),(268,1139543212379906212),(270,14429732998),(273,67),(275,14429503601),(276,13221773446),(277,13355991174),(278,14161297542),(279,1859718),(281,262470492037476336092465086468),(283,129757943210147),(286,125358017413317),(288,886464203846011356751562612804),(289,1153054010859167904),(290,1097841),(298,122060220784775),(300,1035946125218472070),(301,1035941177416278150),(302,1035945575865442438),(304,132506520723619),(306,134702456709255),(307,240188780625112002195844497416),(311,9076811512392852299911),(314,1153045213423935648),(318,123314603042287727034376258),(320,13758644358),(322,13892862086),(324,77078319244940828349309135),(325,14698168454),(326,119860593524899),(329,85837127740363342447116317),(333,9445746390018014355616),(334,9076811514592211124359),(335,1108003719927685303),(336,1148541614937571521),(337,122608969900183),(340,15235530967),(341,117660026331222),(342,117653516066873),(343,1040455223410835663),(346,117659086692438),(347,1337625718875947046),(352,314470019239010186554421731369),(372,628946386297930153534623686821),(384,68725315805240),(389,8389402711),(390,122060220711062),(393,1013428127551529110),(400,124825870961239459784966194),(404,9408852908469007302810),(415,1139534415615606836),(421,14093884496543895789647),(435,77078356160951919358484642),(438,17114521759),(444,9482495749231247368342),(446,9482495749231247278216),(462,13134604257418516668484),(465,981900731069595782),(470,1085493417432424617),(473,1071984270166614182),(478,8597151127729539006632),(481,1071984270166769830),(483,11274821689),(496,569521335144933125875760955528),(499,1135037413527748780),(513,633901773896676373164203925708),(514,123158724812887),(521,1013431976714641553),(531,1148550411231920335),(532,1144045712428351662),(539,14020097521897922011165),(543,9445818464106941382829),(553,14020088513050473963580),(555,15385134060406556999730),(564,76775645023126360302100630),(591,139103322169540),(606,15302271141),(608,38388006895680449608409117),(613,9408852910117603582087),(615,1153060608667254972),(617,1148536116574019785),(625,9408663730893022838934),(627,5192928284428645743144262272819362),(628,1153061708313116862),(629,105015844151461),(644,1842030525603495980),(645,38388006895683748747452445),(647,1013432525395492894),(648,3547445),(649,15237560107816880586802),(650,3547409),(651,3547421),(653,3547423),(654,8892235975917911220360),(656,14942340130748496445506),(658,1044935730676441223),(661,3416373),(662,19647332203720035019259933),(664,125908847050953),(665,114861087508179586625601596),(667,106389641527148872540094481),(668,9445881522749001294014),(670,1013420429359259807),(672,869296994543542434),(673,3547457),(674,76473561187226685007274180),(676,9335115478367811158180),(687,15301918820),(689,14056855885013754445856),(693,2535588435190149223542019976560672),(695,3416421),(696,3449189),(699,3383655),(701,3449191),(702,3481959),(703,118210789040263),(704,968374537145360519),(707,77380144655277889642840224),(708,3481969),(709,1024088),(711,13422870600),(712,12885999680),(713,14429905059),(714,16912531580),(715,17046749310),(717,633901773675301922483341738146),(718,16107225200),(722,38387564200847578690469936),(723,116010759012502),(730,1153060609002791112),(731,9664774160),(738,117661166739545),(739,118210789040294),(744,14362394710),(755,10604298270),(763,968382783818113174),(765,1044935730206638215),(769,68726255444041),(771,12214911030),(772,15436136550),(773,15033483360),(774,1144031963700273247),(776,1144024264971550817),(778,1135017065582592097),(780,15301918808),(785,1097780),(786,2576168111189302646921681460396064),(787,122060220457095),(789,122060220211335),(791,1040455223679312073),(796,4686035992508094652447),(798,720949),(800,1108007568553951415),(801,6510272565),(806,1148541615004549255),(813,945894395627069980082441085022),(818,9371954918370355814558),(826,15237582624166085640230),(830,5906014249),(843,7785078837),(845,9408663734191759048854),(846,110512261300374),(847,7785160757),(848,1085491218744918185),(849,12214345785),(850,1035937871297044532),(851,1080990362929848372),(867,9335097462319832662184),(883,7674750867053080666247),(886,127008023060630),(889,96716463916146683877253149),(891,1008923976489705526),(892,12214280233),(893,14093884498192558907423),(896,9408852908468268966048),(897,1607847196626649136),(899,3416445),(900,8389140541),(901,12282159156),(902,1153061709319864540),(903,1148539965200285846),(904,5906030645),(905,3383679),(906,3137917),(907,314474553190408551085338230815),(909,1067421288924741684),(912,1612349146651205702),(913,8389328952),(916,9371954918371362455710),(917,675614717339238430),(921,42208120924935010239861917906332008598),(923,675609219109912606),(925,64987179143083960426365063),(927,140200014823583),(928,633901773564567404400195633314),(929,1044949476249747591),(930,73753182891143743537709225),(931,63778184683576),(933,63777580441653),(934,1040449725517078678),(935,1108009217821393055),(936,38387564200851427920691238),(937,1099002018231066825),(940,9445818456959310438560),(942,92919471194257),(943,9445818439365111021737),(944,118210990497954),(946,9445818456958035304617),(948,104465886945415),(952,5906112565),(954,88517129011252),(955,963858837386477632),(957,1153060605445120093),(959,64987179071021967939264551),(962,950360138031841430),(963,42374010718411283269738077724578283656),(964,1153060608667254963),(965,9445818439365110866080),(969,1153045214430625985),(971,8892235973167320187016),(972,1867893),(973,999917328266281095),(974,106389051217826614903808017),(975,5192923331761572848966106965835986),(976,3449161),(977,968389382095954055),(978,118211661512887),(981,67103316016415099577352326),(983,1376309),(984,1040432131183288470),(987,1153061709319905485),(991,14020088513050473963612),(993,864759852227338293),(995,7674777890300112208007),(997,1144019871287582878),(1000,135254360244374),(1001,1099004217925451981),(1002,1107994922022486151),(1005,11208491143),(1006,981897982156210240),(1010,8389320777),(1011,9445818456958974943392),(1013,1657454962584436816),(1015,7785341001),(1016,13208440776058035019846),(1017,1108003718115508390),(1019,9445872513900143747260),(1021,1013430327111630998),(1022,8892371100950437871782),(1023,1040432131183132807),(1025,1148541614467727510),(1027,13577375657532561612848),(1029,14130498728526183006240),(1032,13577366650333441073200),(1034,109959552098356),(1035,13134644792563942072388),(1036,14020097521898996146236),(1037,1139516821281816738),(1038,9408979022453853921468),(1039,16912154676),(1040,13221798022),(1041,118207567093831),(1042,981902380337037398),(1044,73753182904656193364787368),(1045,15100870713),(1046,77380587633871627650302125),(1047,11274756149),(1048,1860056473481756734),(1050,7785422935),(1052,869299743725289634),(1053,15385147574504980783164),(1057,9445872513900143747292),(1058,1108003719927357575),(1059,9335137974922383736992),(1060,1035941177416278183),(1061,279808000370424893023302664236),(1062,116011966939273),(1064,74357424376962982666748038),(1065,87971601645703),(1066,10671497351),(1067,14093884491596093440062),(1068,8389402697),(1069,1589840493759103038),(1072,115457101755155197461012511),(1073,314473645795076575262272897056),(1074,11275239489),(1075,134155184300228),(1077,77380144848953015792959657),(1078,13134604257418516668452),(1079,9445818456959444656288),(1081,9445818456959444811977),(1082,450613),(1083,87970997739655),(1085,827448),(1086,8389140535),(1087,8302025743298712903840),(1089,9445881516150522241214),(1090,1040449725517054102),(1092,14093884498193834369118),(1093,1024056),(1095,1108003719927685270),(1097,1724939137335443526),(1098,1108007568553951367),(1101,633901773896676366566597132485),(1102,1044931881915957383),(1104,139102650998985),(1105,8255111224),(1106,6510157880),(1107,8560329692229227577479),(1109,458805),(1110,14093884491596093202487),(1112,118208238518407),(1114,125908847091913),(1116,6778445877),(1118,13577312605486161862673),(1119,314470019017617729175188652064),(1121,96717644530288698296041501),(1122,7933032307332180639879),(1123,7785422921),(1124,522470887988322357),(1127,14899929271),(1128,6510157877),(1129,8892375602350102446216),(1130,110513200824455),(1131,7785062441),(1132,434217),(1135,1148524020133838998),(1136,6778708041),(1139,1013429776953188487),(1141,589329584920792349826102902918),(1142,995409880348672136),(1144,106389051217824415410806801),(1146,8389140521),(1148,1085491218744901801),(1149,968374535937245319),(1150,119860593524788),(1151,8560158547195238596744),(1153,10671546422),(1155,9408924951217222000800),(1157,77378373745326065670439072),(1159,1135026966690889852),(1165,792729753027379335),(1166,8892123371631763832968),(1168,1013420428419653782),(1169,115457101755155196991250463),(1170,9445881522746383933623),(1171,76775681952659249403863214),(1172,8892375574860163776647),(1173,9445818456959310102673),(1175,9335178533710396661980),(1178,648580473110822961),(1179,1107994922022486178),(1181,77380144848956864352297136),(1182,109963444936776),(1183,981897982156275784),(1186,633901773896676373164203933905),(1190,10671546420),(1198,125358352957637),(1199,9076653871010919268502),(1200,1867832),(1202,8523265057398753345686),(1203,16980336836),(1204,1085478024068276390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506352,get4 s2506352 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506352 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66c04680250b2d 0x82c33d815f0c8a 0xc6c18b86bf0d9a 0x24ea046c3770076) (w 0x1a94390415f87fa 0x195c11d82350caa 0x91e01286228417 0x94613f82870685)) (q (w 0xc8c153829711f9 0x1bec38a87be8577 0x1bc41d42cd894e 0x129c37d806d0b52) (w 0x1be04f892a80db 0xbd216dc0550c45 0x1442f042fd8682 0x6340e287508607))) (q (q (w 0x171c1a284750196 0x63602b830d0622 0xb4e16982d911f9 0x32216cc1d7103d) (w 0x3fc07e823902a2 0x188c00a801304ee 0x193c015877500c6 0xc161bb81fb0632)) (q (w 0x197a184c0d90ca9 0xb240f3430f9116 0x16e40d282bf07e6 0x56c2a08431085e) (w 0x56e32c85fd0276 0xfcc403811910d9 0x95c2bf411988fa 0x9343f88656834b)))) (q (q (q (w 0x7544af41e7847e 0xc5c40f42bf892e 0xc5640581908593 0x6fe24581bf11f9) (w 0x188c12b82db0621 0xd2617683378926 0x127418d802d0ca5 0x1c6c23d86330936)) (q (w 0x1c3a016c42b0736 0x229432941c98392 0x742dc82e306ab 0x2e417482b701e2) (w 0x1be41d58829019a 0x233c154823f0c8e 0xd2432b848b061a 0xb6c0e4802d0c66))) (q (q (w 0x8e432782ed0476 0x3c6452864e803b 0xeac41482e705d1 0x15fc47d8473013a) (w 0x68437c80e70c92 0xd44329862301e2 0xb6c0e4802d003a 0x8ec1a4848b05da)) (q (w 0x60431982390c9e 0xa9c098830c803b 0x11941d588290236 0xb6c016888f02a6) (w 0x122c176801d050e 0x8e4327823b0692 0xb612a8622803b 0x39e187811d06a9))))) (q (q (q (q (w 0x96442280f70a49 0x3de17684970bee 0x8e400e80e70c9d 0x1eac313889c81cf) (w 0xd4442c86528237 0x5740b0811b0cbe 0x3dc07386a30c92 0x8e432783490bfa)) (q (w 0x39e0c082db003a 0x4ec04886a30411 0x58421d85cb0c92 0x7442c5865f0e36) (w 0x191c32985e10636 0xd141ab836b054e 0x223c0a9802d092e 0xb6c0e4866101ce))) (q (q (w 0x8ec215839b05da 0x7600e82390c9e 0xc32016c8590c9d 0x75c15d809185b6) (w 0x123c04d40e7854a 0x39e07382028137 0xd0a07bc4970c81 0x4761bb811b852e)) (q (w 0x18cc0a9c6f90939 0x17f4127828a82c3 0x193c04880e7023a 0xaec18b831b0ca2) (w 0xc640488650823b 0x23f415282cf0c9e 0x194c14b82bb066a 0x39c32f858b023a)))) (q (q (q (w 0xe740a287028123 0x19542dc848107e2 0x24415c853105be 0x1a8c132817081cf) (w 0x8c417a849d1056 0x11ec048825f01ce 0x1944132825881cf 0xc6441586a305ea)) (q (w 0x476327849b093a 0x1a8c385809f0eb9 0x1c4c08241719056 0x224a082c40b0aee) (w 0x8fc24e88ad088a 0x3dc18686470d46 0x194330840b05b6 0x10ac177828706a2))) (q (q (w 0x2512032c1d7076a 0xa1c1728505116a 0x24403284b30506 0x1960eb842b03f6) (w 0x89a07bc8cf0d45 0x82617686a30f46 0xc6c328864f093a 0x89e23d858b062e)) (q (w 0xd141a683030619 0xa0e1ea827884ab 0x18ca143c2cb0f39 0xb04065813b01fe) (w 0x197435387510b4a 0x197a154c6570572 0xe8427e856d1062 0x2e406481230872)))))) (q (q (q (q (q (w 0xe5449481010852 0x57433086550cae 0x54c3198063014a 0x17840e882a905c2) (w 0x188c47e835106ca 0x8d4136826b0f32 0xbd433086470462 0xa9c22c848f092e)) (q (w 0x1d341868311068a 0x24445a82db0caa 0x56c324410185da 0x1fc405c820901f2) (w 0x15ec2c483a1093a 0x32c06780d10ade 0x1d442d485ab0b5a 0xf7432e86a710ae))) (q (q (w 0x40413982790462 0xe543cc82f70056 0x6f4067c6550cae 0x3463cc81d1060e) (w 0x1d32091c3dd02c1 0x206c3a0415b85b6 0xdac47e41bd89fa 0x1a9c330420986ca)) (q (w 0x75c04888b484d7 0x123c096853884db 0xd3404480ec825b 0x13cc24784e681db) (w 0x192409981d6854f 0x8e412382728553 0x9b613681d70492 0x22d2096c4f30259)))) (q (q (q (w 0x9b613681d70406 0x75c1a280f70939 0x194a15bc26d0f32 0x1424218809704fa) (w 0x12b42f080570d3a 0x1a8c1e381cd03fa 0x137426b81c710c2 0x160c2d68119093a)) (q (w 0x15e42bb857d0ade 0x192c12681e70cae 0x1e6432a81d70cb2 0x195a08cc2b704da) (w 0xf1c02b8469031a 0x1354215826d0caa 0x63624e81d7092e 0x46608c826d0f32))) (q (q (w 0x4640e3c6a30939 0x71a08cc26d0f32 0x9340c6826d0f32 0x1e640eb81190d4e) (w 0x71a08cc42b04da 0x9b43cc81d700ae 0xbb445081c8831b 0x464330818d03ae)) (q (w 0x63617681d68233 0xaa20e3c8a103ad 0x82418641cd8232 0xa0c06741e780a2) (w 0x12740cd86330056 0x4040f385e103a2 0x194c136879904aa 0x19842fe8761039a))))) (q (q (q (q (w 0x6340eb88fd09a6 0x191c24b829e8337 0x6340eb88fd0336 0x12cc24484028337) (w 0x71c136842b0336 0x34416086328337 0xc4424b864703a2 0xb6c32b86a7061a)) (q (w 0x9b432a81d702b6 0x19841a6818d0856 0x464324819b09e6 0x188a0c6c1cd0ca6) (w 0x75c0c6819b849e 0x14412381e0831b 0x178408c864903ae 0x9fc3324119831a))) (q (q (w 0x66e0cd81d6831b 0x18ca0e3c6a30945 0x48a0e6c153019e 0x40431187430f46) (w 0x9b43cc81d705da 0x4660cd81190cba 0x48e08c81730c9d 0x63c0d487b11091)) (q (w 0x127441586a300ae 0x23f41fc81850f12 0x4cc19f810d0c92 0x46409186530372) (w 0x436215879903ae 0x48e0fd87750fb5 0x207a0c2c8590cbd 0x344330419b8232)))) (q (q (q (w 0x21141a2806b091e 0xbb43cd806b8202 0x3c0cd83170ca2 0x1f6c04a85e1002e) (w 0x37c06d86470246 0x19d42b0400f8046 0x197433083450a6e 0x75c27e84f30c4e)) (q (w 0x193c18d858b0cbe 0x20c04e85b9001e 0x37c32b80cb0fb6 0x123c135400f8246) (w 0xbb40b188450fee 0x126c22287990772 0x5c06585610aee 0x189a065c6570026))) (q (q (w 0x193c06588f1068a 0x207c2fe81191036 0x35c3ed809d0b72 0xb64091800f01be) (w 0x4c01181e0801f 0x189c176806a8027 0xc5c18d86510c9e 0x8c00985e1001e)) (q (w 0x36c323801701be 0x75c164400f8246 0xb62035c6510027 0xa82065c0231162) (w 0x1b2068c7010996 0xcac0688661069e 0x35e1a782cc80db 0x1984068809111d9))))))) (q (q (q (q (q (q (w 0xf6c32a806d01ae 0x1e5c32e80cb060a 0x75c32f800f0c9e 0x25342f080150ca2) (w 0x194c031870b0c8e 0x8c2e588b100d6 0xe44048838e80db 0x197c3f2806c8123)) (q (w 0x8c458865103ae 0x4e17b801280db 0x80c17a81811135 0x1224176836906c6) (w 0x197c279870f0962 0xbb4188824f005a 0x7ec3ba8055091e 0x7ec3ba806b00da))) (q (q (w 0x744323402d80da 0x4ec035c2bf0b4a 0x1502065c0ff11fe 0x1ae2fe813b00d6) (w 0x1e8c41c80c307bd 0xf6c06740d18ed2 0x22fc18d864f049e 0x3e4068864703a2)) (q (w 0xb2c20580cb00d6 0xcdc32b85fd0856 0x4c328805505da 0x198404a85e1069a) (w 0x1dd404e85b9005a 0x3c036808303f6 0x30c0b940138046 0x1e5c48e80f90c9e)))) (q (q (q (w 0x8c009865d02ba 0x1b40fd8775001e 0x4e12b8884801f 0x11ec2f081d10399) (w 0x8e411a86610412 0xc34139848f068a 0x56c02a81010622 0x1e8c1278647004a)) (q (w 0x193c17681190cbe 0x1ae0158160805b 0x20ac1ab81bf12c1 0x8c006862b0ff6) (w 0x1b6176862300aa 0xd340e8885b06f5 0x172c0e480890cc2 0xbb42c5865f0682))) (q (q (w 0x18ac31140cb8656 0x33e2f0820306d6 0x1ac32740d1830a 0x33c32f847b01a2) (w 0x18cc23d815280d7 0x193c08c802b0cbe 0xb6c03580cb0636 0xb4311406b8c8e)) (q (w 0xbd41188266819f 0x22c03580d788b2 0x15fc1888345058e 0x7c006862b0b72) (w 0x33c18d801b05da 0x1b4329401f8c46 0x23c06b401f803e 0x16e41888255058e))))) (q (q (q (q (w 0x172c3118855001a 0x194c067831b01a2 0x7c2f0873700da 0xb6c00d82ed05ee) (w 0x7e09f8584801b 0x33a035c8590ee9 0x200c329849b0636 0xbf2036c2ed05b6)) (q (w 0x11ec3cc865f0302 0x223c1b1806d08f2 0xbb4247870f0392 0x73c324406d85b6) (w 0x1c4c42184db09fa 0xdec07685610d4e 0x22408c864f0636 0x74429d81a28117))) (q (q (w 0x98c0778521039e 0x1e841dd824109b6 0x15842b285770e26 0x741ec83c6819f) (w 0xb1404e865d0c92 0x33c478837f0b72 0x3432c864b00c6 0x8c432b844505b6)) (q (w 0x464327831b063a 0x1784045832f0112 0x12cc1a2823b0412 0x1b433084430692) (w 0xbd40c083510ca6 0x1e6423c82ed0406 0x22e23d865f0b96 0x11ec32f811901e1)))) (q (q (q (w 0x18cc0078648819f 0x8fc2bf86f90d46 0xd4432980cf0116 0x188c3cc82f50302) (w 0x11e423d865f0406 0x784324408b85da 0x33e16d800d01ee 0x1a9c31983d90039)) (q (w 0x11141dd83b7019a 0x3363cc83490cae 0x13f418d81c70c91 0x1e6449788430ca6) (w 0x11ec32f81190c9e 0x74403f85e081a3 0x22b426c8649038a 0x34432e86a700ff))) (q (q (w 0x44066857d0b5a 0x233c1868647047e 0x60431184b30116 0xb6c176820305ea) (w 0x110c23c806d0cc2 0xd2432b847b0cbe 0x224312408b8f32 0x194c2f0831b058a)) (q (w 0x2261a2835706d6 0xedc2be85ad00fd 0x224186823f0562 0x1fe32b865d0d4e) (w 0x128c19e831b0ca5 0x197c08c864f01a2 0x32c2f0408988f6 0xcf424c80cf0ca6)))))) (q (q (q (q (q (w 0x1fc23180d10112 0xbb444784970c8e 0x46432785cb0116 0x11141a4847b0cbe) (w 0xb6c03686610886 0xc6c06580d08113 0xd5c1b586530bc2 0x125c323807f0112)) (q (w 0x172c045888f08c6 0x197c1a481190c9e 0xbb4221844508f6 0x1fe036866105b6) (w 0x18cc324800f0c45 0x432007c6f90d46 0x22624483410fa6 0x6e419e88430219))) (q (q (w 0x1272045c6530856 0x33603f80cb801e 0x18cc07881a10c91 0x16d41ec808b09fa) (w 0xbd447e801d0966 0x12241018089021a 0xb200ec2ed0232 0x17f4031822b00d6)) (q (w 0xb6c24b8311001a 0x231c016406b85da 0x7da016c62300fe 0x1da421e816b026e) (w 0x12fc11583ef0faa 0x4ec0318707070a 0x64418a83c70b52 0x1c240e78087093a)))) (q (q (q (w 0xd442f082d30b96 0x7ec01686530e9e 0x7432f84a700d6 0x233c188888f068a) (w 0xbb42fe80cd092e 0x1b433082db001a 0x24d418a401d80fe 0x233c0318345013e)) (q (w 0x21f438480870c8e 0x197416d800d0b96 0x1b433081cf003a 0x341138652801b) (w 0x242006c01d0cba 0x194c1ad8089812e 0x140c00685e1044e 0x7432e806d03f6))) (q (q (w 0x1ac065400d8976 0x194a006c07f001a 0x1fc3248133118e 0x3432f81190c9e) (w 0xa54032813080d7 0x25c249838d0cae 0xbb4071874f06b6 0x127c19e84890232)) (q (w 0x12740b885b880cb 0x2182045c583117a 0x22c38981051046 0x178432b86a7039e) (w 0xb43298065066e 0x197c08c864f00d6 0x1fc00e865d001a 0xb6c176806d0cc2))))) (q (q (q (q (w 0x7619d88fc801b 0x1eda016c4f70251 0xcd400e406589de 0x15bc3838532803b) (w 0x7e00f842e80d7 0x64a028c05103c1 0x3741d983c30546 0x18a2036c49507a6)) (q (w 0x18b4058804b0432 0x22e122859c80ff 0x222a048c04b0c51 0x5ac27540cb833a) (w 0x1ec40c480ff019b 0x33e1ea81c10056 0x8a404583d104ed 0xb5c13d40d18456))) (q (q (w 0x37406740d7846a 0xd6408782a0819f 0x94c307831b0c2e 0x187c20a82050256) (w 0x12c31480b70126 0x8543a585fc81db 0x3be0ef81d90c02 0xc5c2c780990c2d)) (q (w 0x3bc07686130632 0x152204cc1d90006 0x2dc05883f507ae 0xc42025c04b0c52) (w 0x160424b87b104b6 0x13e0278062816f 0x2492076c2610121 0x78c04840ef89e6)))) (q (q (q (w 0x3de02b82aa81e3 0x59a080c5010ec9 0x120c0d7410587b6 0x466178829c821b) (w 0x166a027c095009d 0x124402f412389fa 0x4a602988fa80bf 0xe2070c00301c1)) (q (w 0xa340ac4039820a 0x4ae46f8786820b 0x21ba018c0850061 0x1d62098c5010142) (w 0x4c605081310646 0x26604c819903d1 0x4ce115822d0315 0x2ba09bc0290d85))) (q (q (w 0xa6c469411f823e 0xbbc19a8530827f 0x56646a828482a7 0x193a0adc0dd0305) (w 0x343284161848e 0x58e23d849b062e 0x75c3288319103d 0x2ea0b3c65306b2)) (q (w 0x11ec327823511f2 0x75c47e865f02ce 0x194c1ac835306ba 0x2f60b080bc8177) (w 0xfc432a80d903e1 0x58632786530356 0x193c24e81590d45 0x11ec2fe801d0fca)))))))) (q (q (q (q (q (q (q (w 0x59e329800d0ca2 0x23f40a284270cb9 0x7143a98329040e 0x42c3b4826500d2) (w 0x21c27187850c46 0x104c2f085b90e16 0x12741e386a30a7a 0x1a62fe85a30a86)) (q (w 0x4aa043c4f510e5 0x36c00c82f504d2 0x1e14311803d04ca 0xac38584e3020e) (w 0x17f4351853d0826 0xf60a280488033 0x12ac118884b003d 0x45c22983f105ea))) (q (q (w 0x19543c282650cae 0x33c2718333065a 0x58406c8145050a 0x104c16785b90e16) (w 0x222c1e386a30032 0xddc32585fd00d2 0x6623d864f0856 0x3ac41581630ca5)) (q (w 0x197c00681d6803f 0x124445801f0093 0x1a622f811e803f 0x122075c48b03e5) (w 0x95c311404982c6 0x7c31980dd0b8e 0x17f406788148217 0x197c328801f0c66)))) (q (q (q (w 0x33e385810b03ae 0x197a085c7ef0ca1 0x47208fc1d711ea 0x127410583c71242) (w 0x10c00e85ab0af6 0x2241a2835f0a1e 0x129c23d86510cae 0x140c353865d0cbe)) (q (w 0x7ec26a800d03ae 0x39c184404380ea 0x1c1c2c4864f03fe 0x16a42d68319078e) (w 0x1784491858b1116 0x1a9c0b186530086 0x129c32886570cba 0x10e00681d70cbe))) (q (q (w 0x188c2fd82e90191 0xf1c1ee86a101b2 0x193c24e82dd019e 0x11ec32884d50632) (w 0x126c00681d70cbe 0x340eb865f08f6 0x33c02180490ca6 0x12432940438e16)) (q (w 0xa241ee88648113 0x11ec05e8087003a 0x1d4a05ec64f0cbe 0x188c00c864d04ca) (w 0x7c31985cb0e12 0x197c04480430cc2 0x1974327800d03ae 0x195420488108033))))) (q (q (q (q (w 0xf1c0e280d909d2 0x16240a2803d040e 0x168c2d085b90a86 0x5840418389013e) (w 0xd742e5870902ce 0x39c00c832b003a 0x198406786570cba 0x197c04483770086)) (q (w 0x66327800d03ae 0xc6400c80bb0179 0x1984006865103ae 0x162c04483770086) (w 0x6600681d70cbe 0x642fe87850c65 0x64176811e803b 0x64385801c8033))) (q (q (w 0x11ec006810a8033 0x12432980a30cbe 0x7632780190c92 0x643ba870b0d39) (w 0x197a00ec01d0092 0x6432480a303e2 0x3c00e80490ca6 0x75c32f847b093a)) (q (w 0x228c431400d801a 0x663c5882a801f 0x761a9835d1049 0x7e08c826f0009) (w 0xf62fd84bd0a49 0x32021c0290d5d 0xf2024c663032e 0xa0411d825707be)))) (q (q (q (w 0x2dc19d846105ea 0xc4405f888f0fba 0x20ac024849700ae 0x3201ec2ed0c0a) (w 0x1a0c01e80499156 0x10ac18d86850632 0x154009403d84be 0x22643a800c8027)) (q (w 0x10e205bc02510a5 0x9c205dc441124e 0x1e8c04540bd8496 0x190c36440bf85da) (w 0x19dc00680bf0dae 0x167205fc6bb0112 0x19dc05f80a111aa 0x243a05fc6bb0112))) (q (q (w 0x562067c0a31116 0x28c050888b0c5a 0x33e2808131019e 0x39e051888b0d95) (w 0x20aa067c0cf017d 0x33e05f80cf0202 0x3c2080c3d102fd 0xff40fa410b87ba)) (q (w 0x75441c81db029e 0x28413a411984fe 0x33e05f8501019e 0x87c0bc81211071) (w 0x5741e9890b01ba 0xd409e803e823b 0x8c31d882b0002 0x11c031801b0b1e)))))) (q (q (q (q (q (w 0xae40428037008a 0x145403783930b82 0xcac199851b0a22 0xd3c0c887170b5e) (w 0x77c08b85e90d7e 0x1a540e2883903ba 0x28c35e847b0d6e 0x161c0d685d3001a)) (q (w 0x1272000c5010c1e 0x1abc05080010032 0x1af423d80bf0a02 0x24fa000c0a3019e) (w 0x2843f382430156 0x33c05f85010002 0xf4c109858e8003 0x163a00cc60f023a))) (q (q (w 0x20bc39185c50252 0x211c35e8019001a 0x4358860f017e 0x142c41686bc8033) (w 0x11bc23081c5041e 0x259407287ff0312 0x174c307893d0b1e 0x6e04a85e9069a)) (q (w 0x163c00d80e506f1 0xef42e2401b927a 0x139431e846d08de 0xb420a805f00da) (w 0x6c35f81df09ee 0x6400684950c1e 0x6600086b1017e 0xbb402b8733119d)))) (q (q (q (w 0x12240218123092e 0x1afc1a6850b0d7a 0x183c0e281df03b6 0x174c04a85e90d62) (w 0x163c3b481108037 0x162a00dc01b08fe 0x6c006402d8b8a 0x11ec088864e8037)) (q (w 0x2fc00d88470d7a 0xb201ac0010c1e 0x211c35e876904b2 0x142c2e9402d8c1e) (w 0x7140ee85e9069a 0xd448386bf005a 0x6c42386bd0c9e 0x1ac430780bf0032))) (q (q (w 0xf4408c40198002 0x6e0ef82d702be 0x31c093809d0065 0x7540a788390036) (w 0xfec0ed81bd108e 0x2fc00c84fd1072 0x2ec015815a8037 0x53c1fd801b07ba)) (q (w 0x2fc27e80191072 0x21ea00dc1db03aa 0x12c085861b105e 0xb440d801a805b) (w 0x3400c80bf03b6 0xb63d7800c8037 0x2fc27e801b0ebe 0xce01486c08037))))) (q (q (q (q (w 0x206c01680d512d1 0x6e05f80190036 0x2fc00d810b0221 0x66006847f0032) (w 0x4fa00dc2b30785 0x94c1e1403585ba 0x140454037882e 0x10e00283a2807f)) (q (w 0x11619c8341007d 0x1a2023c2d5007d 0x12e22d80af03da 0x17e44487151031) (w 0x10bc219828f1095 0x1b603e825c80d3 0x10da037c2491189 0x1fba03ec8890e2a))) (q (q (w 0x154376408588fe 0x140447687588157 0x1b02057c0a105ba 0x18c15a882b01ce) (w 0x7ec3bb86c101ee 0x11e16780468177 0x31e1988563086d 0x1e8c12f82450001)) (q (w 0x664099400185da 0x417687a302fa 0x414215803e8003 0x1b7445c800c819f) (w 0x43178671116a 0xc4c02d887e81cb 0x4044867081cf 0x39c07280ce8003)))) (q (q (q (w 0x9cc004808a819f 0x40db86ed049a 0x606782d5046a 0x2612786e70fa1) (w 0xa02067c0930455 0x1d4c22c80090126 0x416a823505da 0xc4c3fd80048013)) (q (w 0x1741f040e5849e 0x22c11487d10d42 0x22d4176801f019e 0x40498009076a) (w 0x8a402a80e4803f 0x24c00f845905ea 0x6004800105da 0x26280815d10d5))) (q (q (w 0xbcc139862b0509 0x11c3b08357003f 0xcec19a8091007e 0x187c00f405d8002) (w 0xabc02e82dd0002 0x246176824906ae 0x2440498249003d 0x17416e800106ae)) (q (w 0x11ec03b8270803f 0x43c487822b0452 0x17416e801f000a 0x419e83350676) (w 0x7e2e2849a8003 0x1762e681bb0cf1 0x1b62016c0d90059 0x222a03bc6cb106a))))))) (q (q (q (q (q (q (w 0xa940214091905e 0xf6c3a282770532 0xbbc23882390916 0x1ebc01680ed109a) (w 0x24436c402d801a 0x239c3e3803e8087 0x14c411c81530676 0x246016808b004a)) (q (w 0x46a067c3cd114d 0xc3413980450646 0x9402a824f00de 0x18c02080fe80df) (w 0xa5c00a801705d6 0xe406c827704a2 0x9400687af07b6 0x14c4045809100de))) (q (q (w 0x8aa01cc239005a 0x10613d8271004a 0x3e18b8347001d 0x1be2ea852d0d05) (w 0x3c388819d0cc5 0x14b4395400f862e 0xec037800f0bae 0x3fc07e813b0172)) (q (w 0x1b40e281eb0106 0x18a007c0750102 0xeb44b4800f014a 0xb74195800d029a) (w 0x14192832305c2 0x3b402082d1052e 0x5c00a802d0a62 0xf5c13b824f0022)))) (q (q (q (w 0x8e401280cf0072 0x3e006847f0222 0x9dc1a1802b0d8d 0x3c115828b045e) (w 0xf5c020829705ba 0x3b401685310072 0xb4405e400f8472 0xb5c1004011800a)) (q (w 0x137c0f740118022 0x13d444140158962 0x960e588c2802f 0x1fc2016c3ff007d) (w 0x23c2b540398152 0x224051866a8077 0x1a0c1568048807f 0x24c30f4041807e))) (q (q (w 0x344080808a8093 0x1be04e887680db 0x17a040c1471235 0x25405b408f869e) (w 0x8e01181e48123 0x19a2049c79f0991 0x184204ac66f001e 0x19ec36d847f0f46)) (q (w 0x234433440a9801a 0x1f4446f87610cda 0x154006848f108a 0x19a205bc0490266) (w 0x2f633680b9918e 0x162c285831b0ba5 0x3e2067c47f0c2a 0x49406780430186))))) (q (q (q (q (w 0x71441c81db0422 0x11fc05e837d0312 0x18c0508049001a 0x1ca419382f5047a) (w 0xd140c6876106e6 0x225442287d1111e 0x18c05080b70152 0x144024813300aa)) (q (w 0xce417980108087 0x1342008c12307ba 0x19d419585830fd6 0x19dc16582870816) (w 0xba067c81b0022 0x168c15e82c30a2e 0x10dc063833103a6 0x173433c805d0a16))) (q (q (w 0x1dfc067402f869a 0x178c1a685bb025e 0x41c0648080819f 0x19dc06285608103) (w 0x4bc00880cf0e76 0x1274417802f0102 0x2e40078761061a 0x17342dd847f069a)) (q (w 0x125c338866d0bc6 0x2dc054804308c6 0x18c03780830142 0x88c024813300aa) (w 0xbdc0308051001a 0x181c2c981328023 0x24dc3b080bc805f 0x116423084790fa2)))) (q (q (q (w 0x4c03180110142 0x46017800300aa 0x792021c31b0e21 0x224008405181fa) (w 0x15617b806c8023 0x22c114822b0a39 0x1b6014866a80c3 0x1512030c02b00c1)) (q (w 0x10d4075406f890e 0x124c3fe83c10536 0x66402485010142 0x2cc410822f0116) (w 0xf2c02440818452 0x22c11480810153 0x28e05181128103 0xcec04585010f25))) (q (q (w 0x257411e82290332 0x1652000c0010102 0x8d42c780290c06 0x8ec2af80010ba2) (w 0x10d447580488003 0x8a4059822f046e 0x22c00082dd047a 0x22c16e823d0152)) (q (w 0x22a040c0010452 0x43a054c2290152 0xe4c1c8829b0036 0x2cc05480490142) (w 0x20404585010452 0xf9c00481868037 0x28c00d855f047a 0x411481090116)))))) (q (q (q (q (q (w 0x3c2000c2290332 0x26024819907a6 0x40424288c90b1d 0x1744024800d005e) (w 0x430582290116 0x67c3a3401b8abe 0x2400681e5090a 0x430582290116)) (q (w 0x55a004c01b0abe 0x182c004822901da 0x1fc02440018002 0x8a4004800108f6) (w 0x2638886068003 0x163c09a831b0b26 0x22c024800d07a2 0xa3200dc0a30c16))) (q (q (w 0x12409a803712ce 0xde05980010116 0xdc1a088670269 0x165400084890036) (w 0x10c2c7401b8332 0x6c05a8061006f 0x342ca80a30c16 0xde03780368087)) (q (w 0xa42e881330086 0x22c051860b001a 0x165400d8001045e 0x8bc01b808a8087) (w 0xdb42f340378002 0x1c4401286f3011a 0x12140ba852b0a7e 0x6540d980370abe)))) (q (q (q (w 0x182c099800702ca 0x6c000808b093e 0x6e02185910b2a 0x165400d80290ba1) (w 0xf740f2401b801a 0xde16e8046804b 0xa9a00ec3590039 0x89411940438962)) (q (w 0x12e22c804a808f 0x792030c4890125 0x5540f2406f82a2 0x2060ae81e480ff) (w 0x792046c3d903c9 0xf540f2409387a6 0x2a60a581e48147 0x79205ac14903c9))) (q (q (w 0xac0f24027804e 0x8601081e48057 0x79205bc0d503c9 0x3740f240b981be) (w 0x30e06181e4817b 0x792062c0f303c9 0x36c0f240cf81ea 0x35607d81e481a3)) (q (w 0x79206cc0f903c9 0x37604080db81fe 0x37e343800f0d01 0x39633180d10b21) (w 0x39e015802504ed 0x3ae046848b075d 0x2cc024809301a9 0x23842e840498162))))) (q (q (q (q (w 0x5f407381330b1e 0x4045810701d2 0xed4058822b0abe 0xc642e840938192) (w 0xc042e840b3843a 0x65c007821d0b1e 0x2c400d800d0192 0x182405e800881ab)) (q (w 0x2cc061800d0126 0x8ac06282770b1e 0x35405880cf0002 0x9643f785d08013) (w 0x11ec0048607017a 0x33c13b858f0036 0x4058822b018a 0x87c0d381c28013))) (q (q (w 0x24e05085010442 0x1c0dd83310075 0x16dc049860b058e 0x164404080db004e) (w 0x30c05983ef0ee2 0x163c1d480b10012 0x3c245808d01d6 0x12ec11780010116)) (q (w 0xc6c30c801b08f6 0x6640408048800f 0x20434f85908013 0xee00d808b08f6) (w 0x26a024c0cb0035 0x38c0be81f9003a 0x87c0bd85d10266 0x164405085010126)))) (q (q (q (w 0x1c305803b0092 0x8ac14080e70b1e 0x12ec000808b0012 0x67c0b440018036) (w 0x622003c00d0002 0xac0284009817a 0x7624b87f28037 0xee03f80a90229)) (q (w 0x1260318053000d 0x12403fc023000d 0x1014049c0a10117 0x21433486810936) (w 0x67c0cb819d08fe 0x1ad204dc47f093a 0x211442840a98fde 0x15c24b81890f4a))) (q (q (w 0xbb4009802e8163 0x4e23f849d032e 0x964017c0230021 0x1640c440b385da) (w 0x2ec335405981a2 0x30e0ce81970d06 0x19b201ec03d0d01 0x13400340c590ea)) (q (w 0x32e46c800c809b 0x237a067c0ad0019 0x182c029c05301a2 0x11fc24e81970cda) (w 0x33c34280cb001a 0x5bc0b681768197 0x16a417c8456819f 0x120425388890072))))))))) (q (q (q (q (q (q (w 0x8c3954039872a 0x35646c802a8047 0x182c176800b0021 0x2e00680c50d0a) (w 0x32008c2ed005d 0x2c360840501aa 0x14403780c8805f 0x28c05e806f81b6)) (q (w 0xe4067888a818b 0x374068860a8073 0x1b4401c86d7004a 0xcc36c800d018a) (w 0x13c2f6834f0d9e 0x22433680cb0db6 0x1b04202800f005e 0x11fc46b86850016))) (q (q (w 0x2e00680ad001a 0x6240c780cd01b5 0x62405b8114805f 0xe634d81e902d6) (w 0x11ec005c00b0935 0xbdc019c0330db2 0x2de02980068113 0xd9a017c02f00a1)) (q (w 0x13840254051891e 0x110420a80250436 0x133c14b8081087a 0x12e1fc8051103a) (w 0x1141b1802d0e19 0x182016c12d0086 0xbb425880ef008a 0x140034043805a)))) (q (q (q (w 0xe3c19a8036800b 0xd4c00240378722 0xde13a803706ba 0x86068802101b1) (w 0x2ba028c31f0641 0x9401580a1006a 0x6740cb8662806b 0x123c44a80008103)) (q (w 0x6c2000c00d05da 0xc42057c00d08fe 0x33617680570ec2 0x1a3a001c003000d) (w 0x21d4331403d807a 0x236400040cf815a 0xb40304001801a 0x13cc02584b1008a))) (q (q (w 0x6740cb86630cf2 0xda41b1800505da 0xb645580030002 0x40ce8359015d) (w 0xc2798042808b 0xd8c0028065008a 0x1a42021c00106d2 0x10e0ce8043016e)) (q (w 0x5402b80090161 0xd8c00284890682 0xc12f800106d2 0xd6445286d88013) (w 0x97c02180090002 0x2642c800d005a 0x2400083590195 0x32c006831b0cfa))))) (q (q (q (q (w 0x1a02000c00106b2 0x123c0ce8081019a 0x645580030002 0x26012802b01ad) (w 0x4008c011000d 0x560da87c28003 0x600688d90001 0x36a016c08d0191)) (q (w 0xc410b4043897a 0x1cc1a580670522 0x145c38981d300e2 0x168c2cc80c70a16) (w 0x6ec21b84a7069a 0xee001803a808b 0x33201cc0030071 0xcec00240038006))) (q (q (w 0x8e0118006800b 0x22a01bc4f9006d 0x140401a404b812e 0x15dc389865a806b) (w 0x27c013804880c3 0x106c21f8098804f 0x4dc3714017802e 0x1b2c01f868280cb)) (q (w 0x19e0368678807f 0x19aa01fc03f0d81 0x1200cc6830032 0x3c0438289066a) (w 0xccc1494005804a 0xcc02086ca80db 0x4e00980c31116 0x1a2434b80930ce1)))) (q (q (q (w 0x2c23f8013015a 0x12c2f2400b88fe 0x240c01140138126 0xba011c0130bc6) (w 0x125405e8093041a 0x1ba020c0a30056 0x10433180070172 0x22404d802b0146)) (q (w 0x10600580ad10ea 0x2a025c0a1006d 0x106020800f0136 0x972031c07f00c5) (w 0x1413c80170c9a 0xb74012800909ea 0xdc05440058056 0x1342f786390dca))) (q (q (w 0x28404980630ce2 0x10403280ad0d12 0x11fc00582f70112 0xac05580548013) (w 0x5e0d280068017 0x2201bc091000d 0x198a020c3b50c86 0x1aba00bc683002e)) (q (w 0xed4004847f118e 0x21d400b80110082 0x19aa02ac0ad0082 0x3c005802b018a) (w 0x10443a801700aa 0x1fbc340400b815a 0x1cfa00bc0ad08fe 0xe2020c66301ca)))))) (q (q (q (q (q (w 0xccc053820d022e 0x114c08681ab0952 0x37c1f8868b0446 0x144023403984be) (w 0x5bc060803100da 0x145c2b8881710da 0xe42d185990b3e 0x11fc0a18721081e)) (q (w 0x1a241ca868b0446 0x5445583f10106 0x97c06f802b0092 0xc601486910016) (w 0x169c0c7846105e9 0x16c118832b01ca 0x198c383806b0356 0x1e4034405187e2))) (q (q (w 0x6ac01c84a90206 0x1a241118453021a 0xac02480830016 0xe612f80df07e2) (w 0x144c03684a9008d 0x205c436816f0182 0x16642cf85170ae2 0xbe417d80390b46)) (q (w 0x16140a1803105fe 0x22ac02885190af2 0x1a3c2de83f10c7a 0x140138139002a) (w 0x1042f286430066 0x124402483950106 0x1a4c331869101be 0x2c23f86890d16)))) (q (q (q (w 0xac12f802910ea 0x502002c0ad002e 0x18f2013c87508fe 0x140138093080a) (w 0x12c37b858a804f 0x190c01940318cf6 0x21d401380310126 0x24c03b4027800a)) (q (w 0xa4002802700ce 0x1a0a002c87508fe 0x2ea013c005015a 0x11fc43a866b003e) (w 0x9c02985d0803f 0x21d400286cd0cd6 0x18e404285e8800b 0x284031804d0282))) (q (q (w 0x1423f86430066 0x21435e4027819e 0x1732013c029004e 0xc5c06985e30982) (w 0x25402e808e8063 0xd405f88750046 0xdc01880090066 0xa400280cf03f6)) (q (w 0x19a011c02704be 0x8e23f80230d2e 0x9407280430035 0x37c1a7805f0d1e) (w 0x3c12f817d0026 0xcc00a80090056 0x8c00b80050c86 0xc2c0194009815a))))) (q (q (q (q (w 0x2601180090126 0xa400480ad0d21 0x24c41a80328013 0x2623f80230012) (w 0x24056801f0d05 0x1f41988044801f 0x175404185eb0c1a 0x97c015808b009e)) (q (w 0x21d433580bb001e 0x135411180ad0d06 0x2436186c5000a 0xdf43bd40138016) (w 0x3440708287085a 0x18400385610b06 0x3dc165840b0116 0x13c04e860d0b86))) (q (q (w 0x2b4341803f0032 0x97c015808b0baa 0x1b2c43a8067001e 0x135400486c30026) (w 0x33a002c00b000a 0xa003c0050022 0xe0028007092e 0x82004c69f0e55)) (q (w 0x8f405280b5074a 0x5ac0c682f503ee 0x1ec394802f08c2 0x223c03f80d10faa) (w 0x96405888cf0fa2 0x2c1bb82ed00c6 0x1c02b84970002 0x1f2c016400f800a)))) (q (q (w 0x34402c80d9005e 0x1c02b84970002 0x5ac01d4001800a 0x140688001003a) (w 0x140058259000e 0xc03f8075000e 0x2b401e849a8003 0x6001847f0002)) (q (w 0x15c23f807f0011 0xc0078005000e 0xc05940018002 0x400380050016) (w 0xd11b2 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h52 h59 h60 h64 h74 h76 h92 h106 h108 h188
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u90 := (R u106 (R u76 (R u74 Z501 74) 76) 106)
  have u12 := (R u76 Z565 76)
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
  have good : Claims4 f s2506352 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1627,Z2797,Z3986⟩,⟨Z776,(R u101 Z1890 101),(R u57 Z2951 57),Z4067⟩,⟨(R Z1041 u92 92),(R Z2191 u59 59),Z3310,(R Z1041 u92 92)⟩,⟨(R Z1363 u59 59),(R Z2461 u64 64),Z3792,(R Z1363 u59 59)⟩⟩,⟨⟨Z173,(R Z1658 u92 92),Z2849,Z4006⟩,⟨(R u76 Z822 76),(R u37 Z1959 37),(R (R u60 (R (R Z3076 u52 52) u59 59) 60) u188 188),Z4088⟩,⟨(R u85 Z1107 85),(R u37 Z2284 37),Z3519,(R u85 Z1107 85)⟩,⟨(R u60 Z1412 60),(R Z2565 u52 52),Z3877,(R u60 Z1412 60)⟩⟩,⟨⟨Z399,Z1771,Z2911,Z4029⟩,⟨Z903,Z2025,(R Z3181 u64 64),Z4124⟩,⟨Z1199,(R u106 Z2372 106),Z3616,Z1199⟩,⟨(R (R Z1547 u78 78) u90 90),Z2642,Z3906,(R (R Z1547 u78 78) u90 90)⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R Z1839 u52 52),(R u121 Z2934 121),(R Z4049 u90 90)⟩,⟨Z979,Z2056,Z3257,Z4150⟩,⟨Z1231,Z2418,Z3758,Z1231⟩,⟨Z1587,(R Z2695 u124 124),(R Z3964 u90 90),Z1587⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1631 u64 64),Z2806,Z3991⟩,⟨Z781,(R u101 Z1896 101),(R u121 (R u106 Z2978 106) 121),Z4072⟩,⟨(R u85 Z1061 85),Z2214,Z3328,(R u85 Z1061 85)⟩,⟨(R Z1388 u92 92),Z2477,Z3829,(R Z1388 u92 92)⟩⟩,⟨⟨(R u76 Z185 76),(R u101 (R u65 Z1692 65) 101),Z2858,Z4010⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1987 101),(R u57 Z3111 57),Z4096⟩,⟨(R u21 Z1131 21),Z2325,Z3563,(R u21 Z1131 21)⟩,⟨(R u85 Z1478 85),Z2588,Z3882,(R u85 Z1478 85)⟩⟩,⟨⟨Z531,Z1796,(R u57 Z2918 57),(R Z4035 u90 90)⟩,⟨(R (R Z934 u66 66) u90 90),Z2030,Z3205,Z4129⟩,⟨Z1214,Z2389,Z3645,Z1214⟩,⟨Z1559,Z2646,(R Z3942 u78 78),Z1559⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u78 78),Z1847,(R u121 Z2938 121),Z4053⟩,⟨Z988,Z2060,Z3261,Z4160⟩,⟨(R u57 Z1245 57),Z2425,Z3762,(R u57 Z1245 57)⟩,⟨Z1592,(R u101 (R u85 Z2742 85) 101),Z3969,Z1592⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1640,Z2815,Z3997⟩,⟨Z793,(R u37 Z1909 37),(R u121 Z3038 121),Z4077⟩,⟨(R u85 Z1066 85),(R Z2220 u108 108),Z3339,(R u85 Z1066 85)⟩,⟨(R Z1392 u92 92),(R Z2486 u108 108),Z3854,(R Z1392 u92 92)⟩⟩,⟨⟨Z262,Z1712,(R (R Z2884 u52 52) u64 64),Z4016⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1997 101),(R u121 Z3132 121),Z4105⟩,⟨(R u85 Z1159 85),Z2345,Z3569,(R u85 Z1159 85)⟩,⟨Z1511,Z2592,(R Z3896 u78 78),Z1511⟩⟩,⟨⟨(R u76 Z545 76),Z1801,(R u57 Z2926 57),(R Z4040 u90 90)⟩,⟨Z956,Z2043,Z3209,Z4134⟩,⟨Z1219,Z2409,Z3668,Z1219⟩,⟨Z1572,Z2679,(R Z3948 u78 78),Z1572⟩⟩,⟨⟨(R Z694 u10 10),(R Z1865 u108 108),(R u121 Z2942 121),Z4058⟩,⟨(R Z1013 u52 52),(R u121 Z2102 121),Z3293,Z4167⟩,⟨(R Z1309 u10 10),Z2430,Z3778,(R Z1309 u10 10)⟩,⟨Z1598,Z2764,Z3975,Z1598⟩⟩⟩,⟨⟨⟨Z139,(R Z1653 u92 92),Z2839,Z4001⟩,⟨Z811,(R u101 Z1934 101),(R u60 Z3068 60),Z4083⟩,⟨(R u21 Z1077 21),(R u60 Z2231 60),Z3462,(R u21 Z1077 21)⟩,⟨(R u60 Z1401 60),Z2537,Z3873,(R u60 Z1401 60)⟩⟩,⟨⟨Z334,(R u106 Z1752 106),Z2907,Z4021⟩,⟨Z883,Z2011,(R u121 Z3144 121),Z4109⟩,⟨(R u85 Z1171 85),(R u106 Z2361 106),Z3579,(R u85 Z1171 85)⟩,⟨Z1517,(R (R Z2616 u52 52) u59 59),(R Z3901 u90 90),Z1517⟩⟩,⟨⟨Z558,Z1813,(R u121 Z2930 121),(R Z4044 u90 90)⟩,⟨Z969,Z2051,(R (R Z3233 u59 59) u64 64),Z4139⟩,⟨Z1223,Z2414,Z3719,Z1223⟩,⟨Z1583,Z2686,(R Z3955 u78 78),Z1583⟩⟩,⟨⟨Z749,(R Z1869 u108 108),Z2946,Z4063⟩,⟨(R Z1036 u92 92),Z2172,Z3300,(R Z1036 u92 92)⟩,⟨(R Z1313 u10 10),(R Z2456 u64 64),Z3786,(R Z1313 u10 10)⟩,⟨Z1605,Z2793,Z3982,Z1605⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1628 u64 64),Z2802,Z3987⟩,⟨Z777,(R u101 Z1891 101),(R u57 Z2953 57),Z4069⟩,⟨(R u21 Z1044 21),(R Z2193 u59 59),(R Z3312 u124 124),(R u21 Z1044 21)⟩,⟨(R Z1364 u59 59),Z2463,Z3826,(R Z1364 u59 59)⟩⟩,⟨⟨(R u76 Z175 76),Z1659,Z2852,Z4007⟩,⟨Z823,(R u37 Z1961 37),(R (R (R u60 (R (R Z3077 u52 52) u59 59) 60) u64 64) u188 188),Z4090⟩,⟨(R u85 Z1109 85),(R u101 Z2304 101),Z3521,(R u85 Z1109 85)⟩,⟨(R Z1415 u12 12),Z2579,Z3879,(R Z1415 u12 12)⟩⟩,⟨⟨Z404,Z1773,(R u57 Z2915 57),Z4032⟩,⟨Z922,Z2026,(R Z3182 u64 64),Z4126⟩,⟨Z1201,(R Z2379 u78 78),Z3619,Z1201⟩,⟨(R (R Z1551 u78 78) u90 90),Z2643,Z3908,(R (R Z1551 u78 78) u90 90)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R Z1842 u52 52),(R u121 Z2935 121),Z4050⟩,⟨Z980,Z2057,Z3258,Z4152⟩,⟨Z1232,Z2420,Z3759,Z1232⟩,⟨Z1588,(R u37 (R u21 Z2716 21) 37),Z3965,Z1588⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1632 u64 64),Z2811,Z3992⟩,⟨Z786,(R u101 Z1898 101),(R u121 (R u106 Z2980 106) 121),Z4073⟩,⟨(R u85 Z1062 85),(R Z2217 u108 108),Z3331,(R u85 Z1062 85)⟩,⟨(R Z1389 u92 92),(R Z2482 u108 108),Z3830,(R Z1389 u92 92)⟩⟩,⟨⟨(R u76 Z187 76),(R u101 (R u65 Z1698 65) 101),Z2859,Z4013⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1988 101),(R u57 Z3112 57),Z4100⟩,⟨(R u21 Z1132 21),Z2329,Z3564,(R u21 Z1132 21)⟩,⟨(R u85 Z1481 85),Z2589,Z3883,(R u85 Z1481 85)⟩⟩,⟨⟨Z532,Z1798,(R u57 Z2923 57),(R Z4036 u90 90)⟩,⟨Z936,Z2031,Z3206,Z4131⟩,⟨Z1215,Z2390,Z3654,Z1215⟩,⟨Z1560,Z2674,(R (R Z3944 u78 78) u90 90),Z1560⟩⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u78 78),Z1856,(R u121 Z2939 121),Z4055⟩,⟨Z989,Z2061,Z3262,Z4161⟩,⟨(R u121 Z1274 121),Z2426,Z3763,(R u121 Z1274 121)⟩,⟨Z1595,(R u101 (R u85 Z2745 85) 101),Z3971,Z1595⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1641,Z2823,Z3998⟩,⟨(R u76 Z808 76),(R u37 Z1912 37),(R u121 Z3039 121),Z4078⟩,⟨(R u85 Z1069 85),(R Z2221 u108 108),Z3341,(R u85 Z1069 85)⟩,⟨Z1393,(R Z2487 u108 108),Z3861,Z1393⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),(R Z1734 u42 42),(R (R Z2885 u52 52) u64 64),(R Z4017 u90 90)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1998 101),(R u121 Z3137 121),Z4106⟩,⟨(R u85 Z1166 85),Z2349,Z3570,(R u85 Z1166 85)⟩,⟨Z1512,Z2593,Z3897,Z1512⟩⟩,⟨⟨(R u76 Z546 76),Z1808,(R u57 Z2927 57),(R Z4041 u90 90)⟩,⟨Z959,Z2045,Z3210,Z4135⟩,⟨Z1220,Z2411,Z3670,Z1220⟩,⟨Z1573,Z2680,(R Z3949 u78 78),Z1573⟩⟩,⟨⟨(R Z697 u10 10),(R Z1866 u108 108),(R u121 Z2943 121),Z4059⟩,⟨Z1018,(R u106 (R u74 Z2161 74) 106),Z3294,Z1018⟩,⟨Z1310,Z2432,Z3780,Z1310⟩,⟨Z1599,Z2766,Z3977,Z1599⟩⟩⟩,⟨⟨⟨Z141,(R Z1654 u92 92),Z2840,Z4002⟩,⟨Z813,(R u101 Z1936 101),(R (R (R u60 (R (R Z3073 u52 52) u59 59) 60) u64 64) u188 188),Z4084⟩,⟨(R u85 Z1103 85),(R u60 Z2240 60),Z3467,(R u85 Z1103 85)⟩,⟨(R u60 Z1403 60),Z2541,Z3874,(R u60 Z1403 60)⟩⟩,⟨⟨Z335,(R u106 Z1755 106),Z2908,Z4022⟩,⟨Z894,Z2019,Z3158,Z4110⟩,⟨Z1182,(R u106 Z2366 106),Z3586,Z1182⟩,⟨Z1519,(R (R Z2618 u52 52) u59 59),Z3902,Z1519⟩⟩,⟨⟨(R u76 (R u74 Z592 74) 76),Z1814,(R u121 Z2931 121),(R Z4045 u90 90)⟩,⟨Z970,Z2052,(R (R Z3234 u59 59) u64 64),Z4140⟩,⟨Z1225,Z2415,Z3721,Z1225⟩,⟨Z1584,Z2689,(R Z3960 u78 78),Z1584⟩⟩,⟨⟨Z760,(R Z1870 u108 108),(R u60 (R u57 Z2947 57) 60),Z4064⟩,⟨(R Z1037 u92 92),Z2175,Z3304,(R Z1037 u92 92)⟩,⟨(R Z1314 u10 10),(R Z2458 u64 64),Z3787,(R Z1314 u10 10)⟩,⟨Z1606,Z2794,(R Z3983 u90 90),Z1606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z1629 u64 64),Z2803,Z3988⟩,⟨Z779,(R u101 Z1894 101),(R u57 Z2955 57),Z4070⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2195 u59 59),(R Z3315 u124 124),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1365 u59 59),Z2471,Z3827,(R Z1365 u59 59)⟩⟩,⟨⟨(R u76 Z176 76),(R u37 (R u1 Z1666 1) 37),Z2855,Z4008⟩,⟨(R Z827 u78 78),(R u101 Z1985 101),Z3105,Z4093⟩,⟨(R u85 Z1111 85),(R u101 Z2311 101),Z3524,(R u85 Z1111 85)⟩,⟨Z1447,Z2583,Z3880,Z1447⟩⟩,⟨⟨Z512,Z1782,(R u57 Z2916 57),Z4033⟩,⟨(R (R Z930 u66 66) u90 90),Z2028,(R Z3184 u64 64),Z4127⟩,⟨Z1202,Z2382,Z3620,Z1202⟩,⟨Z1553,Z2644,(R Z3940 u78 78),Z1553⟩⟩,⟨⟨Z621,(R Z1843 u52 52),(R u121 Z2936 121),Z4051⟩,⟨Z982,Z2058,Z3259,Z4153⟩,⟨(R u57 Z1239 57),Z2421,Z3760,(R u57 Z1239 57)⟩,⟨Z1589,(R u37 (R u21 Z2720 21) 37),Z3966,Z1589⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1634,Z2812,Z3993⟩,⟨Z791,(R u101 (R Z1904 u69 69) 101),(R u121 Z3036 121),Z4074⟩,⟨(R u85 Z1064 85),(R Z2218 u108 108),Z3333,(R u85 Z1064 85)⟩,⟨(R Z1390 u92 92),(R Z2483 u108 108),Z3833,(R Z1390 u92 92)⟩⟩,⟨⟨(R Z190 u66 66),(R u101 (R u65 Z1703 65) 101),(R (R Z2880 u52 52) u64 64),Z4014⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1995 101),(R u57 Z3117 57),Z4102⟩,⟨(R u85 Z1156 85),Z2339,Z3566,(R u85 Z1156 85)⟩,⟨Z1500,Z2590,Z3884,Z1500⟩⟩,⟨⟨(R u76 Z543 76),Z1799,(R u57 Z2924 57),(R Z4037 u90 90)⟩,⟨Z945,Z2034,Z3207,Z4132⟩,⟨Z1216,Z2392,Z3661,Z1216⟩,⟨Z1562,Z2676,(R Z3945 u78 78),Z1562⟩⟩,⟨⟨Z681,Z1857,(R u121 Z2940 121),Z4056⟩,⟨Z990,(R u121 (R u106 Z2093 106) 121),Z3263,Z4163⟩,⟨Z1289,Z2427,Z3775,Z1289⟩,⟨Z1596,(R u101 (R u85 Z2746 85) 101),Z3972,Z1596⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1642,Z2837,Z3999⟩,⟨(R u76 Z809 76),(R u101 Z1932 101),(R u121 Z3040 121),Z4079⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2228,Z3399,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1395,(R u57 Z2490 57),Z3866,Z1395⟩⟩,⟨⟨Z308,(R u106 Z1749 106),Z2888,Z4018⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1999 101),(R u121 Z3138 121),Z4107⟩,⟨(R u85 Z1168 85),(R u106 Z2356 106),Z3572,(R u85 Z1168 85)⟩,⟨Z1513,Z2594,Z3898,Z1513⟩⟩,⟨⟨(R u76 Z547 76),Z1809,(R u57 Z2928 57),(R Z4042 u90 90)⟩,⟨Z967,Z2048,Z3211,Z4136⟩,⟨Z1221,Z2412,Z3689,Z1221⟩,⟨Z1580,Z2683,(R Z3951 u78 78),Z1580⟩⟩,⟨⟨Z724,Z1867,(R u121 Z2944 121),Z4060⟩,⟨Z1019,(R (R u106 Z2164 106) u108 108),Z3298,Z1019⟩,⟨(R Z1311 u10 10),Z2434,Z3783,(R Z1311 u10 10)⟩,⟨Z1600,Z2790,Z3980,Z1600⟩⟩⟩,⟨⟨⟨Z160,(R Z1655 u92 92),Z2841,Z4003⟩,⟨(R u76 Z820 76),(R u101 Z1937 101),(R (R (R u60 (R (R Z3074 u52 52) u59 59) 60) u64 64) u188 188),Z4085⟩,⟨(R u85 Z1104 85),Z2276,Z3500,(R u85 Z1104 85)⟩,⟨(R u60 Z1407 60),(R Z2562 u52 52),Z3875,(R u60 Z1407 60)⟩⟩,⟨⟨(R Z350 u69 69),(R Z1761 u66 66),Z2909,Z4024⟩,⟨Z897,Z2020,(R Z3179 u64 64),Z4112⟩,⟨Z1188,(R u106 Z2367 106),Z3614,Z1188⟩,⟨Z1530,Z2630,Z3903,Z1530⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z1817,(R u121 Z2932 121),(R Z4046 u90 90)⟩,⟨Z971,Z2054,(R (R Z3236 u59 59) u64 64),Z4141⟩,⟨Z1226,Z2416,Z3722,Z1226⟩,⟨Z1585,Z2692,Z3961,Z1585⟩⟩,⟨⟨Z772,(R u37 (R Z1888 u5 5) 37),(R u60 (R u57 Z2948 57) 60),Z4065⟩,⟨(R Z1039 u92 92),Z2177,Z3305,(R Z1039 u92 92)⟩,⟨Z1341,(R Z2459 u64 64),Z3789,Z1341⟩,⟨Z1611,Z2795,(R Z3984 u90 90),Z1611⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R Z1630 u64 64),Z2804,Z3990⟩,⟨Z780,(R u101 Z1895 101),(R u121 Z2977 121),Z4071⟩,⟨(R u85 Z1060 85),Z2213,Z3321,(R u85 Z1060 85)⟩,⟨Z1386,Z2475,Z3828,Z1386⟩⟩,⟨⟨(R u76 Z184 76),(R u37 (R u1 Z1672 1) 37),Z2856,Z4009⟩,⟨Z830,(R u101 Z1986 101),(R u57 Z3106 57),Z4094⟩,⟨Z1128,(R u101 Z2316 101),Z3525,Z1128⟩,⟨(R u85 Z1475 85),Z2586,Z3881,(R u85 Z1475 85)⟩⟩,⟨⟨Z530,Z1787,(R u57 Z2917 57),(R Z4034 u90 90)⟩,⟨(R (R Z933 u66 66) u90 90),Z2029,Z3204,Z4128⟩,⟨Z1213,Z2388,Z3635,Z1213⟩,⟨Z1557,Z2645,(R Z3941 u78 78),Z1557⟩⟩,⟨⟨Z622,(R Z1844 u52 52),(R u121 Z2937 121),Z4052⟩,⟨Z985,Z2059,Z3260,Z4155⟩,⟨(R u57 Z1242 57),Z2424,Z3761,(R u57 Z1242 57)⟩,⟨Z1591,(R u101 (R u85 Z2736 85) 101),Z3968,Z1591⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1635,Z2813,Z3994⟩,⟨Z792,(R u37 Z1907 37),(R u121 Z3037 121),Z4075⟩,⟨(R u85 Z1065 85),(R Z2219 u108 108),Z3337,(R u85 Z1065 85)⟩,⟨(R Z1391 u92 92),(R Z2484 u108 108),Z3835,(R Z1391 u92 92)⟩⟩,⟨⟨Z261,(R u101 (R u65 Z1704 65) 101),(R (R Z2881 u52 52) u64 64),Z4015⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1996 101),(R u57 Z3118 57),Z4104⟩,⟨(R u85 Z1157 85),Z2344,Z3568,(R u85 Z1157 85)⟩,⟨Z1507,Z2591,Z3886,Z1507⟩⟩,⟨⟨(R u76 Z544 76),Z1800,(R u57 Z2925 57),(R Z4038 u90 90)⟩,⟨Z954,Z2042,Z3208,Z4133⟩,⟨Z1217,Z2401,Z3665,Z1217⟩,⟨Z1563,Z2677,(R Z3946 u78 78),Z1563⟩⟩,⟨⟨Z687,Z1860,(R u121 Z2941 121),Z4057⟩,⟨Z997,(R u121 (R u106 Z2096 106) 121),Z3292,Z4164⟩,⟨Z1290,Z2428,Z3776,Z1290⟩,⟨Z1597,Z2753,Z3974,Z1597⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1647,Z2838,Z4000⟩,⟨(R u76 Z810 76),(R u101 Z1933 101),(R u121 Z3041 121),Z4080⟩,⟨Z1076,(R u60 Z2229 60),Z3458,Z1076⟩,⟨(R u60 Z1398 60),(R u121 Z2516 121),Z3868,(R u60 Z1398 60)⟩⟩,⟨⟨Z309,Z1750,Z2906,Z4019⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z2000 101),(R u121 Z3143 121),Z4108⟩,⟨(R u85 Z1170 85),Z2358,Z3578,(R u85 Z1170 85)⟩,⟨Z1516,(R (R Z2615 u52 52) u59 59),Z3899,Z1516⟩⟩,⟨⟨(R u76 Z548 76),Z1811,(R (R u57 Z2929 57) u59 59),(R Z4043 u90 90)⟩,⟨Z968,Z2049,(R (R Z3232 u59 59) u64 64),Z4137⟩,⟨Z1222,Z2413,Z3716,Z1222⟩,⟨Z1582,Z2685,(R Z3952 u78 78),Z1582⟩⟩,⟨⟨Z747,(R Z1868 u108 108),(R u121 Z2945 121),Z4061⟩,⟨Z1034,Z2170,Z3299,Z1034⟩,⟨(R Z1312 u10 10),Z2435,Z3784,(R Z1312 u10 10)⟩,⟨Z1603,Z2792,Z3981,Z1603⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z1657 u92 92),Z2842,Z4004⟩,⟨(R u76 Z821 76),(R u101 Z1939 101),(R (R (R u60 (R Z3075 u59 59) 60) u64 64) u188 188),Z4086⟩,⟨(R u85 Z1106 85),(R u37 Z2281 37),Z3508,(R u85 Z1106 85)⟩,⟨(R u60 Z1409 60),(R Z2563 u52 52),Z3876,(R u60 Z1409 60)⟩⟩,⟨⟨Z378,Z1765,Z2910,Z4025⟩,⟨Z898,Z2021,(R Z3180 u64 64),Z4113⟩,⟨Z1197,Z2369,Z3615,Z1197⟩,⟨Z1541,Z2641,Z3905,Z1541⟩⟩,⟨⟨(R u76 Z596 76),Z1818,(R u121 Z2933 121),(R Z4048 u90 90)⟩,⟨Z972,Z2055,Z3247,Z4147⟩,⟨Z1227,Z2417,Z3756,Z1227⟩,⟨Z1586,(R Z2694 u124 124),Z3962,Z1586⟩⟩,⟨⟨Z775,(R u101 Z1889 101),(R u60 (R u57 Z2950 57) 60),Z4066⟩,⟨(R Z1040 u92 92),Z2179,Z3306,(R Z1040 u92 92)⟩,⟨Z1347,(R Z2460 u64 64),Z3791,Z1347⟩,⟨Z1617,Z2796,Z3985,Z1617⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
