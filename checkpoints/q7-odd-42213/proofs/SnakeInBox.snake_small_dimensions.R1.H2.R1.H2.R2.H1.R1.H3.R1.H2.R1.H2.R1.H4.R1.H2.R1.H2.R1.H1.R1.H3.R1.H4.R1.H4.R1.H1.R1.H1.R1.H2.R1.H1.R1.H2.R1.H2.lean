import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2604076 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3408153) (lf 548871) (lf 548871)) (node (lf 35736342700049) (lf 138552693194836) (lf 35736342700049) (lf 35736342700049)) (lf 69823350956063) (lf 69825498701911)) (node (node (lf 918828891648401540) (lf 3408225) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288670245) (lf 14295801989) (lf 61029808136231)) (node (node (lf 99516339626117) (lf 126454038577176) (lf 99516339626117) (lf 99516339626117)) (lf 12953460911) (lf 14027448463) (lf 974899)) (node (node (lf 1269787) (lf 105565196386356) (lf 1269787) (lf 1269787)) (lf 31339772813337) (lf 9076798002144061571222) (lf 9372081034554964132026))) (node (node (node (lf 10000343173) (lf 3375413) (lf 10000343173) (lf 10000343173)) (node (lf 123705863938201) (lf 16912449643) (lf 123705863938201) (lf 123705863938201)) (lf 105015911309471) (lf 140202833862815)) (node (node (lf 44533509398543) (lf 3482023) (lf 44533509398543) (lf 44533509398543)) (lf 1532079) (lf 4899528773) (lf 1941739)) (node (node (lf 47832447000599) (lf 123155772080156) (lf 47832447000599) (lf 47832447000599)) (lf 3959873587) (lf 15101206733) (lf 2056371)) (node (node (lf 1286173) (lf 116560447045686) (lf 1286173) (lf 1286173)) (lf 4228341787) (lf 14832853203) (lf 14093884496544902529118))) (node (node (node (lf 13355786375) (lf 3506497) (lf 13355786375) (lf 13355786375)) (lf 29140078370853) (lf 11806208974138999439392) (lf 12986944728738600452128)) (node (node (lf 10403111059) (lf 3408255) (lf 10403111059) (lf 10403111059)) (lf 15906218149) (lf 1695939) (lf 69826438291535)) (node (node (lf 118209782145171) (lf 15771877406) (lf 118209782145171) (lf 118209782145171)) (lf 93091568025198314593222676) (lf 8043744303020015894674) (lf 2007221)) (node (node (lf 1302559) (lf 15772155968) (lf 1302559) (lf 1302559)) (lf 68723839311917) (lf 68725987057693) (lf 141304359002305))) (node (node (node (lf 79791760605864921497911300) (lf 3375445) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 100617059377319) (lf 1597507) (lf 9445746396616225063072)) (node (node (lf 46732801187861) (lf 123154966773776) (lf 46732801187861) (lf 46732801187861)) (lf 12819226767) (lf 15906513101) (lf 17248936145)) (node (node (lf 10330428900450345582600) (lf 17046683683) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 93696104730989123407855654) (lf 9003002017000365523092) (lf 16577781975)) (node (node (lf 1318945) (lf 16912449603) (lf 1318945) (lf 1318945)) (lf 139101174472861) (lf 139103322218653) (lf 3326211)))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 1597573) (lf 1597573)) (node (lf 88521357631641) (lf 14362173526) (lf 88521357631641) (lf 88521357631641)) (lf 69823216672799) (lf 69825498701855)) (node (node (lf 9961593105863934074886) (lf 3539297) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 92919941079177) (lf 56630687899719) (lf 1071983720075411622)) (node (node (lf 6641530511650192507012) (lf 139648178307096) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879686313) (lf 16040845519) (lf 111830139851395718072385586)) (node (node (lf 102815008792731) (lf 116560312827956) (lf 102815008792731) (lf 102815008792731)) (lf 31339772715033) (lf 123709622509781) (lf 14020088513050675216444))) (node (node (node (lf 13221601413) (lf 3522869) (lf 13221601413) (lf 13221601413)) (node (lf 106113677861009) (lf 139654889193596) (lf 106113677861009) (lf 106113677861009)) (lf 140200551833775) (lf 140202699579599)) (node (node (lf 7674566190327676371080) (lf 3252619) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094042157) (lf 4899528713) (lf 1941613)) (node (node (lf 47832446984199) (lf 139648446742556) (lf 47832446984199) (lf 47832446984199)) (lf 12148170899) (lf 1008921229322190992) (lf 9224480056518695862450)) (node (node (lf 88521223397525) (lf 12214689846) (lf 88521223397525) (lf 88521223397525)) (lf 16845873339) (lf 16846151899) (lf 14093884494345342271550))) (node (node (node (lf 11208417415) (lf 3227975) (lf 11208417415) (lf 11208417415)) (lf 95119098552453) (lf 106115691323553) (lf 1585320401323032608)) (node (node (lf 14161240211) (lf 83572547584016) (lf 14161240211) (lf 14161240211)) (lf 8707709976289488437388) (lf 1925339) (lf 16040911055)) (node (node (lf 118209782145159) (lf 12080021539) (lf 118209782145159) (lf 118209782145159)) (lf 134702322458773) (lf 12544308438262509879316) (lf 974951)) (node (node (lf 86441664369572614550765582) (lf 1597512) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 95507501207548606221221916) (lf 105181121517887267174711324) (lf 17249050849))) (node (node (node (lf 84122371432581) (lf 3539285) (lf 84122371432581) (lf 84122371432581)) (lf 127005875314855) (lf 811075) (lf 15235326117)) (node (node (lf 86321931657363) (lf 86871619387416) (lf 86321931657363) (lf 86321931657363)) (lf 1450033) (lf 15906611405) (lf 140753462198480)) (node (node (lf 88520954929289) (lf 11274838056) (lf 88520954929289) (lf 88520954929289)) (lf 93696104730988573316399126) (lf 12618104422856248672326) (lf 7919796280)) (node (node (lf 53328528793629) (lf 14227767368) (lf 53328528793629) (lf 53328528793629)) (lf 139100905906333) (lf 139103053652125) (lf 3449251)))) (node (node (node (node (lf 106662426886276) (lf 3309863) (lf 106662426886276) (lf 106662426886276)) (node (lf 88521357598865) (lf 126458870415456) (lf 88521357598865) (lf 88521357598865)) (lf 106115691405471) (lf 123710025195735)) (node (node (lf 113810124972175) (lf 3178861) (lf 113810124972175) (lf 113810124972175)) (lf 92919873962120) (lf 127008023109831) (lf 843849)) (node (node (lf 7822230220957885309060) (lf 98966515908636) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106114751733905) (lf 53331750412361) (lf 2007251)) (node (node (lf 102815008776339) (lf 12080472116) (lf 102815008776339) (lf 102815008776339)) (lf 4362543157) (lf 123159866687700) (lf 139104127525053))) (node (node (node (lf 7231862348606289805445) (lf 3506487) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8264866511433774596240) (lf 9371810785588751548590) (lf 9371954918371161194702)) (node (node (lf 7674638256168252833928) (lf 3375485) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7315365933) (lf 12101424440460528091144) (lf 1941709)) (node (node (lf 87421443301511) (lf 100066161770526) (lf 87421443301511) (lf 87421443301511)) (lf 1482805) (lf 6107619411) (lf 958517)) (node (node (lf 103914386186389) (lf 12885450816) (lf 103914386186389) (lf 103914386186389)) (lf 16845856923) (lf 9224371956933029675162) (lf 9445881521099734106334))) (node (node (node (lf 1122313) (lf 3457353) (lf 1122313) (lf 1122313)) (lf 11342749829) (lf 141300197728433) (lf 123709890961617)) (node (node (lf 29138736029715) (lf 92368640737296) (lf 29138736029715) (lf 29138736029715)) (lf 3288719375) (lf 6241787981) (lf 16040714415)) (node (node (lf 1253401) (lf 1597475) (lf 1253401) (lf 1253401)) (lf 1098977826827436180) (lf 121510599237829) (lf 8523800663)) (node (node (lf 122608365609119) (lf 14362894422) (lf 122608365609119) (lf 122608365609119)) (lf 103916399665309) (lf 139103053766869) (lf 1157564759124213952))) (node (node (node (lf 684626317392527492) (lf 3473751) (lf 684626317392527492) (lf 684626317392527492)) (lf 127005338427527) (lf 1859779) (lf 129757540286628)) (node (node (lf 117108525670547) (lf 100065759117336) (lf 117108525670547) (lf 117108525670547)) (lf 35737416605737) (lf 6376005711) (lf 140753461969072)) (node (node (lf 119307280490633) (lf 117659019165736) (lf 119307280490633) (lf 119307280490633)) (lf 135802505322647) (lf 12618104422856248573974) (lf 8389615675)) (node (node (lf 53328528793617) (lf 876616) (lf 53328528793617) (lf 53328528793617)) (lf 9298010295745849426076) (lf 9298167940976811278492) (lf 3211529)))) (node (node (node (node (lf 2483200005) (lf 3260715) (lf 2483200005) (lf 2483200005)) (node (lf 123705863954577) (lf 15435915366) (lf 123705863954577) (lf 123705863954577)) (lf 140200686117047) (lf 140202833862871)) (node (node (lf 927828394321764486) (lf 3211631) (lf 927828394321764486) (lf 927828394321764486)) (lf 10994736881380318609442) (lf 1035945575865442498) (lf 893035)) (node (node (lf 17044108140551) (lf 13087506460) (lf 17044108140551) (lf 17044108140551)) (lf 1466419) (lf 12396576851988690042896) (lf 2023635)) (node (node (lf 981871590655615122) (lf 105565330604086) (lf 981871590655615122) (lf 981871590655615122)) (lf 4362543129) (lf 6376104027) (lf 9445872513899808129212))) (node (node (node (lf 4764917767) (lf 3350935) (lf 4764917767) (lf 4764917767)) (lf 319523) (lf 35738356260897) (lf 9371954918370892693662)) (node (node (lf 10134659219) (lf 3506557) (lf 10134659219) (lf 10134659219)) (lf 11879686285) (lf 1695949) (lf 15906480301)) (node (node (lf 118207768879239) (lf 116558836432926) (lf 118207768879239) (lf 118207768879239)) (lf 93091568025198314593337380) (lf 14295916691) (lf 2072821)) (node (node (lf 6936696433977169445004) (lf 117660629778496) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570860085) (lf 68725987057749) (lf 9445881518900173848766))) (node (node (node (lf 40133852209157) (lf 3260747) (lf 40133852209157) (lf 40133852209157)) (lf 12148056197) (lf 1153027620231151776) (lf 9445746397716005191888)) (node (node (lf 46731190542357) (lf 13087408144) (lf 46731190542357) (lf 46731190542357)) (lf 16040468655) (lf 7315628109) (lf 9372022478413690945710)) (node (node (lf 10330320810210796666888) (lf 15033172003) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 34638441930803) (lf 9003002018649834406084) (lf 7986667575)) (node (node (lf 8191210140627843104918) (lf 15436636262) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557138589) (lf 139103322218709) (lf 3227907))) (node (node (node (lf 86321394720901) (lf 3490139) (lf 86321394720901) (lf 86321394720901)) (lf 1035927981531652230) (lf 11953832472922519257092) (lf 1892455)) (node (node (lf 117108525703317) (lf 10201137176) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783081) (lf 7449731143) (lf 958547)) (node (node (lf 972865490711134356) (lf 15771959336) (lf 972865490711134356) (lf 972865490711134356)) (lf 1107989974220161174) (lf 119311441649815) (lf 16980598971)) (node (node (lf 53328528777241) (lf 117661971955796) (lf 53328528777241) (lf 53328528777241)) (lf 35738356211743) (lf 53332690034775) (lf 3178773))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424537) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 53328528744465) (lf 139652204838996) (lf 53328528744465) (lf 53328528744465)) (lf 69823216705591) (lf 53332690001951)) (node (node (lf 918828892453707908) (lf 3440993) (lf 918828892453707908) (lf 918828892453707908)) (lf 3825606697) (lf 954875284410613892) (lf 131407143297191)) (node (node (lf 117108525670533) (lf 10201423896) (lf 117108525670533) (lf 117108525670533)) (lf 11879702673) (lf 14966972615) (lf 1007699)) (node (node (lf 32437673631771) (lf 12080144436) (lf 32437673631771) (lf 32437673631771)) (lf 3825655861) (lf 9076770979996205891734) (lf 2072701))) (node (node (node (lf 11074084997) (lf 3391797) (lf 11074084997) (lf 11074084997)) (node (lf 106113677893777) (lf 16913358972) (lf 106113677893777) (lf 106113677893777)) (lf 140200551866551) (lf 140202699612375)) (node (node (lf 82209907429036952849072136) (lf 3359091) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1925295) (lf 40136939708425) (lf 1958123)) (node (node (lf 47832446984211) (lf 126454307012636) (lf 47832446984211) (lf 47832446984211)) (lf 3691405331) (lf 123709085556881) (lf 1859795)) (node (node (lf 33537051025429) (lf 117659958689846) (lf 33537051025429) (lf 33537051025429)) (lf 12819341499) (lf 16846135515) (lf 14093884496544902529086))) (node (node (node (lf 10134610055) (lf 3522881) (lf 10134610055) (lf 10134610055)) (lf 29139809902597) (lf 106115691421873) (lf 1585320401457348640)) (node (node (lf 12013723795) (lf 3441023) (lf 12013723795) (lf 12013723795)) (lf 12684992653) (lf 1794255) (lf 69826438291503)) (node (node (lf 100615985488007) (lf 138549069316126) (lf 100615985488007) (lf 100615985488007)) (lf 103915996995749) (lf 1744981) (lf 16443416757)) (node (node (lf 34636831121431) (lf 138551351017536) (lf 34636831121431) (lf 34636831121431)) (lf 68723839311901) (lf 68725718556749) (lf 17249067233))) (node (node (node (lf 84122371432583) (lf 3391829) (lf 84122371432583) (lf 84122371432583)) (lf 96218610196615) (lf 565315) (lf 13060772241828601151522)) (node (node (lf 83417800140907063963435012) (lf 126453501706256) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040583343) (lf 14832738501) (lf 17248936113)) (node (node (lf 88520954929301) (lf 98967321215016) (lf 88520954929301) (lf 88520954929301)) (lf 93696104730989123407855638) (lf 9003002018649834291348) (lf 16577781943)) (node (node (lf 18144022470681) (lf 16913031292) (lf 18144022470681) (lf 18144022470681)) (lf 103915996946589) (lf 139103053717709) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 1204359) (lf 1204359)) (node (lf 88521357631633) (lf 15772336214) (lf 88521357631633) (lf 88521357631633)) (lf 69823216607263) (lf 69825364418639)) (node (node (lf 87420906365063) (lf 3228003) (lf 87420906365063) (lf 87420906365063)) (lf 792726454291169416) (lf 47833655336967) (lf 1108012517094375590)) (node (node (lf 7822122132367603810436) (lf 86871887822876) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751766673) (lf 14966972559) (lf 2023669)) (node (node (lf 120407194837147) (lf 117659824472116) (lf 120407194837147) (lf 120407194837147)) (lf 3825655849) (lf 119311441764505) (lf 14020088509751603462204))) (node (node (node (lf 11074183301) (lf 3359031) (lf 11074183301) (lf 11074183301)) (lf 123705863905425) (lf 140200551833759) (lf 122609976598687)) (node (node (lf 7674638247921714299016) (lf 3449251) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288702989) (lf 5436416069) (lf 68726792233005)) (node (node (lf 87421443301523) (lf 10603487262) (lf 87421443301523) (lf 87421443301523)) (lf 12550856883) (lf 1728595) (lf 2007157)) (node (node (lf 103914654638235) (lf 15772074038) (lf 103914654638235) (lf 103914654638235)) (lf 12819325083) (lf 14967070875) (lf 141304358985919))) (node (node (node (lf 13355901063) (lf 3375433) (lf 13355901063) (lf 13355901063)) (lf 11611218085) (lf 141300197744817) (lf 123710025212065)) (node (node (lf 7748434236364146507923) (lf 85771570872336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1433647) (lf 1053962173398220994) (lf 16040911023)) (node (node (lf 6715326495144419672198) (lf 12214255651) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 846776247694688404) (lf 12544308434414017740820) (lf 974935)) (node (node (lf 88521357615255) (lf 14227767363) (lf 88521357615255) (lf 88521357615255)) (lf 106115557187765) (lf 123709890978005) (lf 17249050817))) (node (node (node (lf 92918464454789) (lf 3359063) (lf 92918464454789) (lf 92918464454789)) (lf 127004935774343) (lf 1614019) (lf 15906414757)) (node (node (lf 99516071190675) (lf 10200834072) (lf 99516071190675) (lf 99516071190675)) (lf 35737416622121) (lf 14832738445) (lf 140753462198448)) (node (node (lf 119307817394327) (lf 13087604776) (lf 119307817394327) (lf 119307817394327)) (lf 105015642841239) (lf 12617996332616565440534) (lf 2056315)) (node (node (lf 35736342749209) (lf 14362001480) (lf 35736342749209) (lf 35736342749209)) (lf 7084401006900703232156) (lf 9298167940976811344076) (lf 3514795)))) (node (node (node (node (lf 1089541) (lf 3162411) (lf 1089541) (lf 1089541)) (node (lf 106113677910169) (lf 15772418144) (lf 106113677910169) (lf 106113677910169)) (lf 140200686117051) (lf 140202833862875)) (node (node (lf 96217938911367) (lf 3244397) (lf 96217938911367) (lf 96217938911367)) (lf 96768366002312) (lf 118211393151111) (lf 843817)) (node (node (lf 1237015) (lf 100066027552796) (lf 1237015) (lf 1237015)) (lf 12953460905) (lf 53331750395977) (lf 2007219)) (node (node (lf 120407194820755) (lf 15772057652) (lf 120407194820755) (lf 120407194820755)) (lf 3825639465) (lf 119311374647448) (lf 9445872513900345131228))) (node (node (node (lf 4764803079) (lf 3522871) (lf 4764803079) (lf 4764803079)) (lf 8265006124671624773776) (lf 9371810785588751483038) (lf 8265145767599913156766)) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (lf 7315234829) (lf 647245) (lf 1941677)) (node (node (lf 100615985504407) (lf 10603749406) (lf 100615985504407) (lf 100615985504407)) (lf 33538661834773) (lf 5839151123) (lf 8389566549)) (node (node (lf 121506572230805) (lf 13087801408) (lf 121506572230805) (lf 121506572230805)) (lf 9224227824150620029082) (lf 1810525) (lf 9445881521099734106302))) (node (node (node (lf 22541666164743) (lf 3162443) (lf 22541666164743) (lf 22541666164743)) (lf 99517413499013) (lf 141300197728417) (lf 123709890961569)) (node (node (lf 46730922074131) (lf 98965710602256) (lf 46730922074131) (lf 46730922074131)) (lf 7449600047) (lf 7315529805) (lf 140203773452495)) (node (node (lf 18143619768341) (lf 589859) (lf 18143619768341) (lf 18143619768341)) (lf 9002857884217955877012) (lf 121510599237781) (lf 8523800631)) (node (node (lf 122608365592727) (lf 15033172035) (lf 122608365592727) (lf 122608365592727)) (lf 139100906021045) (lf 121510733455517) (lf 3162371))) (node (node (node (lf 756683911430455428) (lf 3490135) (lf 756683911430455428) (lf 756683911430455428)) (lf 127005875298439) (lf 1613893) (lf 134155586797732)) (node (node (lf 117110136283283) (lf 105563317338136) (lf 117110136283283) (lf 117110136283283)) (lf 35737416605713) (lf 7449747535) (lf 140753327751344)) (node (node (lf 119307817394313) (lf 123156577386536) (lf 119307817394313) (lf 119307817394313)) (lf 135801968320663) (lf 103367511432038389123694614) (lf 8523833435)) (node (node (lf 53330676293663) (lf 1925192) (lf 53330676293663) (lf 53330676293663)) (lf 1564735) (lf 9298154428528259072156) (lf 3211535)))) (node (node (node (node (lf 4630683653) (lf 3309867) (lf 4630683653) (lf 4630683653)) (node (lf 123708011454623) (lf 15772467302) (lf 123708011454623) (lf 123708011454623)) (lf 106115691307167) (lf 123710025162911)) (node (node (lf 927837190414786694) (lf 3244399) (lf 927837190414786694) (lf 927837190414786694)) (lf 1433773) (lf 963883583311200390) (lf 909419)) (node (node (lf 30238650343447) (lf 10469572636) (lf 30238650343447) (lf 30238650343447)) (lf 3691421747) (lf 15101206735) (lf 2023603)) (node (node (lf 981886983952629915) (lf 12214362166) (lf 981886983952629915) (lf 981886983952629915)) (lf 3825541145) (lf 6376087635) (lf 9335178535360133824700))) (node (node (node (lf 9597689991) (lf 3375425) (lf 9597689991) (lf 9597689991)) (lf 417827) (lf 11806208975238779568176) (lf 9371950412022486253726)) (node (node (lf 10403094675) (lf 3539325) (lf 10403094675) (lf 10403094675)) (lf 15906250925) (lf 1679555) (lf 16980484301)) (node (node (lf 118209782161559) (lf 117658348077086) (lf 118209782161559) (lf 118209782161559)) (lf 93091568025198314593337364) (lf 14698602707) (lf 16980549845)) (node (node (lf 8117288054694580748428) (lf 123158187999296) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738221977629) (lf 53332555767837) (lf 9408965512754617893054))) (node (node (node (lf 22541666230281) (lf 3293515) (lf 22541666230281) (lf 22541666230281)) (lf 810742502202318980) (lf 9445602264933595480224) (lf 9445746397716005191840)) (node (node (lf 29138736029701) (lf 9664266256) (lf 29138736029701) (lf 29138736029701)) (lf 12819226791) (lf 7315496973) (lf 17248936173)) (node (node (lf 10330428900450345598996) (lf 15435874339) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 31339772796951) (lf 8117540287063797563540) (lf 17114783975)) (node (node (lf 8191210140627843104910) (lf 876611) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 139101174472885) (lf 123709890928797) (lf 3252619))) (node (node (node (lf 95118293082253) (lf 3277149) (lf 95118293082253) (lf 95118293082253)) (lf 1384489) (lf 14295867589) (lf 7449927751)) (node (node (lf 99516071190661) (lf 116558433779736) (lf 99516071190661) (lf 99516071190661)) (lf 97318524493969) (lf 14027448519) (lf 958515)) (node (node (lf 972861642219094152) (lf 138549740404776) (lf 972861642219094152) (lf 972861642219094152)) (lf 1107986125593821334) (lf 122609976533143) (lf 17114816731)) (node (node (lf 35736342732817) (lf 123159530176596) (lf 35736342732817) (lf 35736342732817)) (lf 69823350956087) (lf 69825498701915) (lf 3227925))))) (node (node (node (node (node (lf 1106053) (lf 3490073) (lf 1106053) (lf 1106053)) (node (lf 53330676293657) (lf 123159664394326) (lf 53330676293657) (lf 53330676293657)) (lf 69823216705567) (lf 69825498701903)) (node (node (lf 25840603766799) (lf 3490145) (lf 25840603766799) (lf 25840603766799)) (lf 3288670217) (lf 1630279) (lf 1108016365720846534)) (node (node (lf 117110136348821) (lf 15771828248) (lf 117110136348821) (lf 117110136348821)) (lf 106114751766697) (lf 16040714439) (lf 1007667)) (node (node (lf 50029859676187) (lf 13087703092) (lf 50029859676187) (lf 50029859676187)) (lf 35737953558553) (lf 9076798002144061472918) (lf 14020088513050675347548))) (node (node (node (lf 13221568645) (lf 3424565) (lf 13221568645) (lf 13221568645)) (node (lf 123705863938193) (lf 17046683755) (lf 123705863938193) (lf 123705863938193)) (lf 140200551866527) (lf 122610245099679)) (node (node (lf 114909770817673) (lf 3391859) (lf 114909770817673) (lf 114909770817673)) (lf 128655344124076) (lf 5436416071) (lf 1925347)) (node (node (lf 47830836371463) (lf 15771861020) (lf 47830836371463) (lf 47830836371463)) (lf 12282405043) (lf 14027432081) (lf 1859763)) (node (node (lf 85837127663781805736280084) (lf 123157516910646) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12685107379) (lf 14832853147) (lf 14093884496544902398014))) (node (node (node (lf 11208351879) (lf 3547567) (lf 11208351879) (lf 11208351879)) (lf 10773096719422698307588) (lf 106115691421857) (lf 12986944728738600452128)) (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (lf 15906349229) (lf 1925327) (lf 13503516619794991923246)) (node (node (lf 118208171532423) (lf 139648580960286) (lf 118208171532423) (lf 118208171532423)) (lf 103915996881045) (lf 51132995510293) (lf 2023543)) (node (node (lf 86441664369572614550798358) (lf 139650862661696) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 33538661785629) (lf 68725718556701) (lf 17249067201))) (node (node (node (lf 92918464454791) (lf 3424597) (lf 92918464454791) (lf 92918464454791)) (lf 127005338443943) (lf 581699) (lf 1892579)) (node (node (lf 83418980840616371656237074) (lf 138548129792016) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 16040452239) (lf 15906480325) (lf 16040730801)) (node (node (lf 84122774184073) (lf 100066832859176) (lf 84122774184073) (lf 84122774184073)) (lf 93696104703966975552176150) (lf 1761367) (lf 16577650871)) (node (node (lf 18144022470673) (lf 17046683715) (lf 18144022470673) (lf 18144022470673)) (lf 139100905971885) (lf 121510330736797) (lf 3375365)))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 1597575) (lf 1597575)) (node (lf 106113677910173) (lf 138552827412566) (lf 106113677910173) (lf 106113677910173)) (lf 96114251522628260181950494) (lf 69825364418591)) (node (node (lf 113809185431687) (lf 3309923) (lf 113809185431687) (lf 113809185431687)) (lf 96768366002340) (lf 56630687948871) (lf 1108016365720617126)) (node (node (lf 7822230220957885309074) (lf 10469269532) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12953460909) (lf 16040714383) (lf 2056437)) (node (node (lf 102814874558611) (lf 123157382692916) (lf 102814874558611) (lf 102814874558611)) (lf 3825655833) (lf 123709622509721) (lf 139105067180253))) (node (node (node (lf 13221666949) (lf 3408183) (lf 13221666949) (lf 13221666949)) (lf 123708011454617) (lf 140200551768223) (lf 140202699579551)) (node (node (lf 7674638256168252850316) (lf 3187075) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315267629) (lf 4899512329) (lf 1639370194860736556)) (node (node (lf 100615582834835) (lf 92369580261406) (lf 100615582834835) (lf 100615582834835)) (lf 12282388627) (lf 5839167571) (lf 1024117)) (node (node (lf 121506840682651) (lf 138550679928886) (lf 121506840682651) (lf 121506840682651)) (lf 16845889723) (lf 14698569883) (lf 141304358756543))) (node (node (node (lf 13356032135) (lf 3408201) (lf 13356032135) (lf 13356032135)) (lf 99517145063557) (lf 141300197744801) (lf 123710025179297)) (node (node (lf 1220629) (lf 86871082516496) (lf 1220629) (lf 1220629)) (lf 3288719399) (lf 1679437) (lf 17114718415)) (node (node (lf 7895918115861830975622) (lf 12885426211) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1098981675319574692) (lf 102762974726246480931749908) (lf 974903)) (node (node (lf 122606352326811) (lf 14228676692) (lf 122606352326811) (lf 122606352326811)) (lf 106115557187741) (lf 139103322218715) (lf 141304224555201))) (node (node (node (lf 92919001325701) (lf 3408215) (lf 92919001325701) (lf 92919001325701)) (lf 100617059360903) (lf 1630403) (lf 134156258132164)) (node (node (lf 117108257235091) (lf 92369177608216) (lf 117108257235091) (lf 117108257235091)) (lf 26941189333009) (lf 1695823) (lf 130857723101360)) (node (node (lf 119307280507017) (lf 11274879016) (lf 119307280507017) (lf 119307280507017)) (lf 105015642742935) (lf 12618104422856248672278) (lf 8523849851)) (node (node (lf 53328528793625) (lf 15033172040) (lf 53328528793625) (lf 53328528793625)) (lf 9298023808194401697964) (lf 8265136760400524181660) (lf 3547567)))) (node (node (node (node (lf 1409359877) (lf 3195179) (lf 1409359877) (lf 1409359877)) (node (lf 123705863954585) (lf 138553498501216) (lf 123705863954585) (lf 123705863954585)) (lf 106115691372719) (lf 123710025195679)) (node (node (lf 113810124955783) (lf 3309933) (lf 113810124955783) (lf 113810124955783)) (lf 96768365985928) (lf 127007486173319) (lf 6912811049)) (node (node (lf 17044108140563) (lf 105563585773596) (lf 17044108140563) (lf 17044108140563)) (lf 11879653521) (lf 53331750395921) (lf 2056439)) (node (node (lf 120409073901723) (lf 138550545711156) (lf 120409073901723) (lf 120409073901723)) (lf 3825639449) (lf 123159866687640) (lf 9445872513900345131196))) (node (node (node (lf 4764852231) (lf 3326269) (lf 4764852231) (lf 4764852231)) (lf 8265006124671490523280) (lf 9371806279240076607646) (lf 9371954918371161194654)) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (lf 11879686309) (lf 647235) (lf 16980484301)) (node (node (lf 118208171548823) (lf 13087522846) (lf 118208171548823) (lf 118208171548823)) (lf 33538930286613) (lf 14430150867) (lf 8389566517)) (node (node (lf 121506840682637) (lf 12885491776) (lf 121506840682637) (lf 121506840682637)) (lf 1548349) (lf 68725987057755) (lf 9445881521099733975230))) (node (node (node (lf 40133852209159) (lf 3195211) (lf 40133852209159) (lf 40133852209159)) (lf 12148121765) (lf 869299194305052832) (lf 141302345474257)) (node (node (lf 15944596496389) (lf 100065222246416) (lf 15944596496389) (lf 15944596496389)) (lf 11879702695) (lf 6241755205) (lf 140203773452463)) (node (node (lf 31337759301653) (lf 14227767331) (lf 31337759301653) (lf 31337759301653)) (lf 1098981675319459988) (lf 119311307415701) (lf 7986798679)) (node (node (lf 7010483411371519295630) (lf 15033983072) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 139100906021021) (lf 139103053766813) (lf 3187075))) (node (node (node (lf 24740957921293) (lf 3539287) (lf 24740957921293) (lf 24740957921293)) (lf 819750800968704134) (lf 46734412161093) (lf 1099008066618687652)) (node (node (lf 86321931657349) (lf 10201096216) (lf 86321931657349) (lf 86321931657349)) (lf 35737416572945) (lf 5436465167) (lf 974965)) (node (node (lf 720660063086346376) (lf 126455112319016) (lf 720660063086346376) (lf 720660063086346376)) (lf 855784546461073558) (lf 119311441748167) (lf 17114833147)) (node (node (lf 18143888220177) (lf 16912449608) (lf 18143888220177) (lf 18143888220177)) (lf 35738356244511) (lf 9298167940976408625308) (lf 3293455)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3326251) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 88521223381137) (lf 138553901154406) (lf 88521223381137) (lf 88521223381137)) (lf 140200686117039) (lf 140202833862863)) (node (node (lf 927837191354310790) (lf 3285391) (lf 927837191354310790) (lf 927837191354310790)) (lf 1532077) (lf 1035941177349128326) (lf 876643)) (node (node (lf 47830836387863) (lf 116558702215196) (lf 47830836387863) (lf 47830836387863)) (lf 3959857203) (lf 123709085573265) (lf 2056419)) (node (node (lf 981886983818403986) (lf 13087719478) (lf 981886983818403986) (lf 981886983818403986)) (lf 1531963) (lf 104576584825608357357961242) (lf 9445872510601273245884))) (node (node (node (lf 10134560903) (lf 3408193) (lf 10134560903) (lf 10134560903)) (lf 811043) (lf 11806208975238779568160) (lf 1843297)) (node (node (lf 12013707411) (lf 3359103) (lf 12013707411) (lf 12013707411)) (lf 12684992677) (lf 1794253) (lf 16980484269)) (node (node (lf 100615985488019) (lf 123155906297886) (lf 100615985488019) (lf 100615985488019)) (lf 93091568007182266614972436) (lf 14430134419) (lf 16980549813)) (node (node (lf 8117414157133615939732) (lf 126456722931776) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311925) (lf 68725987057741) (lf 17249067261))) (node (node (node (lf 40133852274697) (lf 3342667) (lf 40133852274697) (lf 40133852274697)) (lf 1368103) (lf 1153027620231053472) (lf 9445746397716005126304)) (node (node (lf 46730922074117) (lf 116557896908816) (lf 46730922074117) (lf 46730922074117)) (lf 11745419407) (lf 14027432133) (lf 16040960209)) (node (node (lf 10330428896601853558792) (lf 1925155) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 34638441930775) (lf 9003002018649834406036) (lf 17114783959)) (node (node (lf 8191210140627843072142) (lf 1925187) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115557073053) (lf 139103322218701) (lf 3260675))) (node (node (node (lf 112710479126669) (lf 3318163) (lf 112710479126669) (lf 112710479126669)) (lf 3288670247) (lf 117111747289221) (lf 7449927719)) (node (node (lf 117108257235077) (lf 117657945423896) (lf 117108257235077) (lf 117108257235077)) (lf 11879702697) (lf 14966989007) (lf 1007735)) (node (node (lf 972865490711134344) (lf 139649252048936) (lf 972865490711134344) (lf 972865490711134344)) (lf 1107989974220062870) (lf 9076798002144061571270) (lf 17114816699)) (node (node (lf 53328528777233) (lf 126458065109076) (lf 53328528777233) (lf 53328528777233)) (lf 35738356146207) (lf 53332690034719) (lf 3277077))))) (node (node (node (node (node (lf 1204357) (lf 3522841) (lf 1204357) (lf 1204357)) (node (lf 53330676293649) (lf 126458199326806) (lf 53330676293649) (lf 53330676293649)) (lf 69823216672815) (lf 53332689936415)) (node (node (lf 43432789811215) (lf 3514795) (lf 43432789811215) (lf 43432789811215)) (lf 97318121824421) (lf 47834058006599) (lf 1108016365720846502)) (node (node (lf 117110136283269) (lf 138548666662936) (lf 117110136283269) (lf 117110136283269)) (lf 97318390276241) (lf 13893165199) (lf 679987)) (node (node (lf 87421711769747) (lf 12080185396) (lf 87421711769747) (lf 87421711769747)) (lf 4362543159) (lf 9076798001593970114710) (lf 14020088513050675347516))) (node (node (node (lf 11074117765) (lf 3506485) (lf 11074117765) (lf 11074117765)) (node (lf 123708011454621) (lf 17047576702) (lf 123708011454621) (lf 123708011454621)) (lf 105015642808479) (lf 140202699612319)) (node (node (lf 6493974569610265067656) (lf 3506547) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1417261) (lf 44535120453641) (lf 2056427)) (node (node (lf 47832447049751) (lf 138548935098396) (lf 47832447049751) (lf 47832447049751)) (lf 12550840499) (lf 15101206673) (lf 1728691)) (node (node (lf 85837127663781805736230924) (lf 126456051843126) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12685107355) (lf 14967070931) (lf 14093884496544365527102))) (node (node (node (lf 13355835527) (lf 3227973) (lf 13355835527) (lf 13355835527)) (lf 99517413531813) (lf 141300197744829) (lf 1585320401457250336)) (node (node (lf 12013756563) (lf 3539327) (lf 12013756563) (lf 12013756563)) (lf 15906218125) (lf 1794243) (lf 17114718439)) (node (node (lf 118209782210711) (lf 11274616867) (lf 118209782210711) (lf 118209782210711)) (lf 134702859460773) (lf 12544308438262509879364) (lf 1040503)) (node (node (lf 86441664369572614550798350) (lf 589891) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 68723570810909) (lf 68725718491165) (lf 141304358772929))) (node (node (node (lf 92919001325703) (lf 3490133) (lf 92919001325703) (lf 92919001325703)) (lf 100616656707719) (lf 680003) (lf 15906660517)) (node (node (lf 83418980840616371454885892) (lf 85772107743256) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 8781505959783715618958) (lf 13758931085) (lf 15906513073)) (node (node (lf 119307280507029) (lf 105564391079976) (lf 119307280507029) (lf 119307280507029)) (lf 93696104730989123407757334) (lf 47834326425623) (lf 974905)) (node (node (lf 35736342749213) (lf 17047249022) (lf 35736342749213) (lf 35736342749213)) (lf 139100905971869) (lf 139103053717661) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 3227941) (lf 1597587) (lf 1597587)) (node (lf 123705863954589) (lf 139652339056726) (lf 123705863954589) (lf 123705863954589)) (lf 106115691405495) (lf 69825364353055)) (node (node (lf 96217938927759) (lf 3342691) (lf 96217938927759) (lf 96217938927759)) (lf 792726454291169416) (lf 98531217785703672605851654) (lf 9076870067985174806694)) (node (node (lf 7822230220957683957892) (lf 92369446043676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879686289) (lf 1712209) (lf 2007267)) (node (node (lf 120407060603027) (lf 126455917625396) (lf 120407060603027) (lf 120407060603027)) (lf 35737953542169) (lf 123709622493337) (lf 141304224522429))) (node (node (node (lf 13221798021) (lf 3424567) (lf 13221798021) (lf 13221798021)) (lf 123708011454609) (lf 7084410014100092207262) (lf 140202699514015)) (node (node (lf 7674638256168252850312) (lf 3219847) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7315234853) (lf 5436416009) (lf 2072813)) (node (node (lf 118207768879251) (lf 98966650126366) (lf 118207768879251) (lf 118207768879251)) (lf 12550824083) (lf 6107603027) (lf 958549)) (node (node (lf 86322065875085) (lf 139650191573046) (lf 86322065875085) (lf 86322065875085)) (lf 12550824091) (lf 16846119067) (lf 140203773386943))) (node (node (node (lf 7305658333200028598407) (lf 3424585) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12148088997) (lf 106115557105825) (lf 141302345490593)) (node (node (lf 15944596496403) (lf 9663963152) (lf 15944596496403) (lf 15944596496403)) (lf 4228259887) (lf 5436448837) (lf 17114718383)) (node (node (lf 7896026205551422750854) (lf 548899) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1098981675319574676) (lf 12544308438262509764628) (lf 8523800679)) (node (node (lf 122606352326807) (lf 14362001475) (lf 122606352326807) (lf 122606352326807)) (lf 139101174472891) (lf 123709890977949) (lf 17248821441))) (node (node (node (lf 92919001391241) (lf 3424599) (lf 92919001391241) (lf 92919001391241)) (lf 127005875364007) (lf 1728707) (lf 134156258132132)) (node (node (lf 99516339626131) (lf 98966247473176) (lf 99516339626131) (lf 99516339626131)) (lf 35737416622097) (lf 5436465223) (lf 1153052362329948336)) (node (node (lf 119307817394325) (lf 116559507521576) (lf 119307817394325) (lf 119307817394325)) (lf 135802505322663) (lf 12618104419007622332438) (lf 8389615707)) (node (node (lf 35736342749201) (lf 15435874376) (lf 35736342749201) (lf 35736342749201)) (lf 9298023808194401632412) (lf 9298167940976811344028) (lf 3383707)))) (node (node (node (node (lf 4630585349) (lf 3244331) (lf 4630585349) (lf 4630585349)) (node (lf 106113677910161) (lf 139653010145376) (lf 106113677910161) (lf 106113677910161)) (lf 106115691372703) (lf 123710025162959)) (node (node (lf 113811198828687) (lf 3342701) (lf 113811198828687) (lf 113811198828687)) (lf 876591) (lf 127008023044231) (lf 598057)) (node (node (lf 47830433718291) (lf 10469531676) (lf 47830433718291) (lf 47830433718291)) (lf 12953460881) (lf 53331750363153) (lf 2023651)) (node (node (lf 837756402579759250) (lf 139650057355316) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362543145) (lf 123159866671256) (lf 9445872513900345000124))) (node (node (node (lf 2617434119) (lf 3277119) (lf 2617434119) (lf 2617434119)) (lf 303139) (lf 1581121) (lf 9371954918371161129118)) (node (node (lf 1812111379) (lf 3441021) (lf 1812111379) (lf 1812111379)) (lf 12685025453) (lf 12175328519692063703106) (lf 16980484269)) (node (node (lf 100615582834823) (lf 10603790366) (lf 100615582834823) (lf 100615582834823)) (lf 93089501971846011145191444) (lf 14698586323) (lf 7852433461)) (node (node (lf 121508719763613) (lf 116561118134336) (lf 121508719763613) (lf 121508719763613)) (lf 68723839311931) (lf 53332555816989) (lf 9445881521099197104318))) (node (node (node (lf 22541666164741) (lf 3244363) (lf 22541666164741) (lf 22541666164741)) (lf 11611185285) (lf 1153027620231151792) (lf 123709890896033)) (node (node (lf 29139004497941) (lf 9664225296) (lf 29139004497941) (lf 29139004497941)) (lf 12819243183) (lf 7315497029) (lf 131407143362735)) (node (node (lf 31338296188949) (lf 14362001443) (lf 31338296188949) (lf 31338296188949)) (lf 1499191) (lf 121510330671253) (lf 7986798647)) (node (node (lf 8191075032088930599054) (lf 15435874371) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115557138605) (lf 123709890928845) (lf 3195139))) (node (node (node (lf 42333143965709) (lf 3391835) (lf 42333143965709) (lf 42333143965709)) (lf 1035923583082487942) (lf 46734143692805) (lf 134156257886372)) (node (node (lf 99516339658901) (lf 13087473688) (lf 99516339658901) (lf 99516339658901)) (lf 11215841098488869093392) (lf 6375989319) (lf 1007733)) (node (node (lf 7969714099905612644488) (lf 11275165736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1107989974220161190) (lf 122610110881991) (lf 16980599003)) (node (node (lf 35736342732825) (lf 17046683720) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956091) (lf 1826911) (lf 3522833)))) (node (node (node (node (lf 9463472261) (lf 3309873) (lf 9463472261) (lf 9463472261)) (node (lf 106113677893785) (lf 139653412798566) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117023) (lf 123710025097375)) (node (node (lf 1187857) (lf 3342703) (lf 1187857) (lf 1187857)) (lf 1925293) (lf 1035945575395639430) (lf 1007723)) (node (node (lf 47830433718279) (lf 117658213859356) (lf 47830433718279) (lf 47830433718279)) (lf 3557187603) (lf 14027448465) (lf 2056403)) (node (node (lf 981886983952621714) (lf 12214403126) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228358203) (lf 14967087323) (lf 2089087))) (node (node (node (lf 11208302727) (lf 3440961) (lf 11208302727) (lf 11208302727)) (lf 1351717) (lf 11806208975238511067168) (lf 1585320401457348688)) (node (node (lf 14161191059) (lf 3383707) (lf 14161191059) (lf 14161191059)) (lf 11611185293) (lf 1925325) (lf 1957999)) (node (node (lf 118208171532435) (lf 126454441230366) (lf 118208171532435) (lf 118208171532435)) (lf 93091568025196665124454420) (lf 14698569875) (lf 2007253)) (node (node (lf 8117414157133615890572) (lf 12885778496) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738221912093) (lf 53332555702301) (lf 141304359002337))) (node (node (node (lf 40134926082057) (lf 3178833) (lf 40134926082057) (lf 40134926082057)) (lf 88859811084653856798556166) (lf 1153027620096835744) (lf 9445746397715736690848)) (node (node (lf 46732801155093) (lf 117657408552976) (lf 46732801155093) (lf 46732801155093)) (lf 16040452263) (lf 14832771277) (lf 16040960177)) (node (node (lf 10330428900450345598984) (lf 16912449571) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 34638307680279) (lf 9002984002601856041108) (lf 17114783927)) (node (node (lf 8191210140077751713934) (lf 1925315) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139101174472877) (lf 123709890863261) (lf 3293443))) (node (node (node (lf 112711552868493) (lf 3375457) (lf 112711552868493) (lf 112711552868493)) (lf 2751782921) (lf 13758931077) (lf 6912794663)) (node (node (lf 117110136316053) (lf 123155503644696) (lf 117110136316053) (lf 117110136316053)) (lf 106114751783057) (lf 16040730831) (lf 974931)) (node (node (lf 972865490711117960) (lf 100067638165556) (lf 972865490711117960) (lf 972865490711117960)) (lf 9076653868811560468630) (lf 8191327264458147414166) (lf 16846119099)) (node (node (lf 53330676293661) (lf 15772319828) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956079) (lf 53332690001999) (lf 3375385))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28ae1cb838712c9 0x123624685ff0ad1 0xdf2516c72f0ed1 0xd521bac3750e36) (w 0xf8c1a5c34b0e26 0xde21bec10104a6 0x9341a54a2f864a 0x1db43d24a318202)) (q (w 0x28d63a984091467 0x6e251bc52d0ad9 0x151a51cc2bd057e 0xa9251dc7850e06) (w 0x1e9251ec413083a 0x15aa51fc6ff0e06 0x21ac2b5c5710dfe 0x15c60af87ff0fde))) (q (q (w 0x1e62520c4e70101 0x15aa3ccc79d0e1a 0x37c19d479d8c06 0xd3a521c31b0e6e) (w 0x18a42be4a4587b2 0x22fc4354a478eba 0x292e45f882a9493 0x56c1b18a4d8ffe)) (q (w 0x28d2527c0df0636 0x22d44594a518c12 0x1e1452ac88114a7 0xdfa52cc64314af) (w 0xa9421487b305be 0x296e3cc83d507d2 0x19c6338870f0ced 0x1c6c33bc7250d0d)))) (q (q (q (w 0x297e090815a94bb 0x2aa530c24f06a5 0x2362658083011a 0x2ae38c871f0f61) (w 0x1ddc531c6af0f25 0x29243ff4a658e76 0x1e94382836294cf 0x1fac461883114d3)) (q (w 0x29ae43788730fd2 0x29b638087070ad9 0x156e2b187110ab5 0x158e093831b06c5) (w 0x29be39d87750f25 0x1602538c52d0a91 0x29d609a8a738eba 0x29de07580fb0021))) (q (q (w 0x22c453cc8bf1179 0x18343c487a514f7 0x15ba53ec76d0ea2 0x14b43ac8a7f824e) (w 0x15fc38c85849503 0x1616385834e8aff 0x26523cec11d0f39 0x1abc5004a838d5e)) (q (w 0x2a1e10a817c950b 0x2a26208841b0549 0x1da2545c21302f9 0x1f043cb4a8d8e5a) (w 0x3fc2ae4a8f8eea 0x21ac45f88609523 0x2a5645a883c9527 0x24f242ac8af10a9))))) (q (q (q (q (w 0x25ca54bc22d0426 0x1e5a54cc96f0b1e 0x1cf45474a9b8eea 0x22fc43f4a9d87b6) (w 0x191c550c8bd153f 0x2a96549854a9547 0x2a9e296872f0ad2 0x228e3f788a30e11)) (q (w 0xa92554c7c70cb5 0x163c4f44aab885a 0x22ac4124aad93da 0x2ac633e87a2955f) (w 0x2ace4f6858d13d5 0x1eca55ac7310ed1 0xdd255bc4190d8e 0x10ac1bc4ab98856))) (q (q (w 0x22d44314abb8ebe 0x19b255fc881157b 0x2a7c4354ac18d5e 0x20ac1c18360953f) (w 0x2b0e54f85689057 0x2212562c7ef1041 0x2b1e4208885910e 0x20aa564ca951045)) (q (w 0xde2415c33d158a 0x1db43d04ac58eca 0x2b3645588649597 0x1e82567c61b0b01) (w 0x22043244ad18e06 0x1902569c8630fce 0x2b56397854f157e 0x2a4256bc7750f29)))) (q (q (q (w 0xfec3d24a918e86 0x2a9e3a58aa695b3 0xd8456dc6fb0ed1 0x22fc41d4add870e) (w 0x2b863df8a9a95bf 0x242a2a6c72f0a99 0x292c41d4ae3843e 0x244407f891c95cb)) (q (w 0x2ba638d834e95cf 0x280a575c3050549 0x1da2576c9ff147a 0xc4c22f4aef8706) (w 0x2bce10481d695e3 0xcde1a086fb066d 0xd064b780ff12c5 0x2bd64f480ff130d))) (q (q (w 0x1e5257bc6af0f31 0x1e6257cc7130e42 0x1cec4c44afb87b6 0x21f442d4afd8e7a) (w 0x2bfe14c84b71036 0x2c0635186cf0549 0xd3a581c3cf07be 0xc4c22b4b058652)) (q (w 0x2c26123834a960f 0x1abc585c6cf0dd5 0x2c3e1ed8796961b 0x1cbc2a74b118e7a) (w 0x43e05d810e9627 0x2c56109841f08b9 0x207614c87e31039 0x1572415c3831055)))))) (q (q (q (q (q (w 0x1d344154b178a6a 0x1d7c1bc482b8636 0xdd258dc4191633 0x1d345774b1d84ce) (w 0x2c86133804e963f 0x2c8e1f3873d0f2d 0x2c7a53ac62d14e9 0x3e44c44b258e62)) (q (w 0x1572573cae701ee 0x24b2593c5e70e76 0xc941a74b298412 0xa92596c7431657) (w 0x22d44114b2f856a 0x17a435a87989663 0x2cd644388269667 0x152c19e8b3790ce))) (q (q (w 0x179c3ba8b229673 0x9a43b1868c9677 0x2cfe1c88768967b 0xf9c1a74b418e62) (w 0x2d1613083749687 0x22f25a3c4230549 0x2b4c2a74adf95be 0x2b4e44388668a9f)) (q (w 0x260259cc7371671 0xa525a4c98d045a 0x2d361278b4b8626 0xa92327c64f0f2d) (w 0x186c2bf4b4f8576 0x1c64393837a96a3 0x2d563a58a2c96a7 0xdea5abc5dd0cb1)))) (q (q (q (w 0x206c14c4b598ebe 0x854310865e9037 0x2d76135829296b7 0x1b625afc5e11645) (w 0x1c4c3c94b618a0a 0x16c252dca5b16c7 0x1bc229fc53f031e 0x93c1474b658626)) (q (w 0xc14123829496cf 0x2dae189845c96d3 0x2db635b83090de5 0x22f45b7ca3f0ad9) (w 0x191c43f87ef10d6 0x12417c8292917b 0x30c193814f054a 0x3dc0bf4b7196d2))) (q (q (w 0x24d40084b73843e 0x2dd62e081a6926b 0x2d0a5bbc76506f5 0x425a1c3250e7a) (w 0x22f25bcc137025a 0xc4c14948bd8c02 0x279c5bc89ae96f7 0x87c1f0845e96fb)) (q (w 0x2b96572843c96ff 0xcec557caaf116d 0x35c2e083c70f12 0x2abc3c44b818e6a) (w 0x2e162e087889707 0x157a5c3c5b30f11 0x29ec3c34b898902 0x2e2e1fd836094f7))))) (q (q (q (q (w 0x2e3616d82d508a9 0x1d4c1fd8ae506c1 0x2a5654a88b295cb 0x3d40bf4b8f887a) (w 0x2e4e3bf87289723 0xcea5c1cb830671 0x2e40084b958e0e 0x2e660f988e8972f)) (q (w 0x1b1425b88551131 0x2e6e455886e90ab 0x22ac4274b9d9186 0x1ec25cfc883109f) (w 0x22ac4174ba18eea 0x20be3d283611186 0xc40b88a90fb1 0x2e963c087289747))) (q (q (w 0x15825d3c3e50549 0xd441a587270f1e 0x2e9e1e98ba69753 0x295c31f4bab869e) (w 0x1f9c459878894af 0x2ebe52a8788975b 0x22a442b4bb18c92 0x2ed630085689767)) (q (w 0x1ac14a4bb78ea2 0x62c2ea85b080d7 0xf541f482a49773 0x2eee55087a487ab) (w 0x7740eb83ab0861 0x1f863f187e08863 0xa923f1c3290195 0xd441a78421057a)))) (q (q (q (w 0x1ca25dec325145e 0x14ec3bf8bbf8656 0x2314442863e8eff 0x21ca5e0ca510c12) (w 0x2f164188bc3910e 0xa92582c0ef1609 0x10e45194bc78656 0x22c446186430f12)) (q (w 0x21bc3f787e910fe 0x14b43a8856910d6 0x10e62dc87330eda 0x1cdc2dd80e10a91) (w 0x2f263b687888fdf 0x116252aca550c91 0x22c43c44bcb881e 0x2b0e5618642979b))) (q (q (w 0x1e225e7cabf0c85 0x2b2421e4bd1971e 0x132a5e9c33b1593 0x1bc437584fb0d72) (w 0x2ebc3214bd588da 0x1bc415d86e8975f 0x2f6654f864297af 0xa922b1c7590ac5)) (q (w 0x2a543c34bdb8efa 0x2f165e2836497bb 0x2442403c7ed100d 0x2b3445b4bdf81b2) (w 0x11cc3c28b1317c3 0x1ccc33786730d52 0x1e24381854897c7 0x1fac45b886717cb))))))) (q (q (q (q (q (q (w 0x1fae41288270fd2 0x1f663ed87d90005 0x15223edc7330fd5 0x22dc38387e910ca) (w 0x1ccc3ed87890676 0x15245498bb48fd3 0x115a3f5c52d0ea2 0x762412c2db05aa)) (q (w 0x16c0af48658312 0x2e4e29d8b9290cf 0x227a5dac3bd0fd1 0x2f1c1bc4be7903a) (w 0xc941a64be984de 0xcac1d6872897d7 0x2fb613782a517d2 0x2ed606f838f1769))) (q (q (w 0x12c2419c7ed1065 0xa925f7c649173e 0x1fb44144bf184ca 0x20a65d182988fdb) (w 0x2faa5d1c6a90f09 0x145c5f74bf384aa 0x2fd63ed833a97df 0x2ed41c783bd0e0a)) (q (w 0x2fd25dac0df0e66 0xcbc3944bf78e66 0x205c14c4bf98efa 0x2fee5f08548902f) (w 0x1ccc37e86ff0f0a 0x215e42b84b697fb 0xa925ffc3cb0549 0x2454600c3e307a2)))) (q (q (q (w 0x1c0c3c44c039382 0x1f9c43188b30a8e 0x218e2dd854e8fcf 0x208e41188b51001) (w 0x25fa459c2bd069d 0x2602602c38f070a 0x301660289990702 0x301e39b80df0679)) (q (w 0x1d4c08d8409149d 0x21464508850949f 0xb22450c0df17bd 0x1e40df4bdf80f6) (w 0x302e35e866e9813 0xd9e3a9811b06cd 0x303610281f91229 0x2002607c7050f49))) (q (q (w 0x1f4c0014c11957a 0x105c4a147d38faa 0xd9e20483668fab 0x15ba609c5bb0a91) (w 0x48452fca5f14ce 0x1152533c52d0eb2 0x16ec3214c15876a 0x2f165e2856e982f)) (q (w 0x15aa21cc6010871 0x1a9c5ed4c198226 0x1524608815a97b7 0x304660885489837) (w 0x301e11b823b180d 0x30763bd86270f75 0x200a60fc21708a9 0x2f645db48039156))))) (q (q (q (q (w 0x1dd43d94bd98c02 0x308e2968bb69843 0x24c2612c5bb1225 0xfdc5f34c27823a) (w 0x1e843d282d30d8a 0x9d41928baa9853 0x30ae24086729757 0xcea616c1870379)) (q (w 0x191a59ac805166a 0x30c62b58c2f953e 0x30ce4b8860112f9 0x30d629c832d0e51) (w 0x3c461bc1870195 0x30ee21287ba9873 0x30f64cc826912cd 0x38439b85bb0fd5))) (q (q (w 0x310603780ae987f 0x2f12621c5e70ab9 0x3845fa4bc58eb2 0xce25fac735078e) (w 0x1f6c19f4ac99592 0x311e00f81be988b 0x1cd41e381e9175d 0x1b1411e8be69893)) (q (w 0xccc27982d30e12 0x28cc34c82b10772 0x1e143c4863f0f42 0x22c443f88c3114e) (w 0x21cc45f88ab110e 0x308c3f5886b10de 0x1db439a87510a5a 0x14d42c047eb8b72)))) (q (q (q (w 0xec41d7872890d7 0x1fae30087ea90df 0x21ce089805102e9 0xfb2455c2dd014d) (w 0x108c3dd43ed874e 0x22fe150877d04ea 0x26a5f3c77d1875 0xf5c5ff4c3b85ba)) (q (w 0xfba625c34f17ff 0xc546204c4d857a 0x313e06285409883 0x2fd2628c5350abd) (w 0x10043d24bf58b8a 0x2f843c44c538c1a 0x3842e28a7118ab 0x1baa538c735078e))) (q (q (w 0x27262bc6f109c2 0x313c3944c5985ba 0x1a9c26486a513be 0x116417f8bfe989f) (w 0x3644894c5b88ba 0x117c1858a3c98bb 0xad41a64c5f88b2 0x318615d87950e42)) (q (w 0xc945f5802b0b09 0x17142a44c638e16 0x60c0c28afe98cb 0x1c002814c8307) (w 0x319e30b857c830b 0x1d940a0853d0b05 0x106430c87b498d3 0x19342c14c6b8eca)))))) (q (q (q (q (q (w 0x2a4c2a44c6d8b0e 0x288c5ff4c6f946e 0xf741524c7187b6 0x173c0cf4c73879a) (w 0x117c15c81b9037e 0x30440ac4c75844e 0x2fee5fd878882b3 0x3046399876d0b8a)) (q (w 0x1341bd4c7781b2 0xafc0df4c798096 0x1b043618afe98f7 0x1b0e33286868d83) (w 0x5f263ec5a50339 0x8c1a84c7f807e 0x28d2640c0fb02fe 0xc0422e4a358c1a))) (q (q (w 0x117c20a8c729907 0x31cc5e54c8588ba 0x32141868301054a 0x117c1868a889797) (w 0x146c32f4c8788b2 0x322e30d865e9913 0x323628d86170cbd 0xde416a813704ed)) (q (w 0x2140c14c8f86ee 0x324e2e28a7c9923 0x325635f84850d1d 0x325e0be802102f1) (w 0xd441a783a31899 0x2a2416a845c989b 0x2a2264cc3d717fe 0x326e22c845f0616)))) (q (q (q (w 0x2a2417f808f05cd 0x326c1eb8bff1932 0x3276390834e9933 0x152c2d980cd0f2e) (w 0xc341524c9f8a8e 0x116422f840f082a 0x32141808c729943 0x329613783769947)) (q (w 0x9bc653c6931201 0x1baa654c32506ee 0x1d8c6534cab8f9e 0x32a620a8ca9195b) (w 0xe2c478890517fe 0x23c2657c39311de 0xe4c477838b1952 0x32c620782a49953))) (q (q (w 0x28da659c1890765 0x23ec5198cb5973a 0x1d1c39e8743120e 0x23f43068bf3196f) (w 0x44c0a488e9054a 0xdec1f98417081e 0x1a4c480876306ee 0xe2c4788325120a)) (q (w 0x32e6654839311de 0x32ee3af841906ed 0xdd46318b970b09 0xd3a2c2c32506ee) (w 0x18340a68cb70172 0x2e5e08988e90aca 0x44129874117d5 0xdec5cb88fd0282))))) (q (q (q (q (w 0x105c20782a5195a 0x242465c858507e6 0xc9448288f71976 0xe4c477838b11e2) (w 0x1d045f942539952 0xe2c478840f054a 0xe4c4778ca9120a 0x2e5e32985808b0b)) (q (w 0x1612631c58910d5 0x8c1a54585995e 0x1f1c6354cad8042 0xe4c3a088ee98d7) (w 0x1d8c05c8a2e996f 0x32f613b80111973 0xac65e8273194d 0x161465b8beb069e))) (q (q (w 0xc946578ca904a6 0xe4c1c588ef11e2 0xe6c13d88f711e6 0x8b43e7845884a7) (w 0x11c42638ba48b0b 0x1a4c4f74ba588de 0x32be1378ca98d2e 0x313c5bc858f1901)) (q (w 0x4ec6578bff13be 0x32be192822d06e6 0x32de396872f1401 0x28bc65ec7631951) (w 0x1f3c22e4caf995e 0x32bc4d58bff05aa 0x16162c2822d0716 0x5d4192803f04e9)))) (q (q (q (w 0x12413a4caf869e 0x1e5265fc2db06da 0x1a5c4cf4cc18d5e 0x1a843ca8a229987) (w 0x117c15a82a50d4e 0x5f2638cc7117d6 0x29dc2a0803f0b1a 0x132435289df0e52)) (q (w 0xad41528cc58d4e 0x2fac22f80eb01fe 0x331e192822d195e 0x16344ff8c931415) (w 0xfc53b4c938b1e 0x2504649817902fa 0x2ffc4ef8925144e 0x1cb466383b507b2))) (q (q (w 0x33124a0c22d18e2 0x281a649c0ff01d6 0x32a2662c9fd0a5a 0x324c5d28a7704e6) (w 0x25043e68447195e 0x105c20c840f06de 0x32fc1c58cc3064a 0x9ec2c283f305b6)) (q (w 0x313c6254585845a 0xddc1bd841502ce 0x16141928ca90ec6 0x2cba4a0c58d0b1e) (w 0xe2c6614a7785ae 0x183465a8a34965f 0x1a2a627c759024e 0xc9c53b4c938082)))))))) (q (q (q (q (q (q (q (w 0x117c1a78355195f 0x32d604981dc86ab 0x31c24a0c941165d 0x105420787830f9a) (w 0xc9465e837a98e3 0xdc44ef8ba4997b 0x103c6388cbd16f2 0x8b41928c811976)) (q (w 0x2e9607f855e86e3 0x2de43b1869313b1 0x32041b8837506ee 0x1eca1b8c22d064a) (w 0x2de63ad868f0e3a 0x31c638787250699 0x32f6387872506a1 0x331e3a185351749))) (q (q (w 0x19ca664c2d90f65 0x1f840014ccb997a 0x69c03a81828fc3 0x1a2a0c1c1e5034a) (w 0x2ffa666c6650ec2 0x16141b84ccf8602 0x25021b8c741165e 0xdea1b8c3710e82)) (q (w 0x10545ff458584e6 0x314a4a0c45f08ba 0xe8c2194c538ea2 0x1b3c363827699a3) (w 0x334e3af87b306ee 0x2d1a66ac40114f9 0x17143c44b478852 0x336615083ee99af)))) (q (q (q (w 0x336e3a0825906a1 0x10a43d982df06ed 0xdea66ec75f0eea 0x337e1928a2f05b6) (w 0x338638a8779054a 0x28ba671c7631949 0x337c6684ce58ec6 0x1a5c4da4cd1945e)) (q (w 0xdc61b8839719cf 0x1ca2459c8b306a1 0x1ccc66a4ce98752 0x266266ac3c30b8a) (w 0x210a675c3970716 0xb541ba4843908a 0x33be5a38a2e99db 0xd3c66f8bbd19a1))) (q (q (w 0x1d7c6774cf1864a 0x10643af8a2e99df 0x94e1b8825299e7 0xdc61928cdd174d) (w 0x31da67acbdb0f65 0x2a2422e4c778a5a 0x140854cf78436 0xe5c1294cf98016)) (q (w 0x1cb42968c6484a7 0x33f634b898699f7 0xa92129c2530726 0x263a67fc3df079e) (w 0x3846324d018d26 0xa841f84d038e6e 0xb646104d058536 0x1c843d94d0799fe))))) (q (q (q (q (w 0x342e33286849a13 0x33b620a8ced08b9 0x157a637c52d18dd 0x105c1ba4d0d804a) (w 0x2036422880c9a1f 0x5e253dca7b1465 0xe2c4bf4d118266 0xe6c4774d138726)) (q (w 0x1b3c5ed4d158726 0x248a68bc7b90f6a 0x211a68cca1d0786 0x11e623c84b71766) (w 0x211e19281331575 0x1b1c5f38aab1a2d 0x49c4d64aab8eb6 0x333c6504bb39286))) (q (q (w 0xc3422f49419282 0x1c7433a4ccf87ae 0x1ed268ec7931a37 0x347e5ed82a5084a) (w 0xd5439086a10f29 0xd561ed8459069e 0x1ede3db87150f71 0x1ee649f8127134d)) (q (w 0x34861928329029d 0x2902691c60d1465 0x11462c4a418052 0x30ee0228c3a98b3) (w 0x1b623c0c6a70f01 0x11b424c46d98d46 0x1276236849c8933 0x150224dc46d0935)))) (q (q (q (w 0x11ac241454188de 0x127e236849e8907 0x331a5b0c6a316c1 0x3dc5224cc78b16) (w 0x1ab634c86ac948b 0x123a12fc23904bd 0x1a6c362448f88ca 0x198e34e86628d8b)) (q (w 0x290a122c2370489 0x1ce46054a438702 0x30ae39f8c2a9817 0x12325d2c7431749) (w 0x1d1c3d2448d8eaa 0x2b663a98ad89a4b 0x2e2a415c7311055 0x1ce468e4b8b8ea6))) (q (q (w 0x31963998c649a3b 0x348a630c3e518c1 0x1d4c5354d238ea2 0x293e1c08a4e94d7) (w 0x2fa25d4c73d1751 0xa7c5ea4be98ec6 0x2f5610b8c9a853f 0x22f256ec74d15b9)) (q (w 0x1d4c41748bd8e96 0x31262e08c48905f 0x1da25d5c73d1755 0x11446834c9b872e) (w 0x349e3a387689a0f 0x3262360c69b0d81 0x1d8c5f64c99842e 0x2ef666f8bbc97db)))))) (q (q (q (q (q (w 0x296a63ac29d18e9 0x340464a5b8eea 0x2ac63a48ab0811b 0xa64fc73d193d) (w 0x1f5c00147df8fbe 0xe3ee80028faf 0xa6200ec7e50039 0x205414c47dd9026)) (q (w 0xa6640c82988fcb 0x12da409c853096d 0x216c25b481590b2 0x12de42e84b69033) (w 0x1672429c8770b39 0x222c331459d90f2 0x216e447866290b3 0x1c22331c88d0cc5))) (q (q (w 0x229c384485d914a 0x214e45a88528e13 0x201242ec8b510b9 0x221c4054805910e) (w 0x1676443859c9017 0x1fda404c8451011 0x22b43ee47f7908a 0x204e45688128fbb)) (q (w 0x1f923ebc8af0fad 0x22a43fd47e5915e 0x203e454880e8ff7 0x2162422c8a91091) (w 0x227400148499152 0xa6644e82988007 0x1fd240ac89d1029 0x21f43ef47f590fa)))) (q (q (q (w 0x206643e88188fbf 0x4241ac8391069 0x1304008483993be 0x11be23780108983) (w 0x42235c46b0021 0x1184008485992a2 0x11b6236801088c3 0x42238c4710021)) (q (w 0x131c00844bb8976 0x21de4b58010898f 0x4243cc9c90021 0x26cc008487d939a) (w 0x222e4f18010910f 0x42446c9e70021 0x2674008488f93a2 0x22964ec8010913b))) (q (q (w 0x42453c8f70021 0x261400848a993aa 0x22be46c8010915b 0x132a008c9190021) (w 0x24265400f801e 0x3600684ca8013 0x198a265c23d10b5 0x8f44244663847a)) (q (w 0x212639e8c60847b 0x341a42dcbe906e9 0xf7463a44438886 0x23663af8a5a916b) (w 0x2dc2046c0050119 0x4b444348f7864a 0xc744144919826e 0xcdc19d8243063e))))) (q (q (q (q (w 0x4dc096846a8487 0xfe40938362863b 0x20a63b1868a863f 0x20cc1b1495184d2) (w 0xe0c4c2c8c712d7 0x49c18d8409146a 0xc241f5499d8e96 0x1e643c986f30ef2)) (q (w 0xfba4d9c7390d5e 0xd4433783270d66 0x93c3a08cbd0696 0x1ac429086e89393) (w 0x184c30e800c939b 0x2756162879693a3 0x158e20483830ac5 0x2766127832906a1))) (q (q (w 0x2c624efcb471631 0x1c343898cd3026e 0x3b407e887693c7 0xe1c1c8897e93cf) (w 0x2dc636386ea94b7 0x2e843da82e3085d 0x122c3ec442f8eea 0x2fa62b6856b0a66)) (q (w 0x318620083f9135d 0xc9463ac24d06a1 0x341e3a58a3699a7 0x11aa694c51b0cb1) (w 0x156c5488d2b8a72 0x71464881c89a5b 0x21da648c1c9010e 0x28da697c137025a)))) (q (q (q (w 0x4b44564d3194d6 0x9945ed4d33826e 0x2dc43d986870d66 0x34d6332875b0d8e) (w 0x1b1c69bc2690d0d 0x34ee3af86651a73 0x110c69ec41d08b9 0xc2c658444399fe)) (q (w 0x32c622f845905fe 0xbfc69fc41508b9 0x11626a0ccb119fe 0xac1a644438886) (w 0x1fa43828bf69a87 0x2fde3ba87b48fd3 0xc2e18582ff0549 0x160a6a2c0ef10f9))) (q (q (w 0x3540b04d478e3e 0x17f62fe86429a93 0x2ee2659c3271965 0x2ee63bb86250a76) (w 0x190a6a5c13f0195 0x17ec3214d4d9542 0x35463ae8bf69a9f 0x354e4d7841f1261)) (q (w 0x354c20b84191289 0x34c08a815a9aa7 0x29e451f8548822b 0x190c440887f157a) (w 0x1c1c37f83629aab 0x1ffc55e8a4b0a92 0x355e08d815b1002 0x1ff26acc7790f2d))))))) (q (q (q (q (q (q (w 0x16dc6a740038006 0x353e27380828ffb 0x356e20486090f51 0x3576079810708c1) (w 0x1cf42f381050ab9 0x358627487969abf 0x24006800f110d 0x359603c80b09ac7)) (q (w 0x289c004800d1119 0x35a63e08bf69acf 0x35ae045807b014d 0x14e029811902bd) (w 0x35b63d28a790ffd 0x29a26b7c80d0389 0x222443f883314f2 0x35c634f878494d3))) (q (q (w 0x151a6b9c62b0afd 0x2b5a6bac46708c6 0x206444a4d778f82 0x35ee249800c9af3) (w 0x146628c881310bd 0x354242fc7bd1741 0xb7c5d34d7d8f7a 0xf5c68b4d7f8d46)) (q (w 0x36063e2841908ae 0x39a6b8c6991ae1 0x3740b040038006 0xf6c59540dd80ae) (w 0x18b43da40e78e7a 0x360e3ba842b0eba 0x2faa6c2c6c70de1 0x115a6c3c73d07b6)))) (q (q (q (w 0x1f2c4cc4d898832 0x33c2e44d8b935a 0x20543ec887b01a6 0x1f2c4d840d390ae) (w 0x1e5a6c7c9e11b1b 0x1e826c8c3530e42 0x271234fc69f0d36 0x28a26c9c7bd0f96)) (q (w 0x364e6c989c30f8a 0x1eda6c8c73d1b21 0x14d42b04d958d8e 0x191c27987a09b2f) (w 0xbc23544f38c0a 0xedc1fa843c9b33 0x367636387ba9b37 0x15826cfc765145d))) (q (q (w 0x358a6d0c535020a 0x226c3624d639382 0x157c27185f09b47 0x369e3668ba09b4b) (w 0x1cf41f286b715ad 0x232c2f388e49b53 0x2a6e3de8a9a9b57 0x134c51d4dad8e7a)) (q (w 0x225435644cf899e 0x227c36248959032 0x1eec65f85869477 0x36c636386869b5f) (w 0x36ce365826f0d0d 0x345a6dac7bd1b51 0x1d7c20c8d81061a 0x344474d818f8a))))) (q (q (q (q (w 0x36de505800f0012 0x1eea206c8370819 0x2d1c3da48378e3a 0x36e63ba87bd1b52) (w 0x1e9a6ddc52f0a8d 0x1e6a3d3c7a90dfa 0x1c1456c47a98ef2 0x36f65258a7906c6)) (q (w 0x36fe3e28a3d1a2d 0xc0467aca3d19e9 0x2caa6e0c7c5061a 0x370e3a183d9020a) (w 0x37163bb85d10f2d 0x1b1c6e086c718ad 0x101c40d4dc78f8a 0x57c52683669b93))) (q (q (w 0x2e3c5e443678236 0x2e3e3bc8794949b 0x347a6a6cd4d1465 0x36a46a88ba105c6) (w 0x3736365868c9b97 0x2e9c6e7c6b70f29 0x3743ec4dd1854a 0x2eba029c053022a)) (q (w 0x45630480dd8eda 0x1a126e9c00d1b31 0x375e3d88dd58e3a 0x2f462e083c317a1) (w 0x20625eecbdd0879 0x359a2fdc6050bf6 0x1e8a6b3ca27001e 0x2b1c3214dd98ea6)))) (q (q (q (w 0x316c1718bfe958f 0x2f5610b8bd51932 0x326618683010549 0x1eda6d4cda91479) (w 0xf5c5ff8a3d0daa 0x37762dc89ac9bb7 0x377e08281070021 0x27fc49c8bd511b9)) (q (w 0x378e18b845e9bc3 0x11b26dec7531b79 0x1d4c5344de581e6 0x377e0798dde94d3) (w 0x9d26dec3fb1b79 0x379e345868505be 0x37a63218abf0a91 0x190a6a1cd43069d))) (q (q (w 0x14f42374deb910a 0x190c55087a09bdb 0x1ad42f18a6e9543 0xc0c04780ac9bdf) (w 0x1b3c21687b29be3 0x32962138ca49be7 0x37d60828c01069d 0x272a6fbc55706a5)) (q (w 0xfe41b14df99aea 0xbcc2204dfb8236 0x181e30386469bfb 0x1e2a6ffc26106ed) (w 0x188c2be4e018d52 0x38163a487689c07 0x1e1a637c72f18dd 0x242364e07877a)))))) (q (q (q (q (q (w 0x157c2eb85cb0172 0x126a704c04b0ab2 0x15ee02585030af6 0x1e02705c603175d) (w 0x21da3c0c7ab075a 0x85409581311902 0x17d425e85ee8f57 0x17d6301892c8bdf)) (q (w 0x25f2706c69112d9 0x180c30489710eba 0x384670689749c1f 0x38564b28e138ec6) (w 0xf6c1a74e17824e 0x17042dd897b0682 0x1c6c522890f0662 0x145c3234e198e16))) (q (q (w 0x7c0414e1b8406 0x305a70ec0ad015e 0xeb43ca4e1f83fe 0xb5c42482a50d5e) (w 0x1ce44bc83db08be 0xd5639e83549c43 0x1d7c6104e238f9a 0x193e325864e9c4b)) (q (w 0x2b5a713c7c90f25 0xc943df89df0582 0xde2714c73d17d6 0x1c543bc8cdf0866) (w 0x1cf46604433864a 0x38a421987c91c57 0xc944bc834f02c6 0x38b611682150e7a)))) (q (q (q (w 0x58c717ccdb1a5d 0x1a444ba4e31864a 0x337c71ac7631c67 0x38b45d38e311c6f) (w 0x15043944e2d92f2 0x1e5c07585cd0cce 0x33446788beb0f2a 0x10cc39e832512f2)) (q (w 0x10dc2a18e350f92 0x5e2219c5650382 0x21da333ca990682 0x5f40758cd1807e) (w 0x16341bd8cf11902 0x38c619289790eca 0x38e61928e3506f5 0x38e471dc2731c65))) (q (q (w 0x38e607580fb10ee 0x24b471c8e351779 0x38c44b889790866 0x38b4333873d086e) (w 0x10ce4b6863d0662 0x38c64bc87cd1281 0x10cc3df83711c51 0x38b44bc8e3112ce)) (q (w 0x3ec66d443392da 0xc942198d2f1c53 0x38b62ec855a8867 0x110e20c875f0885) (w 0x5f42c1804113cd 0x1d9409d853502f2 0x33fc64c8d3e9c63 0x1f3471ccca1079e))))) (q (q (q (q (w 0x258c1c88967045a 0x1162219c9790866 0x1f341ed8e219c42 0x38fe1c189629c7b) (w 0x38f621989651c7a 0x38f4720ca2b12cd 0x8b47204e3d8866 0x28ba219c4331c7a)) (q (w 0xc946268cdb1a5e 0x161443b4e3d8e82 0x38f4075816301f6 0xc9434889750ec6) (w 0x25b41c88a2b12c6 0x10cc110822d12ce 0x34bc71b8c009c87 0x25e407b8cdb069e))) (q (q (w 0x38de4b18741064a 0x5d4150803f04ed 0x1d8c69783ef06ea 0x336c459834f189a) (w 0x39163a083251c7a 0x25d42c2c7630b09 0x3ec43b8d2f0d22 0xc9471b8e4501d6)) (q (w 0x25b41c88a2b12c6 0x38de21b8e430866 0x39161928c811a5d 0x33da723c38312c9) (w 0x333c67bcbff0602 0x4cc4b2838312c6 0x259c3e78e4312f2 0x328c4874e499c6e)))) (q (q (q (w 0x25944a0896314e2 0x25e4724892d189e 0x38dc4b387cf1c86 0x328e219897b0eda) (w 0x32844968c4f12c9 0x25ec4bc8ca3190e 0x259c3e78e430866 0x13ec24d4ca39c6e)) (q (w 0x370434286f10096 0x328c4be875b0d8e 0x5d42c68a9912e2 0x390c31e897902fe) (w 0x1a444ba86650f9e 0x392e4b68e3712ce 0x37043438cbf08b9 0x39364bc875b0d8e))) (q (q (w 0xac01686dd0ce1 0x12c2bd846d0cbe 0x2e4332868b0d0e 0xe0c62783409c9f) (w 0x1d8c3b0896512e2 0x32fc724892d1c9e 0x10cc4bd845d08be 0x1994726897d02ce)) (q (w 0x390c71b89670f9e 0xe0c65183409c93 0x1d8c3b0896512e2 0x25d43328e4d12fa) (w 0x259c3e7896d0d22 0x25c2728ce431c6e 0x9d44b7813b1946 0x3944727804913ce))))))))) (q (q (q (q (q (q (q (q (w 0x39344be8e490602 0x19943e78e4302ce 0x38dc4b3869112ea 0x29c44874e4992da) (w 0x25046768c7312c6 0x321a538c9791942 0x258c4968ccf19ee 0x29c44b28383189e)) (q (w 0x29c63e789790eda 0x1bac22e86b31479 0x33b43ad8dc099db 0x29c44be8cf78d8e) (w 0x5f42c68a9912e2 0x1a444ba8e4b1c92 0x25ec4b6863d12f2 0x259c3e78e430866))) (q (q (w 0x1b1c6e04e499c6e 0x323c7234dc18eb6 0x11645ff8963074a 0x1f3c7218c990826) (w 0x38dc4b38dc10602 0x1d7c7234e4b92f2 0x11645ff89631c96 0x25e41808c990826)) (q (w 0x38dc4b387cf1c86 0x2ffc71f89648827 0x117422f8419083a 0x39361d3819c9c97) (w 0x12725c3c3b5170d 0x16042c186170082 0x163409a8ace9c9f 0x33461968cd0959f)))) (q (q (q (w 0x4ec64b837906ea 0x2fc01d846e9ca3 0x2b3c0ee8179192e 0x2594204892d026a) (w 0x2b3e1f9858d1ca2 0x32fc33886e708b9 0x1cc2398c970046 0x1a1c24280410962)) (q (w 0x143c33280510d0a 0x23041da8bac997f 0x1afc37287a308be 0x1aa43384e538eda) (w 0x8c01287851cab 0x104426807314a6 0x149c7298685197e 0x196c32f8acf0b66))) (q (q (w 0x19943e7876d12da 0x1ca567c7610b1a 0x149c290800d0012 0x324e01f8c92997f) (w 0x9400486b10ce1 0x1ac43794e538046 0x21dc18b800f1caf 0x32fc6498e5300e6)) (q (w 0x1d846468acf0c22 0x19943e789790b1a 0x25c46518a70959f 0x1d9c3488975159e) (w 0x38dc4b38e4312da 0x10cc4bd87331c92 0x2b3e3638cec94e3 0x25e434889750826))))) (q (q (q (q (w 0x259c3e38e4312da 0x25e472544139c6e 0x29c4209897c9947 0x199c3d5892c94e3) (w 0x390c1c18a3512c6 0x25f431e8a711532 0x1c2c219897b0826 0x294c5c347ab8e36)) (q (w 0xd044608a91069e 0x25941c187ab12c6 0x1c6c34889750ec6 0x25bc4b6870b0e32) (w 0x1cb431e8a711532 0x25ec209897d0eda 0x126a209c9710866 0x19946f3857b1912))) (q (q (w 0x25b434889750f9e 0x25941c18667007a 0x392471b89671c86 0x10ce31e8a711532) (w 0x34bc3d5c0231855 0x199464989e702f2 0x104c219869112ea 0x25bc7248e4312da)) (q (w 0x104e31e8a711532 0xf4097802510ed 0xe0c4b18667198e 0x390c2098e3112ca) (w 0x29c454c896f1c92 0x145c46844138c7a 0x199e1c889668867 0x25d433287631925)))) (q (q (q (w 0x5f44b68a358d22 0x279c1c189651a5e 0x1cfc2af49e781fa 0x21fc524856d0a56) (w 0x145c0f885b30c82 0x25b4468855b0c06 0x1a4012892d0e96 0x38c4697813312e2)) (q (w 0x104c4b9838312ca 0x279c0bc811302fe 0xdec01f817a93cf 0x2a7c2b64a719a5e) (w 0x160c4b84a998c86 0x2e1e09d8580953f 0x32fe2fb860312e2 0xde44bd84450f2d))) (q (q (w 0x190c08985b30b82 0x7845e188850ada 0x348c6e7897a99db 0x103c20c82a512fa) (w 0x2d4c1f9844505b6 0x1c7c38c897906f2 0x25b2718c7270e22 0x21fc3238e378a2e)) (q (w 0x784089856d1492 0x33b44628e309c87 0x243c7218379089a 0x1c6411488d1043e) (w 0x14ac39387110e3e 0x14d44b886030e96 0x35da676c213125a 0x1b3c67f84570dbe)))))) (q (q (q (q (q (w 0x1b1c7084e319842 0xf1c5d7876b0f66 0x32fc718897b0b82 0x1cc44bc875f13c6) (w 0x18243b68c489c87 0x1afc18686ea9c93 0x19bc3d0848104b6 0x19943578a790cda)) (q (w 0x1a44323897510fe 0x23440f0896d0a2e 0x24b430487470452 0x39244bd83310426) (w 0x7846768e4312fa 0x87c4878213125a 0x394e13683749c97 0x120472cc3df04b5))) (q (q (w 0x1abc336866f0f2a 0x25b434889750cca 0x39244bd8e4b0ed6 0x33b4721897d0662) (w 0x24b40f0821f121e 0x39244bd4e4b8426 0x390c4be8e4b0e76 0x243c109892d19da)) (q (w 0x2302676c1e1043e 0xf1c519876d175a 0x1adc3794e438b82 0x1dac6e74e4b8a1e) (w 0x191443f8a790f4a 0x1cc43a38e4312f6 0x396e35e87988c8b 0x1cec72586450b66)))) (q (q (q (w 0x1d1c3048e4312f6 0x103c20c82a512fa 0xfcc2228449082a 0x84c496897919da) (w 0xe0c4b2821f121e 0x784398839112ce 0x1916209897313ce 0x25ec3e28e4912f9)) (q (w 0x243c49686450f96 0xe444b3821f0426 0x1916209897313ce 0x24b468187031891) (w 0x279e10f8213121e 0x340c1e38703175d 0x190c4408abd0e6e 0x39440be4ced8b72))) (q (q (w 0x151a725c7650276 0x14b43a585690942 0x279c4b68e4b12e2 0x220443f8abd1492) (w 0x279e2dc87370c86 0x152449680cd1a21 0x392c4b8852d0c06 0x383c2958cbe9a23)) (q (w 0x84c487892d1a06 0x16e439b8d11043e 0x17d62fa89709a23 0x2af44408e370c91) (w 0x25cc2dc89e71a22 0x3446322896f0826 0x392c61987c10885 0x35a44be444392f2))))) (q (q (q (q (w 0x84c4968e0f0c12 0x9da221c5f70886 0x394602682df0d06 0x25d272ec7c11841) (w 0x216c03a80770d82 0x25e41da83df034e 0x1e5a03ac969128e 0x167c20280750f96)) (q (w 0x25f431b8a3f1542 0x1c843898e511cba 0xde41ba85810a06 0x25c43b2813b0b06) (w 0x1c0c295852d0a5e 0x2af453c87ef0dfe 0x2224440887f1012 0x24b407085bb182e))) (q (q (w 0x110c10f8213121e 0x1f2c71c407592e6 0x34444bd8075080b 0x19144b7841312f2) (w 0x25e43e58d4080eb 0x325c66844438452 0x4cc55d8ab902fa 0x279c6198603125a)) (q (w 0x392c4b8844312f6 0x25cc03a88d10452 0x1d6322896f0826 0x3d4221c06902fd) (w 0x7a40f8890f11a2 0x7846978133125a 0x9dc04781d48a5f 0x7f43b1892d11a2)))) (q (q (q (w 0x2f4487837903d2 0xfc43b80e90176 0x5f40bc8c9706ea 0x25cc03a81e10a5e) (w 0xcd46aa40758826 0x1db42dc8737175e 0x18c074887693cf 0x5f40bc8c9711a2)) (q (w 0x243c0f0852f03e2 0x18241f98e4913ce 0x19144b78417125a 0x10644be841312e6) (w 0x25e420249e780ea 0x3842dd8d549573 0x1cdc0f0821f121e 0x279c4bd8ab919a3))) (q (q (w 0x105c4be892d0c12 0x25cc03a83f30832 0x1d6322896f0826 0x191609d8b530b05) (w 0x1e9203ac0750ccd 0x292453c856d06ba 0x1d472346678eb2 0xca43a08a4480eb)) (q (w 0x5e401e8cad10ee 0x3dc10f8b7307b2 0x1d2c3018a9893cf 0x14bc4b8892d0a5a) (w 0x2ae6089813b0266 0x17dc301858112e1 0x38be1928e2e9a23 0x279c4b380f71456))))))) (q (q (q (q (q (q (w 0x25f2725c07512c6 0x33bc1da85b9022a 0x2d0c459834f12f6 0x24b4515872f064a) (w 0x81c72581790412 0x25bc209897312f2 0x1d044f3896701ee 0x28aa725c07512c6)) (q (w 0x234410e81791c8a 0x279c4b387411c96 0x391603a896301ee 0x383c688853d12e1) (w 0x140c24e4e4b8c06 0x397e03488769ca3 0x5e40bf812b0262 0x4c40be4e618422))) (q (q (w 0x21da731c0630422 0x398c73080fb01d6 0x8cc034817a9ccb 0x21da119cc9701f6) (w 0x1c4429e8bbd01f6 0x25e42fb8c330b02 0x28cc4bd4bbd908e 0x21fc0668a791756)) (q (w 0xfcc5de8c171aaa 0x25e41bc837b19be 0x16ec55c83250e5e 0x2ef6423897d0e8e) (w 0x7446aa857f1865 0x14538817d019a 0x2ef41f9803f009a 0x25f470a837906f6)))) (q (q (q (w 0x2ae4192872f108e 0x31e42bf41d18b76 0x3444725897108de 0x2a7a5dec5f70c06) (w 0x3342a4852b0a5a 0x38f254fca7118f2 0x2a7c43b80eb1756 0x2ef460b8881157a)) (q (w 0x7fc4bc837b19be 0x8cc49683250e5e 0x25cc48785bb1572 0x385c54c4233886e) (w 0x1d9470789710a5a 0x74449687670466 0x1d44b18a2b070e 0x25cc0ff896f0b76))) (q (q (w 0x746722890f0826 0x1cf41ed86af1aed 0x333c51e84588467 0x24b473288d0953f) (w 0x5f25d5c1e903fa 0x21dc4b880630272 0x33407d80eb19f6 0x25c43018d06977b)) (q (w 0x24b443b812f1a23 0x3984089803d00d2 0x8a45de817902fe 0x21fc5248881157a) (w 0x3446688892c977b 0x35de089812b025e 0x5ea707c1271a0d 0x385643b8d7700e6))))) (q (q (q (q (w 0xd2c33783b51c01 0x1d0466d82590e4a 0x1cbc48785bb1c03 0x25cc119897b12de) (w 0x1d44b181d112ce 0x220452984131c8a 0x4c409c8d109c2f 0x19946494d118226)) (q (w 0x25b434889750eb6 0x385c70a8d1102f6 0x25ec5de887f1492 0x243c0e889670466) (w 0x1d44b1896f1c8a 0x38425dec41312e6 0x34443ae8583092e 0x319443b89710a56))) (q (q (w 0x33407d80eb19f6 0x21fc55e8a49177a 0x25ec4b7890f1102 0x7444b389730466) (w 0x104c03a89631c8a 0x385671b88d0977b 0x38de0be8e178452 0x38de71b80631c29)) (q (w 0x84c4964d119a22 0x38f60758e4b02f2 0x38f443b8e17192d 0x16ec70b86489c97) (w 0x39144878bab177a 0x7444b3807512c6 0x385e209897312de 0x385c0bf80691c29)))) (q (q (q (w 0x392c6bb887701f6 0x2ef43248c171a22 0x39144878bab0b76 0x258c0e8896712de) (w 0x3446209897300ea 0x17d26bbc0fb1c01 0x17d2700c12b025e 0x380443b81310272)) (q (w 0x25ec39785bb1aee 0x25bc5de8c170466 0x259c722890f1756 0x25cc03a896303a2) (w 0x34444368a530826 0x17d471b8e4a8beb 0x16ec5de8c170c92 0x243c5d581d112ce))) (q (q (w 0x25cc03a89631c8a 0x325a2fac96f0826 0x38f449688770426 0x2f244bd4bbd8c12) (w 0x5ea688c3b507b6 0x259270ac0fb195a 0x28cc52883f3145e 0x1c2c39e892d12f6)) (q (w 0xca40bc834f0426 0x344470a887701d6 0x220443f8a5314f2 0x2eac2dd8bbd182e) (w 0x25c25dec7470e5e 0x25944ba8e0f199a 0x21fc5248a350d22 0x24b428b86090c92)))))) (q (q (q (q (q (w 0x10410988d112da 0x5ec0bc8063007e 0x383e3b08974946b 0x1044b685830d22) (w 0x2594204892d1516 0x14ac29689711b3e 0x22041f98abd0a92 0x3343978c171aaa)) (q (w 0x16ec5d58bbd146a 0x24b40208a8a946b 0x17dc3048c330afe 0x28d64be8bbd146a) (w 0x25c4619852d1531 0x19f452e8974977b 0x1cf41b48d4304ba 0x1e944bd86bf0e0a))) (q (q (w 0x29e46888a511ab6 0x220443f883314a6 0x18242048c171112 0x4bc09a8877125a) (w 0x2ae44b28bbd0272 0x25f43a38a350226 0x25bc2dd872f0bea 0x243c5d581d112ce)) (q (w 0x25cc03a89631c8a 0x384c51541d18826 0x1c6c1a783db12ce 0x258c0e8874301fe) (w 0x16cc54c45f580ea 0x2e942ad852b8a56 0x1d1c01789711866 0x25f40898d2f0276)))) (q (q (q (w 0xc9466e8cdf06a2 0x259c48781ff1456 0x25e41ed83e7174e 0x17d407f841312e6) (w 0x1d44b181d10e86 0x1e543358ba4946b 0xd3c1a587210e4e 0x7443a180ff146a)) (q (w 0x259a51ac07512c6 0xc945158ab98f96 0x7443a180ff069e 0x2ef651a807512c6) (w 0xbc6cc8a711455 0x1c9c29c835114e3 0x1e3c4b38a910ab6 0x17d451a8bbd07b6))) (q (q (w 0x258c0e8874301fe 0x1d2c29545f580ea 0x25c43018ba50ab6 0x34bc09d892d005e) (w 0x33bc42381130a5e 0xc941a888b30fa2 0x104c4b989791c82 0x258c0e8874301fe)) (q (w 0x21da295c5f500ea 0x5e4640817f007a 0x1c9c29c834f08a6 0x1ca2297c74301fe) (w 0x38ca334c3510cd2 0x28d602580490d16 0x28d40bd8c931c65 0x1d44b180ff12da))))) (q (q (q (q (w 0xf40bf4bbd83a2 0x2ef443b4cdd82f2 0x3fc33487250652 0x138c2f885a30e86) (w 0x104c2fa89e7174a 0x744295852f1522 0xd2a6adc07512c6 0x94017817f08a6)) (q (w 0x14ac2978ba51ab6 0x1d44b181d101fe 0x2ebc3818a988a57 0x4bc70089710a5f) (w 0x2eac089803d10ee 0x114c487817902fe 0x28aa6adc3b513ce 0x356c4b387d10ebe))) (q (q (w 0xd442d9802f0e5a 0x1d145d28a91069e 0x25cc29587190e36 0x7443a180ff0826) (w 0x17d44bd807512c6 0x1a447078c328a57 0x1cb44be876d175e 0x356c3ad8e109ab7)) (q (w 0x259c4f3890f1756 0xed44b68e351456 0x1c6c548834f0b66 0x3fc20989730e32) (w 0x1d44b181d10e86 0x243a5d5c5f512f6 0x7cc0f4896713ce 0x1aa41a1866e9ab7)))) (q (q (q (w 0x294c332878b0cd2 0x190c5d788810ed6 0x3902334c3b50e5a 0x19a42fb8cbf1bb6) (w 0x331c53a892d1ab6 0x1d0c07f89790a6a 0x25ec2958bab1c66 0x1d44b181d10bea)) (q (w 0x28aa334c41312e6 0x376c4968967108e 0x25cc4bc85f70c06 0x1d44b1852b0826) (w 0xb542bd8b7894eb 0x107c58a86d502f2 0x259c5ff8ddb0426 0x3fc4bc88471456))) (q (q (w 0x1d44b181d10a56 0x199424286848a57 0x1c0c52485690d8e 0x356c3218baf10fe) (w 0x1d2c53a852b125a 0x1cb4719866912e2 0x258c5d585f512f6 0xed4209897300ea)) (q (w 0x18246ad8bae8a57 0x4d40bc46698eda 0x18fc3248c3303c2 0x24b473088d10a2e) (w 0x1e2445c88850cd2 0xed4295897d0eda 0x17d44bd872d01fe 0x25cc03a896303a2)))))))) (q (q (q (q (q (q (q (w 0x1c945de452b8826 0xd2c3938ba51b32 0x2eac07f834f0652 0x1d44b181d10e86) (w 0xd4453889668cd3 0x243c393853913ce 0x16cc2e08a910ab6 0x25ec07f841312e6)) (q (w 0x7443a18bab0bea 0x19a203ac07512c6 0x1d64b680750a56 0x1e92295ca550f15) (w 0x1cc44b145f58dee 0x258c1a080e68cd3 0x29562fb87b493cf 0x36fc496830d1629))) (q (q (w 0x25e42fb8c330c06 0x39643cc4a7192e2 0x19b433785510902 0x1a444ba86af0cca) (w 0x150c39d89e70662 0x25f43b58ab693cf 0x312a53ace491892 0x29d44b1832519be)) (q (w 0x24b434889750e7e 0x5ac10f8213121e 0x279c4bd897902de 0x25f467b897494eb) (w 0x294c3c4876d0d22 0x243c2e0863f1102 0x29d465083b51796 0x279c4bd872d12f2)))) (q (q (q (w 0xfcc721897c94eb 0x11746518963121e 0x8a418b89411796 0x1cb453a851711a2) (w 0x16444bc89e712f6 0x1d44b689710e96 0xd3a4f3c41312e6 0xd045964a758e86)) (q (w 0x111c7218ab792c6 0x1bb2596c54307e6 0x1e8442d86bf058a 0x24b453c89750266) (w 0x1e240f488b10d22 0x2cb422a83b5175e 0x1db439689790b82 0x1f2c4bd87c512fa))) (q (q (w 0x234418b82290a1e 0x35946974b2d8a2e 0xcb443b4b7982da 0x31cc1ba837904da) (w 0x30d2136c97908aa 0x25d43c0873f0cca 0xcb40658691031e 0x9b403188770a72)) (q (w 0x3e45bc817500d2 0x8a418b8b2d121e 0x1f2c287851711a2 0x19bc2d98c7a84db) (w 0x1cfc33286b30c7e 0x1a444628975110a 0x103c2238a33054a 0x25ec4bc83f3082a))))) (q (q (q (q (w 0x1e063e2897d0f96 0x2cb618683dd08a9 0x29e45f48da30f41 0x21fc243840b1492) (w 0x1d2c3238c31117a 0xb7452e83768817 0x2de40538c730dc2 0x234418b807908aa)) (q (w 0x4c496840b03e2 0x44c0b68d2f0266 0x251c4bc867910b6 0x1f144be876d12d2) (w 0x87c59687cb12f6 0x87c07c87811c66 0x2ada009c74b04da 0x294c3c483b5078e))) (q (q (w 0x243c2e0863f1102 0x1cb43b6826d0026 0x1f2c3e2897b12fa 0x150c4b8874b13ce) (w 0x25cc03a896d0b22 0x4e4b68e350826 0xde438987251581 0x334456a83f308e6)) (q (w 0x258c2dd80e10a2e 0x8a4073890f11a2 0x10140f0816f043e 0x36ec6bc426d92f2) (w 0x134c28884ab0d5a 0x294c44287850c7e 0x230446282a7157a 0x10542078a33054a)))) (q (q (q (w 0x1db42dc872f07e6 0x21dc12b866e8817 0x25d442d82730d66 0xcb41ba89790d22) (w 0xde438986e18e4a 0x9b44bd840b0f03 0x1d944bb896912f2 0x9b62c5896f0276)) (q (w 0x1f1458c89e30dc1 0x1d1c136440b8832 0x4c09d840b12fa 0x104c4b9807512da) (w 0x4ec20b87808027 0x1824619892d0eca 0x4ec58c426d8f3e 0x1f143da8a710e42))) (q (q (w 0x9b44be875f0832 0x104c4b980130bee 0x9541a5401392da 0x258c6518bff02de) (w 0x36fc1c1829b061a 0x259403a89790eba 0x258a136c7c50026 0xe0c643830117fe)) (q (w 0x180c4968213162a 0x25e43e2826d12e2 0x4c4b2841312e6 0x15d4342426d8bee) (w 0x76464c86e310de 0x102e3b08c8708aa 0x15d635982550cdd 0x1d04332840b1512)))))) (q (q (q (q (q (w 0x25b44bc869112ea 0x24b409a82130bee 0x1d84361440b8c12 0xb7417289750dc3) (w 0x2ffc54481dd0d22 0xe0c4b1840b07ae 0x18244968213026a 0x17dc136897d1866)) (q (w 0x1d4209897312f2 0x9b6009896512da 0x2a24047857703b9 0x1b2c49688d10d0a) (w 0x7a40fe87610cca 0x1cbc3488baf12ea 0x17044bc858b12de 0x1be4333440b8eda))) (q (q (w 0x7f431f8baf10fe 0x1b8e3b685c10a2e 0x13f400380830159 0x16ac318819d0972) (w 0x2a2404781dd03aa 0x1be45d7463185fe 0x24b409381e91532 0x25c437188d10c62)) (q (w 0x25f43a9876d0816 0x25944b6807512f2 0x243c2e0826d0026 0x1172205c41312e6) (w 0x25e451e87c51932 0x23c28780ae8c63 0x221449688d10c7e 0x22e40f481fd0602)))) (q (q (q (w 0x5b43968d11175e 0x18c44be840b0eda 0xf5c1da826d00ea 0x17041e5897917fe) (w 0xf6448783db12f6 0x259471f841312e6 0x4c723440b8026 0x25ec2e08bc08c63)) (q (w 0x2594318896307b6 0x24b410f890f0026 0x8a446885170426 0x104c4b9896d0816) (w 0x1e2c3548b0a8dc7 0x19044408a530e5a 0xf6c5ff897b0b82 0x1b8c4be863112c6))) (q (q (w 0x113c48788d10a2e 0x78410f822908a6 0x25cc4bc83b50816 0x102e136896d0826) (w 0xa844bc8c9908ad 0x1b1c67a4631883a 0xd2c4ba82550eb6 0x25e454f816f0d22)) (q (w 0x1d44b687c50c62 0x8a46f1416f8816 0x38aa318c51711a2 0x2f043d2897b0ed6) (w 0x29e4109892d0812 0x25ea320c63f10fe 0x11641f98a331c42 0x18fc43f8a790c82))))) (q (q (q (q (w 0x25b420989730c62 0x4c4b2874d04da 0x18c60b7897d0816 0x190635684b30d89) (w 0x1a4440e8897113e 0x1e841588403080e 0x294c53c87891466 0x18fc52b888110fe)) (q (w 0xf22371c72d0eda 0x20d41ce892d03d2 0x1b2c44b82a51512 0x19bc37686ad04aa) (w 0x1d0433286a90562 0x25d43c287890c86 0x23143488a53110a 0x11541f98a331182))) (q (q (w 0x145c28988d1062e 0x25e439686e30a1e 0x10dc4b98977128e 0x25f44bd876d0662) (w 0x8a421986e2873b 0x18c43e5897b073a 0x25dc4a3816f12fa 0x9b44b6841312e6)) (q (w 0x102c00989650e9a 0x18c51a817482df 0xca42b088771482 0x9c1a787250e4e) (w 0x6fc3a1834b057e 0x243c4b78341043e 0x16cc19885c10b72 0x19ac2b0426d9c32)))) (q (q (q (w 0x1c84393879b073b 0xd041a583c9869e 0x10ce39e833112de 0x25b413687cb12f5) (w 0x16ec522890e84db 0x1cf43cb84330e42 0x32bc22f44338b66 0x1d0c1a5834f08b2)) (q (w 0x243c4b78341043e 0x10cc4bd85c10b72 0x25e4198816f04da 0x38fc205841312e6) (w 0x19ba009c01312ca 0x25d43a0816f8cca 0xa9416282bd0d22 0x21da136c9790746))) (q (q (w 0xd3c6a180eb1c76 0xdec1368741064a 0x258c1928cdf145e 0x102e0b38e2e84db) (w 0x258c2058e3504d9 0x25b403a83911456 0x5d2009c01312ce 0x28ca03ac0f500d2)) (q (w 0x1c0c705426d8ea2 0x24b43aa8a990df2 0x44c0a0813d12e2 0x10ce29a85828817) (w 0x21da318c0ef10ed 0x23b2371c10701e6 0x258a3aac0130732 0xe344b24781872a))))))) (q (q (q (q (q (q (w 0x258c6e18964906b 0x4c4768395071a 0x17044b7890f10df 0x12413b48978b72) (w 0x9bc205897493c7 0x7e41da8bff10ee 0x1b8c4878b2b19b6 0xc943a0897910de)) (q (w 0xe544b1838d12ca 0x225c024801311da 0x350a205c75512ce 0x5045d78877076a) (w 0x33ec2a489710e06 0x305c06c8881157a 0x2594192872d03f2 0x23b41ca8963071a))) (q (q (w 0x1d544b388970026 0x2cac6a186308dc7 0x25bc371890f07b2 0xc9465d80490816) (w 0x258c4b2874119e6 0x4c4768395071a 0x2a3a205c75512ce 0x38c2318c3e10bce)) (q (w 0x259439e84190ebe 0x1f041ca838d12c6 0x23b44bc840b12f6 0x102e3aa89670026) (w 0xddc05c804910ed 0x2eec32146e386f2 0x1e542d9876b10df 0xa940f682c10f32)))) (q (q (q (w 0x105c20a840f125a 0x33024f3c97907e6 0x1d1c4f386e30e2a 0x361c073840b12fa) (w 0x1cf46a1875512ce 0x258c1c68965064a 0x279e00988ed072a 0x105420782550549)) (q (w 0x259c3e589e69457 0x7b46f549e78eaa 0x105c519892d118a 0xc5c4684a3587e6) (w 0x29060f0820308aa 0x28d446288850c86 0x25944f3897b112e 0x102c4be8747071a))) (q (q (w 0x4c476875512ce 0x225c51a8a4094e3 0xe344b289e712f6 0x259c205897d0e8e) (w 0x28d600988ed0eaa 0x22444b686910c81 0xe7c3f287dd1132 0x28d452c8baf0562)) (q (w 0x29c451987a105a6 0x25ec3b6872d112e 0x259c4bb894713ce 0x102c4be87470eaa) (w 0x225c0fc8bae8c83 0x25ec487876d0e5a 0x19041da83db07b2 0x4c476839512c6))))) (q (q (q (q (w 0x102c4be875512ce 0x45c08f87e08817 0x190642b84b717d2 0x2caa3aac39912cd) (w 0x1b8e1928d430dc6 0x25941bb826f1c21 0x384c00988ed071a 0xe344b28415064a)) (q (w 0x25e45ff801311da 0x22662078a76912f 0x2faa4f3c2d504ed 0x20d447648999132) (w 0x28ac5f548358026 0x225c3a08979106a 0x259470986e2906b 0x1d0400988ed071a))) (q (q (w 0x3502371c897106a 0x1b8c3c04835845e 0x2fca371c01311da 0x40466d478187c6) (w 0x28ae0a48432912f 0x4c47686e30ea9 0x1d563968d268dc7 0x16662cc859b0a91)) (q (w 0x235a2cdc1210add 0x143c29384b100ba 0x1da251ac46308ca 0x29663a58a41871a) (w 0x1cbc538c3950ed1 0x11641d58a76956f 0x1d345a04ad588be 0x2de63328728965b)))) (q (q (q (w 0x15725d5c3fb13c9 0x2e425dec559005a 0x1ccc6ba4c3180da 0xca46cc4c4b8b72) (w 0x24ca63dc34b069e 0x56a643c9170316 0x1582651c385040a 0x4141ec8caf98f6)) (q (w 0x33466ae855c997f 0x15ca67acbab1361 0x2c4a2b9c60d14d6 0x118267bc0d90b76) (w 0x11942cd4d118176 0x387a697c75908ce 0x17146ba4d418c02 0x2cdc19d4d5b8e66))) (q (q (w 0x359639880e10fde 0x1da26bcc6cf0f6d 0x3f46884dbb8e9a 0x376e1c18ab49a23) (w 0xd2c194825908c1 0x3ec2304de3869e 0xf6c6f180eb1bd7 0x378e4f08b251306)) (q (w 0x1cac39e8aef1305 0x378e3a689e11bc6 0x38063a683831519 0x382e70087411305) (w 0x2762707ce011bc5 0x22e46bb84610176 0x2a34569838b0026 0x1cb43a68c4b0b72)))))) (w 0x1aef 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1703885830509216145507382959587332),(4,1053962173398220933),(6,1053962173398220935),(7,1053962173398220947),(8,702641815212294172),(9,92369244856360),(14,124521868339641412000743429),(41,65968618575985228681328421245043335193),(53,792726454156796037),(58,5903665252851260727429),(70,38884340957047103400135936313234882695),(85,1153061708313116883),(105,1382790497486574173689316830798016512346079236),(110,314474553190431072933779046432),(115,1139516820879220884),(135,7822230220958086635652),(138,314474553190431071832119705631),(172,2352987320683521356116354364768264),(183,134156258173092),(193,25942836127355921462632720756362311845709443399697),(194,963857191877664901),(232,7969948295332773699624),(281,140204712665269),(286,218259904028738),(289,28135200106132086874089517689335148249828580032518),(290,1315075283132653572),(297,15099961385),(303,10847144907794660253702),(310,14093884498192559169598),(332,14794766160564486242338),(335,9445804942310728138925),(389,1053948428160475281),(398,887309742174822532),(399,767558490878640635589368889375),(411,11363464596172608667668),(416,6198795141428650868776),(421,103366241058964),(426,9445872482560035258516),(435,314453696969274197120980819976),(440,77380661434353220322779317),(442,104465886920854),(446,99517413433477),(462,73753219744092348088623252),(484,626471412470925673997687627924),(490,1139539361270186141),(502,9298023808193998979227),(514,1139539361538695328),(517,756658070020890664),(518,120897230824728158263427102),(521,1013402285403217960),(535,5192928284428498061084938158391454),(536,5152281742740121736583994464714894),(537,9076770979996407218326),(540,38388006895679902000398401),(545,7969714099905478402181),(560,80273342496835),(565,108311694327940),(566,109411205955716),(567,116008275722372),(568,124804368744580),(572,262470492037476336092465086468),(577,116561924366468),(582,12618036870511105556559),(583,12027736546106405347334),(588,126458200178887),(589,117661570228358),(590,126457663250566),(591,126458200121478),(603,15053020595190753755202),(605,112709740839044),(608,113809252466820),(611,120406322233476),(613,224307217981506),(615,940937193163764738970587111501),(633,945892580172179116144766607392),(652,262470492148165809933201719312),(661,309520072655047512638869700640),(663,20771581045703950444968154482511970326),(671,9224371956933029240979),(672,981902380739747986),(678,12544200348022960848916),(679,287231408959917638049996210196),(685,990910679573102740),(689,11437553330685045284895),(693,1540282755446259734),(696,232759024105024499357919133704),(697,21103887972845122777239654874382327830),(698,134155586674861),(701,14966907031),(703,999917878962077846),(706,1040432131183132807),(716,12544308439912179998740),(717,103367511400510442147602457),(718,129661795582611912733114394),(759,1135030266232471708),(762,14093884494345812033598),(765,122408425186410819356295234),(766,12986944727639021322271),(771,12986944721041146249247),(792,9408979022452310417565),(800,31240913386210107012429784649009799789119212298244),(802,74356907868122320588816537),(807,76473782561664169179316385),(817,222108194725954),(819,1022576860345925811727336153143),(820,98967321747496),(824,15839297700),(827,1108016365720461478),(847,1720444884563615838),(854,200118431744044),(864,2576140873485644109582156943425570),(865,135255904018598),(866,1648378493358686254),(876,1144045712428351662),(880,130857387614374),(881,11274756136),(900,129359564235807841105625138),(938,8523849784),(959,74357940935341591244529847),(960,1098978926540464285),(972,1153060608667254972),(974,12618009843414641926169),(979,1720444884026638398),(980,9335151509363249086651),(981,124259109249157),(987,1153061708313116862),(988,8486322015906839584791),(1001,14351864145614343290884),(1002,9298028312893338910750),(1003,14499438098204019703812),(1004,14647012050793696116740),(1005,11400650838089163833364),(1006,14352044302795457003554),(1007,14942159955973048942596),(1008,15089733908562725355524),(1009,7748447747163028619411),(1010,14499618255385133416482),(1011,126035128903311658865688636),(1012,37782326446705681700921364),(1013,314474552673922235021151223861),(1014,3547445),(1015,12544222866021097578525),(1018,3318031),(1019,3547409),(1021,3252501),(1022,12987079838376621506589),(1025,3449113),(1026,3514649),(1027,3547417),(1028,3547421),(1029,3514655),(1030,3547423),(1031,3252517),(1033,14352044320389790793794),(1034,14794766178158820032578),(1035,14610298719827390726178),(1036,14942340130748496445506),(1037,14905446625006743552034),(1038,15089914065743839068194),(1041,2531609),(1042,1153027620096827559),(1044,1040455772025577638),(1045,2287643992259098345492),(1047,314473645684251975838515740710),(1049,3547447),(1050,77380587561803585030643857),(1051,9408947493957323702462),(1052,129202415255684),(1057,3547457),(1058,3252551),(1059,1148518522441425049),(1060,1153060604975915181),(1063,3449161),(1064,3481929),(1065,126035018123768025208995866),(1066,274854729019115366590001463342),(1067,14610298737421724516418),(1068,80273342496803),(1069,8634116662475879710870),(1070,126035018231867610875183154),(1071,1148557009711120606),(1073,287231408701640696420439924756),(1074,67102393593621030745907350),(1075,84626873593025476285349905),(1077,9076798002144061595798),(1079,314473646569853338256736239648),(1081,720660062951104521),(1083,756685010740740136),(1084,80273342496840),(1086,954843394345042004),(1090,3514721),(1091,864771401797632064),(1093,1134987379439861884),(1094,1143994578694602878),(1095,963850593599782998),(1098,32947139699609123953328172),(1099,99517748977797),(1100,604185468453016533304583037105),(1102,819735405523927094),(1104,810733700538114069),(1105,124826092412252981700476978),(1106,1035908187637710950),(1107,684627416702812184),(1108,1008886589873487968),(1109,53199193175658590463164552),(1110,810728206269186100),(1111,657604719426961424),(1113,1098977826827509908),(1114,633893309312690445698806743186),(1118,38386973832971928157290518),(1119,631423777755100320911433457798),(1132,5192928284428129180262052457062550),(1147,4746613743928654345959106799657096),(1164,7084373967159050666048),(1178,711649014467035166),(1184,9445786914167249608864),(1192,1040455772025577641),(1205,130870573684138970530070550),(1218,115759000938956105846243350),(1230,4686035992508094652447),(1241,633901772789709572763544789148),(1252,9298023803795214139540),(1254,140753462108365),(1256,9408893443614701092999),(1258,77380587633871627382128813),(1260,1098977826223325331),(1263,9408893420521936748694),(1265,1035923583082487959),(1267,1035925232349929606),(1301,74356907868130567932797063),(1302,7919542328),(1303,1107989974220185750),(1304,846776247090651269),(1305,14093884498194169839678),(1306,12102077537173488820249),(1307,12618104422856248696854),(1308,6383316631413488566420),(1309,1837529677708247086),(1310,1148546560793501868),(1311,1720444882952806462),(1312,64878971117593),(1313,11363577188362450542617),(1314,9002880402216092672153),(1315,9408812373322977894598),(1316,3383639),(1317,3383607),(1318,2576175539735826751411898984890400),(1319,38386530966984125631946777),(1320,14093884498192760234015),(1321,3416445),(1322,9445881521099733712991),(1323,309521886338974382107604516944),(1324,63777513332761),(1325,100067638255673),(1326,130857387319462),(1327,19607877710506351531586710472849801236),(1328,9002857884217955917972),(1329,1153060609606975708),(1330,1153060607593504981),(1331,215427259092119380839597547540),(1332,106692389477358200485765142),(1333,103670074928321627548999702),(1334,1540282755446104086),(1335,9445881522748330311893),(1336,64878971101209),(1337,9408839395470833500310),(1338,959370086871089300),(1339,1053947328648847525),(1340,3383679),(1341,2576175541550174941234547688718396),(1342,314474553190408551085338230815),(1343,103367511400510442147602463),(1344,12617964806318856790047),(1345,130304208502836),(1346,130306355986516),(1347,8302007698110253547656),(1348,1053948428495978655),(1349,7969862721992052097160),(1350,8389574712),(1351,9408979022452780179644),(1352,8117540287063797440665),(1353,2810197),(1354,3121473),(1355,869283249036984350),(1356,292183169190877664491052728342),(1357,1148557009576755388),(1358,1148557007965921461),(1359,77380661348762287347245216),(1360,314473646569911886701293961248),(1361,1724931989905735712),(1362,12654988898856275050516),(1363,3468379745758919294996),(1364,77077323035185857238147232),(1365,77380661348783180349800607),(1366,977365238222061640),(1367,3121461),(1368,14093884496543895502887),(1369,977365238222078024),(1370,7919304757),(1371,64876890726425),(1372,1157564203729944616),(1373,1148518522240098454),(1374,3416405),(1375,2892117),(1376,139104597328068),(1377,292183169190877664491053039648),(1378,968378385771675798),(1379,1445708813008863264),(1380,2352920464969264934159934936088608),(1381,14093884498194169970782),(1382,3449173),(1383,77380661348783178403676320),(1384,14093884494345342271571),(1385,3514709),(1386,77379886400860856501141659),(1387,9445881522748867313852),(1388,14093884496543291547703),(1389,7919304755),(1390,1396151622773956646),(1391,3137857),(1392,9408979022453115945148),(1393,7121168378863580069916),(1394,314456417236916848212670988320),(1395,689132662241525788),(1396,1112523260997050516),(1397,8633945523490613739689),(1398,7822288786995836600404),(1399,64878971117621),(1400,1153027620096778400),(1401,67101249760377172994998414),(1402,689132662241689652),(1403,140754468700348),(1404,1153060608666992819),(1405,9445872506202152771765),(1406,139104663273524),(1407,2150158270771006118241827568320546),(1408,140203773083820),(1409,1148557009240989885),(1410,1098981675319402643),(1411,1153027620231151785),(1412,846776247359185044),(1413,1153061708178522287),(1414,1153061709319372975),(1415,77380587633871626241056949),(1416,9445872513898734166197),(1417,1531274456545656852),(1418,9445881489758954447001),(1419,9003002018649968648340),(1420,1148522370866495638),(1421,1148524020133937302),(1422,855784545856962695),(1423,7785078837),(1424,59848580340445931772117127),(1425,9445872513898734067869),(1426,450613),(1427,9335025395928627650708),(1428,6198831174628346757150),(1429,1098981675453816980),(1430,4362526773),(1431,12214280233),(1432,3416373),(1433,1153060606586618013),(1434,84931318742799567664070676),(1435,2793781),(1436,210474592166826171374978236436),(1437,9445881522746786488477),(1438,1071983718196240553),(1439,64878971199541),(1440,7919378485),(1441,1139511323186667668),(1442,855784546259771542),(1443,1148546560659218604),(1444,6641553030194527731764),(1445,106114214822024),(1446,106115020169352),(1447,1067481767030956206),(1448,8302007728899599098006),(1449,116010759012502),(1450,5839167544),(1451,77380587521269540660576461),(1452,1148518522240155798),(1453,77380661308242536426627225),(1454,1040428282288341127),(1455,9445872513899069612189),(1456,1144045712428294318),(1457,9445872513899808129203),(1458,1153052360450777257),(1459,815248300920062088),(1460,869294245496037512),(1461,1153027620230996128),(1462,1153060606787821737),(1463,945889557857612051978509598742),(1464,1153061708178972848),(1465,7969862734086948462728),(1466,703187724824897537175839735820),(1467,968374537145335958),(1468,9224480056519031406770),(1469,106114214838408),(1470,9371635123209427206198),(1471,9445872482559699689625),(1472,309521885637763895933809172505),(1473,2535603292888287675761057946026020),(1474,114852565098911131708653597),(1475,74357129233564152391721113),(1476,9002984002601855647877),(1477,93696436785893249061896230),(1478,869298093920936096),(1479,9445872510601272983739),(1480,7969714102104837128325),(1481,74357940935341591244529842),(1482,93091568128783305247465492),(1483,609134509597110200597730304150),(1484,5829855727766254919704),(1485,3449175),(1486,3137879),(1487,2892105),(1488,9445881522749001547998),(1489,14020592917858611003484),(1490,7969952822025031950489),(1491,1139539361270243502),(1492,77682818922115706425475220),(1493,1143951143354228791),(1494,15385147574505182036028),(1495,309521886338924840862301519904),(1496,309521886338924839761984585760),(1497,9297978755151536250903),(1498,4612100396326712680473),(1499,12618144956902162448454),(1500,1139531116677685405),(1501,13023973340269748404286),(1502,9003002018649834406021),(1503,75566940623001156505264311),(1504,38388006895682650443800607),(1505,3514711),(1506,215426352397754669868924583958),(1507,1053942930132549804),(1508,14020097521899197399100),(1509,9445786914167249436829),(1510,15200680133768086519868),(1511,1535780805556273184),(1512,2535603292888472165723091914457117),(1513,2352920464969264934159934936055828),(1514,9445786914167115210897),(1515,140753461969069),(1516,38386973855493775927328800),(1517,140204578291884),(1518,2535603292888877994092713793224736),(1519,71333560125763489279221905),(1520,3121493),(1521,604183049531168873905681768468),(1522,940937193163764738970586939412),(1523,9408947493956987871391),(1524,65969876167093161302309371872576454660),(1525,1098981675453816996),(1526,4949487369053198098334472266375318),(1527,240188175608754833922501779464),(1528,8634116660276118233255),(1529,1098981675453817005),(1530,4612068855185597153309),(1531,9445881522749001416894),(1532,77078097897519442973646995),(1533,309521886338902317915691253780),(1534,4612222006162847604756),(1535,1053948428361834670),(1536,1053946228801650845),(1537,7084401004151520624668),(1538,864791196093325337),(1539,11363577186163292921881),(1540,66497856775238581375606917),(1541,139103388934308),(1542,864776896871931929),(1543,14093884494344268267571),(1544,38388006841633956014825492),(1545,102762974748764479068282900),(1546,869299193499615293),(1547,12986944728738130296861),(1548,1540314091997552710),(1549,2352987320683521464206593913700372),(1550,9408947493956786569375),(1551,7121298999746992791697),(1552,9445881522749001547966),(1553,12618144956902162473030),(1554,6715317457704702353462),(1555,6715326459403781218327),(1556,519972560624373215246591668519224794775586),(1557,124259109470341),(1558,66497856775239681491239059),(1559,1544788004810915872),(1560,7969754636151019479173),(1561,9371909852130196578344),(1562,75566940623001156706558099),(1563,63475173286816934754680979),(1564,64383048328718116948459667),(1565,113260906021007),(1566,8523260544995784310824),(1567,38386973832974677473402909),(1568,7674606730971398152334),(1569,76473561074627897155887252),(1570,2535588430354003079091302705692692),(1571,66497856775238581375541381),(1572,37783433305411991298629661),(1573,1531292599292960835),(1574,623995531359238162279860240532),(1575,4686035992510107934751),(1576,9002984003701568995476),(1577,14093884496542821785631),(1578,12581242475301330190396),(1579,140753461944496),(1580,113260906135695),(1581,77379886400861957086511249),(1582,6715317451105014849557),(1583,77380661348762287347073169),(1584,1144014365272825887),(1585,9076811516241478590614),(1586,12544348966810663755796),(1587,74357239914028594649227462),(1588,972895730301067411),(1589,9408965501208202059959),(1590,74357239909522245437104278),(1591,35666780080896418227863572),(1592,124807187701924),(1593,1053948428361777309),(1594,9002826357370692731013),(1595,38388006850642804537008153),(1596,1107994922022486151),(1597,9002898420463094104198),(1598,995397782700515474),(1599,7969745628951496278151),(1600,73752444805181622010978437),(1601,1153027620231045280),(1602,77379886400858108460269725),(1603,986373535041830940),(1604,9445746397715736682656),(1605,77379554463065167451390111),(1606,9445746394417134690464),(1607,609136019573621941037767655577),(1608,26125523834744210752942738446213621525698821931025),(1609,1108012517093875847),(1610,9076838540034976899143),(1611,972865490711134341),(1612,128655813984433),(1613,64878971199529),(1614,1130537659506532500),(1615,6896653167013176940455133813817412),(1616,9445786914167585169568),(1617,84628386334138555909193748),(1618,9076838516396282732703),(1619,126454038077464),(1620,1884201),(1621,1071986468787331248),(1622,103366240837765),(1623,604181237950603213443639181446),(1624,77379886400860857709101201),(1625,75564874335441879479607453),(1626,67102393539577835217404039),(1627,16913170549),(1628,8523251546600475107475),(1629,1148524020133937318),(1630,124806717800596),(1631,604181237950603216192418324614),(1632,1153060609606975676),(1633,12214255657),(1634,1035945576267300947),(1635,968391031027835033),(1636,77380661420849018577494191),(1637,1098986073365971092),(1638,127008023036070),(1639,1153027619627049120),(1640,604181238061297200779406393411),(1641,9002835366219214913669),(1642,38388006850642804872568861),(1643,114852565098911130903347229),(1644,9298023808193663434908),(1645,99517748904069),(1646,972865490711117959),(1647,1107986125795221654),(1648,76473819410093227761827990),(1649,1040435979809603759),(1650,1040435979809628310),(1651,12885426217),(1652,74357940935336641697374386),(1653,105565330546729),(1654,37782510954692559136620573),(1655,9408893420522138075286),(1656,5152341179579961632288473840009364),(1657,1148524020133961878),(1658,1144019862965182519),(1659,12544222866020157857817),(1660,954848893111279751),(1661,12544348967910376710164),(1662,12080021545),(1663,1139539361538744494),(1664,126455917215785),(1665,12544348966810663952413),(1666,1135011022027219100),(1667,1540282755446382614),(1668,9445881518900173586611),(1669,135255904018630),(1670,73752444949314401467441285),(1671,869295344537821334),(1672,7859011117465151258691),(1673,100067638190121),(1674,98966247514153),(1675,9445881518899099844780),(1676,9298194926832661831741),(1677,1130537662727880868),(1678,9445872506202152796324),(1679,633902378211967181993612247199),(1680,7896021713497137275014),(1681,14093884498192089202719),(1682,1720444884831944766),(1683,8523776056),(1684,9445746397716005191887),(1685,959382732328190084),(1686,544758907138954721986444574852),(1687,1540278905813262361),(1688,2576158201926000370838845119717398),(1689,6752319063033396625460),(1690,9445881510650615038121),(1691,9076870067985174683817),(1692,9408947490108965576873),(1693,140203236188329),(1694,9445881489758954578080),(1695,9445602261084499468448),(1696,106390158035979087915786269),(1697,1098981675319574661),(1698,64079746868077093224218708),(1699,9261373529272213880982),(1700,84626873552491430371459077),(1701,64987511238525431334469779),(1702,314474553264218049228617269280),(1703,887303695062114436),(1704,9445881522747390746814),(1705,869299739899117598),(1706,2576153251072795879983591515750420),(1707,19275672131033363205785930835484155924),(1708,9445872510600199241915),(1709,1531292598487506973),(1710,959366236432547907),(1711,9335025395928627847325),(1712,77380587633871627382005948),(1713,981897982156210240),(1714,240186060320566859056284057629),(1715,1144034165945630846),(1716,9408979023552426025150),(1717,435807185773826451725500874887),(1718,10367642193655572971582),(1719,130869688240410236721250326),(1720,1711436585663029340),(1721,7969961827575153287318),(1722,1531287651155091523),(1723,40545125371385853611271409615294193719),(1724,1153061707239112879),(1725,8634058129426028748935),(1726,1148557008100319422),(1727,1139542110049312935),(1728,1148539963723669685),(1729,9445881522746920722591),(1730,1153061707843240112),(1731,1139516820879220900),(1732,9445881489759759950000),(1733,1157525168114368566),(1734,141304223260736),(1735,141295566217280),(1736,77380587498732848476881044),(1737,141295700901952),(1738,1153061707843354814),(1739,9003002018100078477460),(1740,108312969494662),(1741,96718677547955176494858271),(1742,9408965512754148131006),(1743,968378385771700374),(1744,73752592532275842887622813),(1745,1783486482179801134),(1746,41875631329832079799190747713813840020),(1747,9445881522749001416911),(1748,77380661434353220591280309),(1749,8154420226473410658320),(1750,1148557007965880501),(1751,42374213577183544972411760654457045159),(1752,1148553160413692070),(1753,1108012517094252719),(1754,140204712566957),(1755,981902380337037398),(1756,77078356160948073013895349),(1757,7785087031),(1758,124826276771579287373799446),(1759,9408947491757964665004),(1760,1148546563343655089),(1761,959372835784401053),(1762,9445872510600132337852),(1763,9408947491758568743105),(1764,1000293939048353528887267131426),(1765,5192928284428498115144628307402911),(1766,1108012515215138982),(1767,9445872513900344737965),(1768,633901773896676369862850158766),(1769,70730204155725630730969234),(1770,1130538762374013126),(1771,77380661402830224773333190),(1772,14093884496544365264951),(1773,7919296565),(1774,9297978721614351212598),(1775,959366236432547868),(1776,77379074744117759553290256),(1777,7121132336870475718711),(1778,7859209291241918349444),(1779,74357461319984127709347974),(1780,287231409033736142291944603668),(1781,6678410487349260632131),(1782,118211661054084),(1783,1153061709319676109),(1784,7674633752569565028492),(1785,9445881521099733590175),(1786,73753109032085114106265757),(1787,604181540181999570305777287332),(1788,1531340429323894851),(1789,767558490066943363399410769945),(1790,96716463916146683206172689),(1791,9076653868811560542377),(1792,8389058613),(1793,77078097784923955066978502),(1794,7785472056),(1795,114852565098911132446892085),(1796,40546200512425496146384477260462194839),(1797,134698563559479),(1798,11275132968),(1799,7121132336866650415157),(1800,15436415016),(1805,12986944728737324933137),(1806,515044718053547161499015979150),(1807,12986944728738130567197),(1809,9335065917328211574932),(1810,9445881522748464283831),(1811,9335178535360133865692),(1812,99517748945029),(1814,9335065929974743072916),(1817,126455112081448),(1820,9445872505100829122720),(1825,2576175540341175249067532026814493),(1828,4686035998005518393373),(1830,981888633085845650),(1831,609136020865042665328319053961),(1832,126458804101254),(1833,855784546259615879),(1834,13154680941),(1835,140751448678576),(1837,1153060607593250989),(1838,9408979023553499766974),(1839,50780529785106249844572200),(1841,972864940955279495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2604076,get4 s2604076 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2604076 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x384e30181e91531 0x64c4998e15824e 0x12044e785c108c2 0x32fc2b0858b122e) (w 0x35dc4e58d111522 0x378c705874d08ce 0x383c4c185ad0b4a 0x35de592899a997f)) (q (w 0x1a5c0288b4d12d1 0x378e23184650962 0x62c4f08d5b122d 0x2a0406689331c46) (w 0x212c55e8a490a96 0x271c3978de3109a 0x16342c789cf1396 0x119432e865b0a1e))) (q (q (w 0x16942d5846308ce 0x163c548484b845a 0x260c3e7884a909b 0x266c65f89d31aee) (w 0x32fe3a68a2c9503 0x1ce43cb4d5b871a 0x1fb452183b51c17 0x119c06f854b10d2)) (q (w 0x273a521c73108c6 0x2902707c58914b2 0x266c3988e178e9a 0x2a3270cca8111ea) (w 0x38ae1c68e218e9a 0x272a657cd5d195d 0x1cf46578e2f945a 0x260c71589e107b6)))) (q (q (q (w 0x1d342d285ad1c32 0x2a0447a899b071a 0x1cf45a089829503 0x38ba657c9e10e9a) (w 0x10f270cc3870e9a 0x1e4c1da87bd1756 0x7fc6434bab8f36 0x1b2c3704c8783e6)) (q (w 0x9745588ba713ae 0x2b744e789830dee 0xfec5db8b410ed2 0x27945258a4914f2) (w 0x1e4c5d587bd1076 0x119c4ee84650f36 0x1abc370c3870e9a 0x16bc6578c871563))) (q (q (w 0x36ea5d5c9e10b4a 0x1f245314c87870e 0x260a657c5a50b5e 0x1cbc39889cb19a2) (w 0x2eac65789d299a3 0x149c32e4bab93c2 0x266c59689b09c63 0x27845d5873d1306)) (q (w 0x2eae54089b11336 0x38d63968c871335 0x2a0654089b11756 0x29fa5d5c72d190d) (w 0x26c253fc46708ca 0x17145264e379756 0x2cb44c14e3b8786 0x120412c8ba89c7b))))) (q (q (q (q (w 0x11845a089831646 0x34443a681870bce 0x2ea61fd89e50eea 0x2d044c1825906a5) (w 0x1c0ce83af074e 0x272c4f0873b0e9a 0x390639d8ab09c7f 0x27743de8d791ba1)) (q (w 0x1cc44c18e458eea 0x38fc2308191190e 0xfec4f28d1107e6 0x2eac4f08ba90e76) (w 0x30242304ba99396 0x235c0c385e707ce 0x38fe0ff8207122e 0x391e56185b31c81))) (q (q (w 0x7345a089831c7e 0x27843ba8ba90bee 0x11944e58d111756 0xfec4f2874d08ce) (w 0x272a0e6c38716aa 0xd3a5d4c38716aa 0xd2a1d7c19d075e 0x1b1c3d84e4b849e)) (q (w 0x275c3de8e598eb6 0x672730c7750d26 0x392c4ec83a707ce 0x2d044c18e6112d2) (w 0x399639d8d110e9a 0x2f0c46285f50ed1 0x119c2328bb70c02 0x39942fb8e468beb)))) (q (q (q (w 0x1dd45d4846708ca 0xe1c0e685f513ca 0x38fc71e41cd8e9a 0x2ea468881cd03c2) (w 0x7364cd8a811362 0x7345d4ca8d13c1 0x26c44cd83870e9a 0x49c6b78874839b)) (q (w 0xfe40f98a7f0c06 0x1d340c081cd1266 0x207a0e6c9b11336 0x9f404482f70fea) (w 0x191c15482cd0142 0x10f421f8add038e 0x210c419880d10fe 0x425a88751492))) (q (q (w 0x2860f983f9070e 0x260c12e824f0519 0x20cc3a68b4115ba 0xe1c421843f05d2) (w 0xd82166c1f307f2 0x1fcc3f2832104fa 0xb344b482f50112 0x10fc0e382a905a2)) (q (w 0x210c419880d087a 0x44ed894f096a 0xfe41c3874d0302 0x1dd4720400183e6) (w 0x34944f089cb13ca 0x16cc37b872d0e5e 0x222446386430ed2 0xfe41c3874d0002)))))) (q (q (q (q (q (w 0x39944e5400183e6 0x1da4396872f13c2 0x42fb860913ca 0x274c1c3874d1266) (w 0xe1c3b440019362 0xaa634889d68113 0x3c315857f0922 0x138c2408461138e)) (q (w 0x14d42c58cc719a2 0x1cbc39889cb1306 0x4d44ee8c870e56 0x64d88001139e) (w 0xc6c1de88a31799 0x2166c46908ce 0x2a044cd89d3039a 0x7363978c868003))) (q (q (w 0xb4611082150331 0x49c23384650ae5 0xc8634b896885ef 0x34b21b0c38716a9) (w 0x156c5a089830902 0x43a68d110b1e 0x1d34717899b1362 0x12d64cd89b1070e)) (q (w 0xe1c3a6858f1c5d 0x1b3430e87b68ae7 0x66c00783ab0fcb 0x2a4c6ba47f38332) (w 0x1fd6397874d14fe 0xb4406480c10b01 0x273c30c875d0cbe 0x207e5ad89330fea)))) (q (q (q (w 0x253e007800908c1 0x277426f89db8a36 0x175c2ed87f29527 0x1f0c5ad881f1396) (w 0x20a3f9c5b313ba 0x24421880ad0536 0x207e00380c1001e 0x17dc40f8e4d075d)) (q (w 0x29e421d8a3305d2 0x24cc46b87431086 0x7ec4c188bb1162 0xb343c481e103ce) (w 0x1cb43b683c3149a 0x175c2ed89e1122e 0xe1c2d989dd0bb2 0x1fcc4f283fb0e9a))) (q (q (w 0x425a85731526 0x64cd89b11502 0xeec19d8b370a99 0x118c233831b01c2) (w 0x3862166c72f070e 0x64cd89b10002 0x1cbc4f085d91395 0xb344c143af8e5a)) (q (w 0x118448b89cb01f6 0x405d81b31a22 0x266c4d884b50b66 0x6ce070833a8003) (w 0xc82166c74113b1 0x235c114817500de 0x67225acde30a2e 0xd2a2a6c3a707b2))))) (q (q (q (q (w 0x3444230854d04b2 0xe2c12780128ae7 0xf6c4f0872d0ed2 0x15cc0638351069e) (w 0x31e688874d0e86 0x15ce4e786031585 0x260a3f9c7311b75 0x84c0cc481f964a)) (q (w 0x1d842c14a93843e 0x2d6e34b89c6966f 0xf843cc4bcd92d2 0x34461898b7e99a3) (w 0x37e2696c21302f1 0x36ec4cd4d6f8b76 0x276e29089da9bf3 0xd2a6f5c0bb1bd5))) (q (q (w 0x27642a64ad595aa 0x37ae6f58e4b0e82 0xd2c194824d08c1 0x37ac4c14e3f869e) (w 0x37e41c580130706 0x4e0008a811336 0x1cc44e580c71305 0x266c00080130e5e)) (q (w 0x392c5e640019502 0xf6c39789cb1aba 0x266a009c72d13c2 0x4c70b40c79c2e) (w 0x4e4cd800111ea 0x1eda540c3130519 0x1e6a6f5c6cd0c5e 0x1e52720c73b0bce)))) (q (q (q (w 0x1af439c877507be 0xe9c2f187969c8f 0x399655a89829c9b 0x23d41c6874d0026) (w 0x23d2009c99b0002 0x266c0008e679c56 0x28d651a89c68003 0x3912000c00113c1)) (q (w 0x1cf44ee8dd1085a 0x16247174e458eea 0x25ae4b588749cd3 0x29642cd81210df6) (w 0x39b615489c69cd7 0x1abc3378e6f8cca 0x439e8bcd049e 0x4c4d8899b1c7a))) (q (q (w 0x266c70b88f48003 0x1fb419d40138e5e 0x119402e8bee9c7b 0x140c2c14bef88c6) (w 0x8b40bc4e718b02 0x117c16b8b4e9ce7 0x15ba5a7c9dd08b2 0x39d623384650eb2)) (q (w 0x8143218abf19ed 0x17a44e989cb122e 0x118c2d985dd0bc6 0x160c281863699ef) (w 0x84403781749cef 0x11940fc8a5e9cf3 0x297e090875908ce 0x39ee2ae84e30abd))))))) (q (q (q (q (q (q (w 0x190a6d2cda50ab9 0x27744ed4e7d83e6 0xec41d587b493b7 0x15f402585809cff) (w 0x3a0e249857e9d03 0x17740cc800d028a 0x20c2742c00b0bc2 0x37ec1fc81c51016)) (q (w 0x32743c3850236 0x1abc3374e8989fa 0x3a3602485829d17 0x2c168813103b9) (w 0xe1402e815e9d1f 0x86c10c89b111ae 0x3fc4c14e9183c2 0x26c439680889d27))) (q (q (w 0x1ef43e289e11d2b 0xfec2fa4e978e9a 0xa4a74cc74d070e 0xd6442e4e9b80ce) (w 0x1cb43b68a330ed2 0x2f0c4628e991b1e 0x27943008bb710da 0x11a423384651d2e)) (q (w 0x2a9c4e543598e9a 0xd661ac899a9d2f 0xd8a74ec3bb0675 0x9ac4eb4e9f95b6) (w 0x271c1278691051e 0x144174828512d2 0x201441d815f087e 0x1d341b188311496)))) (q (q (q (w 0x3a8637d8205071a 0x3a841fd87bd13c9 0x2d04396898313c2 0xe343a680010ed2) (w 0x363a750c8f51336 0xe343a687690e5a 0x3a9637b87689d47 0x3a847514ea78e9a)) (q (w 0xa92750c8f51336 0x3aa64ee8a89196a 0x161a755cd5b1335 0x11ec38a800d0926) (w 0x260c3578da10dc2 0x179c0c58dbb0e62 0x14d408989dd122e 0x16bc0ce4ead8e76))) (q (q (w 0x1c5c3364eaf8ef2 0x124c2bf85870aa2 0x1b842d285e3001a 0x14d408989dd0d5e) (w 0x3ab40d08eaf0e76 0x24cc10280131396 0x1e7c3e8838d0236 0x3a8475184370c7a)) (q (w 0x266c1ac89cf11ea 0xaa2756c0010016 0x1d744e38587092e 0x272c29a8ead13ca) (w 0x273c75081130026 0x3682009c00106b2 0x36ec398898308f6 0x178c39d86e11d5e))))) (q (q (q (q (w 0x1f4471786b50016 0x16ac315862d001a 0x3a8c21b82050026 0xe34750811b1266) (w 0x1d3400089dd11ea 0xd644e7863d1336 0x1cec07c8c428027 0x342498d728553)) (q (w 0x2a4473d85a50332 0x321c398898301fe 0x14d439d858b0552 0x2c4ee81cd1396) (w 0xaa2370c9cf0272 0x1f42621c5350b16 0x1b8631e84370dc2 0x2a440bc85a51525))) (q (q (w 0x2a4e29a858b01fe 0x2da46b9ca8908a9 0x1e2449983b50426 0x22e4033831314a2) (w 0x2184569896914f2 0x2a3462585b90716 0x2c7c4c18a931396 0x36344f0872d0eda)) (q (w 0x2c4ee86e11362 0x27944e781390e9a 0x36861e3833a8dc3 0x160c750c4971cd9) (w 0x1d7409c85350b16 0x1f144d84e199c32 0x273c00986e11c32 0x4e4cd800106b2)))) (q (q (q (w 0x207a1acc3a718f9 0x1b8609c800b1526 0x2d32549c24f0529 0xe0c4b4898300ce) (w 0x2d363a687690716 0x1b8637089cb0e5e 0x1abc54883590f29 0x27844c18c431d5e)) (q (w 0x321c395872d0e62 0x26c400585350b16 0x26c41c38e2f0dc2 0x266c3a680010dc2) (w 0x18f42c843598026 0x19c54546e18a86 0xe2c1c381d11362 0x150c3a687690262))) (q (q (w 0x327c4c141d18e5e 0x245c1f087690706 0x16ec55e89b113c2 0x1fd443680a10b72) (w 0x744499860314fe 0x1cbc3a6846308ce 0x7464e781810dc2 0x32370c3131d35)) (q (w 0x16ac317819d1c9a 0x1572621c7750016 0x5d264fc5ad0b4a 0x260c033821301fe) (w 0xe1c1c189691362 0x38666dd81310716 0x310c3ca83a71c89 0x27943ba8b3b0d5e)))))) (q (q (q (q (q (w 0xd52621c9dd1d32 0x3fc62189b10426 0x1cb439889e11306 0x38664e58e190e56) (w 0x11642d981e10c85 0x10241ed89e5151e 0xd8c4f0898307e6 0x1bec395872d0e62)) (q (w 0x39163a687690e9a 0xc4c46b8229015d 0x378c021850f0a2e 0x19c07f89c7096a) (w 0xe2c1c1840b1306 0x214443f89b11c8a 0x21c452480a11066 0x49c3018a7f10ea))) (q (q (w 0x7444e58e191266 0x40c08359139e 0x286009899b0e9a 0x1cb44f083db1c95) (w 0x378a1acce1703a3 0x102e28b8e1b173e 0x65c1d383ab08ad 0x41420588d717aa)) (q (w 0x1a5c4b483590626 0xd6600589c713ba 0x207a205c50f0c7d 0x2ea21acc8f506b2) (w 0x12d61c6874d0e76 0x354473f841f032d 0x235a5cfc75d0c62 0x77410b89c717de)))) (q (q (q (w 0x67400683ab012a 0x2c3c2d985a50bc6 0x277448b8eaf03f2 0x3aa25f7c1450016) (w 0x8340c487990d7a 0x24cc0a28bef0bce 0xf6c5cf89e50c12 0x260c5d485f70016)) (q (w 0x12d41c6874d164a 0x25a406681d0973f 0x18c448b8e6114be 0x1cc44f289e11306) (w 0x273c52c86010e5a 0x17dc25a838d173e 0x29620e8c8f506b2 0x356c4e543598e5e))) (q (q (w 0x297e55b8982896b 0x74647a81d10969 0x1cec39e8a5f1395 0xe343a68ba9096b) (w 0xe343a68ba894bf 0x266c05088f5173f 0x2cb41f3898297df 0x161c249800d1666)) (q (w 0x3abc38f871513ba 0x2c3bc819f028a 0x35460e889b10b5e 0x210c21e83b51665) (w 0x18ac56c800d118e 0x27941fd8d510bee 0x1dd42d78eaf033e 0x2c4ee876b0ef2))))) (q (q (q (q (w 0x7444d88205071a 0x2af46ba4d5191ea 0x190c4e588810e5e 0x326adc5b30bce) (w 0x272c3158d9709ca 0xe9c0d88ab7033e 0x2c8c3cb87931306 0x17dc00589dd1ab6)) (q (w 0x33dc3cb41b18b56 0x67431583a7001a 0x17dc2d581b10332 0x6c6102800b13ba) (w 0x19418a851f0119 0x8d44e3869712d2 0xa741d5809503ba 0x6640ce800d028a))) (q (q (w 0x1e5c3ca85a509d2 0x23631e800b13ba 0xe9c0ce85a514c5 0x35440d8800b011a) (w 0x7444d88a5f17de 0x1d3400980a111ea 0x298a046c0011336 0x35440468e2f0bce)) (q (w 0x452f838d0e9a 0x266c00980a111ea 0x310c499408d97de 0x20cc4e58983063e) (w 0x21d437d872f0e62 0x2344e78d2f14b2 0x7444d88a5f17de 0x4c05088f5071a)))) (q (q (q (w 0x4e4cd874d0002 0x1e5c1d38caf0339 0x23639d85d91d5e 0x1d3423384651cd5) (w 0x3430f84308143 0x67423d803b0542 0x3fc2d68e2d02ee 0x277439889831522)) (q (w 0x8542c785d90016 0x4098801313a6 0x24cc05088f50ed2 0x1efc4f283fb05ee) (w 0x2c21b8387011a 0x274c4cd874d0002 0x35c71e403b8026 0x4c473a88f510ea))) (q (q (w 0x16ac10d81dd0226 0x6740cb841b0126 0x33fc18d83830e62 0x1e5c4c183b5074e) (w 0xec4d887cd161e 0x266c4ee85d90e76 0x3abc48b801313a6 0x34ba01dc0010016)) (q (w 0x118c23380d9154a 0x24e39c8a62811b 0x25474741778f9a 0x17740ce800d0756) (w 0x29fc49981770b4a 0x2a9c43085f71492 0x119c4ee84650a96 0x2c757874d08c6)))))))) (q (q (q (q (q (q (q (w 0x245c397808d11ea 0x260c1ed8ad482ef 0x8b40bb80cd01c2 0x23447a89dd0f9a) (w 0x26c2046c9170e5e 0x272c397808d190e 0x274c4cd80010076 0xd844cd403b8026)) (q (w 0x2d3c1d58458811b 0x26c43e683e10f32 0xec11085e1011a 0x3a22046c01313a6) (w 0x1e4c330865b09ca 0x1574716871f0f92 0x1cec2c780f9193e 0x2774110808d1396))) (q (q (w 0x274c01d85e10002 0x33d4050408d8026 0x5de1c687cd0f7e 0x260c4e58b3b13c9) (w 0x2845a0872f07f6 0x5dc3a6838d14b2 0x17841f08af68143 0x23d40bb80a11362)) (q (w 0x274c4cd803b011a 0x13846bd403b8026 0x186c0a2865d0b0e 0x1c7c3bc85af033e) (w 0x272a046c00b0e2a 0x1e5c4c1873b1486 0x1e640468b5f0143 0x27742f0822707c2)))) (q (q (q (w 0x662046c7cd11ea 0x382a0d8c5ab0c36 0x3abc3e6819d074e 0x1cf4521898283a3) (w 0x16243cb82359396 0x654754865b07be 0x6563e681450436 0xe9c3cb873b0469)) (q (w 0x1f340e88195032e 0x65600581b11d5e 0x5141d5809503b9 0x17740cc819d001a) (w 0x65e2d28e850ca6 0x277404681b1032a 0x65a046c8f50016 0x320cac00b0362))) (q (q (w 0x15fc3cd84930d76 0x5141d38e69096a 0x6c47578199033a 0x5164ee81950016) (w 0xe340a284b5195d 0x39a20a2c74d11ea 0x273c47a838d0e9a 0x4c4e9899b0076)) (q (w 0x65e3e489d2832b 0x66638a871f1d01 0x196c5af81ab0141 0x6540cc81970bc2) (w 0xec4e7814511ea 0x266c000801313a6 0x1c144628ad88143 0xfe40e28e871016))))) (q (q (q (q (w 0x24cc4f2811b03d6 0x2842fb861b0c32 0x60447a808d1362 0x274c4cd874d0002) (w 0x23601d89cf0026 0x1c442c1804102f9 0x4e435d879b0e16 0x342f083a70762)) (q (w 0x185c0d882d1033e 0x2c4ee85ab0c36 0x3a842bf40a18b1a 0x2342c681390142) (w 0x274c000803b139e 0x7dc21e403b8026 0x125c1358ccc811b 0x51634889d70143))) (q (q (w 0x65606680ff1d2d 0x27820cbc31b0675 0xc820d5c03b1c6a 0x39d44e741b180ce) (w 0x15320e2c1130272 0x107c3e384591096 0x260c384876d13ca 0x24cc5aa838306b6)) (q (w 0x2b4c5248a7f1cea 0x118c233854b10c2 0x8b43a6800b08d2 0x272c2c689cf0e5a) (w 0xbe463941d18b1e 0x22d451e845908ba 0x27942e287c7122e 0x4c44998c4f0fea)))) (q (q (q (w 0x272c0e880cd02ea 0x27742c6858f139e 0x1a5c4b4822d0016 0xe0c6d041d18362) (w 0x3e44c189170636 0x2af42a589cb01fe 0x33443a886d0fda 0x7440be817f038a)) (q (w 0x1cb423184670362 0x26c473389c7045a 0x274c01d89e10356 0x64cd80010026) (w 0x10f2009ce690b25 0x197201dc3f903d6 0x5dc74889e50c42 0xd8c4f0893307f6))) (q (q (w 0x1bec39683af1bf6 0x201c4198121071a 0x1194233859b10ea 0x214451a8e0f0e9a) (w 0x16244e7859b10e2 0x271c3a6846708ca 0xe340a8874d0026 0xc4c37940139336)) (q (w 0x1f341ed8af682ef 0xebc4f089830357 0x26c4063872d0e62 0xb8c67f40138026) (w 0xc4c375845f08ba 0x1f3434b89690d5e 0x31e11689c713ba 0x2a220d8c9dd159d)))))) (q (q (q (q (q (w 0x2c7c4998983199e 0x11740d889e5189e 0x25a44eb87cf0626 0x1cbc4ee86970d22) (w 0x273c06389e1045a 0x163c4e589c70b1a 0x31c0e689b0818f 0x4c47a858f1396)) (q (w 0x3fc24140139336 0x139435789c901f6 0x1d04127866f0ce6 0x31e5e6822d0442) (w 0x93c33786af173d 0x31c47a8b5b12d2 0x2ea2063c7411336 0x6c63a686610f92))) (q (q (w 0x1ddc0e2c00d13b5 0x27843e486af0f26 0x6c4290851b151a 0x6c63a689dd071a) (w 0x1ddc290851b0389 0x1f2435787930cc2 0x313c4e541d193ba 0x273c4f289331522)) (q (w 0x184430986150b4e 0x196c290851b038a 0x38da0e2c9dd0cc2 0x7444f081c50f9e) (w 0x31c3a081b111ea 0x4e73780131336 0x3ac194853d0195 0x186432c40c7825e)))) (q (q (q (w 0x71604489b08363 0x23d20e8c5390ab9 0xe1c1c689b1045a 0x4c1d78dba846b) (w 0x253a11ac99b046a 0xb6c22e42d1801a 0x2ffc17bc2fd051a 0x1a5c4b4824f15e2)) (q (w 0x8d44ee87cf138e 0xc863578b8e846b 0x266c3a682350389 0xb42009c013075e) (w 0xb5c37741c593ba 0xb4609c8e82846b 0x2c3a1b0c6650ce5 0xc4422f43af8f9a))) (q (q (w 0xfe639c8cc08763 0x4e4cd8013103d 0x16c2218c73b0c61 0x1eda25ac6130ef6) (w 0x1e4a2a6c4fd09fe 0x137427085590e3e 0x1c8c33645ab8e76 0x18c629d8e808b5f)) (q (w 0x29aa3facaa30f4d 0x2c2405c60107f6 0x1baa425c52500fa 0x714379885189fe) (w 0xc843bb85e31932 0x277435783f915ee 0x71675589cb0e76 0x363c0e283db1cc9))))) (q (q (q (q (w 0x266c1c6874d13c2 0xe343a68a8d1362 0x120433841c59336 0x22d63de8dca90e3) (w 0x21c24a7cadb1bf5 0x2f344f0824d0d5e 0xe343a687690e5a 0x21c675589cb1336)) (q (w 0xec1da8a611799 0xee4cd838d1076 0x24cc01d8a4b129d 0x21c423083291a96) (w 0xe343a680011aba 0x14d43a181c51336 0x271a01dceab1396 0x19943364145828a))) (q (q (w 0xec0a28bcc90e3 0x25a417e8b668077 0xfe4028827f174e 0x1ef43ba825d02be) (w 0x27945e289e1100e 0x202c37d872d10ea 0x273c52c8d2f0242 0x119c4ee84650076)) (q (w 0x714102899b071a 0x266c40f801313a6 0x51611f86708077 0x37e20e2c6d10dd5) (w 0x19bc12789830e62 0x1a444b489d70cca 0x1cec4e386af0d2e 0x207e0ff843c84ff)))) (q (q (q (w 0xbe44a7c2630525 0x91c03382a513b7 0xd3c1a58e3f064e 0x26c44c180ff07b6) (w 0xe2c1c3838312d2 0x23d44cd89dd04fe 0x2e2213fc73b0076 0x14e43f14a3581fa)) (q (w 0x27843968df89487 0x1b42304a5984fe 0x49c4e74a5f80ce 0x5ec109858b1266) (w 0x3fc1c389b102ea 0x23d44cd83831306 0x297a530c1130076 0x40898a611486))) (q (q (w 0x260c07f838b12d2 0xec47a899b0706 0x298630186429487 0x2924499887f03d2) (w 0x291473a812b122e 0x14e419489cf0fc6 0x274c000899b018e 0xec47a80ff0026)) (q (w 0x276c23040018e86 0xd441a7824d17fe 0xec47a8a5f13ba 0x11541a18294818f) (w 0xa9451e821305f2 0x1db44f28b6911ee 0x159473a886d10ba 0x1d34234846713ba))))))) (q (q (q (q (q (q (w 0x1cb401d88f51336 0x15f218cc3270632 0x130c2cf87e3893a 0x9943938e7b0be2) (w 0x31ec227828b17fe 0x4e40bf8b731b32 0xc644e7858b198e 0x4c4ee80c70e36)) (q (w 0x1d0c07f827f13c2 0x260c521800114be 0x16cc1c389b10706 0x266c52c838b12d2) (w 0x24ca063c03b11ea 0x784109858b0ae6 0x297c063817502f6 0x260c07f8a430002))) (q (q (w 0xe1c1c189691362 0x119c2328a590716 0x266c3a6801313a6 0x62d9803b11ea) (w 0xfe2063c54d0ddd 0x260c1c389b107b6 0x272c39787690706 0x9fe4cd874d0002)) (q (w 0xe2c4b4824f0699 0xe1c4d883db0e7a 0x1cbc3b483831306 0x266c3a680011396) (w 0xc64390827e8633 0x1cbc3b483871b1a 0x266c3a680011396 0xf6407b8e4a84ff)))) (q (q (q (w 0x26c44c1827f0bde 0xe2c1c3838312d2 0x44e5872f0ed2 0x23d44cd874d0026) (w 0x9ac14840018076 0x3ec5a6846084ff 0x2784396899b01d6 0x392c18cc03b11ea)) (q (w 0xa544ec8a5e8ae7 0xbe418c824f0e82 0x23d44ee857317fe 0x266c3a68e950076) (w 0x260a18ccbcd13c2 0x27844cd83191c02 0x15ce6b789ca8633 0x274c4cd81ff1561))) (q (q (w 0x26c43ba873d0026 0x35dc4c18319153a 0xf9c6d648f78002 0x46bb89830632) (w 0x276447b891693b3 0x84c6c7845891ef 0xfcc20483db1266 0x279474c85f51362)) (q (w 0x1d346bb898311ee 0x1e0c01d88f51336 0x17d600989d30632 0x23d423184650329) (w 0x2a744f286010076 0x260c18c83871362 0x274c000899b0706 0x260c1ed8e4b0026))))) (q (q (q (q (w 0xe1c1c189691362 0xc644cd85f50716 0x3fc2c58b168027 0x363c57d89828beb) (w 0x266c1c383831362 0xc6435787830002 0x17d44c148f79bf2 0x23d439787311396)) (q (w 0x4c4e780010076 0x647b83190e72 0x29da009c53b0b01 0xa4c1bd83750656) (w 0x275c4b482690522 0x44ee86910d2e 0x43b2813b0077 0x8c2304319938e))) (q (q (w 0x1c94196803f0ce6 0x41bc83750e26 0x266e196837a91ef 0x275c4b4826914be) (w 0x276600086910d2e 0x27624edc2691c9d 0x1d944e383190276 0x1d2c5a043198002)) (q (w 0x296618c89cf1487 0x180c4f288471265 0xd42531c0010c02 0xe5c4b4824f032a) (w 0xc943a08a630ed2 0x118c2328a591306 0xc644e7874b0002 0x19b427485f0832b)))) (q (q (q (w 0x1c8c29b80e70ab6 0xc945228ba501fe 0x21b455e85730e82 0x291453189170ad2) (w 0x119c23283250e82 0x274c18c89cf0002 0x23de47b8a8a8ae7 0x180c2b789330226)) (q (w 0x2a9c3af84191492 0x1fbc07089e510c2 0x118c2338465187e 0xc644e7874b0002) (w 0x1d7c09988f6948b 0x180c4f289331aa6 0x273c00083570c02 0xf8462348f78632))) (q (q (w 0x4b42d989e108c2 0x5fc2a38c4b007a 0x87c55380cd02f2 0x42318a45122e) (w 0x21b455e85731306 0x6544d888f70ad2 0x273c4e984650e96 0x1eaa2b9c4670632)) (q (w 0x4b42af84610e46 0x1cfc0008165007a 0x16cc0f08ac282cb 0x119c232855b02f2) (w 0x1eae18c89cf0e96 0x3b448bca5f1799 0x26c447b81650f56 0x15cc4e589d3032a)))))) (q (q (q (q (q (w 0x191c28b89c682cb 0x1eae0f0822911ae 0x3b407e813708c1 0x5943d5817f02fa) (w 0x292443f85731396 0x6544d888f70ad2 0x4233846513a6 0x59618c89cf0e96)) (q (w 0x94414882691cd9 0x11843b482530826 0x1d2c0008137025a 0x2d0474989ca832b) (w 0x118c23388610a96 0xb143384463819a 0x1d04127834d19de 0x94c2098983064a))) (q (q (w 0x44ee87691682 0x29242b4860d13ca 0x8b449989b108c6 0x6540be817b150e) (w 0x273c3a5846708ca 0x275a0b2c1650632 0x1a444ec81958ec6 0xc660b28001138e)) (q (w 0x59418c812d122d 0x9a414841658002 0x1a444b489d704a2 0x16ba18cc0010d2e) (w 0xd3c5d2855b0f22 0x272c4c1832501fe 0x1cb4397873113c2 0x59600081650e56)))) (q (q (q (w 0x5b418cc319138d 0x409b812d08c2 0x1ce4560416582ca 0xee4ec803a8827) (w 0x43b18165138e 0x11863e48af682cb 0x1e4a231c76506fd 0x1ce43ba86af0f7a)) (q (w 0x5960b28e6c8ae7 0x1cc42d7c74b0ed1 0x235e20c83748f57 0x23de2ec873b0ab1) (w 0x245e2ec87bf14dd 0xd42499c26906f5 0x5ea4d8c0ff0e86 0x19124e5c025005a))) (q (q (w 0x19163b2803f0082 0x21aa31bc4bd0c6d 0x65401d486b8eca 0xc744e380010d22) (w 0xc6201dc1650002 0xee0b2803b004a 0x596192874106a1 0x1d0412780eb06a1)) (q (w 0xc661108174832b 0x369a4e7c6190f61 0xafc12d49d38c3a 0x1d7c215837e93b3) (w 0x2786127816493bb 0x1da24f2c3951569 0xef421e4a458736 0x297e536836494b3))))) (q (q (q (q (w 0x34004800f10f9 0x10946594a6393fe 0x3ac07d887c94ff 0x160424b8dec950f) (w 0xd32548c7610afe 0x2baa54ec24f064e 0xbf43754aa385f2 0x2a963cc83d50d96)) (q (w 0x2a9e13282fd0525 0x2f3a558c76306ed 0x2ade2dd87ef03d2 0x126a560c75b0d09) (w 0x2b0e34386890ec2 0x1a32567c763177d 0x2bfa56ac6c70eb6 0x96a56dc403080e))) (q (q (w 0x19944a84aeb805e 0x81c0f988cc95f7 0x2c5e1028b98961f 0x2c8e37d86f506c5) (w 0x2cee15283d50f51 0x229a3f3c5b90fcd 0x2414004800d001e 0x2d3e1d5819c969b)) (q (w 0xd8a5adcb471c49 0x292c090875914da 0xe8c1524b5f9492 0x1e5c3c982c516cf) (w 0x10c099809896e7 0xa2a021cc3b06ea 0x380a00fc027003e 0x75a04cc75d0a76)))) (q (q (q (w 0xf1c5c24b89969e 0x7c43234b858eda 0xe643b44b8f8a2e 0x2e7e2c881789733) (w 0x2ea609d858d0afd 0x1c3c38e83e10f29 0x2f36277848e977f 0x2f3e1fd860116dd)) (q (w 0x5e464b80e910b1 0x1da437b8c5297df 0x310e3a38bc3118a 0x311e2b686f90ed1) (w 0x18343a383991886 0x1a4c4f089469887 0x17041e18bae9897 0x4b4714885898a7))) (q (q (w 0x37fa64fc325026e 0x11cc3384caf882a 0x330609d85829967 0x31d63a1810718e9) (w 0x21625d4c6191751 0x6541bd80fb04ce 0x327e1928c9f13c2 0x19c67ac24f0521)) (q (w 0x3ec42c8cf784ce 0x1d8c4ad8c4b01d6 0x1c440654c4b993e 0x1cf471d895e993f) (w 0x25341a681eb0732 0x103c1d1892b12c2 0x23ac19284210846 0x34be39783f31896))))))))) (q (q (q (q (q (q (q (q (w 0xd345ff8b991299 0x2554397824f0e82 0x312c475895d01e6 0x9a44ad874919be) (w 0x350a6a5c32506f6 0x34bc15282b70e82 0x844aa890d052a 0x216463a824d0202)) (q (w 0x337c51782671a96 0x34be192895d06f6 0x352e12680210521 0x2d1c4a68c4312c1) (w 0xd241a282471132 0x255c14882931256 0x21640a4803d0286 0x23ac4ae836d1a96))) (q (q (w 0xd2605c81131896 0x253244cc7491731 0xa5439788990626 0x31d4126802112aa) (w 0x124134885912b6 0x34bc05c834906ee 0xd2662588eb064a 0x352c42c803d19e9)) (q (w 0x33d61a480b906e6 0x2ffc697c4151689 0xc944ae824f069a 0x352e67a83490e16) (w 0x25745d38a8d12bd 0x312c47583990e8a 0x1c2c1a68d4b129a 0xa321a4c3250692)))) (q (q (q (w 0xd24130837505ae 0x474621434999ea 0xd2612783489887 0x312e13380c10299) (w 0x1b0a1a4c34913c1 0x211444d46c384de 0x251c34b89529137 0x2ba1a4c34919eb)) (q (w 0x15b26a5c5270456 0x16c0b04ad195a2 0x93c357816e80b7 0x1cf4348895b1aa3) (w 0x356e39383509aa7 0x354e67a8d5312a5 0x24006800f10b1 0x35be12a8c0a9abb))) (q (q (w 0x30826bac21308b1 0x21fa6bbc6c70eb6 0x139424146678cce 0x3636116845c9af7) (w 0x363e3b686010f41 0xe1c6a98e2112bd 0x254a1a4c3491296 0xa926a9c95b0d22)) (q (w 0x9943598bff153a 0x1994127828d0cde 0x1a5c4a383130e82 0xd261a4894d12ba) (w 0x37326d0c5170c91 0xd244a94da784ca 0x372e6dd894a8693 0x2a726b9c2131ae5))))) (q (q (q (q (w 0x354a6e6c7410796 0x28f464143498692 0x2a7e54f8ccf17fe 0x126a641c41916d5) (w 0x3a6c667c6870a0a 0x9a43b186650626 0x354e348895b15f6 0x378e09b806702e9)) (q (w 0xa52667cccf12a1 0x2164152806d0492 0xcac13382611546 0x257458c8375065a) (w 0x39244864ded8832 0x84c10f89591256 0x37e61a48949045a 0xdda6a9cd5312a5))) (q (q (w 0x17146224dfb8656 0x8dc11d83c701c2 0x31161a489490e6a 0x37fe1a48b411291) (w 0x33fa700c5e70f2d 0x2ad44a44e038d9e 0x6440654e0b8692 0x383e27e86608323)) (q (w 0x190a2e4c4d10b91 0x342a70bc601040a 0x1c0c5db4e198ec6 0x1b0a70dc4f309de) (w 0x15946a94e258ec6 0xe0c4a58393128e 0xe544758391129a 0x354e1a489491c16)))) (q (q (q (w 0x1b40b4899b10b1 0x1d8c13482931d36 0x1d2c6a94e2f8626 0x38d62dc87e89aa7) (w 0x357271bc06d02fd 0x16cc3cc4d5d92ba 0x1bcc27f86d89c77 0xa9435b8e3d8dd6)) (q (w 0x38fe4ae8415081e 0x115c1ba826119fd 0x37b41898e2f1c7e 0x252c4a6813b1c72) (w 0xe4c1c18391128e 0x255c1a4894912ba 0x1fcc4a44ded9aa6 0x37b470547f38692))) (q (q (w 0x2dcc26f8d5c9c5f 0x188c5eb84290c52 0x1b1c6bb8b5b0f62 0x1d244b0895b0eea) (w 0x255c3b2895d0e8e 0x1fcc4a58e2f1aa6 0x120a3f9cded0e72 0x27944a44ded805e)) (q (w 0x38be3f988eb0692 0xed44aa873b1c01 0x8dc11d8339180e 0xd244a483950e62) (w 0xf5436a86c2980f 0x1cec2f386c38f2e 0x1d344a5874512ba 0x25843ba874912b6)))))) (q (q (q (q (q (w 0x25743614e018e8e 0x16cc3a4895b0e8a 0x252439880df0a92 0x1bfc70089550692) (w 0x1dd4603882715a6 0x1d344a5874712c2 0x38bc39c87f311d6 0x301e29086f28d87)) (q (w 0x1d1c7174e018d6a 0x25341dd808c9c5f 0xfcc415894b18d6 0x20f411c861917ee) (w 0x243406b833d1662 0x1fcc47583950d86 0xd244a4823b0e62 0x354c4ab875d046e))) (q (q (w 0x23671789610eea 0x1a444ad86af16e1 0x17c4678947062a 0x584717896100ba) (w 0xcf4413880503f2 0xe5411b823b0e62 0x2524361890d01ae 0x23ac04689590692)) (q (w 0x197a02fc9530fe6 0x17c4af408d8a4e 0x256c69d8cf480bf 0x2d043a687491296) (w 0x258211bc3491292 0x25245a082370e8e 0x276c14a42378692 0x14d42c58959051a)))) (q (q (q (w 0xfc44aa8e49057a 0x105c1d18c451256 0x3284642845d121a 0xc4c3b28df90276) (w 0xe544a3894b11d6 0x25743b483930706 0x25243988d5312ae 0x8dc4a687830692)) (q (w 0x252211cc74700be 0x326211dc349164a 0x4ec22e83790656 0x257411d894b0832) (w 0x25843ae8237129a 0xcf66a989570472 0x13442c80fd1b49 0x160c389832d0c46))) (q (q (w 0x4ec1ba837914e6 0x162c29a875d0832 0x252a361cd5312ae 0x31144aa86c3163e) (w 0xcf4116821f121a 0x1e0c1a489490e62 0x258411b894d00be 0x38144ad405f8472)) (q (w 0x1d7439887b30d8e 0x354c4ab823912c2 0x252402f88eb072a 0x10646e5433d8692) (w 0xd244a483950e62 0x256c69c8cf48d87 0x1d743a687491296 0x1c743b48d5312ae))))) (q (q (q (q (w 0x23ac1ca86c3067a 0x1cc411c896100be 0x8dc4a683491292 0x258469d895a80bf) (w 0x1d343a387491296 0xd244a487310ed2 0xcb40118858846f 0x15e41bd8293051a)) (q (w 0x1d8457d8269092e 0x251a11ccd5312ae 0x1d1c5a0433d846e 0x1fce3988d268d87) (w 0xcf64a986970679 0xc4c348823912b5 0x251c4a5894d12a6 0xcf41c983830722))) (q (q (w 0x255211cc3491292 0x216448680ed188a 0x325c0be864517de 0x4ec11c8df902f2) (w 0x257a19ecd5312ae 0xcf602f833d0f96 0x23ac322c3950fe5 0xcf61a48949067a)) (q (w 0x5f4415c44d06e9 0x25241c18e0a90b3 0xcf44a587470692 0xd243618948867b) (w 0x37fa19ec33d129a 0x10644ad894d0e92 0x4ec5a98b1904d2 0x255c393833d12c2)))) (q (q (q (w 0xe5411b48cf9aa6 0x252446788eb046f 0x8dc4a448cf8692 0x1f044af42378692) (w 0x25546ff8c45129a 0x5ec07a80fd121a 0x12ec4ad806d0e92 0x3574196826904ce)) (q (w 0x188c3148b1906ea 0x23ac09d8a730f5a 0x354c4ab88cf046e 0xcf44b0823900be) (w 0x17c11d894a80bf 0xec47a405f99ea 0x8de23486628077 0x132a11cc4690479))) (q (q (w 0x1f04723423b88d2 0xcf63de8d76847b 0x17d21a4c0ff150d 0x1d8c65244cb8e86) (w 0x198e3a087808beb 0xc822d5c4df0b55 0x1d9451543218e72 0xebe39e83ae8f03)) (q (w 0x2992467c7411539 0x1d6418f48eb8ba2 0x166e3ac859a863f 0x36e247ac7351709) (w 0x7fc5e8490d8ebe 0x251e3ad8dc69257 0x31ba4a4c7431be9 0x1f1454f494b8e96))))))) (q (q (q (q (q (q (w 0x254e3e28da8929b 0x374241ac7cd1069 0x1ccc26749558e7a 0x255e3ae8dae899f) (w 0x2b424acc75914bd 0x1d6c6ce495b8ea2 0x257e3a98bce92bb 0x43608680070221)) (q (w 0x44631a84c30c71 0x18d634487170d19 0x65231cc3970dc5 0x1d446c741958652) (w 0x1a3625f89468d13 0x390a267c5c3099d 0x1d7445a45c38e6a 0x251e1238d86916b))) (q (q (w 0x1e646c8871f0739 0x3c6e9439d8f2e 0x276e6548e1092c3 0x44c1b58a55146d) (w 0x1b0411c436b8e42 0xac4169839f102e 0x35c43c2826d0f42 0x294c42e8853118a)) (q (w 0x2dc51b886d1786 0xd5c00083230246 0x17c29687330ea6 0xb4c1cf8816816f) (w 0x1e1413687a10562 0x2f0c52988c51ae2 0x122c094856f10da 0x43fc87fb0fa6)))) (q (q (q (w 0x8e602f875306ae 0x9b4158839f1b91 0x294c4628d710f0a 0xc8e02f886d1786) (w 0x1a7c3c282b1102d 0x217445188c11162 0x1d4c1af839f080e 0x68c2ce46c180be)) (q (w 0x35c419984b701c6 0x23044628a5310ba 0x122411d86c10f4a 0x1f841918569090e) (w 0x4a409087d90fbe 0x8e43a983570002 0x2244356412980be 0xac41cf84070fba))) (q (q (w 0x23146b8878504da 0x28dc4368bc314a6 0x1ccc3a980b70252 0x17c23a84770a5a) (w 0x1f8411d88a2816f 0x122c244812306be 0x29e42b4856d04da 0x1d4c1ab80011492)) (q (w 0x2dc2a4412380be 0x48c45888610f12 0x2de296873308ee 0xac4384881d0475) (w 0x12241af839f080e 0x9b434f87850f12 0x29e445c85690ada 0x151c4308ad31492))))) (q (q (q (q (w 0x14b43998753016e 0x1efc5d040b780be 0x4a63e18e308247 0x25620d1c4e50f31) (w 0x37b211cca4b1492 0x2f84632423b89c6 0x1ccc38287070f12 0xe34090815c8563)) (q (w 0x1adc1f287988647 0x19c13382908667 0x4e4097888c86bf 0xf960838de4873f) (w 0x17c3e987f901c5 0x110e07d844281c7 0x11d609780eb02f1 0x11de2c7822d02fd))) (q (q (w 0xa2a2cec44f0529 0x1a8c5ff8aa305be 0x1c2665e8c2a8d83 0x15823a9c0ff049a) (w 0x12ec263846b0be2 0x18243018a0e8fa7 0x24ec30089448fbf 0x1d344d747df8fbe)) (q (w 0x1a4450e47fb8e8e 0x228e3488a1a90a7 0x1a3c551895993e6 0x1f4c024804b0516) (w 0x32f438d87270d82 0x5b40ca824f06a2 0xf6c3a980ff0e86 0x5d2360c3d90796)))) (q (q (q (w 0x1c9c3e980670b3a 0x1d0c0ca824f06a2 0xf641ed875301fe 0x1264027459d8d82) (w 0x268a027c2e50da2 0x1eea360c74b0e9a 0x16747254a2b8daa 0x98c145459d81fe)) (q (w 0x297e09588a894ab 0x19c5518a550549 0xca46d287d30992 0xf6c1e583d90e4e) (w 0x1d0c1a5835107ae 0x93c2ce875301fe 0x23340fe890a8b3b 0x7a40f888ca8ea7))) (q (q (w 0x1c2c49947538ea6 0x383c32d47d38e26 0x14842ef865c94ab 0x29ce2c488f694cb) (w 0x2d9a543c2011bf9 0x6ec0de82e10586 0xb3254ec1d915e6 0x1042bf42cd81e6)) (q (w 0x18344ad4a9f807a 0xe1c5354aa3823a 0x1c8c2b04ad198c2 0x13443214b1f8e1e) (w 0x17c61444d18c8e 0x60e02f818296a7 0x1f5a121c05f0485 0x17c3f047d780be)))))) (q (q (q (q (q (w 0x1f6602f87d88fc3 0x324240dc05f1035 0x17c40e4b6780be 0x205e02f8816903b) (w 0xa623eec05f0fb9 0x17c5f4429980be 0x2bfe02f8afe970b 0x34a029c05f00a5)) (q (w 0x17c00140d380be 0x190602f86408007 0x21da02fc05f15b5 0x1c046074adb81e2) (w 0x19c1338292979f 0x172440a887a97a3 0x20562e88e768b93 0xbce28c82f315fd))) (q (q (w 0x34da43dca5d06f5 0x145c4724be98cca 0x1b643764bef93ea 0xb0415a86ec981f) (w 0x2400688a89853 0x2d32622ca13001e 0x229a630c5e90baa 0x31be1a68cad0652)) (q (w 0x14f43b281410b01 0x68e27181a29923 0x1e543cc87770bd9 0x33d67018e5c994b) (w 0x34e614980230519 0x1b8a5b1c72116c5 0x1d2450f4d159a2a 0x16343304d538e8e)))) (q (q (q (w 0x2fc431a4d5d845a 0x21ae09d886a9ae3 0x35de548849d0afd 0x1a2a6c7c2570ce1) (w 0x36463b0826b092e 0x215a05ac0b501c5 0x2f1a071c5ff0bf2 0x17e61ba89df04c2)) (q (w 0x6ca2ffcb470f75 0x5fa0d9c7370776 0x2f1e2418025005a 0x39f2499c7631265) (w 0x4841b14d9d8b72 0xd8e18d87590702 0x36a63368ded0cdd 0xc4c6d7c69712f1))) (q (q (w 0x12fc6d44db993e6 0x2fa26d4c6a50d42 0x10424d4be98ec6 0x34de3b18d369b8f) (w 0x3726343804d0d09 0x123a6e5c6a50d46 0xdea247c857108a 0x180405b48458276)) (q (w 0x2e40bf4dd18eda 0x4dc41c4dd382fa 0x1c442c34de5825a 0xddc4f183789beb) (w 0x37e607e847693c7 0x1eca6fec0fd02fd 0x29144bc4dff8eb6 0x380e090856a948b))))) (q (q (q (q (w 0x30661bf84851831 0x19ba702c02d0905 0x2bac3364e0b847e 0x3d40ba4e0f8cde) (w 0x38be3ad8e5c9c23 0x31fa718c2530dc5 0x159424d4c7f8092 0x3b40bd4e39898a)) (q (w 0x1a5c4f94e3f825e 0x5f2722c9791c87 0x202c2b54e478276 0x29e46924e4d8c02) (w 0x10fc3b4883b0dee 0x372c71c4d258e8e 0x38e63008a269b97 0x19ba72ecc871355))) (q (q (w 0x398635286a1049e 0x34de35286a31a6d 0x1da44c9872b1cc1 0x1d347228e659682) (w 0x36e66dc89c1070e 0x2ef2539c53514e5 0x399e2ec873b0a6a 0x39146dc8d371355)) (q (w 0x39863a08e609b73 0x2562734c69113e5 0x1d744e749599b72 0xa424e7c6a30d4e) (w 0x2bfa6dcc06d049a 0x81421f4e6b8782 0x39be07488389cdb 0xd3273ac13b06e9)))) (q (q (q (w 0x3a3273bc70b0e36 0x39844c94e7d809a 0x3a0e026849c9cff 0x1da431c83911cfd) (w 0x3a162dc8bb49cff 0x202c53689850f4d 0x3a1e300812107f6 0x20ba744c23f0519)) (q (w 0x202c7268a6d0d02 0xfec1c28e870c02 0x180431f46818242 0x3a1e07c81789c9b) (w 0x2612563cac70881 0x3a36535898594da 0x85409a8c971521 0x3a46031817c9d1f))) (q (q (w 0x1a8435187c50dd5 0x1a8c3754e9392b2 0x96a74ac9590d42 0x1804701425b8056) (w 0x3a5e3a38a409c07 0x3a663968e93144e 0x2912730ce6112f1 0x26ac4f988a31a6e)) (q (w 0x3a4c51387471d32 0x27043e58a230e5a 0x2262451c9051d2a 0x226645189050e5a) (w 0xe6469b8dbb1355 0x226450d8daf0e5a 0x224244cc9051146 0x4f461c47dd8fba)))))))) (q (q (q (q (q (q (q (w 0x27ca522c539065a 0x1d1c73248999132 0x288c1cc87bd144e 0x228c44c8e450dd6) (w 0x24144ac86a10d46 0x228e39c879a9133 0x45e08b811f0fc1 0xee63b883b90f0d)) (q (w 0x29623b8c04b0935 0x105c22e4905840a 0x30e634b8e6094b3 0x2d044c94daf93e6) (w 0x39963a38e619b5e 0x256435086a31955 0x39944e04cab9426 0x372c5604cab9956))) (q (q (w 0x1a946558a270eb6 0x372e3518e691436 0x372c50587c3139d 0x273e5098cab144e) (w 0xc7a509c06d1c21 0xc7e301812714da 0x17b41e388a31445 0x132425f86a7124a)) (q (w 0xed44e7863d0d42 0x1a9e10f8e868993 0x228e44c80f51cdd 0x1fba513c32d186d) (w 0x1fb455e81b30e0e 0x286c3a48e7e8367 0x3974722872f1a6e 0x2c944d54c378e5e)))) (q (q (q (w 0x22644ac88a317a2 0x1bc29486ec9147 0x264c45181751957 0x12fc351821f1b5e) (w 0x18f44ac86a1098a 0x22647218979139e 0xe0c3f48a229147 0x132407089ab0e72)) (q (w 0x286c4c98d371b52 0x16ec4f986911872 0x390c4bc88a3124a 0x273c2a18c371382) (w 0x22641288de48993 0x2b0471c856c9147 0x2f1441884851786 0x9e41c1831b06ca))) (q (q (w 0x36bc4c988a31356 0xa4c14a825d0092 0x256435282a30d46 0x1d2c2648113139e) (w 0x39146558e450a5a 0x1a8426284bf0d46 0x273c31e889912b2 0x12fe12882948547)) (q (w 0x4bc4bc883900da 0xa8c5058e430272 0xa8e44c89590992 0x1326505874b1cc1) (w 0x27042ce8ddb1325 0x2264505874b0992 0x34dc4d589cf0c7a 0x39a450d8e4312f2))))) (q (q (q (q (w 0x38fa264c2a313fe 0x19b43378d990512 0x36442c58ac30e7e 0x286c72189790992) (w 0x226415189ff1cd2 0x1a8c26286a10d4a 0x11416e82768513 0x83c4ee842b03ba)) (q (w 0x13e456542a38c42 0x4a2262c60b0ad2 0xac08544c98c42 0x1e82305c0e71b0e) (w 0x11e2350c79b0ed6 0x57427b80170946 0x135451b85990ade 0x5e29685490a96))) (q (q (w 0x24a0aec0f71685 0x1f3422f44798eea 0x8cc48444a387b6 0x3382119c8ef120e) (w 0x9cc34544d58512 0x103c20a82a489ef 0x2d622ccc28906f2 0x8b425146a3864a)) (q (w 0x20e620b84588d4b 0x226636386651581 0x121c2448819046d 0x244c1f08998846f) (w 0x249635786709147 0x205e1fa83fd102d 0x256639c87910ce9 0x26ea23cc4791385)))) (q (q (q (w 0x27624bcc7c90f96 0x10646b44027804e 0xf1419b49938ebe 0x19946d842418482) (w 0x10643da43c58eb6 0x1f244c649ab8ebe 0x273e09b888a9383 0x336c4598cef025a)) (q (w 0x26b45148741064a 0x27661448995120e 0x21c24f9c71d0cd9 0x27fe4c78a830e72) (w 0xa92505c2891479 0xa2446c42a58512 0x286e1448a8891b3 0x2fb242dc28910b5))) (q (q (w 0xa241ea4a238512 0x28f61448c0087ab 0x31ca544c28917fd 0xa246424bc58512) (w 0x2aae1448aaa97db 0x29da4a0c2891281 0xa245a34a778512 0x2ffe1448ca0968f)) (q (w 0x2e9a600c28919fd 0xa2468f4ba78512 0x30e61448cf0986f 0x33ba1b8c28906e1) (w 0xa2462d4c738512 0x277e14489de98b7 0x32c2004c2890011 0xa2462f4c858512)))))) (q (q (q (q (q (w 0xc2e144830a98bf 0x3a006c2890019 0xa244e8400f8512 0x2436144890c93a3) (w 0x255245ac2891169 0xa246df49558512 0x252614489489943 0x32625eac28917a9)) (q (w 0xa247044c998512 0x2536144894c9957 0x37024a9c28912a5 0xa242024cb18512) (w 0x2f2e1448bca880b 0x2dca41ac2891069 0xa245ad4b738512 0x2a961448aa496b7))) (q (q (w 0x2a7259dc2891675 0xa246b94a9d8512 0x2586144896099c3 0x35c22ffc2890bfd) (w 0xa245f84cef8512 0x33c61448cf497e3 0x222a144c2890bf1 0x86c47445f98256)) (q (w 0x250254bca9711fe 0x244564cf58f9e 0x347e0a1837499ff 0x244c48588471251) (w 0x24007889c9a6f 0x35c6007888a9ad3 0x24007800d1149 0x36a63678a889ae7)))) (q (q (q (w 0x2daa6d7c31314b1 0x23fc54b841f0f8e 0x2a5e479890911d2 0x115a046c22f0119) (w 0xf5c5054da99b52 0x36fe22e845f1b63 0xc145448a0b08b1 0x332a6dfcdbf05f2)) (q (w 0x2a22665c24f0e82 0x3467f4dc184c2 0x282a6f2c00f1b97 0x382622c845f060a) (w 0x38e612586b30cdd 0x390e12586b30ce1 0xbde12782f71511 0x3916241806d0529))) (q (q (w 0x397650d831308a9 0x21da4a9c953160d 0x2daa730c009001e 0x38241ef8e659416) (w 0x1f044a94e698f82 0x8b4734495387b6 0x2b8e1098ae29cd3 0x39be670824b0529)) (q (w 0x34fa73fc3130945 0x34fe5788c010626 0x35e2743cdf3186d 0x3a4e5d38d79885a) (w 0x77274ac42d0549 0x25609880951712 0x312a574c70b15d1 0xcac1d983770396))))) (q (q (q (q (w 0x72e3af8289054a 0x1e2a018c0790061 0x1c1419c478b877a 0x240068d709713) (w 0x2e265c487889897 0x23ba6b8c2011195 0x228645088e701c2 0x28ae3ad842d1455)) (q (w 0x3a662c8806f02fd 0x23c2594cb29121d 0x36b274dc399070e 0x32d26d6c7bd1d26) (w 0x36fa65ac2a5085a 0xd82749c7c7044e 0x36fa750c741049e 0x28f45844dbf8f8e))) (q (q (w 0x2d62214c429168e 0xf747324b5984ce 0x2c72704c7c71c12 0xc241524b1d826e) (w 0x6241524e6585fa 0xf540df81bd00f6 0x25944c989669d47 0x93c5f5499392f6)) (q (w 0x10841524ea98e82 0x44c4a54eab884e 0x8ce11988f29d5b 0x115c17c83050395) (w 0x14143d841cb8832 0x308428486329d5f 0x2d1c1444eb197ee 0x236635b88d88513)))) (q (q (q (w 0x2594487815d12c5 0x23663de88d89d67 0x24007800d0021 0x317662e88f09d6b) (w 0x229a54ec1871539 0x3ade47380ef0202 0x22b25acc32516b1 0x273c4d64eb9865a)) (q (w 0x3aee1968932939f 0x35a2730c00d1cc1 0x103c1524d69801a 0x33ee06c8cfa9d7b) (w 0x24ca75fc08f0151 0x1c944a84ec1864a 0x9a45584ec39266 0x3b1e39283769d8b))) (q (q (w 0x2c4268fc2671a3d 0x327639e83db193a 0x3b263e6821b1b5d 0x3b2e033813102e9) (w 0x286a54ec12b1539 0x35d422f8ecd860a 0x3af620a8ebc9aeb 0x337a767ca830dd5)) (q (w 0x50c4544ed18ec6 0x1b443c4ed3827a 0x3b5e2138b449dab 0x3b6630a861f1bc9) (w 0x3b6e3e4851b0cb9 0x32a76ec7cf1795 0x1ce44f9418d831a 0x34424f9c0930d5e))))))) (q (q (q (q (w 0x26d44fa891b0f96 0x2fb417c8bc49a23 0x3b8610f8edf95e2 0x3b8e099821502f1) (w 0xddc14582b7168d 0x7a408a4ee58ebe 0x22cc2cc8c389dcf 0x32bc5444ee9864a)) (q (w 0x1409b810a9dd7 0x2e9c6264eed8172 0xc947754eef869e 0x3bc66e382929dd7) (w 0x3972779c24b1815 0x1a1a584c3d91612 0x2f6c53f4e5d8d96 0x81c6d04a7f854a))) (q (q (w 0x61c64f834e9b43 0x1eda64fc32901de 0x36a63e283131b52 0x3b6a77ac5270cc1) (w 0x1b443774edb8c3e 0x3bde5d3879105fa 0x2af44028bc3002d 0x35aa416c82d1062)) (q (w 0x1f240494d6b80ca 0x3bee35e82a49df3 0x120a605cc0b0549 0x8b473f4efd89c6) (w 0x233c6388c0a9dff 0xa4414a82d5174e 0x88e1118454919f 0x3742605c12b1139)))) (q (w 0x19c4464dd18b72 0x1b4033888a9e03 0x3c166bd866e9e07 0x3c1e07b8a3d0695) (w 0x233a70ac7591c29 0xb46bd48cf849e 0xd446bdc6730cde 0x784c7170e36))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,207993875794555023565875363844),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(9,9076798003793396162710),(11,31243389005767659499948714568716881419559453769748),(14,124521868339641412000743429),(15,792726454290980997),(19,98967322140813),(24,59243416400319521383055493),(29,548888),(33,7600914342913118437519),(39,591804859909034297331337461895),(41,8052809884763821860513723162288153),(45,84626873593025476285333521),(47,2576128490155799620174094440783916),(53,792726454156796037),(58,5903665252851260727429),(68,64878971199543),(70,9445746397715736567953),(73,140754468946140),(74,4503234736435614099234905578946695),(76,1148538315999994054),(80,127008022798471),(85,1153061708313116883),(90,163423802254450953630540414980),(91,2576175541549289389421073097367607),(99,77380661366800326631866544),(105,168797668150216573936684183442075429158916),(110,314474553190431072933779046432),(113,119687567288493311217205314),(115,1139516820879220884),(134,954862087519273109),(135,7822230220958086635652),(136,1144037465621446814),(138,314474553190431071832119705631),(139,15089828501747556081668),(145,9408979023553500029150),(148,9408852909568585629841),(162,15839297573),(172,2352987320683521356116354364768264),(174,1139511323186667673),(178,100617461989524),(183,134156258173092),(187,1153051260939149481),(193,3166850113202627131669033295454382120826470417),(194,963857191877664901),(198,63475505413778654446649491),(200,63475505413779753958277267),(202,99517144965267),(203,93091568025198314727579668),(204,1130525566757953671),(209,1153060606586691772),(213,1139534415548391605),(216,77380661308244735987212496),(217,1072182108116885335159970635805),(226,1153051260871901359),(229,42540468498600943404209442386947088536),(230,5704785975),(232,9003002018649833898131),(273,7121298999746992775313),(281,5608377720134768689176),(282,9445804952206936891567),(283,262473212563341868572330221634),(284,124825059254940277282226198),(285,121510263562405),(286,140204712665261),(288,93089354384378223936118804),(289,3434472669205577010997255577311419464090288134),(290,1315075283132653572),(297,15099961385),(301,810742502202318997),(303,10847144907794660253702),(310,14093884498192559169598),(319,1040424433662099591),(324,1148518521837527190),(332,1806001728584532012),(335,9445804942310728138925),(337,5172583969358076896419974768468118),(338,12483674284),(340,9335025395928627650713),(344,37782326446705681365180436),(358,117110136447123),(360,8191327264457945718919),(377,144294679032498808326202026140991415001134),(379,9445602264383369846944),(389,106115355779217),(396,8301741982433502462088),(398,887309742174822532),(399,846844682201280440997161394207),(400,140754468438203),(401,10330568524683177787400),(409,1153060607593193645),(411,11363464596172608667668),(414,140204712976574),(416,6198795141428650868776),(420,815235655193903188),(421,103366241058964),(426,9445872482560035258516),(428,47834460512281),(431,824251651548455047),(432,134155922342052),(433,11437373172956055117849),(435,314453696969274197120980819976),(437,56829689748087464120031080548154400853),(440,9445881522745175892149),(442,104465886920854),(446,99517413433477),(462,633901773675207343042540773524),(463,9371914347487110922366),(471,9335178524913699397813),(472,9445602263832808652945),(476,14020088509751603191861),(482,17114652838),(484,626471412470925673997687627924),(490,139100905914525),(498,959376134184804486),(502,9298023808193998979227),(508,140754468946108),(514,139101174423712),(517,1585381974309847132),(518,120897230824728158263427102),(521,16980394180),(532,77076068480927015890034836),(535,5192928284428498061084938158391454),(536,1148557007496159389),(537,9076770979996407218326),(540,38388006895679902000398401),(545,7969808679346279424133),(560,139103322210492),(561,7932955736241568268438),(565,108311694327940),(566,109411205955716),(567,116008275722372),(568,124804368744580),(570,7969961813278951940243),(571,8301994206003069091976),(572,9445881504603434876992),(577,116561924366468),(582,12618036870511105556559),(583,2150187984958800258232302042628102),(588,126458200178887),(589,117661570228358),(590,126457663250566),(591,126458200121478),(593,9335065917328211706016),(602,9408852908469007302810),(603,15053020595190753755202),(605,112709740839044),(607,96768365756549),(608,113809252466820),(610,945889557857643590370040889423),(611,120406322233476),(612,9408852908465047462033),(613,990910129817165977),(615,14021056788617746849869),(616,1585320401457225760),(618,9335183005420965167254),(633,945892580172179116144766607392),(635,9076838540037124972679),(652,262470492148165809933201719312),(661,309520072655047512638869700640),(663,20771581045703950444968154482511970326),(671,9224371956933029240979),(672,981902380739747986),(678,1153061706366836926),(679,287231408959917638049996210196),(685,990910679573102740),(689,11437553330685045284895),(693,1540282755446259734),(696,232759024105024499357919133704),(697,17114833116),(698,134155586674861),(701,14966907031),(703,999917878962077846),(706,1040432131183132807),(716,9076667379610442629270),(717,12617964804669589348377),(718,8265100717857529208985),(725,9445872495206566863053),(727,7785340984),(737,314474553264218049226603929629),(740,20605184100368234344513846969725632540),(759,1135030266232471708),(762,1040432131183337631),(764,76168193389470842753155196),(765,122408425186410819356295234),(766,12986944727639021322271),(767,77078245480485829779841196),(771,12986944721041146249247),(773,626461740068109465145184551058),(792,9076798003793396162695),(794,130857387475110),(795,9371954918370355814558),(796,11274821689),(800,3813588059840100953665745196412329075820142596),(802,8523259929),(807,76473782561664169179316385),(817,100617462063261),(819,874024055631680178739441246263),(820,98967321747496),(824,15839297700),(827,1108016365720461478),(832,2576168112700459921436118094372889),(836,14093884498193632993367),(838,140203236368577),(847,1720444884563615838),(848,63475768852545530715811022044098576478),(849,1148518522441482390),(850,9335065917328211706009),(851,7969952812676565639318),(854,200118431744044),(864,14362787959),(865,8523358261),(866,1648378493358686254),(876,1144045712428351662),(880,869287647956377735),(881,11274756136),(900,959366237439295621),(937,711654512695975969),(938,8523849784),(952,117661570228375),(959,74357940935341591244529847),(960,7969961830873688367239),(965,114852565071885135562416181),(972,1153060608667254972),(974,12618009843414641926169),(979,1720444884026638398),(980,9335151509363249086651),(981,5838929973),(987,1153061708313116862),(988,8486322015906839584791),(1001,1103508914581086358),(1002,9298028312893338910750),(1003,1769950938648330244),(1004,1787965337157812228),(1005,11400650838089163833364),(1006,1643872141999194156),(1007,1144031963700273247),(1008,1842008532686258180),(1009,609136020754362200886062203014),(1010,1153061707440578750),(1011,126035128903314407644758076),(1012,37782326446705681700921364),(1013,314474552673922235021151223861),(1014,3547445),(1015,12544222866021097578525),(1017,8523284533),(1018,38387453493361538668937248),(1019,3547409),(1021,17047142519),(1022,12987079838376621506589),(1025,3449113),(1026,3514649),(1027,3547417),(1028,3547421),(1029,849265253923603832262216835094),(1030,3547423),(1031,3252517),(1033,14352044320389790793794),(1034,2832539046847017811025500864471235890003558550),(1035,14610298723676822274079),(1036,14942340130748496445506),(1037,1819512527466643500),(1038,1842030525603495980),(1039,96717644530288698296041501),(1041,2531609),(1042,1153027620096827559),(1044,1040455772025577638),(1045,9482495749231247368342),(1046,423330872915607259666758432974497137213460),(1047,314473645684251975838515740710),(1049,3547447),(1050,1139534413736370321),(1051,9408947493957323702462),(1052,9445602263833748177055),(1057,3547457),(1058,9076766458802244731033),(1059,1148518522441425049),(1060,1153060604975915181),(1061,7563957791726800871560),(1062,8302025742199402438809),(1063,3449161),(1064,1153051261006373040),(1065,138553901154377),(1066,274854729019115366590001463342),(1067,14610298737421724516418),(1068,636366469308212113727013699720),(1069,1040435979809554582),(1070,126035018231867610875183154),(1071,1148557009711120606),(1073,287231408701640696420439924756),(1074,67102393593621030745907350),(1075,84626873593025476285349905),(1077,8191327264458348617881),(1079,314473646569853338256736239648),(1080,134156258173124),(1081,720660062951104521),(1083,756685010740740136),(1084,80273342496840),(1085,9076870067982288863382),(1086,954843394345042004),(1090,3514721),(1091,864771401797632064),(1093,1134987379439861884),(1094,1143994578694602878),(1095,963850593599782998),(1098,32947139699609123953328172),(1099,99517748977797),(1100,17114652870),(1101,3006791),(1102,819735405523927094),(1104,810733705034899477),(1105,9334903781686459678748),(1106,1035908187637710950),(1107,684627416702812184),(1108,1008886589873487968),(1109,53199193175658590463164552),(1110,810728206269186100),(1111,657604719426961424),(1113,1098977826827509908),(1114,9408979010357816631455),(1118,38386973832971928157290518),(1119,631423777755100320911433457798),(1127,139100369002632),(1131,1148524020133838998),(1132,77078356043826441867206806),(1141,140754468692181),(1146,14020097521897922011165),(1147,9335065929974743187652),(1154,792319407653467451461200158745),(1158,1148557008100057269),(1163,1148557009039925461),(1164,7084373967159050666048),(1170,16980148388),(1173,309521886338924824917369618461),(1177,1040432131183288470),(1178,711649014467035166),(1184,1153027619761332384),(1187,9334921796642577686697),(1188,959366238379032733),(1189,3468402264857574031380),(1190,140200686035104),(1191,792729753027149959),(1192,1040455772025577641),(1193,1148557006153883817),(1194,9445872513896452366510),(1195,5172633490890096238072543470485671),(1196,9335070436322008604836),(1197,115465033918161135642271766),(1198,1148555359436914878),(1199,945889557857517472536567668758),(1200,981897982156251301),(1205,103669742742809814099181590),(1212,141304223498304),(1218,7769009664852241030844502493290518),(1225,77077212111474248343011368),(1229,1107986124788383891),(1230,4686035992508094652447),(1237,9445881521098123124919),(1240,959366238378950809),(1241,633901772789709572763544789148),(1248,1157564204535513140),(1252,9298023803795214139540),(1253,972885831676248197),(1254,140753462108365),(1255,76167972019532010070442038),(1256,1148541615004549255),(1257,9445881522749001441487),(1258,77380587633871627382128813),(1260,76167787439489182427676696),(1261,1884328),(1262,9408663734191356371094),(1263,1148518522240204950),(1264,100617462030484),(1265,74357424264358147099312296),(1266,7919280153),(1267,1035925232349929606),(1273,140754468700356),(1279,9334935305788366569524),(1285,140200686117036),(1289,6235720159176139391109),(1293,106115691282591),(1297,604184562976222496840935071894),(1299,63475357754257671850197139),(1301,9408965504507206557855),(1302,7919542328),(1303,1107989974220185750),(1304,846776247090651269),(1305,14093884498194169839678),(1306,9002984002601855688837),(1307,12618104422856248696854),(1308,6383316631413488566420),(1309,1837529677708247086),(1310,103915996954781),(1311,1720444882952806462),(1312,64878971117593),(1313,5839003701),(1314,959367336615452819),(1315,9408812373322977894598),(1316,3383639),(1317,3383607),(1318,2576175539735826751411898984890400),(1319,38386530966984125631946777),(1320,14093884498192760234015),(1321,3416445),(1322,9445746396616225054880),(1323,309521886338974382107604516944),(1324,9445602261084499345567),(1325,100067638255673),(1326,130857387319462),(1327,67705712652168438530211936),(1328,12986944727638752886815),(1329,981901280825409620),(1330,9445746397714998100125),(1331,215427259092119380839597547540),(1332,106692389477358200485765142),(1333,103670074928321627548999702),(1334,1540282755446104086),(1335,9445881522748330311893),(1336,64878971101209),(1337,1139534415213011140),(1338,959370086871089300),(1339,105015844151461),(1340,3383679),(1341,2576175541550174941234547688718396),(1342,314474553190408551085338230815),(1343,77075957791451526288629917),(1344,106114214838436),(1345,130304208502836),(1346,130306355986516),(1347,96716463916146683206115345),(1348,106115557138606),(1349,7969862721992052097160),(1350,8389574712),(1351,9408979022452780179644),(1352,8523395679932774531204),(1353,99517614858376),(1354,3121473),(1355,51082724256422824237056024),(1356,292183169190877664491052728342),(1357,1148557009576755388),(1358,549711874266461908909560070291),(1359,999917878961578119),(1360,314473646569911886701293961248),(1361,115465033918161135172050969),(1362,77380587570814084632092829),(1363,127005338443912),(1364,77077323035185857238147232),(1365,9445881510652762488991),(1366,977365238222061640),(1367,3121461),(1368,1040435979809603750),(1369,977365238222078024),(1370,7919304757),(1371,29319919496391666742583325),(1372,1157564203729944616),(1373,1148518522240098454),(1374,3416405),(1375,2892117),(1376,1148548762367180998),(1377,8781690634858308878470),(1378,968378385771675798),(1379,240188780772618393643479597088),(1380,2352920464969264934159934936088608),(1381,14093884498194169970782),(1382,3449173),(1383,75566866777478066511241399),(1384,6957495422603290617428008413421590),(1385,3514709),(1386,140203236311206),(1387,9445881522748867313852),(1388,14093884496543291547703),(1389,64381498707634834069553192),(1390,1396151622773956646),(1391,3137857),(1392,9408979022453115945148),(1393,869283249036443676),(1394,314456417236916848212670988320),(1395,689132662241525788),(1396,135802303979668),(1397,887308094182588581),(1398,7822288786995836600404),(1399,64878971117621),(1400,1153027620096778400),(1401,67101249760377172994998414),(1402,689132662241689652),(1403,140754468700348),(1404,1153060608666992819),(1405,127006882062505),(1406,139104663273524),(1407,262470492037476332793191841836),(1408,140203773083820),(1409,1148557009240989885),(1410,1098981675319402643),(1411,1153027620231151785),(1412,58337349278956849164689556),(1413,1153061708178522287),(1414,1153061709319372975),(1415,711647912471830561),(1416,9445872513898734166197),(1417,1531274456545656852),(1418,9445881489758954447001),(1419,711652310518341665),(1420,1148522370866495638),(1421,1148524020133937302),(1422,855784545856987271),(1423,1022438075987951764),(1424,59848580340445931772117127),(1425,11437508280944943357974),(1426,450613),(1427,9335025395928627650708),(1428,6198831172421740118044),(1429,1098981675453816980),(1430,4362526773),(1431,12214280233),(1432,3416373),(1433,1153060606586618013),(1434,84931318742799567664070676),(1435,8523368657784919343254),(1436,210474592166826171374978236436),(1437,76473561164703735578198173),(1438,1071983718196240553),(1439,64878971199541),(1440,7919378485),(1441,1139511323186667668),(1442,855784546259771542),(1443,140200551833772),(1444,6641553030194527731764),(1445,106114214822024),(1446,981897982155882520),(1447,981889732597473426),(1448,8302007728899599098006),(1449,63473212966842433501781209536038182956),(1450,5839167544),(1451,77380587521269540660576461),(1452,9408663735840825065607),(1453,9445881522748464226476),(1454,1040428282288341127),(1455,124825059254943575884357657),(1456,1144045712428294318),(1457,1153060608667254963),(1458,1153052360450777257),(1459,3189150858733424164177580376726053472253952017),(1460,869294245496037512),(1461,1153027620230996128),(1462,1153060606787821737),(1463,945889557857612051978509598742),(1464,1153061708178972848),(1465,77380587633871626241040558),(1466,703187724824897537175839735820),(1467,968374537145335958),(1468,9224480056519031406770),(1469,106114214838408),(1470,9371635123209427206198),(1471,9445872482559699689625),(1472,309521885637763895933809172505),(1473,2535603292888287675761057946026020),(1474,8052963399303364416785811996065796),(1475,74357129233564152391721113),(1476,7708078258235046477295710500200484),(1477,93696436785893249061896230),(1478,869298093920936096),(1479,12986944728737324982289),(1480,7969714102104837128325),(1481,74357940935341591244529842),(1482,93091568128783305247465492),(1483,609134509597110200597730304150),(1484,64878971199513),(1485,3449175),(1486,3137879),(1487,67707742059733873673289876),(1488,9445881522749001547998),(1489,14020592917858611003484),(1490,7969952822025031950489),(1491,139100905971886),(1492,9408852905718818726041),(1493,8389140535),(1494,15385147574505182036028),(1495,309521886338924840862301519904),(1496,309521886338924839761984585760),(1497,9297978755151536250903),(1498,4612100396326712680473),(1499,12618144956902162448454),(1500,1139531116677685405),(1501,13023973340269748404286),(1502,9003002018649834406021),(1503,9445872506202622533789),(1504,38388006895682650443800607),(1505,3514711),(1506,106115557081245),(1507,7969948315126936633497),(1508,14020097521899197399100),(1509,1153027619761160349),(1510,12027736547755672788998),(1511,1720444882952634419),(1512,824255500174696583),(1513,2352920464969264934159934936055828),(1514,1153027619626934417),(1515,140753461969069),(1516,38386973855493775927328800),(1517,140204578291884),(1518,2535603292888877994092713793224736),(1519,71333560125763489279221905),(1520,3121493),(1521,604183049531168873905681768468),(1522,940937193163764738970586939412),(1523,9408947493956987871391),(1524,130857387352233),(1525,1098981675453816996),(1526,9445602261084499345565),(1527,1134986279256858705),(1528,1040433780048076967),(1529,1098981675453817005),(1530,4612068855185597153309),(1531,9445881522749001416894),(1532,77078097897519442973646995),(1533,309521886338902317915691253780),(1534,4612222006162847604756),(1535,1153027620096893088),(1536,139101174472878),(1537,7084401004151520624668),(1538,864791196093325337),(1539,1153051262080098480),(1540,66497856775238581375606917),(1541,55011991546214832195797046),(1542,864776896871931929),(1543,76775497444674020832575662),(1544,38388006841633956014825492),(1545,102762974748764479068282900),(1546,869299193499615293),(1547,12986944728738130296861),(1548,6937193211099269804917620864696407),(1549,2352987320683521464206593913700372),(1550,9408947493956786569375),(1551,7121298999746992791697),(1552,9445881522749001547966),(1553,12618144956902162473030),(1554,6715317457704702353462),(1555,6715326459403781218327),(1556,130855843766437),(1557,124259109470341),(1558,66497856775239681491239059),(1559,1544788004810915872),(1560,7969754636151019479173),(1561,9371909852130196578344),(1562,75566940623001156706558099),(1563,77380661402821424854696095),(1564,628947897897755379059177734292),(1565,113260906021007),(1566,8523260544995784310824),(1567,38386973832974677473402909),(1568,7674606730971398152334),(1569,572004985794191385),(1570,1008926177124515936),(1571,12618104422856248459286),(1572,37783433305411991298629661),(1573,1135026966690889852),(1574,623995531359238162279860240532),(1575,4686035992510107934751),(1576,9002984003701568995476),(1577,309521886338924840860489351197),(1578,12581242475301330190396),(1579,140753461944496),(1580,113260906135695),(1581,9445602264933125587089),(1582,6715317487940734992405),(1583,9445881489759759761553),(1584,9335047910074916995096),(1585,9076811516241478590614),(1586,12544348966810663755796),(1587,74357239914028594649227462),(1588,972895730301067411),(1589,9408965501208202059959),(1590,74357239909522245437104278),(1591,604171565363247490315808981016),(1592,124807187701924),(1593,1148518522441531542),(1594,959366238378991749),(1595,38388006850642804537008153),(1596,1107994922022486151),(1597,9002898420463094104198),(1598,995397782700515474),(1599,972869339471618183),(1600,73752444805181622010978437),(1601,9445881489759424290976),(1602,9445602263833748177041),(1603,7785160759),(1604,9445746397715736682656),(1605,77379554463065167451390111),(1606,9445746394417134690464),(1607,609136019573621941037767655577),(1608,999917878961954963),(1609,1108012517093875847),(1610,9076838540034976899143),(1611,972865490711134341),(1612,12953534641),(1613,64878971199529),(1614,9445872497404247711892),(1615,6936791010669057196179),(1616,1148553159809441964),(1617,84628386334138555909193748),(1618,5192923329947888899567644306800796),(1619,126454038077464),(1620,1884201),(1621,4949465081598539522601394424545431),(1622,103366240837765),(1623,9076667379610442653865),(1624,140203236270257),(1625,15839035461),(1626,631416522281496054645212233863),(1627,16913170549),(1628,8523251546600475107475),(1629,1148524020133937318),(1630,124806717800596),(1631,5704712247),(1632,74356907868128918665355417),(1633,12214255657),(1634,1035945576267300947),(1635,968391031027835033),(1636,77380661420849018577494191),(1637,107764287611028),(1638,127008023036070),(1639,609136323133382032338839715974),(1640,9445872506202152771741),(1641,9002835366219214913669),(1642,38388006850642804872568861),(1643,114852565098911130903347229),(1644,9298023808193663434908),(1645,99517748904069),(1646,972865490711117959),(1647,1107986125795221654),(1648,7121289985950399848601),(1649,1040435979809603759),(1650,1040435979809628310),(1651,12885426217),(1652,74357940935336641697374386),(1653,105565330546729),(1654,37782510954692559136620573),(1655,8781690619463803961513),(1656,9408979023550479843517),(1657,1148524020133961878),(1658,1013416031312847008),(1659,824258248953766023),(1660,954848893111279751),(1661,12544348967910376710169),(1662,12080021545),(1663,65894058146388948185825332),(1664,126455917215785),(1665,12544348966810663952413),(1666,1135011022027219100),(1667,1540282755446382614),(1668,9445881518900173586611),(1669,135255904018630),(1670,73752444949314401467441285),(1671,869295344537821334),(1672,6235688615831369416732),(1673,100067638190121),(1674,98967322034233),(1675,9445881518899099844780),(1676,9298194926832661831741),(1677,1130537662727880868),(1678,9445872506202152796324),(1679,855784545857036423),(1680,7896021713497137275014),(1681,14093884498192089202719),(1682,38386863053418398090657824),(1683,8523776056),(1684,9445746397716005191887),(1685,959382732328190084),(1686,7969862721992052097172),(1687,869295345141883030),(1688,2576158201926000370838845119717398),(1689,6752319063033396625460),(1690,9445881510650615038121),(1691,54709649410832983379918876),(1692,96768366002309),(1693,140203236188329),(1694,9445881489758954578080),(1695,9445872482560169549984),(1696,106390158035979087915786269),(1697,1098981675319574661),(1698,64079746868077093224218708),(1699,9261373529272213880982),(1700,84626873552491430371459077),(1701,8301827550826086908040),(1702,314474553264218049228617269280),(1703,887303695062114436),(1704,1139544861646954665),(1705,17047535735),(1706,2576153251072795879983591515750420),(1707,19275672131033363205785930835484155924),(1708,9445872510600199241915),(1709,1098994319703179412),(1710,77379554481079565961142425),(1711,9335025395928627847325),(1712,77380587633871627382005948),(1713,981897982156210240),(1714,240186060320566859056284057629),(1715,1144034165945630846),(1716,981897982156128310),(1717,435807186105872349752217182343),(1718,10367642193655572971582),(1719,139103388999853),(1720,5756032705080064180249),(1721,1035947774888738918),(1722,77378373745318368485040281),(1723,67103352950438941372235908),(1724,1153061707238989983),(1725,1099002568120762517),(1726,1148557008100319422),(1727,1139542110049312935),(1728,1148539963723669685),(1729,9445881522746920722591),(1730,1153061707843240112),(1731,1139516820879220900),(1732,9445881489759759950000),(1733,1157525168114368566),(1734,9445746381771072995481),(1735,129755526832261),(1736,1040455773166313607),(1737,141295700901952),(1738,1153061707843354814),(1739,9003002018100078477460),(1740,108312969494662),(1741,96718677547955176494858271),(1742,106390084249006641368277023),(1743,968378385771700374),(1744,12986944727637813633041),(1745,1783486482179801134),(1746,5111771402567281864138860839272596),(1747,1108012515215138985),(1748,9408839382824771821737),(1749,8154420226473410658320),(1750,9408979010358152175775),(1751,9445602261084029583519),(1752,1148524020670898357),(1753,1108012517094252719),(1754,140204712566957),(1755,981902380337037398),(1756,815244452427931781),(1757,7785087031),(1758,124826276771579287373799446),(1759,9408852893623049855136),(1760,7121294493398921978023),(1761,959372835784401053),(1762,9445872510600132337852),(1763,117661570228361),(1764,1108016365720846471),(1765,8043708269822869651508),(1766,106115422920873),(1767,9445872513900344737965),(1768,38388006895679902000422967),(1769,972865490711109768),(1770,1130538762374013126),(1771,77380661402830224773333190),(1772,14093884496544365264951),(1773,7919296565),(1774,9297978721614351212598),(1775,959366236432547868),(1776,77379074744117759553290256),(1777,6752269527285920596103),(1778,981897982156111924),(1779,74357461319984127709347974),(1780,287231409033736142291944603668),(1781,1153061706232479903),(1782,116561924366501),(1783,1153061709319676109),(1784,7674633752569565028492),(1785,9445881521099733590175),(1786,9076901588234025877654),(1787,604181540181999570305777287332),(1788,8301994206003068993669),(1789,1107989974488637606),(1790,7969952794534355206277),(1791,9445881521099197178046),(1792,1153060607928934576),(1793,103367843486942513972305945),(1794,116561924366485),(1795,114852565098911132446892085),(1796,9408852893622244475037),(1797,134156258132005),(1798,11275132968),(1799,9003074081739215569064),(1800,5903665252851260653701),(1801,292183169117068167445876023318),(1802,29319845718422571293335581),(1803,106390158035981836829073433),(1804,130857387475127),(1805,63477777053699592938987387461638414368),(1806,515044718053547161499015979150),(1807,12986944728738130567197),(1808,8389066807),(1809,9335065917328211574932),(1810,130857387352239),(1811,9335178535360133865692),(1812,99517748945029),(1813,8389058585),(1814,9335065929974743072916),(1815,9408979019154983493822),(1816,15100870713),(1817,126455112081448),(1818,37782510914146418796437524),(1819,7969754636150751002757),(1820,134155586609321),(1821,1153060608666992733),(1822,9445877009802451091630),(1823,7969961830870668173448),(1824,9335178530960543547549),(1825,13154754729),(1826,64080595598463314714460313),(1827,7969961814378463568008),(1828,4686035998005518393373),(1829,103366241099924),(1830,12987079838376689066064),(1831,609136020865042665328319053961),(1832,126458804101254),(1833,855784546259615879),(1834,13154680941),(1835,140751448678576),(1836,1153061709118496990),(1837,1153060607593250989),(1838,1108012517094187174),(1839,50780529785106249844572200),(1840,981897982156013608),(1841,972864940955279495),(1842,12483698857),(1843,9335065929974877429893),(1844,9408979012005607579801),(1845,20771337592410081520240230993746149422),(1846,96717644530288698027540505),(1847,58337607564904026292297864),(1848,9076770979996205965462),(1849,8302007716801951219860),(1850,968378385771577497),(1851,135802303979684),(1852,6235715653377287422097),(1853,9002984002601856114836),(1854,9076770979996205637767),(1855,9335065917328211648672),(1856,9076798002144061571207),(1857,126457663250599),(1858,4612122914324849532953),(1859,77380661420849020724936863),(1860,96768366002213),(1861,139104597328036),(1862,7768477350635348317326295869874198),(1863,69823768117495883099267225),(1864,7969714099905612619911),(1865,9408852893623049855133),(1866,1148522920823586975),(1867,69826773442585),(1868,554661822953380429376729022609),(1869,100065759207481),(1870,762606125446892033885715275796),(1871,11437512784544570728470),(1872,127006747828393),(1873,626464157218668824716580651153),(1874,8255356984),(1875,8254849079),(1876,103366375415977),(1877,105015642783903),(1878,5571340099208631459860),(1879,77380661420849020725223623),(1880,5192928284428498070106432943407262),(1881,76470756885714495001133084),(1882,981897982155915292),(1883,6678405983748827086872),(1884,6752319077325906935860),(1885,1040432130579153043),(1886,106115691372716),(1887,62870599701049876713406600),(1888,1040432131384615062),(1889,1040440377856041110),(1890,1040435979809603753),(1891,1108010315655078054),(1892,9335065917328345866399),(1893,6235720160275651002503),(1894,869299743322611871),(1895,9445804921418463281204),(1896,1040432131384664214),(1897,8264965591174996852832),(1898,6235688627930359971912),(1899,824254950418931862),(1900,8302039248048468779060),(1901,9335065932173363380383),(1902,1013416031312674973),(1903,9445602261084029583517),(1904,9445602261084029558937),(1905,8302007711304795758740),(1906,631406548532830796058300022920),(1907,314474553190431071832119697437),(1908,76775866442592144233513108),(1909,9076667382909313130665),(1910,7822243731756700311687),(1911,604172774658078561908974387348),(1912,7896134314484145922214),(1913,139103388934313),(1914,9445746396616224669841),(1915,633901772826603069157905178793),(1916,139104999973084),(1917,139104127238318),(1918,121510263562372),(1919,9335065917328211648665),(1920,76773025234156882953797758),(1921,9297920205609078169724),(1922,9003029038047501254788),(1923,815247201072816281),(1924,1112523262607663268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2604076 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2c19382470549 0x35aa785ca3d069e 0x177c0074d6b860e 0x9442414f0d8b9e) (w 0x3c461138ede9e1f 0x3a2c036806708e1 0x233e1278195119e 0x48e369875b0245)) (q (w 0x35ea789c59f0bd9 0x372a78ace4b18e2 0x39726e5c5cf1e1a 0x1de4786c2a517e2) (w 0x17746f24f178e3a 0x39947784f198b9a 0x3b0c1958a5d0a0a 0x17e2778c2691266))) (q (q (w 0x1afc31a45f98262 0x39562398e549e37 0x5a78ecacd0a8d 0x209c524880515a6) (w 0x4c460540179042 0x4c4095888c9043 0x3c7e63c846c9817 0x9e2790c2091425)) (q (w 0x50c4454f2385aa 0x29745584f25827a 0x1ab2794c2691e4f 0x109443247dd8fba) (w 0x3cae2828dc690cb 0x198252cc21314b1 0x4dc43c4f2d8a42 0x89c7044f2f825a)))) (q (q (q (w 0x87c5e2845e9c13 0x3c6e2428f1a9e63 0x112e58e844b17a1 0x1a3a4b5c96b146d) (w 0x286c5b54f338936 0x35d61098d7507be 0x1ce477c871d1d15 0xcac72e82a49e6b)) (q (w 0x1d8c755837f0e4a 0x146c29089609e6f 0x3cd44d989f30eee 0x3af422b4f399df2) (w 0x3cf618986b71e77 0x3cfe69f87750395 0x3d06313862f1ad1 0x117437882e31801))) (q (q (w 0x18fc0f0850f08be 0x3b3422c4f439bd2 0x282a766c21b08be 0x14245fb423d847a) (w 0x286a7a2c7750f66 0x128e25184591092 0x16a433c20310cd 0xf3c185405b8406)) (q (w 0x105c10b8c8508ba 0x1834204896a842f 0xddc41289e292d7 0x90612082429e8f) (w 0x2b2121c6b71415 0x1adc50d4f49857e 0x299a7a5c79508ae 0xfcc33f845903c2))))) (q (q (q (q (w 0xcec1b18365076a 0xc6c1c0882d002e 0x5e06f87370242 0x90e19e824315ad) (w 0x68a1b1c12712d5 0xbc575848307be 0x1ce4357866d0cde 0x84c41c43658cca)) (q (w 0xc6e18d83628cff 0x120a1b1c0490d15 0x20e612c882d8346 0xc6a4b5c6bf0dd5) (w 0x1a1218dc74b0706 0xe4c3714a678e1e 0x3d3639c8e8a95d7 0x3bc27a7caeb16a9))) (q (q (w 0x3d46134829302d2 0x1b2c7a9c6af0dd5 0x1b547174f559802 0x2ada717c23d1802) (w 0x167c7584f578c06 0x1d6c11e8a8f17ee 0x1b543434bf78e72 0x300464c8b0a9d63)) (q (w 0x1dd435783f9079e 0x1b8c3b44b0b943e 0x3d6e3a08d509eb3 0x3d761898bf10519) (w 0x19bc33683db1071 0x1ce433286af06ca 0x20b4336483993b6 0x199474586af04a2)))) (q (q (q (w 0x3d7e2a1882d8e72 0x8a426f84ff0a51 0x117c37986eb045a 0x240418986af15ee) (w 0x3d7e2a188391ebe 0x269a7aac3131ea9 0x117418d816906ea 0xb7c1718a1f16f6)) (q (w 0x1abc49f86eb0d9e 0x263c1898d751802 0x3d7c1ed8f551202 0x3d627afc5431072) (w 0x2bba7b0c72f0e96 0x220431f4f638e96 0x30fc2dd8abd094a 0x30fe300852d0fde))) (q (q (w 0x1bca7afc7cb1ebd 0x1abc57b8ca509be 0x2dfc22f822d0e72 0x23e44b685430626) (w 0x3d967af86930f96 0xf843c18d11121d 0x1fbc55f8f429a23 0x1cbc29686010b76)) (q (w 0x34fc4cf4abf81c2 0x27b449b822d0636 0x326455f896d1aea 0x3d9447c8d11079e) (w 0x2c3218dcf5f0d26 0x23b44848c010626 0x2c36586897c957f 0x3d0e5bd82df1ea5)))))) (q (q (q (q (q (w 0x24dc0d380770305 0x1bc3a988db13e2 0x2024524848d1e86 0x16ec3f7886910c2) (w 0x1de16580e10a5a 0x1dc4f68e6913ed 0x1a4c64c8b0d1aea 0xf841e783b51802)) (q (w 0xec18d8abf1a22 0x261c7af86931eca 0x1a443e58f6507b6 0x251c75e40779ebe) (w 0x69e1cd8b548307 0x2c2a18dc27b1e9d 0x3cf471d448d86ca 0x5540ab897f1532))) (q (q (w 0x37c4b18769071a 0x55e397874b0a5a 0x2a66397874b14e1 0x78479e8e3b1bd1) (w 0x2d541c6845f12fe 0x55c54c89630626 0x25b20abc72f0a5a 0xf40384abf834e)) (q (w 0x3443c4b0b9a72 0x146c586c00f0012 0x1abc57b86f30b9a 0x2afc18989ed1c02) (w 0x34c20abc1a702ae 0x60c4cf838d0242 0x3d84189845707e6 0x55e0d381570e96)))) (q (q (q (w 0x27dc55fc77507f1 0x20b436c415782ae 0x2db435b851b0dd6 0x86c22d8a1b0836) (w 0x25b44f689370626 0x18343cf81a70a86 0x264a20dc1570c02 0x25f42468963002e)) (q (w 0x1e0c2a1897712d2 0x55c2fb81a70e96 0x1da00bc0770836 0x3cfc4fb415786b2) (w 0x5442b28157133e 0x5e00b80770836 0x5c4b6895313ed 0x5e03b81a70836))) (q (q (w 0x34e401e80a500e1 0x9842028b450526 0x1abc4cf86f31d7a 0xcda052c15106b2) (w 0xc4c05241579046 0x69c1ef8c011ec2 0x5e3e58077002e 0x29637586cb1801)) (q (w 0x263c5418313105a 0x1a4441c8a990f06 0x1f2c00b80770a86 0x1de1908c98802f) (w 0x20e40d3c24f1e29 0x1f2c1ed873d0a86 0x1b246b14017802e 0x68c1fc86eb0eee))))) (q (q (q (q (w 0x383c33682bd056a 0x1ce435786650cde 0x106e13d8693137a 0x39941d283a31561) (w 0x138c55289b2874b 0x19b4128848309ba 0x1abc39c86651d16 0x106c4b38691137a)) (q (w 0x65e1c181968837 0x1d6c1528bf11d61 0x150c20d89b4891b 0x1a444da441b802e) (w 0x19bc33286d9937a 0x1abc6738967049e 0x106e20d873d002e 0xc6e00b831b1301))) (q (q (w 0x1bb2416c0171369 0x137459d86cb05fa 0x19b4128848309c6 0x24543328ef31d16) (w 0x20b43488c3f137a 0x1abc6c9831b12ce 0x106c3c1854312f2 0xc6e00b87391302)) (q (w 0x339a20dc38b0ed1 0x35444de4839802e 0xc6c39e882d0d22 0x5e00b883912ce) (w 0xc6e36386c91acd 0x1de46d98efb0f31 0x21ea416c7970e3a 0xb5437548398ec6)))) (q (q (q (w 0x2d6a48ace5d10f7 0xfa61ea83e90d9e 0x21ea4c9c6d10dd1 0x2b7c5e7487b85be) (w 0x2a661fd8ae5087a 0x19ba552c1f71241 0x1e6a572ce0f056a 0x3c6a5b6c7770baa)) (q (w 0x109474a4bcf84ba 0x34466d982a4987f 0x6e2698c71d0ef2 0x3aac42d42c7858e) (w 0x364e099817c9aa3 0x3bea71dc83d0875 0x17a43c94e698ef2 0x189c7304e8b8d76))) (q (q (w 0x1e5c73487989d2b 0xfaa758c3d51cd3 0x1b547124efb8746 0x302607a8c089e2b) (w 0xecc06485ad0a81 0x353a064c32b159e 0xc9463a45ad8052 0x21ae2c5886a98eb)) (q (w 0x399a6a7c3251c51 0x4cc4104e298b12 0x274e3df89d29043 0x38fa700c7c91c01) (w 0x1d1c5654e3f8b16 0x132610c84c89ccf 0x36ca0cbc731032d 0x1ce47454db38ec6))))))) (q (q (q (q (q (q (w 0x22d631688b49d17 0x2d22ffc75f0bfd 0x1e0c4ff40b58076 0x29fe51e8a7e93ff) (w 0x320a76ec2271db9 0x1cd47034c838f8a 0x1e2e39a878a9c0f 0x3ac21f4c7bd07d1)) (q (w 0x1ccc3f34f3d8e72 0xac62e282b08fcf 0x123a747c61b1d1d 0xe3c482448f88ca) (w 0x8de2348236871f 0x23b204ac00b0129 0x1c2c7844469952e 0x69e3a081a6920b))) (q (q (w 0x13a05bc76d016d 0x1d5c340404f8d96 0x2a5e3e08f3e8d03 0xdaa568c35715a1) (w 0x1a7c5a9436b8e36 0x2d4e0f28b668d3f 0xf220e5c1cb15e1 0x4141a5873d0bce)) (q (w 0x1d2c54643c987ce 0x35ae1058d6a96cf 0x3a3a467c739119d 0x1a7411b4e8f8b1a) (w 0x2562618094846f 0x2c2234ec0e91539 0xb7c0274a9d841a 0xb7e3cf8ad0809f)))) (q (q (q (w 0x1e52212c42512a9 0x93c7a64ad18582 0x80402e81609613 0x1c54390837e9e13) (w 0x3d0e38e879a9e7f 0x2bec77885050ee1 0x1b2c5d34f4f97d2 0x120c29081a30dd2)) (q (w 0x19940b7866d04b2 0x3d7e35787c90e7a 0x56a6b0cd6115ad 0x62c0ec4f6183ee) (w 0x3d9e1508b3a9ecb 0x3da60ff820511cd 0x244a7b5c20f0cb9 0x3844c34f6d81c2))) (q (q (w 0x2d7c41d4f6f9236 0x27440078cfe96bf 0x28424e8c61d0c26 0x3dc64b98cff8d26) (w 0x2d52653cca711d9 0x287a7b9c0170c72 0x120a7bac97d0d26 0x1c5472e4f7789ba)) (q (w 0x3dee34b89ec9ef3 0x1c941bc4f7d92e6 0xaf47074f7f8e2e 0x12327c0c66502de) (w 0x1e9a7c1ce65053e 0x1c9435f837f07e6 0x1214089868b0c6a 0x292453c8bb70ada))))) (q (q (q (q (w 0x1da27c2c6010ec6 0x290c00b4f8794b6 0x3e2e1cc88ee9f13 0x1ef41e2828716e1) (w 0x3e36357873902de 0x1d2c2b28f4f1f0d 0x3e3e7b980170e5e 0x261a7c8c67b0ad1)) (q (w 0x3e564c78f938d22 0x16ba7c4cf891f1e 0x3e5e3978f8f8732 0xb408580b919bd) (w 0x3aa44f083e7174e 0x3e6474d8a2c9f33 0x233c00b85430e2e 0x1d2c1278f4d124a))) (q (q (w 0xa92492cf731f12 0x356639e8ba71ab2 0x33ba7b9c00f1269 0xa843658aa71b8e) (w 0x3e261c88f8a954f 0x12a42578c2f176d 0x12943234c2f8c02 0x201c5248889176e)) (q (w 0x180461781610ffe 0x1abc7c084609f17 0x17442f18e609f33 0x3e7620c8f449f37) (w 0x23241f081fd11cd 0x78420b821708b2 0x23241f08c84842f 0x23a40f481f111ce)))) (q (q (q (w 0x334210bc1e1042e 0x38bc5474c858bce 0x3e7e36586f099a3 0x29ba7d0cb4112fd) (w 0x275639d877513aa 0x29be3b48731130d 0x129c3208531176d 0x1663a580590a22)) (q (w 0x29ba7d1cab512c5 0x178c5a64fa58d2e 0x19a27cecf9d0ba2 0x772334c7691f4a) (w 0x298a7d3c61f0122 0x19a27d4c5cd0bba 0x10327d5cd150e96 0xb5c15242998532))) (q (q (w 0x9a43b18cce881b 0x17442f18eb4999f 0x19941288c2a9f5b 0x18d452e8c189f5f) (w 0x28fc3d083f30d7e 0x1d8c3008f850e06 0x247260cca791492 0x25427c2c5d90bc2)) (q (w 0x3e7a7d8c47108da 0x1f2475883150a4e 0x3ece2b28f4e9f3f 0xdd4558804b1d71) (w 0x2bec7798faf1d7a 0x3ae64c482690cca 0x25fa7dacfb31f55 0x3ed63a58fb513ca)))))) (q (q (q (q (q (w 0xfcc34787251561 0x256c51f84850d7e 0x292453c856d0ad6 0x3ecc4784fb78ec6) (w 0x3a7a7d5cfab1f6a 0x4843ac8e9f9496 0x3e7c4694fb5871a 0x3e147b08f091222)) (q (w 0x1ffc6518f61131a 0x2bf44c083fb1f6a 0xe340908925164a 0x2c947c689969947) (w 0x2c944c34ca39946 0x3712651cfab1946 0x1b2436589611802 0x11ec3e583131d9e))) (q (q (w 0x1e0c4ff86651e9a 0x37164c48afd0cf2 0x328c7d58925164a 0x8e45e7895a9947) (w 0x328c33442399c06 0x1d667d58759071a 0x298a5e7c0f11859 0x29e411c4c2d8a3a)) (q (w 0x8e630081211492 0x1d644778b251f55 0x1414006849a8eb3 0x2fc423d868b0d0e) (w 0x1c7c3bc87770ac2 0x328e332873b0e2a 0x328a701c7511569 0x3c2354ca38bb2)))) (q (q (q (w 0x3b3e240847b001a 0x3cca784c26f1d61 0x354476d87250286 0xa6c3b1820f0bea) (w 0x380a799c6cb04de 0x9a460c4f61872a 0x13e46d14c198ea2 0x1d442b5895b170a)) (q (w 0x1542458570970b 0xf5436d879a8ae3 0x1c7c3918e5d0d0e 0x19a42ec8f389b47) (w 0x26244c08f890ea2 0x3ac279cc9251ec2 0x15942ec8f391e66 0x25fc4928afd1312))) (q (q (w 0x3d844c08c43125e 0x143c2d989b29e67 0x306443f86471c2e 0x1d4433482050c02) (w 0x3ccc4c68f8912fe 0x3c9a4d9cf611302 0x3ac478486cb084e 0x2bf44c489b30bce)) (q (w 0x310c497897f124a 0x15c24d9cf611302 0x29bc28880d3023e 0x191c70b84d10ffa) (w 0x18043a8878310fe 0x19a22b8c0d5040a 0x1d443ac85711832 0x3e244bf89831322))))) (q (q (q (q (w 0x3d844c089b31382 0x368c2ca8b268ae3 0x1d64066856504d2 0x27062f387c90ec6) (w 0x256c27c85310a31 0x1d442b588670ada 0x270433448678c02 0x3e244d985711222)) (q (w 0x2bf44c487511302 0x15c67b0897f124a 0x19a24d9c9251b89 0x249475c49c19a2a) (w 0x15b41698a3e964f 0x2e163a88b8512b6 0x25fc2b88b271381 0x380a2b8c7511ec2))) (q (q (w 0x257a4e0c357180a 0x328c77c495f8242 0x231c4af898d0bb2 0x3bcc41888331786) (w 0x15943b48b230cca 0x24944c481210ea2 0x27044c0866907f6 0x1d443ac80cd180a)) (q (w 0x380a3acc57106ae 0x19a21c0c5710702 0x1d641c0838d1366 0x2dba1c0c7510ae2) (w 0x29e45c245718ea2 0x1ffc0af47599492 0xe543d547598eb2 0x26ce29f800e92bf)))) (q (q (q (w 0x309a4e0c3e91665 0x178c6f24b278242 0x2dcc313862f16df 0x1ef419e8e591be6) (w 0xe044cb875b0eea 0x257c492898915fa 0x26242ec8ef8970b 0xe044cb8775124a)) (q (w 0x2d7c21e4c0592be 0x2d6c1da8f8912fe 0x33444ea87971302 0x1dd44928afd1312) (w 0x30144c6860303da 0x1b1c3de8b85125e 0x257c4cb833d07e6 0x140c44c49d58702))) (q (q (w 0x27542e8863315fb 0x2e1460287bd1cb2 0x1dd449289890aca 0xe061c0895f132e) (w 0xfaa4eac5d116dd 0x2bbc47843eb874e 0x380c7d98d1496bf 0x2d7c1c088ef1212)) (q (w 0x23bc48487310ea2 0x82c7514b6f8702 0x97478d8bb68417 0x29e45c58a3f0f4e) (w 0xfec3008a4b1492 0x2e2e5a088f2970b 0x1cec3e08f9d19a1 0x23ec4778b8b0eb6)))))))) (q (q (q (q (q (q (q (w 0xe043a58b6f124a 0x23bc3a5873116be 0x32542b44b5f8702 0x2e2e0968eba96df) (w 0x1e9e51f8b6f0f4d 0x183420081e71a49 0x2dbe04580a8947f 0x183409382df188d)) (q (w 0x340048fb085bf 0x198452a88eb0a42 0x2e2c3e4858f0bb2 0x20b41d28f50980b) (w 0x176439d8269180a 0x23da1d2c7630f92 0x3c416c46f08d6 0x23ac290800d0012))) (q (q (w 0x163c2ec866114aa 0xe944cc48f78f92 0x23dc11683910706 0x2d7c2b287ab1c62) (w 0x207640e8a3a980b 0x101251dcebd10b5 0x26ec18989a51ea2 0x2ad41c88aeb0706)) (q (w 0x1d2c5af8565180a 0xbd41d28962980b 0x159416f8a3f12fe 0x854497822b11a6) (w 0x2d7c47b82211222 0x38c41d28a5a947f 0x263447b8b49147e 0x15943a58c05132e)))) (q (q (q (w 0x1ce40b743a596be 0x90e7178242947f 0xe0c0ad8823032d 0x208c1da83f89047) (w 0x208e09080d703f2 0x3016378854d0a51 0x189c5478b030f6d 0x37bc39d8e611f36)) (q (w 0x18ca581c41f1bd6 0x1edc2e88791018e 0x35e43af8f40818f 0x18ce20f8c0119e2) (w 0x15b453686f90675 0x20043ff8b311492 0x84c2024c2782b6 0x311e3578f809887))) (q (q (w 0xe5408e80d7184d 0x325634889f6984f 0x31c2b94ca3943e 0x300431e85650d9e) (w 0xfe41ef83131416 0x2fda063c9db0eea 0x18f42b280c71c5e 0x208e4118b4c818f)) (q (w 0x18cc6bc86271d6a 0x107c6f587751802 0x3eb44118d688c67 0x18cc54781cb0ba2) (w 0x1dd439d85651aea 0x107c6f58def0862 0x1b2c15241cb93b6 0x1dc19086eb1ade))))) (q (q (q (q (w 0x325450f86af0cca 0x1ba2218c99707b6 0x358c35786cf0a9a 0x1baa319cdef0ba2) (w 0x11e4357863305ae 0x26045d386cf0f06 0x35e223cc77507f2 0xf3c6f282a50c4e)) (q (w 0x107c6f583db07be 0xd321e7cdef157e 0x37dc33a441f848e 0x286c390841e8c67) (w 0xf6c1898b071e96 0x292c524831e9047 0xa6c14e8434863f 0x84c07f8354951f))) (q (q (w 0xf7c5058cf086ab 0x1adc15b86ee957f 0x1c741fc4bf789fa 0x55e0ab8160992b) (w 0x24c4f987771d9d 0x18340f18c2693e7 0x19d412d8560984f 0x2d6c5fb8ba084b7)) (q (w 0x39625adc6cd0ebe 0x3fc1a74bf78c26 0x33c63178d7899a3 0x309a6bccc011cd1) (w 0x178c6224c278e96 0xa92622c9f30ba2 0x1de47798e65038a 0x26020e2c6af0e3a)))) (q (q (q (w 0x27ca6d1c3950732 0xaa41f54dc5838a 0x2b8429b84b5109a 0xaa62c7873b0bb2) (w 0xfae2c7822d14a9 0x1534055884d1df5 0x295432c822109fe 0x1a3a25ac61d0b1e)) (q (w 0x125636b8271092a 0x2c4412787210699 0x2e4084468f87b6 0x37ce11684048213) (w 0x3622091c61d0245 0x37de3af8313157e 0xd92701c3331ab1 0x1ddc71343659ebe))) (q (q (w 0x1bcc28d8fa914c6 0x1ce435783131c02 0xf3e1e780c69c2f 0x1eaa6d6c6271b59) (w 0x8a42024e2795d6 0xa6c1818e1c9c5f 0x248c0fc89009cd3 0x3ac62df86489d47)) (q (w 0xbac21f4eb98a26 0x10fe06a811685d7 0x259c4be8b03018d 0x31e0e580c69607) (w 0x72e19883cf08f1 0x15c202dc43f00b5 0x10240938a6b130a 0x37ac6788424887f)))))) (q (q (q (q (q (w 0x3e6c6d644258eea 0x24b46f784251cc2 0x2982212c97d12c6 0xefc543447983e6) (w 0x386a4c2c51915fe 0x9f44174a618e96 0x34942d786fb0dee 0xbaa13ec60107f6)) (q (w 0xf6c7d142eb87fe 0x25aa417c74b15ee 0x1bdc1ed8aa100ee 0x1abc55a876912c6) (w 0xd547138962950f 0x7e40f488ed125a 0x180441785b3150e 0x259c642890f1606))) (q (q (w 0x27121aac6af0e96 0x20be19881cb0862 0x2a1e05682c31c39 0x1c741ef83db1c1d) (w 0x2c0e357809315ee 0x1abc1ed8f81131d 0x2c3436486ea99e3 0x1eac678807713b6)) (q (w 0x339c58185d10bc6 0x1cec1aa86930d2e 0xc742cc43558d5e 0x96c68a8d130902) (w 0x1b8c39d83df07b6 0x13546a7891884b7 0x260467588f30666 0x1c5438e871f04b6)))) (q (q (q (w 0x1abc0498af716c6 0x311c680425b8dc6 0x1b8c57583db0667 0x20be417899689ab) (w 0x115c32183f31775 0x344c2028c9903c2 0x3cec4784b638dc6 0x18cc66882551932)) (q (w 0x1dac417860116c6 0xc8456b871d0e42 0x1d2c39d84d507f2 0x96c2d9838b0d5e) (w 0x339c57586e30736 0x1eaa12dc3550dc6 0xd142b043558c72 0x276a1a2c73b1a3a))) (q (q (w 0xd1476786d1122a 0x1abc4b183459c06 0x1ddc38f871d0e2a 0x13561aa8af70126) (w 0xd5457b873b0665 0x1c7c3bb834509aa 0x24c57b87150e3a 0xc7c43f43458d5e)) (q (w 0x3e6c5ad847912ca 0x10962d9897d084a 0x2400784710cd9 0x1cec23ccecf001a) (w 0x1b445d344d58d5e 0x153431a8f748da3 0x2e9c16b82d509f6 0x135436886eb0dd2))))) (q (q (q (q (w 0x1744357873b0666 0xd141aa84250bc6 0x1a5c4fb42d78c72 0x2b5c212c97d0667) (w 0xb5e357873b05ae 0x16bc37b896b0f41 0x2b1c43f82e914f2 0x1356300874b0c86)) (q (w 0x25c28f8303150d 0x3eb44858dab174e 0x7cc0ff82071222 0x1e0c1da84d503c2) (w 0x25e2f185e70b66 0x2f64242868513b5 0x2a8435f85af0df2 0x135630086390e96))) (q (q (w 0x24412a8e690549 0x242c6d586330a3e 0x7fc10389111f5a 0x1dac26a81e103e6) (w 0xc8438a871d0e42 0xd5416b809707f2 0xd142d985e70bc6 0x1cec3c1825b0c72)) (q (w 0xc0c15240978d5e 0x25e04b8f7c84b7 0xb5e23284670ad1 0x3b3c007847112b1) (w 0x178c2e8800d0012 0xd5604881da868b 0x3af417f822908b9 0x7b43a988a311ce)))) (q (q (q (w 0xf7c1f081c103d2 0x4cc68742ff9802 0x11961398ab087c3 0x15821cec73b0739) (w 0x4cc774446781fe 0x3524320463381fe 0x2ba02cc74b00b2 0x1f4031800d0a3e)) (q (w 0x6fc5e7818b10ee 0x190607c81bd1812 0x12dc433805b0a31 0x13443238a6100b2) (w 0x16630081f90ffa 0x16202bc0571a91 0x20fc5248a791006 0xfdc1ff89851076))) (q (q (w 0x191c28c82f51a4a 0x16610286010ffa 0x15b43628117113d 0x16bc37b86f90f42) (w 0x292453c82eb00ae 0x222443f8843100e 0x814300874b00b2 0x2e6c5db40578d26)) (q (w 0x13cc27780599186 0x16e300874b0c8e 0x29e42b484f90f41 0x1be402d887f1492) (w 0x18043a585af0dee 0xefc178844080b7 0x16bc34986f70d3e 0x222443f884314f2))))))) (q (q (q (q (q (q (w 0x18043a581ff09a2 0x2ae404b41178966 0x1afc37642eb8c7a 0x311c57286a105e3) (w 0x1b121dfc6af0cca 0x26d2169c7a105a6 0xbac1fbc6970f96 0x3aca175c63d012e)) (q (w 0x25d456c83bf0662 0x1c7c72043bf92fa 0x2e9a1ffc3e71abe 0xc941a7831d1da2) (w 0xb7c4b1834112ca 0x1d2c492892d0d86 0x18c12e8ac28683 0x147c4b280a71532))) (q (q (w 0x17d404783030d96 0x16b41a18ba71be2 0x5bc1da82bd1f02 0x84435786650cda) (w 0x39a461482a48967 0x3b3c048851f0d92 0x12cc3cd87790eee 0x19b423d816f0422)) (q (w 0x24639d86af0cca 0x2e144b288211aa1 0x16bc33486fb1ade 0x12ce332874b10fe) (w 0x16cc28b809111a1 0xd0425986430c8e 0x276c332866d0902 0x1ef44be86af0e76)))) (q (q (q (w 0x243c0ff863d012e 0x30e2048c96d05d6 0x267c240831d0ec6 0x9f43368af5130e) (w 0x276c4fb86650f56 0x1cec4928697086e 0x18f404b87bd05d6 0x246a1a0c0910d5e)) (q (w 0x24434b834103fe 0x2ad4759409185d6 0xb7e0d0874b05be 0x1dcc2b48b9d077d) (w 0x143c2e484a50a62 0x16c321864709a2 0xec3a589250f06 0xd064be897702a2))) (q (q (w 0xc0c70783e70c81 0x2344105829b011e 0x24b42598341040e 0x25f44b682df1652) (w 0x18f404b87bd05d6 0x19b424086790342 0x179c07c89db0cca 0xb7e39d86af0122)) (q (w 0x9f44cf815d1f49 0x1a5c4fb82eb0e96 0x18f404b87bd05be 0x2db4586427d8122) (w 0x383c37683e70a3e 0x82c14d83030d96 0x7cc103893711b6 0x11ec16f869704fa))))) (q (q (q (q (w 0x3e44ed86650cda 0x1cec35780910bce 0x16fc069409185d6 0x25943b184d50b6e) (w 0x19943ac811f0242 0x3e2c61789db01aa 0x16c4bb89690d22 0x1bdc37c896d040a)) (q (w 0x23b4487897d0b5e 0x1ef404882eb0f06 0x15a06ac63d012e 0x27c44fb811700b6) (w 0x1a5c4e388f91236 0x24417580d51ed2 0x15e31e80970f7a 0x276c2ca83ff16bd))) (q (q (w 0x18f435780570aca 0xccc61940578122 0x159402b86010f7a 0x25a02bc63d012e) (w 0x1b8c31c863d07ee 0x31c50f405780ae 0x1b2c6bc405b8f96 0x35d449f40918de2)) (q (w 0x143c2d98090812f 0x2463e586470c86 0x328c063c7cb018d 0x1f2c1e7843081ab) (w 0x35d469f8930822f 0x47e0f0843705fe 0x35d408f83b10ea5 0x4cc73c411f83c2)))) (q (q (q (w 0x267c46d89370417 0x232c105890a84fb 0x1f2c0bb420b9226 0x2dfc3e5811e82ef) (w 0x26d208fc7cb0626 0x26d216fc6af02ee 0x15aa175c9870b3a 0x3ae40718647094e)) (q (w 0x13bc2db80d285ff 0x191c32184d10ad6 0x38c28a8eb081a7 0x1fc417f806101a6) (w 0x5406787d90fae 0x33e3e5882280c3 0xcc03085330005 0x56c2b6856b002a))) (q (q (w 0x2c1a001c2d702be 0x561ed81830f96 0x1ef4019c0c7079d 0x3544cb40618cf2) (w 0x143c16f40d38cf2 0x15c2048127117a 0x1a444cf40d58d22 0x38c06a893681c7)) (q (w 0x1f2c34880571aea 0x184069869111f2 0xca030c691136a 0xce3e0873b0486) (w 0x10fa06acb5f1201 0x24fc50f81838706 0xb5e3a589a7131e 0x23ac0e285e312c1)))))) (q (q (q (q (q (w 0xfe457b8f4d0cda 0x1cec7aa86650d5e 0x35d43ef82d70f96 0x15c06a85650f96) (w 0x24da019c0610066 0x1863a582eb0306 0xcc4c08ddb1331 0x257c7c940338e96)) (q (w 0x2c944c741838066 0x5441c08183134e 0x60e52180338066 0x263a0e2c691130e) (w 0xcc16bc74b1682 0x19b216fc0571f1a 0xb7a175c4e109ba 0x12945db42df838a))) (q (q (w 0x21fc46186471736 0x1bdc37c8b8515b2 0x18042d78a6f0df6 0x60c4bf8997131e) (w 0xb7c0198a5b0e96 0x3a9c3404033838a 0x7163de81ca8307 0x2c2447983db18e1)) (q (w 0x23e20e5c8cf049e 0xb7e3488057119e 0x33c300843f126d 0x1cec1c689b513ee) (w 0x267c17fc0570e96 0xc0e16f8691038a 0x3bdc36684fd1741 0x15cc1fc83450e2e)))) (q (q (q (w 0x1ef43ba824f1612 0x60c4fb433380ae 0xb7c18183990d22 0x1a444cf80330666) (w 0x24042ce89bc8307 0xcc0e580568683 0x180421f893e868b 0xec64de8a1f019e)) (q (w 0x57c32384af05fd 0x180411c87ff10fe 0x271211cc121071a 0xe341d88239022e) (w 0xcc402b874b0e76 0x292453c8570822f 0x2c9c04883f310fe 0x33c1898b070c02))) (q (q (w 0x362c4d789a707b6 0x7141a281171332 0xcc02b873b0f06 0x233c48040918306) (w 0xcc02b8f5b019f 0x1ffc00141178306 0xfec6de8a6914d6 0x28641998a1f0c02)) (q (w 0x9ec3a589250f06 0x4841cc833100ae 0x269a001c0571eb6 0x24408b80031eb6) (w 0xe01980570306 0x34c6ba860100c1 0x26d447c87cb018e 0x15c31e8691130e))))) (q (q (q (q (w 0x180421f80968067 0x16c06a83830f96 0x15c3a5898f137a 0x1f2c64240338066) (w 0x1864da891b00b7 0x16e4de805b1d45 0x7e402d869100c1 0xce357803302a2)) (q (w 0xc0c1d8838d0681 0x1d2c39d8033038a 0xce00180570c7a 0xcc02dc0e3134d) (w 0x1f2c7aa845e8067 0x376c4c040618626 0x72c0f0874b00c2 0x18601980570006))) (q (q (w 0x2d7c030811f1331 0xcc00180570396 0x5447ad838080c3 0xce02b803300c2) (w 0x1a443a58b41130d 0x246019806185ae 0x15c04882df019d 0x2460018033040a)) (q (w 0x1be4242805915b1 0x1b2c2d78cef0dee 0x18042f38b3b0542 0x3bcc52189971222) (w 0x1cec7c686af0cca 0x296c7d081ff00ae 0x24400180330e96 0xe02b80911eb6)))) (q (q (q (w 0x13fc4f985e30a51 0x1f2c0bb8e2f0dd6 0x18f436c86af0626 0x11e2019c00300ae) (w 0x1bac47585ab09fe 0x1cec18987cb02ee 0xcc2ca86d90d5e 0x3d3c02b863d0aca)) (q (w 0xce00180570aca 0x240402cc69111f1 0xce03080328123 0x3994030c2610519) (w 0x93c75483d3174e 0x3d3c00180570066 0xe00180570aca 0x3c02019c107114d))) (q (q (w 0x15e64b817d01da 0x25e2ec8dc51df1 0x12d41548ecf1c59 0x1cec57087bf0b1e) (w 0x31e48b86bd0bb2 0x3b407e800d1059 0x163c06384b50552 0x176439d8ae10f7e)) (q (w 0x31e48b86bd0d76 0x27b4067c7c9012d 0x34e4ed80030d22 0xc4c0bb88511889) (w 0x3564dd86af12f2 0x27b2071cb411319 0x33c4ed41178d22 0x34e06980031422))))))))) (q (q (q (q (q (q (q (q (w 0x1e6a08fc311183d 0xc7be418389ca 0x35600180d4838b 0x38e001874b01c5) (w 0x38a0e5c0671151 0x34c0e280d51eb6 0x34c39d8f9881ab 0x1a5c4b340e38bb2)) (q (w 0x35407185d90356 0x2c3424a8d588357 0x41c35d86bd10f2 0x1e6438a877701e6) (w 0x1f341ed83af073a 0x199407181ab136a 0x38e06a85d901a6 0xc5af80c70749))) (q (q (w 0x21ec7bc400381a6 0x1f243328ef90d5e 0xc2ec80d3174e 0x118406a80e3086e) (w 0x35406780d50bb2 0x297416c828e8007 0x11ac5f882a51926 0x31e38d8329064e)) (q (w 0x34e0ff82071195 0xa2a06ac60d087d 0x93478382fb1156 0x38e037821d00f2) (w 0x36cc342829f0549 0x37fc38e877b0efa 0x10643e286c71962 0x25dc34b89f08357)))) (q (q (q (w 0x289450c8d3b038b 0x1a444f842399352 0xaa60838cda851f 0x15f211cc28f0471) (w 0x2d0216bc5350b12 0x38c43aa42d98e92 0xc4c69c8fb085bf 0x2ad44df8aeb1b22)) (q (w 0xc9419689911682 0xbee3b2837b0e4a 0x286417d82690389 0x26a43a3813b051e) (w 0xa3e29e8e4e838b 0x15f217dc6c91a15 0x3bac75442ff8e22 0x115a199c9bf0607))) (q (q (w 0xccc4bb4287850e 0x28243b2839b0732 0x25dc7ad8a188667 0x27c41a0c6970d22) (w 0x1da21a2c72d1442 0x240c3a383450666 0x264432289028667 0x8e450481c50666)) (q (w 0x2e542a441c59352 0xcce1e38bae8473 0x191a1a2c7cf1b5d 0x13413a4381840e) (w 0x3be213ac6870d0a 0x23c21cec5cd0eee 0x25fa1d2c3950706 0xebe1d288ef071a))))) (q (q (q (q (w 0x26e21d8ce810939 0x281a1dfc9b70006 0xe344cc43cf8d22 0x7ac46643f78732) (w 0xf7c3cc43ff8402 0x24944c544318d6e 0xe5447e443f9312 0x11e63498a0688c3)) (q (w 0xc4fe869312dd 0x25c224acb5f124a 0x184c4d5447988f2 0x12ce3e68e16894f) (w 0x25bc25ac69713d1 0x176439c8b0289ab 0x25a26ac4d50f9a 0x166204bc4d50f9a))) (q (q (w 0xc944a3860b0282 0x135404b84b289c3 0x12ce3b284e0812f 0xde4065840f0335) (w 0x1d94196853d0282 0x16043298e5a8337 0x1d946368e830c2e 0x373a26ac7cd1a7e)) (q (w 0x111426a871f0e22 0x24cc1bc859906f6 0x13563e68d3f0eca 0x13862228b451801) (w 0x13843278b970f2d 0x135439087130e4e 0x13563e68d3f0eca 0x11241b682c10519)))) (q (q (q (w 0x34fc3ca8b071d7a 0x7c16444ef8f9a 0x1e342be846d0492 0x396c38f864b0ca6) (w 0xc4c22b8ebd06da 0x1f3469f876509de 0x3c440cd87390292 0x13541ce8ec90f9a)) (q (w 0x34e40388292803f 0x7c2278c0104c2 0x12cc08684d50292 0x1f347888d3f106a) (w 0x2ad200fc0970a86 0x2a5c507874708c2 0x25c49280151316 0x3a2419b419b803e))) (q (q (w 0xe540ad88011662 0x13841308113066f 0x66c1da844f1802 0x78406c80151316) (w 0x23f47888d3f123e 0x25c49287cd003e 0x66e34b89ea803f 0x1d1c50744b392e2)) (q (w 0x138634b88f889ab 0x33f44b144ef91da 0x1f341b289da89e7 0x7c27cc54306cb) (w 0x1d94660401f812e 0x7e6f9801e812f 0x145627d800d0939 0x147e58686971cc1)))))) (q (q (q (q (q (w 0x29546ae852114c5 0x8b42c6865b0c22 0x17641b245338f9a 0xd9447b853286cb) (w 0x3d4a1b2c22d09f2 0x1f3417c845d05c6 0x2bc227cc22d06ca 0x8b43e684f91802)) (q (w 0x1c2c17f436586ca 0x13e630d814a85ff 0x14ce39787311311 0x52a2b8c7151a8d) (w 0x12445604595800a 0x50423545ab8da6 0xd7c43c45ad8292 0x16de0ca824f1a9e))) (q (q (w 0xf122dfc4171589 0x15622e4c899009a 0x2c34305cecf0bae 0x1c9c73d46418e7e) (w 0x964384464f8e26 0xbbe17785188cd3 0x2af42a386ff0ed1 0x50406545199102)) (q (w 0x15f2340c53d065a 0x15f234fc71b0e4e 0x21da350c46d08de 0x1a5c44588a51eb6) (w 0x2ad439688ad0d22 0x24944d046bb8ed2 0x4cc67246c59346 0x216c17188388da3)))) (q (q (q (w 0x3262374c29b04de 0x2e40a646fb8656 0xd1610d83448e13 0x1d6625c84dd181d) (w 0xa441af806d1f61 0x72a3b9cb8b04d2 0xc4fd41cb80da 0xe341b34779924a)) (q (w 0x25fc4cb88ef125e 0x262c001843e86cf 0x1e363578a3e887f 0x21e23d0c3870ea9) (w 0x39442c147ab8d22 0x14d43b2813b10d6 0x1cbc60947bf8b16 0x1dd43de83f88faf))) (q (q (w 0x1b3424e85868fe3 0x1d743da87b70e3e 0x208e27d849c9043 0x20b63968bfd0ed1) (w 0x322a417c5db0ab5 0x15f40a588230436 0x1a5c43c48238b02 0x21462e5865a906b)) (q (w 0x1eda42dc14713b9 0x127441185050832 0x208e3e386190eba 0x219e2c6813516a1) (w 0x1aee3a3839b0d75 0x3bac1bb828717d5 0x78460a4287864a 0x227e0478bc490f7))))) (q (q (q (q (w 0x3641a783d91d69 0x29dc22f48a3819a 0xc0c45648bd88b2 0xe6c1ca889d10ee) (w 0x257c45348cf871a 0x20be2c7882e91d7 0x252233c74308cd 0x3a0204ac61f042a)) (q (w 0x184474048f78c2e 0x24561168aa89207 0x1dec3be8f831581 0x1f0c72c86c70e3a) (w 0x251e133828a922f 0x1c3c38e84e30305 0x4bc51a84708307 0x1c5c2c585811d02))) (q (q (w 0x32ea4acc7230e1e 0x25861928cf30092 0x25a607580fb111d 0x223a4bbc13716b1) (w 0x29d24bcc12d026e 0x3dc18c498581fe 0x26a61e789ea8633 0x262c6a789791d82)) (q (w 0x23f41c389a30722 0x223a4d5c6390732 0x2fea4dfc06700da 0x1f6c19f87050e0e) (w 0x294c5c4433f8e66 0x1945ae47059662 0x1f6e61a888c8e0f 0x38f217dc49105f5)))) (q (q (q (w 0xb0614d82b50582 0x2b224eec6b10cd9 0xa92504c735077a 0x1f6a2ccc5990656) (w 0x9441258d911e2e 0x1cfc4fb869712fa 0x1d143fd8d530cca 0x36444be47db956a)) (q (w 0x27dc65186970cca 0x25f4128888c9433 0x28664fb86971432 0x9a415283ad08c5) (w 0x5046d9832d186a 0x38844d74a218ec2 0x265c3ed8a291442 0x19944be824f0496))) (q (q (w 0x27dc6518a190d2e 0x25f23edca030e7e 0xe541cd8997049e 0x1f6e48487db144b) (w 0x280c3ed80ed1431 0x167c2818ece9433 0x1d8451aca910b06 0x1574017839f1946)) (q (w 0x1cfc29a858b0abe 0x28d2017ca191406 0x1f6a1cfc7610a6a 0x14242bf402f805e) (w 0x1c84065457f8a0a 0x15401b815e8fb7 0x1561b18de6806f 0xd8e2f285d30011))))))) (q (q (q (q (q (q (w 0x28663b0849118cd 0x5e251ac5d71e59 0x1994414405780ae 0xc5b38a28947f) (w 0x28965128a61941e 0x29a605c80c10371 0x280a535c5a5033d 0x2982512c02f144a)) (q (w 0x1a72530ca03005e 0xfb40df469d8412 0x93c4cb43ed8376 0x298431c839114df) (w 0x92c51d8ca294c3 0xe0c12889af16fa 0x38da53ac59d132e 0x2df402b4a918056))) (q (q (w 0x15c1c18a6e80af 0x29d42c7822d1522 0x242453089c51406 0xc5148b67144a) (w 0xbe501802f141e 0x109202bc39316cd 0x3c3c438402f805e 0x4a212c7390f1a)) (q (w 0x3e44174a258c22 0x14e4079855c905f 0xbdc0d34a618e86 0x22240d9888094df) (w 0x29d630d8d768367 0x5fc2ae80251a55 0x8842ed882f19ba 0x2a5e3e18d849523)))) (q (q (q (w 0x135c3b486fd0f09 0x1ccc26786490a32 0x4bc2c144cf8b72 0x12e426185f089af) (w 0x37630080dc8b07 0x167c27e84df1bc9 0x1704573855c9533 0x272554c5430b66)) (q (w 0x100452642e585ca 0x29361d184348803 0xa92115c22b1de9 0x3cb46f24ab985c6) (w 0x2b061ce8c8d1e32 0x2b1628d85211bc9 0x32345328dcb0cb5 0x19843088ac4958f))) (q (q (w 0xb1455c4ae18cb6 0x2ae61d186f30de2 0x2c9e3b2814718c5 0x1e02035c31100d5) (w 0x14b46f44781892e 0x115a594c5b90e66 0x34f47984b518df6 0x3a345194b59843e)) (q (w 0x300403b4b5b8ea2 0x1bf45d640778602 0x182c6f24301907a 0x2e42ae460b8e7e) (w 0x22b430585cb144a 0x1cfc4b18d911f5e 0x1a5c3b086651432 0x14d42c489871f2a))))) (q (q (q (q (w 0x16042d487288c17 0x1ca22d4c0b9017a 0x157c2d1839f0186 0x1cfc29a85a90aba) (w 0xbea061c6650ec2 0x1ac443842fb8ec2 0x37942d4cecf073f 0x3ebc45680c305f6)) (q (w 0x1a5c33289631b22 0x30e39f89871f2a 0x9a40a08d39098d 0x368c1c6831312fe) (w 0xd9c25787f496bb 0x1afc30481ed0812 0x24bc4bf825d132e 0x50466688990d0a))) (q (q (w 0x1d844778579027e 0x3a9c6b6413f8cca 0xe34204811b02be 0x3aec4bf411b8e8e) (w 0x1f6c2d8411b8236 0x154476786250326 0x26520c9c5350aaa 0x15564ff83679c42)) (q (w 0xbec08d892f0326 0x38e4510897f071a 0x1cfc6c88faf115a 0x46e2c588ef0cca) (w 0x27543c987cb1301 0x26545418ad91e2e 0x29e469387550dee 0x46c257864710fe)))) (q (q (q (w 0x4fc17d87610d22 0x38e4510897f071a 0x1cfc6c88faf115a 0x19944c3869712c6) (w 0x30c2c588ef1f2a 0x64c497860903da 0x4fc17d86910aaa 0x38e4510897f071a)) (q (w 0x1cfc6c88faf115a 0x19944c3869712c6 0x30c2c588ef1f2a 0x46e5fc848c8187) (w 0x38e408d80c3132d 0x258c6c88faf115a 0x1a5c3b086650e7e 0x30e29a89871f2a))) (q (q (w 0x30e061860b1319 0x26604c86310939 0x342a08dc50d05c9 0x13fc27d8f950ec2) (w 0x1d945c3413f887e 0xb967c389808327 0x1a5c357842512c5 0x137c246c9871f2a)) (q (w 0x4a09fc13f13aa 0x504263450d8b2e 0x19c4128850d0292 0x1e144c586a90eca) (w 0x152423987030a5a 0x17ac3968a990a9e 0x22045298abd09be 0x262428785b30c92)))))) (q (q (q (q (q (w 0x153e09f8995131a 0x131c128806b0a51 0x1d94340850d0292 0x17ac2d284c31532) (w 0x368c68a813f09be 0x1556477838d12fe 0x15bc2a384a1130d 0x5542aa898b0a5a)) (q (w 0x34544bf854f019a 0x2af45248769071a 0x143c324888110fe 0x26344ca872d0b66) (w 0x556477813f1312 0x105c22a889f03b5 0xe3468a897f0622 0x7b4497876911de))) (q (q (w 0x80c46982051302 0x16940aa81e111de 0x2a642f784df0bd6 0x263409f89950e5a) (w 0xa945a383b282ab 0x1aa43368d8f0e26 0x1e1478a8665076a 0x146452984730f12)) (q (w 0x131c0f686491102 0x5240a38141125e 0x263c4c5897f0a1a 0x1d2c3a68767132e) (w 0x1d1437e87470e92 0x16cc28788ef02aa 0x26344ca872d1532 0x17ac2d285a31312)))) (q (q (q (w 0x258a0aac13f09be 0x261c286c6971a76 0x1d344cb898f12fe 0x3e5228cc7470e92) (w 0x2d2286c9870a1a 0x15a451b801b0072 0x2af452485490a8e 0x180431f888110fe)) (q (w 0x2e2c7d8401b8a5a 0x1a5c10e89631426 0x261c2948f95092e 0x262c3b2813b0b0e) (w 0x143c28689970036 0x26543968a990b66 0x5440d0898d027e 0xa9205ac4df0a32))) (q (q (w 0x390c07480cb065e 0x258c7908483115a 0x261c29486970116 0x16940ec81d705c2) (w 0x6c4c581351532 0x1cb40d081510a32 0x143c5e0892f0412 0x25fc4c685b3132a)) (q (w 0x17ac26185a1016a 0x17bc0aa898909be 0x1f14172401b827e 0x1cb454c8f951cb2) (w 0x55405a8519132a 0x17ac26185a30b42 0x262409f85ef09be 0x126a00dc01b132e))))) (q (q (q (q (w 0x3e5405ac8990b92 0x296c0998ef082ab 0x3354546892f1f12 0x245c2e789971222) (w 0x261c34b8963158a 0x3e5409f89951532 0x26244c5874b0036 0xe8c72183f085cb)) (q (w 0xc4c22f8bc708ba 0x762197c98112c6 0x484497897f082e 0x1740ac8113023a) (w 0xcbc47788a103ea 0x2b142e785a51222 0x2a642d989870d2e 0x4fc4ca872d09be))) (q (q (w 0x234c32b86510caa 0x262c296801b0a4e 0x17617289811312 0x25fa0accb5d0ed1) (w 0x23bc19781931756 0x4c4cb874702b2 0x2b1448b8ac70b42 0x1a5c33289631b22)) (q (w 0x3e5402e8761130e 0x6c32a86510cae 0x265439684df1532 0x172c5624013827e) (w 0x10440ed401b8026 0x26044978187041a 0x9ac6438bc1115a 0x18d4677897f132e)))) (q (q (q (w 0x13ec2808be91132 0x143c6f285f109fe 0x1cb426f8a990b66 0x6c4c6813f132a) (w 0x3ebc332873f1c72 0x4c4c3869712c6 0x47c497405d9f2a 0xed41f984091302)) (q (w 0x1e243d2897f190e 0x21fc5298a791832 0x1db4300863f1102 0x130c0aa8529132e) (w 0x3e5434b896300ba 0x137c2d9850f130e 0x4fc4ca874b0e5a 0x30c4c5801b131a))) (q (q (w 0x1f1472c40138026 0x13ec0558a468037 0xfec6ec405d89fe 0x1e6c36d87968157) (w 0x18943158de4823f 0x1de3e58076827f 0x5563ae823d1e89 0x217a0acc4b90c6d)) (q (w 0x64e36686290eba 0x2dba0fac2d30f49 0x144431f420d80c6 0x3ca44bf423d8c0a) (w 0x1d5435f83f3071a 0x21fc53c8e671466 0x253c5e242d38e8e 0x3e52172c0670626)))))))) (q (q (q (q (q (q (q (w 0xcbe0338b7b04d6 0x4e32f80130cb5 0x3282208c43f06cd 0x125c59b45018eba) (w 0xcb40a0837a8a1b 0x3f468645198eca 0x8a418b80b08a9f 0x1cfc2408d968aab)) (q (w 0x15be3e28d948ad3 0x39b422083fd1cd5 0x37ba2bcc2051b36 0xb8c5d045a38f7a) (w 0x16963ba87b516e6 0x16922f5c5110c0d 0x17fa2d2c73b0f7a 0x1cd419945ef9602))) (q (q (w 0x2e7a199c76d0b82 0x199477946058426 0xa427384828c0f 0x246c07b88f88053) (w 0x1b7c33844e7930e 0x2784010802d052a 0x2b7c21e460b849a 0x18c609a8a8a8c4b)) (q (w 0x18de09b812d10f9 0x10361d182b70819 0x314a26ac74b09a9 0x19942ba465183fe) (w 0xb8c1bf46558e82 0x195e3b1826f1c4a 0x1d9e19283a3069d 0x2fc3b380c519c9)))) (q (q (q (w 0x50424d40bf8e82 0xeb465c8b2a8ecf 0x1d8c05f87290752 0x2fe3a083250cca) (w 0x1f6e4db83c31239 0xb141a980f31af5 0x9bc15282550cde 0x2fc3a083250cca)) (q (w 0xc9405c837a8feb 0xd4a42fc7630fea 0x1d0412a866f058a 0xa943b38656913f) (w 0x1a1c282885f113e 0x2c05f87f51052 0x2fe19286650ec6 0x1d0412c8d7b19b5))) (q (q (w 0x223421c88a88ecf 0x21f444788871116 0xa942a08ce88873 0x35ec35984c306a6) (w 0x1412c866f0936 0x1242c245418e82 0x1d9c78f84390d16 0x2fc19286650ec6)) (q (w 0x47c77e866c8873 0x195c5d386af1a62 0x9cc41486870096 0x35bc3a083250ec6) (w 0x11ac336411f8cca 0x19943b3811f0d5e 0x47e05f8741064a 0xe5c3aa44398872))))) (q (q (q (q (w 0x222c4438877111a 0x1a2c57d82730ece 0x19943b18439090a 0x10e608f80bf064a) (w 0x19544458ebd08c9 0x19941928767017e 0x18342dc8eac8feb 0x24d412a80cd1446)) (q (w 0x223c237888d1152 0x9cc5f58b2b10fa 0x3c7c6d9868b1512 0x1d9c05f87410ec6) (w 0x47c3fa8665064a 0x228c4a544398872 0x5c62586010b72 0x22344548113114e))) (q (q (w 0x21f425d888f098e 0x339436887670982 0x199421b841708ca 0x5e05f8741064a) (w 0x21dc39983970b5d 0x9cc443887d111e 0x1d9c78f868b15f6 0x2fc19286650ec6)) (q (w 0x32200bc439002e 0x17d45d382a51a62 0x3aac3a083250ec6 0x3542064c6651ade) (w 0x1d9c32a888b0286 0x199421c80170192 0x11b200bc0bf064a 0x1a1471282730a82)))) (q (q (q (w 0xc9433287630d0e 0x10e636380c9817e 0x199412a8d7b113d 0x20a2232c741064a) (w 0x19943b1827318f2 0x38c43b44541864a 0x1ccc3a880170da3 0x21f4447888d1116)) (q (w 0x47c05f85411f62 0x168432c411f8872 0x1b7439480090b4e 0x164c1d486c90db6) (w 0x35ec23f8353002e 0x353c12c86730cde 0x1d8c1528439023e 0x3243a083250cca))) (q (q (w 0x1dc4414401788ca 0x5c13786d70cae 0x5e06483250cca 0x32064c7410ae9) (w 0x1ca429b8ecf13ba 0x126c025837f075a 0xa943a083250d06 0x5c3328db30192)) (q (w 0x21da08fc6c90ec6 0x10e612c88790d2e 0x30ac235454184e6 0x2bec2a045758ce6) (w 0x47c34582730aea 0x5c3328741017e 0x9642ba411f8ec6 0x1a1c342827308da)))))) (q (q (q (q (q (w 0x5c05f87410cca 0x229a00bc11f0ec6 0x331c342831b0d76 0x11b443c84bb098e) (w 0x93c12c8d9910ee 0x199400b80bf0aea 0x13da08fc7410ec6 0x2218dc763092e)) (q (w 0x13de235847f0d92 0x2e4c27b84390ce5 0x1a141378465054a 0xc943b1868b15f6) (w 0xc6c08f80bf0e82 0x3442137c665002e 0x19cc23f80091726 0x1d8c232846d04b2))) (q (q (w 0x47c05f8741064a 0x9bc24886650636 0x2a245f94017802e 0x242a05fc7411d7a) (w 0x4dc2c2411f83d6 0x22cc4ef8c3884df 0x249447e4439864a 0x7bc49e446591f6)) (q (w 0x384158447f91c2 0x3b3c33642b197ea 0x33ec48844f78e7e 0x15064ca898911de) (w 0x15d62e585d71cc1 0xca2c9c32b14ed 0x211c319403381e6 0x1f3425145a18e86)))) (q (q (q (w 0x1e32251c21b07b6 0x8ee35788710476 0x272434382651479 0x93c6bd89051c96) (w 0x4a22d3c6650e82 0x1cfc5bc4129844a 0x10ec54a8bc8844b 0x25e221dc3fb0786)) (q (w 0x186c59346338276 0xce07f80328caf 0x3e9a20fc3d7083d 0x84c76546838432) (w 0x19a608386688d77 0xee2253c77b094d 0x51c2df43b98e6a 0x1b5e29d89028b7f))) (q (q (w 0x17226bc53d09ad 0x105405f405d8c52 0x90e3e08242817f 0x35e2347c73d0d1d) (w 0x1f046fb46dd8f96 0x3563a880d48ee3 0x3c5a0d5c75f0355 0x103455c47c18e2a)) (q (w 0xac61e382b09053 0x2c0a34dc69b1039 0x13943ac481d8f96 0x1096357842489cb) (w 0x2a9a382c7350e09 0xa5c17747598536 0xbbe3a88fb6852f 0x127a14bc29705e5))))) (q (q (q (q (w 0x35c19b42f39046 0x16de2db8986866f 0x2292411c85313e9 0x6546a7824f06be) (w 0x16dc3488afb131e 0x3c1c6bd89c890bf 0x24144d38da70cca 0x267c3a0824f0d22)) (q (w 0x25fa42fc85f12fe 0x5c480489f849e 0x3e2474d88f90d22 0x263a481c3991147) (w 0x1a447a7849f19ee 0x3c2c4e4449f8b6e 0x19942d38d7b0d96 0x1d0434889a7122f))) (q (q (w 0x127c4bf899f113e 0xe1c2a1890310be 0x24942b284370722 0x2fc4048449f9c62) (w 0x31ba42fcdcd07ae 0xa3414a885f007e 0x23cc3a0824f0626 0x233a44fc49f1c62)) (q (w 0xd3473b8cad017a 0x16a05ec7410696 0xf5c5448bf104c2 0xa3414a803f017a) (w 0x93c1c68dcd0626 0x315467d40bd9c62 0x182467c72f0b8a 0xed44678c0305fa)))) (q (q (q (w 0x270c1fb876d1d52 0x38c405e824f124a 0x2e746834061893e 0x227a467c60d1a46) (w 0x390c2ff406180c2 0x1d9c016860b0e3a 0x4f40a1888719b6 0x182e19286211576)) (q (w 0xddc133870913c1 0x1c263af83251632 0x1b623b3c2b71d51 0x91c3b3828d187a) (w 0xe343058709168e 0x94c47983f7138a 0xe34484460b9c62 0x1d0420f4709935e))) (q (q (w 0x32b41a5810b0652 0x282c222824716d2 0x2fc3848e931b7e 0x150c24f80610c16) (w 0x36a23b3ce310aca 0xa3244fc94b0bee 0x93c725831310be 0x171444f80cd1c62)) (q (w 0x11a447888e7024e 0xcc4129863d0466 0x1c247188e930ece 0x150c24f80610c16) (w 0x18430580bd0aca 0x8ce2b28543093e 0xc0c05e875f1211 0x1594030860b0466))))))) (q (q (q (w 0x18624f8e310a86 0x2c647bf87131c71 0x17dc68381130512 0x22e43c4876b0f6a) (w 0xf1c4308ad31492 0x10643af8c650b8a 0x38241d288a111ce 0x241c48488ef0f8e)) (q (w 0x184296872f124a 0xdac46b40bd9c62 0x3e5420c82691d8a 0x1f1c2a088611492) (w 0xe544bf89971c12 0x150c3a580bd071a 0x2f60308e31124a 0x1847ca83950121))) (q (q (w 0x17141e38c548467 0x241c473876d1a06 0x2a8c4974253872a 0xed45248a791d9a) (w 0x24442a08c7710c2 0x3c4412988ef132a 0x14b439789250a86 0x1f3c05e8e3100c2)) (w 0x38c41198be90d7e 0x5ec061075e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,16980287575),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(9,77379554490087313092378676),(10,1139516820879220905),(11,15503646901),(13,1148555359436914881),(14,124521868339641412000743429),(15,139103321989303),(19,98967322140813),(20,14228693133),(23,139649050722388),(24,59243416400319521383055493),(25,959366236432547864),(27,84627500849881825581146119),(29,548888),(33,7600914342913118437519),(39,8818507533770757832839),(41,8052809884763821860513723162288153),(42,74357461319984127709347991),(43,68725315641385),(44,10201391128),(45,15436529718),(46,9445881502405955821775),(47,2576128490155799620174094440783916),(48,8301850068270575165497),(53,869287647822094469),(58,5903665252851260727429),(59,16980123825),(68,64878971199543),(70,9445746397715736567953),(72,15436283928),(73,140754468946140),(74,8301967165713808564359),(75,7969961829224420925593),(76,631423777459952433327488295118),(80,127008022798471),(82,77380587570814082820317360),(85,14093884496544365289527),(90,140203236442318),(91,314474552378751811843661570103),(94,8301904111466103611449),(95,106115691372725),(97,118211795648564),(99,4685796226887568003430141805232260),(100,15168086189),(103,139103322153129),(105,702640713217089569),(106,572004985190408223),(110,314474553190431071833931874336),(113,6678482549341814923397),(115,1139516820879220884),(132,6641530511650326749316),(134,954862087519273109),(135,7822230220958086635652),(136,1144037465621446814),(138,314474553190431071832119705631),(139,15033229408),(141,131402243891334),(143,5829873724570430832665),(145,1148557008704381135),(148,9408852909568585605265),(159,8228216242956611608628),(162,15839297573),(170,9445881522746920919233),(171,148569731631237256790002532360),(172,1144037465621373086),(174,1139511323186667673),(178,100617461989524),(183,134156258173092),(187,1139540462057037993),(193,1139535514053419196),(194,963857191877664901),(198,63475505413778654446649491),(200,63475505413779753958277267),(201,140204712845519),(202,99517144965267),(203,1387141674270367764),(204,1130525566757953671),(205,14362001449),(209,1153060606586691772),(211,116560850493609),(213,140203236270263),(216,77380661308244735987212496),(217,106691282632183030533759005),(226,7181353014),(229,8264902537481343279200),(230,5704785975),(232,9003002018649833898131),(250,945896811412547767347213746254),(261,418470887030793752442518601744),(262,62870046294220767264604295),(267,633901771793472780796741034008),(273,7121298999746992775313),(274,9224480049370997866674),(277,9445746396616224612497),(282,9445804952206936891567),(283,3652860698394811244615),(284,6896781871368011090964169355599892),(285,1139544861647282388),(286,12987079838376689000521),(288,3434472669205577010997255577311417814017540102),(289,1148557009576845505),(290,1315075283132653572),(301,102266461061265),(303,10847144907794660253702),(310,14093884498192559169598),(311,1040432131183157383),(314,74357719596934550942761128),(318,51082761248976968647688208),(319,1040424433662099591),(323,633899658054901407606826770601),(324,1148518521837527190),(327,609136020865042665324292497545),(331,17614096561584327188257083269163991089),(332,311992928758686608703401328670),(335,9445804942310728138925),(337,5172583969358076896419974768468118),(338,12483674284),(340,117110136520837),(344,562996686424023069),(352,1153061158020030629),(355,71635791567149200395419796),(358,117110136447123),(360,8191327264457945718919),(361,7160262572795086959521488251027481),(363,9076811516241478590662),(364,6912745525),(367,123706333454461),(370,7121294485700729839751),(373,134155586904269),(375,1022608294668062850242652594198),(376,129756332163183),(377,42373807876991340754215504991204032646),(379,9445602264383369846944),(381,15503909071),(383,1103503968993730758),(384,11843372710703680684092),(385,1107991623487627433),(389,106115355779217),(396,8301850071023783952520),(397,1040455773166428295),(398,887309742174822532),(399,124825169935409667409109023),(400,140754468438203),(401,10330568524683177787400),(407,7121253953303814922292),(409,38388006895683748143300637),(411,3570122564148607815151962409869334),(414,140204712976574),(415,37782326446705681499455508),(416,139100368494665),(418,1013416031312748703),(420,815235655193903188),(421,103366241058964),(426,67103020796430335752749201),(428,47834460512281),(431,824251651548455047),(432,134155922342052),(433,995412629462950021),(434,1139534415212847257),(435,1135006065902411828),(440,9445881522745175892149),(442,104465886920854),(446,99517413433477),(448,12986944728737795022865),(455,96718677692073663508422681),(462,16980386011),(463,134155922415812),(466,100065759141941),(471,100067638968377),(472,609136020754362200886062203079),(476,1711436585125765173),(479,1139528366354497600),(482,17114652838),(484,139102516584605),(487,126458199195721),(490,139100905914525),(496,869295344537821337),(498,959376134184804486),(500,1148557005885464733),(501,77379554481078466382405785),(502,5111711971772587458231506138464396),(507,105565330546713),(508,140754468946108),(511,711647910324084761),(512,2576175539735826751410799204630559),(514,139101174423712),(517,1585381974309847132),(518,12819341489),(520,963869280062332980),(521,16980394180),(525,64878971117609),(527,9002880402216092803241),(530,1139537713546494121),(532,77076068480927015890034836),(535,5192928284428498061084938158391454),(536,1153060607593291949),(537,9076770979996407218326),(540,74357940782199410422628500),(541,2576175539735826751408600114397213),(543,139102583685172),(545,7969808679346279424133),(549,9482495749231448629383),(560,963853888912826421),(561,7932955736241568268438),(562,1139528367697231896),(563,8117526774614708363417),(565,108311694327940),(566,109411205955716),(567,116008275722372),(568,124804368744580),(570,7969961813278951940243),(571,8301994206003069091976),(572,126458199867478),(575,8264852992934283845665),(577,116561924366468),(582,1139527267648962612),(583,262474119257666047147497807878),(586,1139509673046769751),(588,126458200178887),(589,117661570228358),(590,126457663250566),(591,1013357750618955833),(593,1139534413736353951),(595,9445881507354026451127),(601,14362673238),(602,14227767337),(603,15053020595190753755202),(605,112709740839044),(607,96768365756549),(608,113809252466820),(610,945889557857643590370040889423),(611,120406322233476),(612,1148541614802854033),(613,990910129817165977),(615,940937193163679166728839299104),(616,1585320401457225760),(618,17047404663),(619,9076770979995400216723),(624,10200883224),(626,9371981930071911170222),(627,671075930386694168),(631,11275534360),(633,12080971828),(635,1062973771504853198),(636,557140423225784329681402740870),(640,1148539965200146604),(646,8523368657784918950023),(650,1035947775090065607),(652,118209782268051),(655,119860593524904),(661,309520072655047512638869700640),(663,20771581045703950444968154482511970326),(665,14228553845),(671,9224371956933029240979),(678,1153061706366836926),(679,73752444949314401802985605),(682,7674714813513627435144),(685,990910679573102740),(689,11437553330685045284895),(692,990910129816895621),(693,1540282755446259734),(695,1148544913472233662),(696,1130522268155822230),(697,17114833116),(698,8302030245798761267240),(700,29231426687488808817556849196952186265974580961305),(701,14966907031),(703,1076479072627450006),(705,1135030266232430748),(706,1040432131183132807),(713,860288146155643045),(714,6715326495144419672197),(716,9076667379610174193814),(717,12617964804669589348377),(718,8265100717857529208985),(720,9076757451603191259289),(721,140204712829133),(722,9408979023552426246357),(723,76171108326348798794571945),(724,9003051559345247076557),(725,1148544913740849359),(726,968382234062151812),(727,7785340984),(731,824251650809593908),(735,968380035039117471),(737,314474553264218049226603929629),(740,17114652807),(757,12986944720490987782175),(759,9408965499556988379308),(762,1040432131183337631),(764,9297875169613139968124),(765,122408425186410819356295234),(766,12986944727639021322271),(767,9408965508355497320620),(770,554661822953488515218030117012),(771,139103724478633),(786,14130498728526183071776),(792,7969961819875954598024),(793,824242854582845526),(794,130857387475110),(795,7822243730107432730708),(796,11274821689),(800,68010121106633660036661320),(802,8523259929),(807,972894631259168916),(808,37783433390982036237852701),(810,15503630509),(811,1013428127954034847),(817,100617462063261),(819,874024055631680178739441246263),(820,14295670917),(824,15839297700),(827,1108016365720461478),(831,9445602263833748168857),(832,968374535534575763),(833,8301967182756440096913),(836,14093884498193632993367),(838,140203236368577),(839,9445872497404247711913),(845,4095636594410358423596),(846,8191345248066774179987),(847,999917878962077875),(848,74357129233564148096352388),(849,1148518522441482390),(850,9335065917328211706009),(851,7969952812676565639318),(854,200118431744044),(861,7121204408210355814535),(864,14362787959),(865,8523358261),(866,1139528367697477686),(872,123706333380724),(875,9076811514592278274183),(876,15436611648),(878,1139544860908855470),(880,869287647956377735),(881,11274756136),(884,127005875363990),(893,106115154469041),(898,126035128795207673676472356),(899,1040428282288414855),(937,711654512695975969),(938,8523849784),(940,1040449175492616361),(952,1148557006153900201),(953,1040432130579267737),(956,139103254085719),(959,74357940935341591244529847),(960,8523368657785120546951),(965,14020088505352482988085),(966,16980435108),(972,1153060608667254972),(974,12618009843414641926169),(976,69827377504311),(979,520008286142058536432497507166646136660030),(980,9335151509363249086651),(981,80273342496871),(987,1153061708313116862),(988,8486322015906839584791),(991,8486470664936548933766),(992,1139548709937578153),(1001,1103508914581086358),(1002,9298028312893338910750),(1003,12544222866021097381908),(1004,1787965337157812228),(1005,7822284264151601283133),(1006,4021867631414518071340),(1007,1144031963700273247),(1008,1842008532686258180),(1009,609136020754362200886062203014),(1010,1153061707440578750),(1011,15385147560759206117436),(1012,37782326446705681700921364),(1013,314474552673922235021151223861),(1014,3547445),(1015,12544222866021097578525),(1016,17114833084),(1017,8523284533),(1018,76170849986352927976366204),(1019,3547409),(1021,17047142519),(1022,12987079838376621506589),(1025,3449113),(1026,3514649),(1027,3547417),(1028,3547421),(1029,849265253923603832262216835094),(1030,3547423),(1031,3252517),(1033,14352044320389790793794),(1034,2832539046847017811025500864471235890003558550),(1035,14610298723676822274079),(1036,14942340130748496445506),(1037,1819512527466643500),(1038,1139544860908855464),(1039,96717644530288698296041501),(1040,633902377621617324592161013894),(1041,16913318012),(1042,1153027620096827559),(1044,140751448563901),(1045,9482495749231247368342),(1046,4612172457770383507476),(1047,1013427027301343385),(1049,3547447),(1050,80273342496809),(1051,9408947493957323702462),(1052,1071983717189468310),(1057,3547457),(1058,9076766458802244731033),(1059,1148518522441425049),(1060,1153060604975915181),(1061,7563957791726800871560),(1062,8302025742199402438809),(1063,3449161),(1064,77379554490088964776173728),(1065,138553901154377),(1066,274854729019115366590001463342),(1067,14610298737421724516418),(1068,636366469308212113727013699720),(1069,9408807852129016660127),(1070,126035018231867610875183154),(1073,287231408701640696420439924756),(1074,77077212197062438848536726),(1075,1013428126947205273),(1077,999917329071923353),(1079,314473646569853338256736239648),(1080,134156258173124),(1081,720660062951104521),(1083,756685010740740136),(1084,80273342496840),(1085,869299193498804257),(1086,954843394345042004),(1090,3514721),(1091,864771401797632064),(1093,1134987379439861884),(1094,1143994578694602878),(1095,963850593599782998),(1098,32947139699609123953328172),(1099,99517748977797),(1100,17114652870),(1101,3006791),(1102,819735405523927094),(1104,810733705034899477),(1105,83567246254104),(1106,1035908187637710950),(1107,684627416702812184),(1108,1008886589873487968),(1109,53199193175658590463164552),(1110,810728206269186100),(1111,657604719426961424),(1113,1098977826827509908),(1114,1148557007630278815),(1118,9445602263833949544608),(1119,631423777755100320911433457798),(1127,38388006850642804671242262),(1131,1148524020133838998),(1132,77078356043826441867206806),(1141,5608467797629437927477),(1146,14020097521897922011165),(1147,74357239914028594649227399),(1154,135803914592420),(1158,1148557008100057269),(1162,77077323035185857238147225),(1163,623995532798178781668895432868),(1164,7084373967159050666048),(1170,16979255381),(1173,309521886338924824917369618461),(1177,1040432131183288470),(1178,711649014467035166),(1184,1153027619761332384),(1187,6752301057431852613767),(1188,959366238379032733),(1190,140200686035104),(1192,1040455772025577641),(1193,1148557006153883817),(1194,9445872513896452366510),(1195,5172633490890096238072543470485671),(1196,1022439175633936537),(1197,115465033918161135642271766),(1198,1148555359436914878),(1199,5838905369),(1200,1148524020133961863),(1204,7896021699202881994838),(1205,140753327489135),(1211,9408663735840825090183),(1218,959370086871089305),(1225,1153051260939264175),(1229,1107986124788383891),(1230,4686035992508094652447),(1236,15436791894),(1237,117653516066873),(1240,959366238378950809),(1241,75566055071188231870718099),(1247,7895967656007152246870),(1248,9445881522746249633949),(1252,9298023803795214139540),(1253,972885831676248197),(1254,140753462108365),(1255,76167972019532010070442038),(1256,9408852910117267865652),(1257,1148557009711014095),(1260,76167787439489182427676696),(1261,1884328),(1263,1148518522240204950),(1264,100617462030484),(1265,74357424264358147099312296),(1266,7919280153),(1267,1035925232349929606),(1273,1153060607593455822),(1279,1139518469944688692),(1284,309504657153562302308401053728),(1285,140200686117036),(1289,6235720159176139391109),(1292,8523409190731657134287),(1293,106115691282591),(1298,9076811514592278274198),(1299,63475357754257671850197139),(1301,9408965504507206557855),(1302,7919542328),(1303,1107989974220185750),(1304,846776247090651269),(1305,14093884498194169839678),(1306,9445746394417000456352),(1307,12618104422856248696854),(1308,6383316631413488566420),(1309,1040437629076996246),(1310,103915996954781),(1311,127006882062502),(1312,64878971117593),(1313,5839003701),(1314,959367336615452819),(1316,3383639),(1317,3383607),(1318,9371806280889344049310),(1319,38386530966984125631946777),(1320,14093884498192760234015),(1321,3416445),(1322,9445746396616225054880),(1323,309521886338974382107604516944),(1324,9445602261084499337369),(1325,100067638255673),(1326,130857387319462),(1327,67705712652168438530211936),(1328,990910679572979859),(1329,981901280825409620),(1330,9445746397714998100125),(1331,1108020214481346758),(1332,6936696433976968110220),(1333,995397782834733202),(1334,1540282755446104086),(1335,9445687834975313141920),(1336,64878971101209),(1337,1139534415213011140),(1338,557138307605708094319627387012),(1339,105015844151461),(1340,3383679),(1341,2576175541550174941234547688718396),(1342,314474553190408551085338230815),(1343,9408654724793481027741),(1344,106114214838436),(1345,130304208502836),(1346,130306355986516),(1347,515044718533180521813973803150),(1348,106115557138606),(1349,7969862721992052097160),(1350,8389574712),(1351,1144019320927789214),(1352,73752777004220176993034388),(1353,99517614858376),(1355,1148544913673683120),(1357,1148557009576755388),(1358,7121258456903845126292),(1359,999917878961578119),(1360,314473646569911886701293961248),(1362,8264843959344669401113),(1364,4949442797771027083831316274978868),(1365,9445881510652762488991),(1366,977365238222061640),(1367,3121461),(1368,1040435979809603750),(1369,977365238222078024),(1370,7919304757),(1371,29319919496391666742583325),(1373,1148518522240098454),(1374,3416405),(1375,1148557009710751933),(1376,633901772974213054942042914868),(1377,8781690634858308878470),(1380,2352920464969264934159934936088608),(1381,14093884498194169970782),(1382,3449173),(1383,75566866777478066511241399),(1384,77380587633871624093409445),(1385,3514709),(1386,140203236311206),(1387,9445881522748867313852),(1389,64381498707634834069553192),(1390,1396151622773956646),(1392,633893310309008311800724455476),(1393,869283249036443676),(1394,9003074081739215610024),(1395,689132662241525788),(1396,135802303979668),(1397,11274756149),(1398,7822288786995836600404),(1399,64878971117621),(1400,1153027620096778400),(1401,67101249760377172994998414),(1402,689132662241689652),(1403,140754468700348),(1404,1153060608666992819),(1406,140203236516047),(1407,262470492037476332793191841836),(1410,1098981675319402643),(1411,1153027620231151785),(1412,139103388999849),(1413,53198971810221708677349513),(1414,119860593524808),(1415,711647912471830561),(1416,9445872513898734166197),(1417,1531274456545656852),(1418,9445881489758954447001),(1419,711652310518341665),(1421,1148524020133937302),(1422,855784545856987271),(1423,1022438075987951764),(1424,59848580340445931772117127),(1425,11437508280944943357974),(1426,450613),(1428,37782510954693660795731988),(1429,1098981675453816980),(1430,4362526773),(1431,12214280233),(1432,3416373),(1433,1153060606586618013),(1434,84931318742799567664070676),(1436,210474592166826171374978236436),(1437,76473561164703735578198173),(1438,1071983718196240553),(1439,64878971199541),(1440,7919378485),(1441,1139511323186667668),(1442,855784546259771542),(1443,140200551833772),(1444,6641553030194527731764),(1445,106114214822024),(1446,981897982155882520),(1447,981889732597473426),(1448,9445602264933595537587),(1449,389300641935232441916208542080267184160785),(1450,5839167544),(1451,77380587521269540660576461),(1452,9445881489758954430617),(1453,314474552378729280099683065878),(1455,1139537711398584407),(1456,1144045712428294318),(1458,1153052360450777257),(1459,8389320760),(1461,1153027620230996128),(1463,62870046294216368882516103),(1464,1153061708178972848),(1466,703187724824897537175839735820),(1467,968374537145335958),(1469,106114214838408),(1471,9445872482559699689625),(1472,309521885637763895933809172505),(1473,2535603292888287675761057946026020),(1477,1040432130579177619),(1478,869298093920936096),(1479,12986944728737324982289),(1480,7969714102104837128325),(1481,74357940935341591244529842),(1484,64878971199513),(1485,3449175),(1487,67707742059733873673289876),(1489,14020592917858611003484),(1490,7969952822025031950489),(1491,139100905971886),(1492,9408852905718818726041),(1493,8389140535),(1495,309521886338924840862301519904),(1496,309521886338924839761984585760),(1497,9297978755151536250903),(1498,4612100396326712680473),(1500,1139531116677685405),(1502,9003002018649834406021),(1503,9445872506202622533789),(1504,38388006895682650443800607),(1505,3514711),(1506,106115557081245),(1509,1153027619761160349),(1510,12027736547755672788998),(1512,824255500174696583),(1513,2352920464969264934159934936055828),(1514,1153027619626934417),(1515,140753461969069),(1517,140204578291884),(1518,2535603292888877994092713793224736),(1519,71333560125763489279221905),(1520,3121493),(1521,604183049531168873905681768468),(1522,940937193163764738970586939412),(1523,9408947493956987871391),(1524,130857387352233),(1525,1098981675453816996),(1526,9445602261084499345565),(1527,1134986279256858705),(1531,9445881521098727366875),(1535,1153027620096893088),(1536,139101174472878),(1538,633902377916774230923454840976),(1539,1153051262080098480),(1541,9371662145907978174590),(1542,864776896871931929),(1544,38388006841633956014825492),(1547,12986944728738130296861),(1548,124830114095224165166227543),(1549,2352987320683521464206593913700372),(1550,9408947493956786569375),(1552,9445881522749001547966),(1553,12618144956902162473030),(1554,6715317457704702353462),(1555,38386604776478418539880473),(1557,124259109470341),(1558,68010121088617062100770900),(1560,7969754636151019479173),(1563,77380661402821424854696095),(1564,628947897897755379059177734292),(1565,113260906021007),(1566,8523260544995784310824),(1567,140200551743647),(1568,7674606730971398152334),(1569,1139516820879040665),(1572,37783433305411991298629661),(1573,1135026966690889852),(1574,623995531359238162279860240532),(1575,4686035992510107934751),(1576,9002984003701568995476),(1579,140753461944496),(1580,113260906135695),(1581,9445602264933125587089),(1582,6715317487940734992405),(1583,9445881489759759761553),(1584,9335047910074916995096),(1588,972895730301067411),(1589,9408965501208202059959),(1590,74357239909522245437104278),(1592,124807187701924),(1593,1148518522441531542),(1594,959367338091946117),(1597,9002898420463094104198),(1598,995397782700515474),(1599,972869339471618183),(1600,73752444805181622010978437),(1601,1148524020133863584),(1603,7785160759),(1604,9445746397715736682656),(1606,9445746394417134690464),(1607,609136019573621941037767655577),(1608,999917878961954963),(1609,1108012517093875847),(1610,140754468757692),(1611,972865490711134341),(1612,12953534641),(1613,64878971199529),(1614,9445872497404247711892),(1615,6936791010669057196179),(1616,1148553159809441964),(1617,17047535742),(1618,5192923329947888899567644306800796),(1619,126455112728600),(1620,1884201),(1621,4949465081598539522601394424545431),(1622,103366240837765),(1623,9076667379610442653865),(1624,140203236270257),(1625,15839035461),(1626,631416522281496054645212233863),(1627,16913170549),(1629,1148524020133937318),(1630,124806717800596),(1631,5704712247),(1633,12214255657),(1634,1035945576267300947),(1635,968391031027835033),(1636,77380661420849018577494191),(1637,107764287611028),(1639,8523413693229625057414),(1641,9002835366219214913669),(1643,114852565098911130903347229),(1644,9298023808193663434908),(1646,972865490711117959),(1647,1107986125795221654),(1648,7121289985950399848601),(1649,1040435979809603759),(1651,12885426217),(1653,105565330546729),(1654,37782510954692559136620573),(1655,8781690619463803961513),(1657,1148524020133961878),(1658,1013416031312847008),(1660,954848893111279751),(1663,126458870366249),(1666,1135011022027219100),(1667,1540282755446382614),(1668,9445881518900173586611),(1674,98967322034233),(1675,9445881518899099844780),(1676,9298194926832661831741),(1677,1130537662727880868),(1679,855784545857036423),(1680,7896021713497137275014),(1681,14093884498192089202719),(1683,8523776056),(1684,9445746397716005191887),(1686,7969862721992052097172),(1687,869295345141883030),(1689,6752319063033396625460),(1690,9445881510650615038121),(1691,54709649410832983379918876),(1692,96768366002309),(1693,140203236188329),(1696,106390158035979087915786269),(1697,1098981675319574661),(1698,64079746868077093224218708),(1701,8301827550826086908040),(1702,314474553264218049228617269280),(1703,100617461899397),(1705,17047535735),(1706,2576153251072795879983591515750420),(1707,19275672131033363205785930835484155924),(1708,9445872497403442348204),(1709,1098994319703179412),(1712,77380661434362020106969276),(1713,981897982156210240),(1714,240186060320566859056284057629),(1715,1144034165945630846),(1716,981897982156128310),(1717,6383334645262242160775),(1720,5756032705080064180249),(1721,1035947774888738918),(1723,67103352950438941372235908),(1725,1099002568120762517),(1726,1148557008100319422),(1727,1139542110049312935),(1728,1148539963723669685),(1729,9445881522746920722591),(1730,1153061707843240112),(1731,1139516820879220900),(1732,9445881489759759950000),(1733,1157525168114368566),(1734,9445746381771072995481),(1737,7969817686545936883848),(1740,108312969494662),(1741,96718677547955176494858271),(1742,106390084249006641368277023),(1743,968378385771700374),(1744,12986944727637813633041),(1745,105565196328985),(1746,5111771402567281864138860839272596),(1747,1108012515215138985),(1752,1148524020670898357),(1753,127008761110703),(1754,140204712566957),(1755,981902380337037398),(1756,815244452427931781),(1757,7785087031),(1760,7121294493398921978023),(1761,959372835784401053),(1763,117661570228361),(1764,1108016365720846471),(1766,106115422920873),(1767,9445872513900344737965),(1768,38388006895679902000422967),(1769,972865490711109768),(1770,1130538762374013126),(1771,77380661402830224773333190),(1773,7919296565),(1774,9297978721614351212598),(1775,959366236432547868),(1776,77379074744117759553290256),(1777,6752269527285920596103),(1778,981897982156111924),(1780,287231409033736142291944603668),(1782,116561924366501),(1784,7674633752569565028492),(1786,9076901588234025877654),(1788,8301994206003068993669),(1789,1107989974488637606),(1790,7969952794534355206277),(1791,9445881521099197178046),(1792,139103322087600),(1794,116561924366485),(1795,14020088513050138124341),(1797,134156258132005),(1798,11275132968),(1799,9003074081739215569064),(1800,5903665252851260653701),(1801,292183169117068167445876023318),(1802,29319845718422571293335581),(1804,130857387475127),(1807,12986944728738130567197),(1808,8389066807),(1809,9335065917328211574932),(1810,130857387352239),(1812,1139534415213011077),(1813,8389058585),(1816,15100870713),(1817,126455112081448),(1818,37782510914146418796437524),(1820,134155586609321),(1821,15347983837391013478448),(1823,968391028141875336),(1824,9335178530960543547549),(1825,13154754729),(1826,64080595598463314714460313),(1827,7969961814378463568008),(1828,4686035998005518393373),(1829,103366241099924),(1830,12987079838376689066064),(1833,855784546259615879),(1834,11006746693),(1835,140751448678576),(1836,1153061709118496990),(1838,1108012517094187174),(1839,50780529785106249844572200),(1840,981897982156013608),(1841,972864940955279495),(1843,1720444885033402462),(1847,58337607564904026292297864),(1848,9076770979996205965462),(1849,8302007716801951219860),(1850,968378385771577497),(1851,135802303979684),(1852,6235715653377287422097),(1853,9002984002601856114836),(1854,9076770979996205637767),(1855,9335065917328211648672),(1856,9076798002144061571207),(1857,126457663250599),(1858,4612122914324849532953),(1859,77380661420849020724936863),(1861,1153060609606656157),(1863,1040455223410417817),(1864,7969714099905612619911),(1866,77077249176143169047486504),(1867,69826773442585),(1868,554661822953380429376729022609),(1869,100065759207481),(1870,762606125446892033885715275796),(1871,15237542063728738361366),(1872,127006747828393),(1874,8255356984),(1876,103366375415977),(1877,105015642783903),(1879,77380661420849020725223623),(1882,981897982155915292),(1883,6678405983748827086872),(1884,12986944719391476154397),(1886,106115691372716),(1887,62870599701049876713406600),(1889,1040440377856041110),(1890,1040435979809603753),(1891,1108010315655078054),(1895,119861063303365),(1896,1040432131384664214),(1897,8264965591174996852832),(1898,6235688627930359971912),(1899,824254950418931862),(1900,8302039248048468779060),(1901,9335065932173363380383),(1902,123708011634845),(1903,9445602261084029583517),(1904,9445602261084029558937),(1905,8302007711304795758740),(1906,631406548532830796058300022920),(1907,314474553190431071832119697437),(1908,76775866442592144233513108),(1909,9076667382909313130665),(1910,7822243731756700311687),(1911,604172774658078561908974387348),(1912,1040449173949063318),(1916,139104999973084),(1919,9335065917328211648665),(1921,9297920205609078169724),(1922,9003029038047501254788),(1923,815247201072816281),(1925,9002826355171669549204),(1926,9076838540036319576233),(1928,9445746381770603176093),(1929,8265145769249046364316),(1930,140203236188335),(1934,15532680978203457241156),(1935,9076694401208206639236),(1937,1035927981732978822),(1938,9297983259302731743356),(1941,131406002446473),(1943,824242854582845512),(1946,139103322210468),(1947,8523220015354763010198),(1950,1153060607593136285),(1951,1130507972356915350),(1953,9335151509363719110844),(1954,9445881522749001294014),(1955,5192905994554511962466671706652840),(1956,62870636653088118829883534),(1958,16980394148),(1959,127007955804329),(1963,29319661241974634808860701),(1964,92366896529448),(1966,8523265059048020844708),(1969,63777513332789),(1970,67103463518288104782012566),(1971,76473561164703736450613405),(1972,702645111263600673),(1973,77379554490089513994674333),(1974,6715317451105015078933),(1975,810733700538499093),(1976,126458870956128),(1977,65894058146376852752597022),(1979,116562259910788),(1981,15033172009),(1982,15033761888),(1983,124807321936022),(1986,1139534415614607388),(1990,140204712976553),(1991,63777513414681),(1992,103367511508608379687460946),(1994,15436513332),(1995,47834460594201),(1997,9335047913926496157736),(2007,127007888580741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2604076 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18405e8da311e5 0x24647784061893e 0x266436c877304a2 0x38c42b289810706) (w 0x26f205ec49f00c2 0x1d044da8691122e 0x24942a180bd049e 0x390a05ec49f1c62)) (q (w 0x16a119c24b1c8a 0x1d647ca83831d7a 0x146c2908233054a 0x117422f88290746) (w 0x38c411687cf0626 0x94c3e78a6e84a7 0x18405e8e31045a 0x1865aa85430aca))) (q (q (w 0x2f648380df1329 0x1e2c38286a90289 0xef452984730a8a 0xfb415e81be828b) (w 0x37347ae4027804e 0x94e33280c9049e 0x3b121b5c7551329 0x11b444c43ed9d7a)) (q (w 0x359c007800d0012 0x1a1c16a827488d3 0x1dec5fb449f8dda 0x18547b545418f86) (w 0x1a4c50e45458b9e 0x1c167c88aca8c17 0x37ea384cb471a2d 0x278405e4767968e)))) (q (q (q (w 0x1d7c38440bd819a 0x369c3878f0a8e13 0x1a1a3c5c76312a2 0x1d6c38e8bdb05aa) (w 0x146c290846885ab 0x1e7c363854117ae 0x9414a44698f86 0x92c37985210906)) (q (w 0x276c18486b31c86 0x2c32234c7c308d2 0x248a241cd730d22 0x227e48d885f8d22) (w 0x1d04750824f1e09 0x1a5c4bd49038cca 0x261a4a5c9f5122f 0x258a4a7c99f002e))) (q (q (w 0x253c34b8965002e 0x9436f829492a3 0x93c48185a70cde 0x94c33287411d42) (w 0x1b7e14d8cd88b4f 0x11b423780971139 0x240e75e8376812f 0x25e64db80611371)) (q (w 0xd2a4c7caeb0561 0x346c1fc49d581f6 0x277639c87cb0d5e 0x28863ae86191d01) (w 0x288e2e585d71619 0x7dc1fd86250155 0x3c607881d08c4b 0x9641278f77093d))))) (q (q (q (q (w 0x21c40b786650ec2 0x10453a41d18e82 0x163410a8c9702fa 0x27f210ac13510ce) (w 0x269a24fc9250006 0x127c50348678eca 0x12e40cc87e2893f 0x32a523c71f0e2a)) (q (w 0x19ca0c7c18f025e 0x1cfc1288481163e 0x29d671c82a494df 0x118a54acf7f168a) (w 0xcac53a4a998292 0xe441584a758e4a 0x178c2e884829547 0x1f2c37584ff13e6))) (q (q (w 0x276c18986af02ee 0x25ec001896e8907 0x27ce1048f6489ff 0x2a9e50080611419) (w 0x214255cc58f0b1a 0xec417f48518c2a 0x2b1654f8d768763 0x62e0c585cf0b61)) (q (w 0x26522d8c24f1501 0x1152563c731049e 0x1f560f081ed0faa 0x7b44a18d391e49) (w 0x2b661308d2f0626 0x3c0c1668475154d 0x1b8a23acab902d2 0x1cbc3b4839b017a)))) (q (q (q (w 0xd644d681510e96 0x2a9e1ec8ea8817b 0xe543718927132a 0x2d544e185bb0736) (w 0x26b405e8f971bd2 0x2854296860106b2 0xc0a05ec72f00c2 0x26b44e189950ebe)) (q (w 0xe341cc83950dc6 0x28a456fcb550736 0x1cbc69340bd817a 0x2b7e56f8a2915f7) (w 0x1b8c3ea8ad91789 0x239418b8adf0736 0x249c10289c30406 0xd644d680bd03f2))) (q (q (w 0x1e2a05ec061142a 0x36e407b83251e3e 0x35045218927132a 0x30641348b8b10fe) (w 0x18450a80bd120e 0x18e469342038ec6 0x80e514872f0406 0x654127835f1115)) (q (w 0x25ec52189951a9e 0x241c1018a1d0d26 0x321c4d64203817a 0x25ea101c72f0406) (w 0xe0c1c5899504a6 0xd664d6882315f6 0x26546f480cd13c1 0x1e2e2dd8ab703d2)))))) (q (q (q (q (q (w 0x249c3c58a591285 0x349a3eac3131dc2 0x1fd63fa899515d6 0x1f544bd8693143a) (w 0x150c10189c306b2 0x2f4483872f0a5a 0x18450a8a290c02 0x1cbc2a187f48407)) (q (w 0x18410187d11452 0xd664bd8693143a 0xd644d6838b1a4d 0xd66514872f12f6) (w 0x14b44a1878b1765 0x285451486010e5e 0x27d23c5c35900c2 0x2af44408e4d094a))) (q (q (w 0x1e2c30280cd0fae 0x15946118a370226 0x18043a5852d0a86 0x241c10187d11452) (w 0x285449385bb017a 0x934035478b80c2 0x2e7c4a188e50bf2 0x3340f081e903fa)) (q (w 0x1fbc3eb8c17132a 0x21b45248abd10fe 0x150c2b289270f16 0x285451486010a5a) (w 0x18410187d106b2 0x2652035c0bd120e 0x4cc54e89ad0706 0x222c78184be8bf3)))) (q (q (q (w 0x392a25fc44b025a 0x26b42b1899507b2 0x2e7c2fc8943097e 0xd6418985430aca) (w 0x80c3e8806b043e 0x21d441980bd120e 0x28a43a5872f0ed2 0xe0c4d644bf80c2)) (q (w 0x222c4ca829304ce 0x3d407480f71e06 0x1d2c3978769097e 0x80c3e883590626) (w 0x1ac05e890700c2 0xb947378bb2897f 0x3c0c445829304ce 0x44c5098b9f01d2))) (q (q (w 0x1ac10f84bf146e 0x80c3e883590626 0x150c2b28a290c02 0x241c3a58061142a) (w 0x3d8c4d6406b817a 0x3ac7818a928407 0x241c3978203132a 0xc4c4e14203817a)) (q (w 0x1cbc4d68203190e 0x3ec075888a8407 0xad414442e592ee 0x222c4e7835f17a2) (w 0x1dcc411435986ae 0x250a1acc3590056 0x3a455d89271eae 0x26541ac812d065a))))) (q (q (q (q (w 0x2854296820305ca 0x1ac05e890700c2 0xb960e689c28407 0x270c1728b4113b1) (w 0x1ac3cf80bd0e96 0x341441240bd8406 0x34d43598a0a8407 0xb9618987c516e2)) (q (w 0x1ae03580bd1046 0x252a05ec6390ed1 0x189c3da406b80d6 0x4b44e743598ef6) (w 0xd5c774835f99a6 0xd7e1af89ac897f 0x27242ce847508ed 0x39ca2b1c06b1402))) (q (q (w 0x158c4e4859d1572 0xb9a2b1c06b1402 0x11e1388635008e 0x17e62a787271901) (w 0x3612313c5631295 0x4bc44546398f8a 0x172c426478b8272 0x2a4431347b58a6e)) (q (w 0x28342c780ff0e86 0x27223e8ca150996 0x11d40bf47d5845a 0x176c4a587d502f2) (w 0x3fc50a858f0fa2 0x5fc1668f0288eb 0x27d23e8c94b01fe 0x3c0c0bd47d58d2e)))) (q (q (q (w 0x1f5e4a580ff059a 0x1d0c07f835f1295 0x12043c5435f8fae 0x2fbc323478b998e) (w 0x158c10e831f10fe 0xe1c3c58a0d0c06 0x1f443eb81e101fe 0x18f44a5859d1386)) (q (w 0xc7e1af894308ea 0x3fc09a86271419 0xd7e3e8831f0412 0x3fc2a780231ab5) (w 0x3fc31345638e86 0x1f4418f82090f17 0x5ec4e58ac48faf 0x167c2c18cc706be))) (q (q (w 0x11d431e85351b4a 0x1f4418f820901fe 0x1f5c50684cb0e86 0x162c3c58a0c863f) (w 0x19a4063435f863e 0x208c332836106a2 0x3c2c14d85af158e 0x3fc1c3835f1296)) (q (w 0xc7c2c58a0d0e86 0x270c2ce8916818f 0x27d423a863d018e 0x3fc25f894a818f) (w 0xd7e06389ad0e86 0x26b41af87631045 0x338c429435f818e 0x27d44a4835f168e))))))) (q (q (q (q (q (q (w 0x31c4d683251166 0x2834313874301fe 0x31e07f831f0b16 0x208a044c72f0111) (w 0x2dda063c0c70b4e 0x31c4a5431f864a 0x1bd4300856c818f 0x5c503435f8df2)) (q (w 0x11d61348b7a86c3 0x1f0c51a89d10025 0x13163a884c4897f 0x96a23ec47d0ab5) (w 0x1c441d8425b861e 0x1ccc2e2843a861f 0x10ee3968f8e8763 0x3b1468f8725199d))) (q (q (w 0x26542b28b671a2a 0x5322adc92f16be 0x1c9419683751926 0x3454762826908ea) (w 0xfcc2ad81c116ce 0x10ec4c085650ec6 0x5360a88b5f132a 0x13d401a84a5091d)) (q (w 0xd608e81c90f3a 0x72649784170ab5 0x2e6c4428647006a 0x231c46188c5101a) (w 0x16d42de814d0f4a 0x18043b687470cf2 0x2d7c4ca843b1302 0x2d9a01ac99102a2)))) (q (q (q (w 0xd432182d31a2a 0x18040a88b5f132a 0x53639f816e806b 0x260401a81ed0391) (w 0x5445af89950876 0x397453a4035932e 0x92c39f866507da 0x1d8c3aa8da31502)) (q (w 0x5445af899504d2 0x265416f80611312 0xd44c6815116be 0x125c7614035932e) (w 0x146469c88ad0292 0x26520e4c2690626 0xeb43aa87290e72 0x14f40a0832d06fe))) (q (q (w 0x94412588ad054a 0xb7e3898a7485a7 0x3974169878d06d5 0x7246d186650142) (w 0xd44c5876304d2 0xd5c4a84035932e 0x28201ac0350143 0x94469941c984f6)) (q (w 0x258c01a88ef0ee6 0x1ba453a40358392 0x258c01a87d31266 0x2b3a01acd3b0392) (w 0x2820e4c2a517b6 0xa41644035806a 0x2863598e430496 0x3e52169c5110c8d))))) (q (q (q (q (w 0x1acc3764035806a 0x18fc269878486ff 0xb7c1bc43ad8b7a 0x18245c743ed9a5e) (w 0x84c114892f11a6 0x123e6dd897e8877 0x349a269c3af1a4d 0xfc227ac0c30a66)) (q (w 0x379411983a713e6 0x17ec2fb84cd03b2 0x264434d881b1596 0x11544c6874d1306) (w 0x2dac3e589950626 0x260427983af0426 0x156e01a897f070e 0x1afc2b6c6b10dd9))) (q (q (w 0x17dc09f8e670a4a 0xe9c0ea81d90136 0x156c1538f0d0542 0x22e453c8885047a) (w 0x26543b687891162 0x199422a87cb076a 0xc4c5b5876105f6 0x261c4c68f950d22)) (q (w 0x13cc19780c30a66 0x4d4203840307e6 0x2604204892f0426 0x13d41d7897f070e) (w 0x111c72b409b806a 0x8cc01484dd0592 0xc4c359824b1c86 0x234c0f08c40827f)))) (q (q (q (w 0x274287886f0a2e 0x24bc15086091782 0x1d3409f8a1b1e1a 0x261c4c6803512fe) (w 0x1db433284f3065e 0x12ac43d87e6813b 0x18245e088c110de 0x43a11ec76d14a2)) (q (w 0x39e45e282950056 0x1a1c61d826500de 0x17dc35f81dd03b2 0x22c453c8a330f46) (w 0x84c22a83b50f12 0x27411e892f026a 0x261c4c6874d0eda 0xebc06185331312))) (q (q (w 0xe1c4c083130136 0x13cc01a897f09ea 0x3e5433282fb0ec2 0x27fc26e81768137) (w 0x26c4ca8a83091a 0x13d41c389810d22 0x261c279803512fe 0x3d9c786409b8186)) (q (w 0x1ce43b086650c0e 0x24444ca8f951506 0x26c2d985b90b76 0x263427980c31312) (w 0x38841ae856a8137 0x16d45d1409d9736 0x1a2435f88550dda 0x101c04e88b71186)))))) (q (q (q (q (q (w 0x43e3b6872d0c02 0x3b40ba88850875 0x1bc2b588ad0226 0x23141d78b9b0e0e) (w 0x43c1368b671186 0x144c28884a511a6 0x260c4c8850f0a2e 0x2eac4c083130c02)) (q (w 0x37444c48faf0d22 0x26c4c5843f132a 0x261c4c6803512fe 0x15aa087cf9509e6) (w 0x21720bbc4b110e6 0xa9211ec35b0ace 0xb2c0b6871b031a 0x97412f8b7b0d16))) (q (q (w 0x204411e8a6d06d2 0x121c24582371032 0x15742398177090a 0x3b429c85611222) (w 0x22b42d985b50b82 0x10ec19783ad1c9a 0x294c5cd884f110a 0x230c46283af1066)) (q (w 0x9b45b388c71182 0x9ec3a689831322 0x26043b6872d0c02 0x38e47d786911756) (w 0x1cfc2798f950cca 0xd44bf8dd11312 0x262c21f8995130e 0x5de087898d0136)))) (q (q (q (w 0x1fe43f080e50039 0x12dc2e082af0566 0x1e243c3805f1026 0x29e45298885075a) (w 0x260c4c888c1118a 0x1db4396803512fe 0x16f43558a56803b 0x7434488550d36)) (q (w 0x1cb430089831322 0x25fc20384030eda 0x199c31f401d806a 0x2cc00e85b50a62) (w 0x338419783b5115a 0x1db4300838d075e 0x1a445d589810626 0x3e543328e391f5e))) (q (q (w 0x37444c4873f09e6 0x43c4c6843f132a 0x25fc0bb8409125e 0x262c2458487006a) (w 0x261c25484a10136 0x10fc4ca872d1a4e 0x1d645e2401d8136 0x13b4269831319c2)) (q (w 0x16d42e088551222 0x230c72683ad0d12 0x7404e88b71106 0x5dc2048407125e) (w 0x1cfc3328e39021e 0x26244c08f950d22 0x1cb43b68dd11756 0x262c21f8601132a))))) (q (q (q (q (w 0x260c4c889870136 0x13cc4c6803512fe 0x265452d8e20803b 0x3e541728f8d1302) (w 0x265c279803512fe 0x14cc247401d803a 0x742c784be80bf 0x18642c680128137)) (q (w 0x26c4c480611316 0x2b0204dc01d0f86 0x7421f87c90b1a 0x2624030898a813b) (w 0x2ce00e858f0b1a 0x9e2072ce2112fd 0x296c02f410f807e 0x17e4c080c3006a))) (q (q (w 0x296c21f80e51329 0x17e4c0805f006a 0x395a072c4690a01 0xe3420841778a42) (w 0xd9a0c6c03512fe 0x5dc0c680c3084a 0x3e5434b89630626 0x7402f87cf130e)) (q (w 0x30e01a897f071a 0x26c4cb809d06d5 0x18f402f84371692 0x5de06188ef003a) (w 0x3b6421a87591f29 0x2b843308a550a42 0x230452987890b66 0xfcc1d183b50f4a)))) (q (q (q (w 0x38c41898b6b08be 0x17dc396876d02ee 0x2740098997132a 0x23bc5a480b30136) (w 0x17c21b87cf0186 0x18f401a897f0e9a 0x26fc14a4013803a 0x761898195049e)) (q (w 0x1bc4354850f0a55 0xed454486cf0dd6 0x18cc51740358f8a 0x1d241b0405f9a9e) (w 0x3a94437409b8d82 0x2ce30e8c88813b 0x146c3db840d0ddd 0x17746db861d0d9a))) (q (q (w 0x3be435783f90b9a 0x253400940c38eea 0x6361e3819682ef 0x1d6c363866504e9) (w 0x117437d8c8e832f 0x8f63098914846f 0x4a12eca890025 0x18746db427587b6)) (q (w 0xb3444542af8c26 0x19a42d88295007e 0xace001824f0626 0xb3636b88f70019) (w 0x10e2172c7c916ad 0x27aa197c7110e32 0x3a7c3ff435b8006 0x16a46b1435d8e9a)))))))) (q (q (q (q (q (q (q (w 0x4e428643618e7e 0x5b40b485f886cf 0xc944d843698e86 0x1fbc3818bb086d7) (w 0x220455e8733078e 0x28021d7c5b90c92 0x117a201ca0d00d6 0x1522203c3db00ee)) (q (w 0x1db453d44118b72 0x10ee06f8e34884b 0x3d1a13cc2db04f1 0x2ca216dc4190356) (w 0x18540c5443f8c02 0x121e1c18b668317 0x2d9a245c38d0ea9 0x31ec628448d8716))) (q (q (w 0x2f6c1d9448f8e86 0x12860d482a51416 0x12c67548dc10b61 0x182455b86ff1569) (w 0x76428581d4896f 0x12fe30c870883b3 0x367c1ba82030b31 0x3d1a101cebd0eca)) (q (w 0x1d2450344d396a2 0x1f9400444f38e96 0x13d63e78419094e 0x142e50780611405) (w 0x143648f80611239 0x14466db806114c5 0x144e01f803d06e9 0x14c6503806113f9)))) (q (q (q (w 0x395a299cd810025 0x14843e789db0626 0x156e349896c8a93 0x1f3c32e80b50c75) (w 0x175c29084bd0972 0x27d439686d08acf 0x9a45854583803e 0x160c1898ef108ea)) (q (w 0x159c116822f0b4f 0x15264f5874b0a92 0x18842b3c75513ed 0xd1410d8e310cba) (w 0x7c4fa87cf0a92 0x160a1a2c5d70a42 0x15264f5874b1de2 0x31d400983c7184d))) (q (q (w 0x6144fb854913b6 0x246c00f89f509ea 0x23e410d8937044e 0x27da0c2c9eb045a) (w 0xf1c61382df1636 0x3af458344f59a5e 0xc943a1841f1512 0x13d669784f50026)) (q (w 0x3af414383730b61 0xa1e1928743083e 0x21e425387e5001d 0x309c133836d13ee) (w 0xa1c00983c7066e 0x1f3c4ed831309ea 0x23e408e801f13ea 0x246c49b81850b4e))))) (q (q (q (q (w 0x8b4113821b045e 0x4764f5874b03c2 0x117454082bd1d79 0x6161898af104d2) (w 0x2c32143c4190acd 0xaf63e784a70fca 0x23e41ca82870ace 0x2504009801f13ea)) (q (w 0xa1e3e78345023a 0xcde38587171c1d 0x90404282ed0145 0x21e4033896d1c62) (w 0x5e402880cd01da 0x44c0928c9702fa 0x236c28781e516a6 0x1fb43fb822b0cc2))) (q (q (w 0x231c2d985c7101a 0x27dc3068a3314fa 0x105c20c82a7126e 0x27c44e383f31d7a) (w 0x1d2c00f89f50e5a 0x150c55689410026 0xed476e891b0c7a 0x2ef2028c7cf17fe)) (q (w 0x1664797857b14ce 0x1b9c29b8337046e 0x198432d8b0d0dca 0x18f42a18aad07d6) (w 0x7c76e8bff1a0a 0x11741868b6b1282 0x38644ed40a38f9e 0x146c32f85090a06)))) (q (q (q (w 0x1445b580a31446 0xd1408e8287155a 0x150c3e7863d13d6 0x21e439f8bbc80a3) (w 0x288c58686111922 0x14d42c48765059a 0x14145b289da8147 0x146c30b8a1905ae)) (q (w 0x14d42c487650146 0x12f432040a38f9e 0x162429a80a30972 0x18642b7405180a2) (w 0x1a4c4fb89ef0832 0x27d44b68e310eaa 0x28e03089eb003e 0x1c7c0cc82f30af9))) (q (q (w 0x18646358c910ade 0x4a08ec7650832 0x1d1c7758a8d072a 0x4c1ca82b0824b) (w 0x115c0508ebc8333 0x1f3c0518313024a 0x4744fb88f90eca 0x27d44f4806113d6)) (q (w 0x299415e40a1803e 0x89c3e784190c32 0x1f3c7888e310ace 0x1844f5801f13ea) (w 0x27d2051c05113d2 0x4764f4801f131e 0x33d43268d810acd 0x27d4718811d0026)))))) (q (q (q (q (q (w 0xc0a050c0a1003e 0x18408ec9eb0eca 0x28c48d80a10332 0x27a400f89f511f2) (w 0xb1460340a180a2 0x28941018b0d061a 0x4ec2c68c8d17fe 0x1d94050822d1dba)) (q (w 0x1444f4806113d6 0x31a050c01f0f9e 0x3347b7876d01ce 0x1d1c3048d5510de) (w 0x7841f9841913ee 0x19fc22f8457126e 0x28e48d85bb0e5e 0x1bcc72184dd0465))) (q (q (w 0xb144fa8013131e 0xc3405183df07ae 0x27da051c91b0a86 0x24dc0b486090512) (w 0x784109829519da 0xcfc1898b6b047e 0x16ec0098f6f131e 0x39e0518ebd1236)) (q (w 0x24dc08a803513ed 0x25040f08213089e 0x246c2dd872f01ce 0x2bac25b4035876a) (w 0x4ec55f8d2f13ee 0x4c4f589370eca 0xf6c4928c431802 0xd648d803513ea)))) (q (q (q (w 0x3af401a8b0713b5 0x14b470940358146 0x4cc4f589370e96 0x39e2dd81130276) (w 0x4961ab898f129d 0x3b0c225806d08d9 0x27d40928b8b08ea 0x246c51d80a30f96)) (q (w 0x150c09f83788147 0xb7c3b28d2f0b32 0x49605189db1a5e 0x16dc3f78be111e9) (w 0x4944f5852d13b6 0x1f2c3e289f513ee 0x246c07380a3006a 0x21e40748b9e806b))) (q (q (w 0x276c2258c311e5e 0x28e10f85430b22 0x2f142cc813f08a9 0x276c10f83131a5e) (w 0x150c05187650276 0x27b401a821f1796 0x254457587548147 0x2f2c3e289f706ae)) (q (w 0xd410f840513ea 0x39e05080a313da 0x112c5c58ed508e9 0x2f2c05180e7024b) (w 0x2844f68035043e 0x28e0928184806b 0x2bac202856713e9 0x170477340e78146))))) (q (q (q (q (w 0x246c49b83b5024b 0xc946e185a1130a 0x2844f680e70026 0x1cb43b1803513d2) (w 0x1f144fb840513ea 0x2bac0d5856681cf 0x28c07389410026 0x27d2051c40513ea)) (q (w 0xfcc22285c31b9e 0x16141ba87210e26 0x3cbc43c8a3b04e6 0x24dc304821f1236) (w 0x153c0bd40e78426 0xd6c2c585350276 0x27d20b4c0fd0e76 0x5a60b481859c92))) (q (q (w 0x21e407382731055 0x24dc3a381691e5e 0x39e10f891b0426 0x39e07381ab13ed) (w 0x2614544844519c5 0x170c4fa4199864a 0xfcc1ad84d50fbe 0x2c6c1bc8e3f13ee)) (q (w 0xcb40968b8b00e6 0x4c07380070016 0x87c114891b0332 0x27b43b180a30426) (w 0x28e01a89e90142 0x14d409d881510d5 0xd6c36e87650b16 0x18242e189f50e76)))) (q (q (q (w 0xfcc20c841513ee 0x246c109893713da 0x2c744ed40e7843e 0x3cbc1bc832d10f2) (w 0x246c109893702d2 0xd6c0c24169843e 0x84c49b81690eca 0xfb20b4c21f1236)) (q (w 0x1c0c4ed8e130226 0x1d244f586031892 0x235a0c2c5c113de 0x14d409d87bf1cfa) (w 0x27d20ccc75f0b16 0x1d7c0cc835b030a 0x27b4073816913ee 0x84c49b89ef0e92))) (q (q (w 0x276a073c21f1236 0x39c0b4c0130b3a 0x5a44f440e793d2 0x61605189da82d3) (w 0xf345378f2f1529 0x16cc2e0891b01f2 0x3f404141998e7e 0x10c13e806f0aaa)) (q (w 0x246c0ec81d503fa 0x2a5449b8bc5074e 0x44c0e186b11a5e 0x143c2b586ed06fe) (w 0x9b472686bf0cf6 0x292453c88850d12 0x1e2406e88b11172 0x27ac300873f0332))))))) (q (q (q (q (q (q (w 0x115458e83b50f7e 0xc4c39689ef06ae 0x27d464189f70eda 0xee457f4043880a) (w 0x16d4042c085112a 0x26cc32181c709da 0x32c2a881f10302 0x1ec43c86a711b6)) (q (w 0xa5401284e506da 0x1c743918a810592 0x38e41258e430d66 0x1efc088873f14ea) (w 0x294c4428de3075a 0x231407c83dd101a 0x1e9448d88c71182 0xa9c49b86090b86))) (q (q (w 0xfcc75e8417082a 0x320c4fb876d0086 0x1cb40b481850626 0x1d24073840513ea) (w 0xd44f480a313de 0x2844f689f1138e 0x27946e18012806b 0x16e42e089e91236)) (q (w 0x7b41f9876d10de 0x1d1c20b89370c12 0x4a021c41913ee 0xe543b580a392aa) (w 0x1e642d9809d10de 0x27d43e586b707be 0x7b430487470086 0x106420a893713ee)))) (q (q (q (w 0xfcc2078ebd082e 0x25b400a80128087 0x120a00ac39b072a 0x1cbc00989e9002e) (w 0x543a38d27156a 0x156c4f7401591f2 0x544fb833d0ee2 0x5647c89ed0086)) (q (w 0x1d244fb81ab13dd 0x23e41ca8ab50e8e 0x276c3328db2813b 0x4463e2856681cf) (w 0x2e0204ec0350139 0xe544f287010dfa 0x1d7c3e282da82d3 0x25b41cd875513ee))) (q (q (w 0x61619283d9154e 0x115c77580e71511 0x33cc0e78231062e 0x1d7c3e2894d1b02) (w 0x3741da8ea881cf 0x25b408e80130e5a 0x39c4fb87550736 0x61448d81f90b82)) (q (w 0x544fa809d0026 0x27b401a88f90086 0x1a4c48740158142 0xacc4a540359246) (w 0x241a021ca0d0806 0x170448e409d818e 0x32c44f340e78b72 0x281208ec457160e))))) (q (q (q (q (w 0xb1416341858ef2 0x24a0ccca390cde 0x70e30387c10476 0xcca0e7c9251409) (w 0x29ac0dc41d983fa 0x177c2e780088407 0x8c632889128457 0x8ce48e81011a89)) (q (w 0x1ac399852d0821 0x3cc1a94237924a 0xd8c23e42418652 0x73c4fd427d8012) (w 0xa1e2478012839f 0xa2662f8db118b5 0x2b92106c2110419 0xd0c3cd42118576))) (q (q (w 0x1ddc2e88537044a 0xace0ff8862844b 0x23e047842d03b5 0x20a0edc00908dd) (w 0x20e05780a90572 0x2a64db89251371 0x382a0edc00d03b5 0x1cd45ee8a090d52)) (q (w 0x3abc18742b9877a 0x189215dc70d05fe 0x8842f942bd870a 0x130c25c86590cbe) (w 0xb160fb8d708443 0x1d3c5248a790e09 0xb5e1ec8012858f 0x156216dc6231cc1)))) (q (q (q (w 0x1b8c71042df9d9e 0xbce3718a8c85db 0x25ea17fc1351a59 0x388439589db0486) (w 0x25f43a686e30ed2 0x25940d589da8487 0x2d9c39784fe8607 0xc3e3a586e30ed2)) (q (w 0x4a19bc62f1d29 0x90c18143439a86 0x1b8c3aa424392fa 0xbec4ed43038486) (w 0xdce11d881c868b 0xb6a1bfc10315b5 0x1d740c985a50b46 0x416082801285b7))) (q (q (w 0x21c2172c52105c9 0xe9e39f86af1d9e 0x8d636782350f65 0x1fa207bc0f70025) (w 0x6a40ee43ad877a 0x188c04c41a983be 0xca400940998986 0x1dbc2da8bae83bb)) (q (w 0xee639f85a88653 0x10c21e6c7471eb1 0x299453143d98f96 0x1f46f883d487b7) (w 0x3b6c2a28a631666 0x3e1410c85270f92 0x148c61642198342 0xf7e4f288fa87ab)))))) (q (q (q (q (q (w 0x2f921f5c69113f9 0xfb639988691176 0x4a1f1c3e30025 0xd340094247848e) (w 0xd461a88012869b 0x4a1bec37d0025 0xd3c0094411945e 0xf2e1e58012869f)) (q (w 0x4a1ebc3d70025 0xd4c00940ff81fe 0xd2e1a5801286a7 0x4a216ca310025) (w 0x3bc00941018202 0x3ae075801281df 0x4a079c0f30025 0x41c00940fb81f6))) (q (q (w 0x10c639e8012820f 0x4a225c7430025 0x934009444f8e82 0xc961928012849b) (w 0x4a1f8c33107e1 0xf440094327864e 0xf4e1e9801287a3 0x4a127c24f0025)) (q (w 0x964009425584aa 0xd1e1a3801284b3 0x4a1f3c3e70025 0x2fac00944759686) (w 0x123e51e801288fb 0x4a253ccf30025 0x211c00944b7995a 0x13b65d2801289cb)))) (q (q (q (w 0x4a27accc70025 0x22cc00944ff9092 0x153e62680128a93 0x4a2a8cba70025) (w 0xdc400945559872 0x1566639801286e3 0x4a2adccdf0025 0x316c00945679902)) (q (w 0x15ee63880128adf 0x4a2c1ccbd0025 0x361c00945a19a42 0x16a648680128b4f) (w 0x4a2d8cdb50025 0x2cac00945b7916a 0x173e6bf80128b8f 0x4a2efc9490025))) (q (q (w 0x378400945f39bbe 0x180e5ea80128bf3 0x4a303c6630025 0x2c44009460d9c96) (w 0x185644b80128c27 0x4a1a4c3490025 0x278400946259362 0x5960b280128c4f)) (q (w 0x4a265c4cb0025 0x16740094195832a 0x110e22180128b3b 0x4321f2c3e50025) (w 0x31d4009410d8662 0x18ee73b80128c5f 0x4a320cd4f0025 0x574009464d8d4a))))) (q (q (q (q (w 0x196e351801282bb 0x4a32ecee90025 0xcc4450465f9dd6 0x198e75b80128cc3) (w 0x4a333ced10025 0x29fc009467f9996 0x1a6e77780128d13 0x4a351cc9f0025)) (q (w 0x39fc00946a59d52 0x1b4671180128d57 0x4a372ccf50025 0x34dc00944298852) (w 0xbde17b80128dcf 0x4a374cc9d0025 0x254c00946f595d2 0x1c0e77f80128df7))) (q (q (w 0x4a382cf070025 0x2c140094707920a 0xf261e480128e57 0x4a0d3c1a70025) (w 0x2614009473d9612 0x1a3e34780128e83 0x4a3a1cd590025 0x38c009441f883e)) (q (w 0x1256198849481c7 0x4a334c6690025 0xcc408443418682 0xc6618c80128213) (w 0x4a3a7ca610025 0x25dc009446788ce 0x1d664b080128ea3 0x4a00bc0170025)))) (q (q (q (w 0xcc401340bf817e 0x128e2518012804f 0x4a129c2530025 0x32400944398872) (w 0xce01980128193 0x4a154c2a90025 0x744009476f8f6a 0xc7e18f801283a3)) (q (w 0x4a063c0c70025 0x158c009477193aa 0x17e02f80128ac7 0x4a1b5c36b0025) (w 0x26c00944b18962 0x27604e80128137 0x4a203c4070025 0x74009477392d2))) (q (q (w 0x10e0218012803b 0x4a197c32f0025 0xda400942418482 0x8ce119801286d3) (w 0x4a32ac6550025 0xcc410842898512 0x4e11280128423 0x262112c6c10ed1)) (q (w 0x35457643318b1a 0x281a3bcc9f91272 0xe341124197832e 0x38c41c186aa8f0b) (w 0x1e2e51689f88f0f 0x27e439787870ed1 0x1e7600f86c10d8a 0x1e74116878508c9))))))))) (q (q (q (q (q (q (q (q (w 0x27e4397801f0d8a 0x306c08984a68f3b 0x8943c586ff09aa 0x3640f0872f0562) (w 0x14342e2822d11fa 0x27e43ce8403044e 0x118425889a2894f 0x23f42538e31071a)) (q (w 0x12c471844a7845a 0x2dac09f8ebc8963 0x11842538e310f9e 0x7447e413f8962) (w 0x4fc4d1838d0706 0x1cbc112413f9c62 0x12c609f846193f2 0x1e960a1813d111d))) (q (q (w 0x143476f869712e1 0x2843e786e50562 0x100c253813f0962 0x25c209fc9f90f3a) (w 0x1a4434b8a071e9e 0x14609f8051094f 0x1ac437984dd0ce1 0x13760288a048963)) (q (w 0x1c7439189570c69 0x18a42d586d3167a 0x247b946d38922 0xc9c39446e5801a) (w 0xf441a947298efa 0x1cfc16f479d864e 0x2a4216fc5890a6a 0x25c45347b58b1e)))) (q (q (q (w 0x1f0634889e88f6f 0xf6a107c20f14c9 0xf6e3e185450c42 0x15163c18a850f29) (w 0x1c7439e869712dd 0x9d44f484310a8a 0x11343dd45458f96 0x8a40bb473d8f62)) (q (w 0x1dec31187b08fa3 0x38141a947d38eba 0xfe44ee84e30e42 0x113c13a87cb15ee) (w 0x1f6426888568faf 0x1aa06dc0db02a6 0x1c6c1a8406b924a 0xf1c66b41538e16))) (q (q (w 0x80c0df44d18e66 0xf7614e83dd0407 0x8e20adcb3502b5 0x8e639b8b31157a) (w 0x1f6607a80e90975 0x1f8618987c51b11 0x1e2470384d90d59 0x1baa26cc3bd0e6a)) (q (w 0x1f9a356cc21081a 0x16e41d683bd028a 0x25c43498196828b 0x19fe240867e832f) (w 0x19fc447827f079d 0x93c0ca89bf13d6 0x1da213fc4b301fe 0x9fc4fc872f0136))))) (q (q (q (q (w 0x7741a743cf9356 0x1cd64d5878a8cff 0x281c3c5c6910029 0x1f9e1e789b9002e) (w 0x1da41c5801d12e1 0x26e44fc872f0136 0x1f9c4d1827f079e 0x9fe58384d28137)) (q (w 0x36da253c4a713d5 0x1dec31c8c570a9a 0x281c65886c71bfe 0x134e4b887c50d26) (w 0x26e4269841d032d 0x743608dda832f 0x26e425381971346 0x1cb43c289a2803b))) (q (q (w 0x2ad447e86fb141a 0x268c1c686c11372 0x65e259801d11fa 0x2f145068169123d) (w 0x6ac23c441d9802 0x32ba23cc1971372 0x197c20e86cf1a12 0x1d7c50284790fc2)) (q (w 0x1f140cb80510832 0x7600e88fd1372 0x2ad2028cb251359 0x14dc0ed419789aa) (w 0x9c472e41db8a72 0x3a1c36d87ba84e3 0x25f44968337187e 0x107638b8836866f)))) (q (q (q (w 0x2d1c3d944798d9a 0x1e3c4c98550894f 0x2924300895a89a7 0x5c4ba453794f2) (w 0xd141dc8e608a9b 0x2e4350463993b6 0x1b5c3088bbd0aba 0x1d8439f8575144a)) (q (w 0x14d44ed83450c72 0x1f0c3f243458b12 0xd1418789708aeb 0x197e12a8352868b) (w 0x381a1c0c5170701 0x110455a82ad0dfa 0x349c12142ad877a 0x1b6e3aa897c8daf))) (q (q (w 0x25c237dcd2712f9 0x1dec31cc30f0c72 0x25d41f985f712ba 0x1d244b3892b0ca2) (w 0x1da44be82430dfa 0xd144b986e30eaa 0x15a443b43458e5a 0x1dec311853f06fe)) (q (w 0x25d431c85c90ba6 0xbcc3a3874912fa 0xc3c4b88345121e 0xb6c0c98f9a85e7) (w 0x25c437187f312fa 0xb6e179897b061e 0x1abc3b080130f19 0x25ec39d89db0c72)))))) (q (q (q (q (q (w 0xc3c4b882db05e6 0xbce3988e9c85b7 0x2c2187c67913b5 0x21da058c20d1cbe) (w 0x2c403c807b196a 0x4d434e886504b6 0x15cc37d40b18c5a 0x25bc39786e3041b)) (q (w 0x38844b2434585b6 0x1b8c5da801706ff 0x18e616d896f0b72 0x1b8c31c86d712cd) (w 0x18e616d896f0e5e 0x15043e189cd1cc1 0x1844b882fb0d8e 0x1bec328c2db12de))) (q (q (w 0x25ec31c89730f0b 0x1cbc37188ed068a 0xb6c4b78e0d12ea 0x25bc39783cc868b) (w 0x5144a843cd85b6 0x1b8c1c08e211102 0xe0616d896f12da 0x24b44b8850f0161)) (q (w 0x367431f85af043a 0x5141588881121e 0x23441768965002e 0x25ec4b985b90702) (w 0x90c2b9865112ce 0x1cbc37183cd12fa 0xb6c4b78e0d12ea 0x16bc4b840b1868a)))) (q (q (q (w 0x1b6a176c72f0dc6 0x1b1c4be43458dc6 0xe064bd86e30eaa 0x2b343598cb30a8d) (w 0x22fc01388b7054a 0x1bfc4be821d0f12 0x1da43aa88d10dfa 0x220448780cd1b42)) (q (w 0xac41de83ad11da 0x5c7128e85028a 0x1cbc05885f70dc6 0x25bc4bd85b912da) (w 0xe043438dc905b6 0x1b8c1bf866512ce 0x1b8c36b897b0ec2 0x83416d896f0e5e))) (q (q (w 0xb6c4b7872f0dc6 0x1cbc3718784804f 0x9c4b982db12de 0x18c09c8174804f) (w 0x9e0138e328163 0x15f432c8a470a29 0xa5c2bc420d8e3e 0xbb4013896c852f)) (q (w 0xd12013c2db12de 0x276a158c9db0ca2 0x1cbc37186fb0246 0x173473082db12de) (w 0x9c158897b0bba 0x13a435983368247 0x2ec4338870d03e6 0x8fc25584730ce6))))) (q (q (q (q (w 0x1fb456683390a8e 0x25d445d88b70cca 0x1bf437f87490f12 0xef43aa87330e02) (w 0x25cc16d896f12da 0x1b8c01385b30246 0xbb639987688563 0x259c17687450561)) (q (w 0xb6c4b786e30606 0x1d242a689648563 0xac4176c7690e9a 0xb6c4b786e30e66) (w 0x1b8c39782ec8563 0x35f2176c2db12de 0x20f42fb881f07e6 0xeec0d982390c86))) (q (q (w 0x25bc37181ff01c2 0x1e7c121896705b6 0x17a40c98e608473 0xbb411c890f0baa) (w 0x48c4b980270b66 0xac4035897112f6 0x207a013c2db12de 0x9c37d412387f6)) (q (w 0xb6c4b7872f0dc6 0x1cbc7188d26804f 0x113c2d9881c8473 0x1cbc2048a4f1aae) (w 0x150c492813e8487 0xb6e00385948563 0x116427f80ff0ef1 0x193471884a30da2)))) (q (q (q (w 0xd9411682b10e06 0xbb659282750f9a 0x27a434b81a7004d 0xc0e5928544834f) (w 0x1a3a19bc0030965 0xc0c3e68b250bb2 0x66e001819a868b 0xcde1818345066d)) (q (w 0x68c3a782cd08d5 0xcdc5398e290b12 0x176430987150e3e 0x2c9413a87cd0606) (w 0x185c50c820c8347 0x15c2106c71f0e2a 0x3c23686a109f2 0x83435a82cd0012))) (q (q (w 0x184c3cc87150e3e 0x2c94176827506ae 0x90a106c7cd073a 0x1aac3c380d903c6) (w 0x3ad45a68d670dca 0x2c9430b864b0c32 0x17841ce82ed0346 0x35da06cc20d0bba)) (q (w 0x34004800f0296 0x10c413a834e8297 0x1c541fc41e383ba 0x78c05c82750b02) (w 0x1f3406c8b250a7a 0x124c34f834e83c7 0x9d40f1810b0982 0x68c2a18b250862))))))) (q (q (q (q (q (q (w 0x177406c814b0bc2 0xd5c176839d041a 0x15fc03b86f083c7 0x52c28d81e305b6) (w 0xe74176835701b2 0x36610685dd0f9a 0x147a0a5c6971619 0x36410d86ab191a)) (q (w 0x17743e6839d164a 0x209414940d9841a 0xd0c189874300e2 0x184c67c8721083e) (w 0x89c11786530dd2 0x10c413a87cd0d56 0xbb40d18b250a86 0x1a5c013407181b2))) (q (q (w 0x8e44fb40d980e2 0x68c06c87cd02aa 0x17742e6814b00e2 0x1f3457b8071004e) (w 0x68c1588b2504ea 0x127c3e481c280e3 0x9c00187390d22 0x374403540d98d2e)) (q (w 0x1d7c21483768297 0x5c0484155864a 0x70e45188f28347 0x21ba0f1c7390db9) (w 0x1f2c1fc876b0e8e 0x30040f481e30b66 0x78e00f88ff0c12 0x1c740df82bf0cdd)))) (q (q (q (w 0x1ce43cc879b089a 0x6d40cc41bf8d7a 0x13f428486ee8333 0x130478f81490b0e) (w 0xf7422482c904ae 0x6fc63086810332 0x2efc20b84650eca 0x1f2c3ca87210e3e)) (q (w 0x300439c8ebd0d7a 0x84422f4199882a 0x2efc0cc81ad1dbe 0x105460081bf0f96) (w 0x2fc75e86bd0e72 0x16ec0f48d548333 0x1cdc0cc88e70cc2 0x23fc30483f311f6))) (q (q (w 0x23a420c8909003e 0x1b720ccc0bf082e 0x6640f188e70bce 0x1064484841507e6) (w 0x66639c841711d2 0x23fc3a3821710dd 0x1e542d9876b003e 0x30041f987cb1e7a)) (q (w 0x7c47f8609082a 0x105c47484191212 0x6b675e86bd0e72 0x42424a8e7111f9) (w 0x2d3433a824b0056 0x1ddc2f185570aa6 0x1e6438a871d0e3e 0x43435e87390f2a))))) (q (q (q (q (w 0x2fc0cc81ad0f96 0xae20a8c011d7a 0x13ba084c02118a1 0x244332873f1c72) (w 0x1ec464410d9d7a 0x92c0f88bc50592 0x170c575886f11ce 0x3264359874715f6)) (q (w 0x23ec2dc86090eda 0xac483810d017e 0x1064484841711d2 0xfcc20a840f1d7a) (w 0x3b7426888e68333 0x1db43d188c114a6 0x3264359896b0e8e 0xac05f89070f9e))) (q (q (w 0x103c75e84191212 0x23fc08688fb07e6 0x2d0400b402b8332 0xac47980910e8e) (w 0x4365f48026817f 0x13ba0ccc6a5004d 0x2fc48480911a76 0x6b62dc882c817f)) (q (w 0x231c3b486f70155 0x26820dac74d1066 0x30944d041bf9bba 0x280c4928a0e83c7) (w 0x8460fe852a841b 0x268a0fec1fd075d 0x85e4d289a100c2 0x22ec2a58e551c0d)))) (q (q (q (w 0xcec41387ed15a6 0x2d0438086fd0dfe 0xef41c8873101be 0x12e426185ec8437) (w 0x1c400f89a2844f 0x183c04381c6845f 0x8bc39a89b8810f 0x30e3e480c309aa)) (q (w 0x30e06180cf0965 0x167c37a82750be1 0x8b40208a9f0866 0x4e466e817b0d4e) (w 0x13d4271858b01fe 0xa5401340cf8996 0x90e3a6841a8473 0x95e3a6838b1519))) (q (q (w 0x96607d82590695 0x9a158cc9908b9 0x1a4434b88a504a6 0xafe227834e84a7) (w 0x2842166c38b004d 0x1c941a742db822e 0x93c01342ed8e1e 0xcde0ee83508607)) (q (w 0x544cf433b81d6 0x9c12b86970687 0xd963e58406868b 0x3fc2c580cf050d) (w 0x9c1b98ca8819f 0x31c13a80cf0862 0x2d2a067c09b068a 0x94c43c424f849e)))))) (q (q (q (q (q (w 0xdce12780ce868b 0x1b403381950689 0x246a067c0cf06e6 0x19fa0cac9e90b76) (w 0xc9c1d9437381d6 0xe061148e9086ff 0xd3c67083271931 0xebe1a5844f04aa)) (q (w 0xece3868721069d 0x282c1528cc908ad 0xecc19387c504aa 0xf361a582bf0dea) (w 0x69a1eec2571341 0x69e3a080cf00c2 0x49c203c38b16b5 0x269a204c99f126e))) (q (q (w 0x101e2b58489080e 0x102420386950f71 0x1f7c51988c31736 0x352203c74b0aca) (w 0x24f44d2840f8716 0x107c72e8406883f 0x11541f98435171a 0xbc01383271932)) (q (w 0x112c2ce87410cba 0x15942c8816d0a86 0x31c1e682ed0dea 0x33c1a583af06ca) (w 0xd142278372886b 0xd2c011843519ba 0xfcc02a840686e7 0x107c64c804b08aa)))) (q (q (q (w 0x171c01383270b42 0x112c2ce8741005e 0x5d40bf85910a86 0xd9406383af06e6) (w 0xbb437a80cf0aca 0xbc202ac3cd0696 0x130c3358aa10a52 0x36942af864f1552)) (q (w 0x1db43c187270e26 0x9c20f87df07ba 0x87c0f085650c1a 0x1d2c02a82290426) (w 0xc9c64c8325019e 0x5ac1a583cd005e 0x11c654416b80aa 0x11e3b6886f07e6))) (q (q (w 0x1704489840f1215 0xd14152804f008e 0x107c3ef825904aa 0x5ec2c8859d004e) (w 0x7842b2802f02d6 0x1d2c02a8213043e 0x77419280cf079a 0x11e1a583271932)) (q (w 0x276c2d082710549 0x16440bd860d04aa 0x33c2b280470a86 0x84c1a582ed0dea) (w 0xfe2023c32700aa 0xecc02380c70f96 0x324c4ed4047857e 0xbb437a860d00e6))))) (q (q (q (q (w 0x11c01180550452 0x16744fd40478696 0x269420f8c4f004e 0x13e0678a17127a) (w 0x15649c840f1341 0x1f3c45e8327034d 0x11e1a58047045a 0x5ae017862515d9)) (q (w 0x39ec767851d150d 0x1dbc31283470abe 0x33c02a816a834f 0xb840d3806107ae) (w 0x974144830b0ade 0x15940a785a1018a 0x11c1e582d7019e 0x8b40bc8cdd004e))) (q (q (w 0xc5c0e9845c818b 0x8b40bc80c5011a 0x70403085f8811b 0x184067409f813e) (w 0x154144850a818b 0x2342c7809f018a 0x9c11680cf0aca 0x158c66e807280ab)) (q (w 0x1ce11684770b1e 0x15403980610969 0x1563e780cf004e 0x1543e7822d05ed) (w 0x315c6024055808e 0x9743e88c990d9e 0x11c1e583d71416 0x794470407380aa)))) (q (q (q (w 0x2363a9893d1242 0x3a6204fc38b0ea9 0x8a406785650b3a 0x5ae34b8408818b) (w 0x9c0b58257135d 0x13c1f987df018a 0x33c2b286030ade 0x1540238275018e)) (q (w 0xac20b5c22900e6 0x11c1e583d71436 0x10944fb41a78426 0x9c34b89ed0fbe) (w 0xb8c37586a905ee 0x97464c845d07e6 0x1540d383cb076a 0x33c2b286c100e6))) (q (q (w 0x11c13a80c70e5a 0x167416680d483a7 0x17040738ae31226 0x1cb416b83b501ba) (w 0x3560678275018e 0x25142e081270a5d 0x1f7c06a89af1252 0xb5c1da80cf0aca)) (q (w 0x13c13a80c70e5a 0x1cc13a80c703a6 0x1540b581a7011a 0x1594360804705ae) (w 0x1e7c0274073819e 0x1540238275018e 0x13c3e28a16809f 0x1ca027c07300aa)))))))) (q (q (q (q (q (q (w 0x49449840d58f8a 0x27e396809f1226 0x27c06ec48d135d 0x14bc0628752813f) (w 0x16745cf80e70226 0x1d2c396809f004e 0x159402780d50fbe 0x31c16b83b5019e)) (q (w 0x1cc229805504ea 0x33bc4fe404f808e 0x15ac35f84850cf6 0x22c452485371a0e) (w 0x181407381130f12 0xb5c1da85650b3a 0x13c02a83cb07ae 0x31c39686010eda))) (q (q (w 0x27e067804704ea 0x27c0138b2f0ea9 0x27e0238275018e 0x1b4062c24d0529) (w 0x167430287c51816 0x114402a80cf0aca 0x496027804700e6 0x31c06780d501b9)) (q (w 0x494013804704ea 0x16747be409f813e 0x44206ac055013e 0x376013838b0d2e) (w 0x1c06e81cb0189 0x1e2288275018e 0x37435d8a5f0c09 0x27c4d280d5000e)))) (q (q (q (w 0x159402a8073009e 0x11c13a80c7019e 0x52023c627000f 0x1c02380270d2e) (w 0x9c033824e800f 0x3ac07d869704a6 0x19c0134047800e 0x1da40be838b009f)) (q (w 0x385449b82130262 0x139c4f68195133e 0x3dc2b281510b22 0x1ccc296800701fe) (w 0x11c00a874b00d6 0x3ec1a280cf00c2 0x9ba02ac00701d6 0x11c57a4067864a))) (q (q (w 0x1ed2003c055000e 0x235c02d404781f2 0x25c09c875d1cfa 0x2d8435986ee80ab) (w 0xdd475e84150892 0x14a40be805b10b2 0x39f42198e7102b2 0x8b41c080551d02)) (q (w 0x38fc04b813902fa 0x1d9402d40558c62 0x38fc04b836700aa 0x1ce148802680ab) (w 0x25e1b386e113b5 0x227c47a8aaf0319 0x1d7424188231946 0x15400380971cfa))))) (q (q (q (q (w 0x5ec06686a706ce 0x8b416d40558272 0x1541b3813902fa 0x25e5bd802680ab) (w 0x2d465884fb0de1 0x27e3e288990d8e 0x18a42d5871d0035 0x31609d85588037)) (q (w 0x116a067c30d0591 0x36da06ac7c51416 0x123a06ec59f09d2 0x446192837704c2) (w 0x24d403c8069014d 0xddc09b812d05ba 0x2d1c2ac8111191e 0x1d7c19283e3091e))) (q (q (w 0x233419282bf09ca 0xd5c37380f709ca 0x185445341258f3e 0xc9455d8143027a) (w 0x81c0928b171ed2 0x4960f081ff03e6 0x18447d862f13b5 0x50c09e88fd114e)) (q (w 0x104409288ff028e 0x80a093c75f0856 0xa741f1807b14d2 0x229c060837e80f7) (w 0x1ec21683b3054a 0x554208811104c2 0x239c3af86630852 0xc1c123894682b3)))) (q (q (q (w 0x99c0328377168e 0x7bc4648ca702b2 0xc9409388e903ce 0xa52032c75f03c2) (w 0x49e0378307048e 0x79c0acc6411269 0x49c2ac812d0ea2 0x24820b5c06509ca)) (q (w 0x352a071c0e30a1a 0x22a4260831518b2 0x18bc071418d80de 0xddc096816b031a) (w 0x49c5a380c50ab2 0x1394092875f064a 0x232062c0650ea2 0x4ec1b681110a1a))) (q (q (w 0x1b43b881751dca 0xc9407d824d0c5e 0x38e272875f03c2 0x49e45781ef1269) (w 0x10a4225850d0b21 0x1d7c208843902f2 0x5ac2c6808c82d7 0x104407581790852)) (q (w 0x10dc0718127025a 0x1d44272875f03c2 0x7ec0f388cc811b 0x1394062808d01c7) (w 0x18449c408d80ca 0x2ea42c780c59276 0x196c13b804d18fe 0x49e272875f0ab6)))))) (q (q (q (q (q (w 0x49c09b812d02b1 0x7840f38127927a 0x23403284e5024a 0x49e272812682b3) (w 0x4418e882f0c6d 0x23720b5c12d026e 0x5fc0b5844306d2 0x110c447418d95ce)) (q (w 0x4ec0c6806111be 0x14c20c6c12d026e 0x63409d858f0d26 0x56409381ef004e) (w 0x1940f08125011a 0xddc45589e2831b 0x1ec0348b47191e 0x238445480f700f2))) (q (q (w 0x4dc096818d1242 0x7bc272875f064a 0x1940468159024e 0x1432093c1e1024a) (w 0x3dc07f89211752 0x9dc01f804d02ea 0x564093855b0cb6 0x7840928065011a)) (q (w 0x10ac20840658ebe 0x7ac3af890b011b 0x24fa092c06503ee 0xc941518127861e) (w 0x56603281eb024a 0x99c1be80ef1269 0x2aec1bd85590852 0xc9409281590822)))) (q (q (q (w 0x49603281eb0ebe 0x1d7c092808d1279 0x23603281eb040a 0x10ac7b881110859) (w 0x1d7c490893d1da6 0x176c03083da824b 0x223c2ba84c90a4e 0x220acc42b115e)) (q (w 0x1f0c2ba820f06b2 0x50c09e81590c42 0x234092875f028e 0x80410281eb03ee) (w 0x56621581e100ca 0x4142ef826102a9 0x24ec09380611272 0x18640944127864a))) (q (q (w 0x8ac5a385748253 0x24d4080807b0252 0xffc09381410292 0x7dc046812502b2) (w 0x784032820503d6 0x1d7c3e18c3680f7 0x6741aa41278c42 0x14342eb85cb1d6a)) (q (w 0x31f40474129853a 0x4a4093408f8542 0x13242158621011e 0xb144858147027a) (w 0x7dc046812500f6 0x784032820503d6 0x7dc0f388e880cb 0x1ec08f88e680f7))))) (q (q (w 0x24f40f588fe80f7 0x7fc008408d962e 0x7cc485408f9152 0x2a9447f411f83fe) (w 0x79c49a41259ed2 0x49e07d80eb0022 0x312032c01700c9 0x163c2c6850d03ce)) (q (w 0x7ec03488cc8253 0x232a0aac90b126a 0x79c0f7801100d2 0x33740bf812d02aa) (w 0x14320aac1e102f2 0x5f418f806301c6 0x3fc0938eed18fe 0x38e0f0812902aa)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491011),(1,16980287575),(3,12953264180),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(9,5132058769976383924501000251285556),(10,12953509960),(11,15503646772),(13,1148544913002586305),(14,140202094542912),(15,139103321989303),(19,1376296),(20,14228693133),(21,869299743725125656),(23,139649050722388),(24,59243416400319521383055493),(25,959348643239198744),(26,126455112761372),(27,84627500849881825581146119),(29,548888),(33,1135024766794563636),(35,1099002018432000153),(39,84121834545192),(40,138550679928885),(41,8052809884763821860513723162288153),(42,4381532852988701921359624315920516),(43,68725315641385),(44,10201391128),(45,15436529718),(46,9445881502405955821775),(47,9076653868809882091572),(48,15100207189),(50,1148518514655920161),(51,1040432129505288244),(53,8322211925),(56,139103321989175),(57,91270472073256),(58,5903665252851260727429),(59,16980123825),(61,711654513232584737),(65,515044717463179285298995593348),(66,4237311746518375420279600279721436911402885135),(67,708140088780875086135868735505),(68,64876890824759),(70,1008893188150665249),(71,67705601940169452897706017),(72,15436283928),(73,140754468946140),(74,8301967165713808564359),(75,106114013265960),(76,9408947489558740271319),(77,117658012532788),(78,138546787024920),(79,140203236442305),(80,123708011634760),(81,9445872513896452309044),(82,77380587570814082820317360),(84,1139528367697559616),(85,14093884496544365289527),(88,7932820611758059298951),(89,9445881507353825239200),(90,140203236442318),(91,314474552378751811843661570103),(94,92366896529473),(95,105015642619928),(97,139103322161238),(98,1013427578130907166),(99,138548733771828),(100,15168020532),(103,8707732500884695056524),(105,702640713217089569),(106,9408708775685859410080),(108,1139534415144869961),(109,32154218092820564943392167222132992806042644660230),(110,8744761115165628940374),(113,557128331864542265940438843425),(114,9408852909568250511553),(115,954848891298914397),(117,84122639949876),(119,86321663205428),(120,9003002018649833971859),(121,117107988783156),(123,86321931657268),(125,84122639835188),(127,117108257234996),(128,86321663090740),(130,117108525670452),(131,117107988668468),(132,73752444958323253210849413),(134,130857387352104),(135,1035927981531652233),(136,74355948520328650103693364),(138,314474553190431071832119705631),(139,15033229408),(141,131402243891334),(142,77380661164113053357498502),(143,711654509541597217),(145,792320012116377257676275900445),(146,1008892088639037473),(159,1013427578131193942),(162,126035128817739416312676405),(165,4685909891720541708343),(166,129757875970212),(169,135800693096500),(171,148569731631237256790002532360),(173,2352908083755225069485065934913556),(174,1139511321576022068),(178,100616321007668),(180,563003283292266521),(181,68008829550787633747755036),(183,134156258173092),(187,140200685862964),(193,1139535514053419196),(194,139103255052384),(197,9224385467181551575197),(199,542282724718235084737572143251),(200,63475505413779753958277267),(201,140204712845519),(203,139652338483253),(204,103366374359080),(205,139102583955497),(209,100615514914840),(212,67102393467518591308046478),(213,140203236270263),(214,4612172460519162576916),(216,77380661308244735987212496),(217,106691282632183030533759005),(218,11474446831477519220791),(223,9298113876332685008950),(225,105563317280792),(226,7181353014),(228,631423173033954123608812273836),(230,5704785975),(231,1139533865390080096),(232,71939794170722952454520884),(236,38388006895683748143276049),(237,117112150016204),(238,12013690932),(241,7822239228153448603702),(250,945896811412547767347213746254),(254,37782510914157413711192081),(261,418470887030793752442518601744),(262,1144053407936053374),(264,2535588435190149223537620587618321),(266,1013428127484076185),(267,963886880704430134),(268,76472860080309007312625748),(269,6051095052863760932889),(272,5192920848324896140774745310879897),(273,7121298999746992775313),(274,117659958935608),(275,1008927826794635420),(279,1139534415145738326),(280,3691784822940294446786204498665526),(281,7822090597270244720668),(282,77380661420849021664755887),(283,1531277205459083284),(284,96768030212136),(285,1139544861647282388),(286,77077323026178108227592345),(288,9002970478055991173172),(289,7785078825),(290,1315075283132653572),(291,95119098552372),(294,92919806599220),(298,11611185204),(299,8389058601),(301,12483698833),(302,106115557081140),(303,10847144907794660253702),(310,14093884498192559169598),(314,139101174472756),(316,1035932929870848134),(318,65894427121817113412665477),(319,77380329289354562200109239),(323,65289927318511755197464628),(327,609136020865042665324292497545),(331,1961687838096656972459921906114772950156539145343696363545),(332,311992928758686608703401328670),(335,9445804942310728138925),(338,12483674284),(340,117109934825524),(342,940931148534436962450360606752),(343,9408852910117939150934),(345,287231408701640696422654517268),(348,40546038005532243858281225880972181536),(349,633902378212016725990781419735),(350,314473646274561299195126587417),(352,1153061158020030629),(354,702640711069343769),(355,124826276911211769093611602),(360,8191327264457945718919),(361,12986944728737727979552),(362,9408970011955728621740),(363,106115556941876),(364,6912745525),(365,15436873824),(367,8302025744948517314766),(370,1139534415682797773),(373,134155586904269),(375,1022608294668062850242652594198),(377,93089686439286748240650260),(381,15503909071),(383,7969961819875954598036),(384,11843372710703680684092),(385,11073388584),(391,1376359),(396,8301741982433502363700),(397,1040455773166428295),(398,887309742174822532),(399,968374536339898420),(400,140754468438203),(401,10330568524683177787400),(402,12282388532),(403,12550823988),(404,37783211944483109334384672),(407,7785390790849267400756),(408,77078097834468499038855321),(409,38388006895683748143300637),(411,1098968478965194804),(413,1098968479300739124),(414,140204712976574),(415,37782326446705681499455508),(416,139095402160180),(417,12952600630),(420,689132665597231156),(421,103365100077108),(422,1098981675118133300),(423,1098981675118002228),(424,1098976176620339252),(425,9002857882567748780084),(429,139102583955528),(430,1265545583910117398),(431,12618144967897949855766),(432,8523377663884393971776),(433,995412629462950021),(435,8523368657784918974599),(436,7859002109165579575348),(437,959367336950964276),(440,9445881522745175892020),(442,104465886920854),(446,95118292983860),(455,96718677692073663508422681),(462,16980386011),(463,134155922415812),(466,100065759141941),(467,1139537713949221070),(470,37782326446708430479990804),(472,314474552046588804282506936349),(476,1040451374985887949),(479,1139528366354497600),(482,17114652838),(484,139102516387892),(487,963854438668705844),(488,103916399468596),(489,139100906020916),(490,8302016734450324480084),(491,106115557072948),(492,139102986444973),(495,954846691805790261),(496,869295344537821337),(497,103915459944500),(498,959376132037197876),(499,139100905775156),(500,1148557005885464733),(501,126458064961609),(502,15938549880221713530900),(504,9298010295745312423989),(507,105565330546713),(512,2576175539735826751410799204630559),(513,138552828133500),(514,139101174423712),(517,1585381974309847132),(518,12819341489),(520,1107989974219931700),(521,16980394180),(525,64878971117609),(526,1148548762098712766),(535,5192928284428498061084938158391454),(536,16980549684),(537,9076770979996407218326),(540,74357940782199408342237236),(541,37782510914146418796437529),(543,38388006895679902000087060),(549,16443416628),(551,2007092),(560,963886880704348216),(561,7932955736241568268438),(563,8117526774614708133940),(564,140202833772717),(565,108311694327940),(566,109411205955716),(567,116008275722372),(568,124804368744580),(570,1139511321575981108),(572,1148542714449092798),(574,1098981675453677620),(575,8264852992934283845665),(579,68725315657781),(581,69827377422361),(583,103915527053364),(588,126458200178887),(589,117661570228358),(590,126457663250566),(591,139103657705574),(592,5172492350612421461391375919718549),(595,77380661420849021798768812),(600,140751247114404),(602,14227767337),(603,103363288014900),(605,112709740839044),(607,9445881507353757933740),(608,113809252466820),(610,115465033918169381509677135),(611,120406322233476),(613,990910129816936500),(615,940937193163679166728839299104),(617,76473265949237966959779892),(618,17047404663),(619,9076770979995400216723),(620,114861382656092460143779884),(622,963876435411075158),(624,10200883224),(627,671075930386694168),(630,7969952822025031721012),(633,15436791927),(634,968391031027605556),(635,1062973771504853198),(640,1148539965200146604),(645,1144038014773264510),(646,1013427578130890780),(648,8302016735550037934284),(649,104465886683271),(652,118209782268051),(661,309520072655047512638869700640),(664,1035951623716372582),(665,1148539963723669556),(671,9224371956933029240979),(672,140203236532443),(674,1139527266909978676),(676,1098976177224319028),(679,623995531359238160629116338228),(680,139100905914420),(682,628947897897755379057097343028),(684,1148518521837371444),(685,1107986125392363572),(691,73752444791660927054290996),(692,990910129816895621),(693,1540282755446259734),(694,130855844028592),(697,17114833116),(701,124807187562548),(705,124805576818740),(706,1040432131183132807),(713,860288146155643045),(716,9076667379610174193814),(717,12617964804669589348377),(721,140204712829133),(722,9408979023552426246357),(723,1139516820879081524),(724,1148557008100057140),(725,1148544913740849359),(726,968382234062151812),(727,7785340984),(728,140204712501300),(731,1148557007630098484),(735,968380035039117471),(740,17114652807),(743,1139542110049198132),(751,959364588843016244),(757,12986944720490987782175),(759,9408965499556988379308),(761,959348643239198748),(762,1040432131183337631),(765,122408425186410819356295234),(766,12986944727639021322271),(767,9408965508355497320620),(771,100616925061172),(773,138553901154345),(778,97867072053300),(786,959364588171894836),(787,100616656551988),(791,959367337286344756),(793,824242854582845526),(794,130857387475110),(795,7822243730107432730708),(797,135802303840308),(800,100615582687284),(802,8523259929),(810,15503564852),(811,1013428127954034847),(813,1148518521434718260),(815,9002857882568352759860),(817,5608481308422950846488),(819,1040432130981806132),(820,14295277620),(824,15839297700),(827,1108016365720461478),(833,8301967182756440096913),(836,9408623198495705374772),(838,140203236368577),(845,604172774658065048909860995124),(846,8191345248066774179987),(849,6936691930377273630772),(850,103366375317556),(854,77380661434359820681314493),(864,14362787959),(865,8523358261),(866,1139528367697477686),(873,1148544913002586295),(876,15436611648),(879,1135012671898640540),(882,981897982155931678),(890,135802303709236),(898,783716505653289012),(899,135803914453044),(900,1153061707239055532),(916,77078097897519442973646900),(917,1098981673708707892),(926,77078245480485829779923105),(938,8523849784),(940,1148524020133584948),(947,9408947465916823994534),(953,7895895596213285339188),(959,74357940935341591244529847),(960,8523368657785120546951),(965,12953509991),(966,16980435108),(974,9002853371271070253108),(976,69827377504311),(978,7896030709700805820502),(979,520008286142058536432497507166646136660030),(980,9335151509363249086651),(981,80273342496871),(987,65289927016740892275294232),(991,8486470664936548933766),(992,14227923028),(1001,1153061708313092311),(1002,16912449577),(1003,1139527266910634036),(1004,923324245542609030),(1005,7822284264151601283133),(1006,4021867631414518071340),(1009,609136020754362200886062203014),(1013,314474552673922235021151223861),(1014,3547445),(1016,17114833084),(1017,8523284533),(1021,17047142519),(1022,12987079838376621506589),(1025,3449113),(1026,3514649),(1027,3547417),(1028,3547421),(1029,849265253923603832262216835094),(1030,3547423),(1031,3252517),(1033,14352044320389790793794),(1035,14610298723676822274079),(1036,14942340130748496445506),(1040,633902377621617324592161013894),(1041,16913318012),(1044,140751448563901),(1047,1013427027301343385),(1050,80273342496809),(1052,1071983717189468310),(1057,3547457),(1058,9076766458802244731033),(1061,7563957791726800871560),(1064,77379554476576516424859807),(1065,138553901154377),(1069,9408807852129016660127),(1071,126454306775068),(1075,1112515566226948150),(1077,999917329071923353),(1080,134156258173124),(1084,80273342496840),(1086,954843394345042004),(1090,3514721),(1091,864771401797632064),(1093,1134987379439861884),(1094,1143994578694602878),(1095,963850593599782998),(1100,17114652870),(1101,3006791),(1102,819735405523927094),(1103,15436316700),(1106,1035908187637710950),(1107,684627416702812184),(1108,1008886589873487968),(1111,657604719426961424),(1127,38388006850642804671242262),(1131,1148524020133838998),(1132,77078356043826441867206806),(1141,5608467797629437927477),(1146,14020097521897922011165),(1153,9076667379610442629286),(1164,7084373967159050666048),(1170,16979255381),(1178,711649014467035166),(1196,1022439175633936537),(1198,1148555359436914878),(1199,5838905369),(1212,1013427578131185728),(1229,1107986124788383891),(1230,4686035992508094652447),(1236,15436791894),(1237,117653516066873),(1247,7895967656007152246870),(1248,9445881522746249633949),(1253,972885831676248197),(1254,140753462108365),(1257,1148557009711014095),(1261,1884328),(1263,1148518522240204950),(1266,7919280153),(1289,6235720159176139391109),(1293,106115691282591),(1296,9408852906269715611783),(1298,9076811514592278274198),(1299,63475357754257671850197139),(1301,9408965504507206557855),(1302,7919542328),(1305,14093884498194169839678),(1306,9445746394417000456352),(1307,12618104422856248696854),(1309,1040437629076996246),(1311,127006882062502),(1312,64878971117593),(1313,5839003701),(1314,959367336615452819),(1316,3383639),(1317,3383607),(1318,9371806280889344049310),(1321,3416445),(1326,130857387319462),(1336,64878971101209),(1339,105015844151461),(1340,3383679),(1346,130306355986516),(1349,7969862721992052097160),(1350,8389574712),(1351,1144019320927789214),(1355,1148544913673683120),(1356,7932955736241568268423),(1357,1148557009576755388),(1361,562996687028002845),(1365,9445881510652762488991),(1368,1040435979809603750),(1369,977365238222078024),(1370,7919304757),(1374,3416405),(1375,1148557009710751933),(1377,8781690634858308878470),(1380,2352920464969264934159934936088608),(1382,3449173),(1384,77380587633871624093409445),(1386,140203236311206),(1387,9445881522748867313852),(1390,1396151622773956646),(1399,64878971117621),(1401,67101249760377172994998414),(1403,140754468700348),(1404,1153060608666992819),(1405,8523522104),(1406,140203236516047),(1415,711647912471830561),(1417,1531274456545656852),(1418,9445881489758954447001),(1421,1148524020133937302),(1423,1022438075987951764),(1424,59848580340445931772117127),(1425,11437508280944943357974),(1426,450613),(1430,4362526773),(1432,3416373),(1436,210474592166826171374978236436),(1437,76473561164703735578198173),(1439,64878971199541),(1440,7919378485),(1442,855784546259771542),(1443,140200551833772),(1447,981889732597473426),(1452,9445881489758954430617),(1459,8389320760),(1463,62870046294216368882516103),(1466,703187724824897537175839735820),(1471,9445872482559699689625),(1473,2535603292888287675761057946026020),(1479,12986944728737324982289),(1480,7969714102104837128325),(1481,74357940935341591244529842),(1484,64878971199513),(1485,3449175),(1487,67707742059733873673289876),(1493,8389140535),(1495,309521886338924840862301519904),(1496,309521886338924839761984585760),(1500,1139531116677685405),(1505,3514711),(1506,106115557081245),(1510,12027736547755672788998),(1513,2352920464969264934159934936055828),(1515,140753461969069),(1517,140204578291884),(1518,2535603292888877994092713793224736),(1519,71333560125763489279221905),(1521,604183049531168873905681768468),(1523,9408947493956987871391),(1526,9445602261084499345565),(1536,139101174472878),(1542,864776896871931929),(1544,38388006841633956014825492),(1550,9408947493956786569375),(1557,124259109470341),(1566,8523260544995784310824),(1573,1135026966690889852),(1579,140753461944496),(1580,113260906135695),(1582,6715317487940734992405),(1588,972895730301067411),(1590,74357239909522245437104278),(1599,972869339471618183),(1603,7785160759),(1608,999917878961954963),(1610,140754468757692),(1613,64878971199529),(1616,1148553159809441964),(1617,17047535742),(1618,5192923329947888899567644306800796),(1620,1884201),(1621,4949465081598539522601394424545431),(1627,16913170549),(1629,1148524020133937318),(1631,5704712247),(1633,12214255657),(1634,1035945576267300947),(1648,7121289985950399848601),(1651,12885426217),(1653,105565330546729),(1654,37782510954692559136620573),(1663,126458870366249),(1667,1540282755446382614),(1668,9445881518900173586611),(1675,9445881518899099844780),(1676,9298194926832661831741),(1679,855784545857036423),(1681,14093884498192089202719),(1683,8523776056),(1684,9445746397716005191887),(1702,314474553264218049228617269280),(1705,17047535735),(1712,77380661434362020106969276),(1714,240186060320566859056284057629),(1716,981897982156128310),(1717,6383334645262242160775),(1725,1099002568120762517),(1729,9445881522746920722591),(1733,1157525168114368566),(1734,9445746381771072995481),(1737,7969817686545936883848),(1740,108312969494662),(1741,96718677547955176494858271),(1742,106390084249006641368277023),(1744,12986944727637813633041),(1753,127008761110703),(1763,117661570228361),(1769,972865490711109768),(1770,1130538762374013126),(1771,77380661402830224773333190),(1777,6752269527285920596103),(1782,116561924366501),(1786,9076901588234025877654),(1788,8301994206003068993669),(1790,7969952794534355206277),(1792,139103322087600),(1794,116561924366485),(1795,14020088513050138124341),(1800,5903665252851260653701),(1807,12986944728738130567197),(1808,8389066807),(1813,8389058585),(1821,15347983837391013478448),(1824,9335178530960543547549),(1827,7969961814378463568008),(1828,4686035998005518393373),(1830,12987079838376689066064),(1833,855784546259615879),(1835,140751448678576),(1836,1153061709118496990),(1838,1108012517094187174),(1841,972864940955279495),(1848,9076770979996205965462),(1850,968378385771577497),(1852,6235715653377287422097),(1853,9002984002601856114836),(1856,9076798002144061571207),(1857,126457663250599),(1858,4612122914324849532953),(1861,1153060609606656157),(1863,1040455223410417817),(1867,69826773442585),(1869,100065759207481),(1877,105015642783903),(1882,981897982155915292),(1884,12986944719391476154397),(1886,106115691372716),(1887,62870599701049876713406600),(1891,1108010315655078054),(1895,119861063303365),(1897,8264965591174996852832),(1899,824254950418931862),(1905,8302007711304795758740),(1929,8265145769249046364316),(1930,140203236188335),(1934,15532680978203457241156),(1937,1035927981732978822),(1941,131406002446473),(1943,824242854582845512),(1946,139103322210468),(1947,8523220015354763010198),(1951,1130507972356915350),(1953,9335151509363719110844),(1954,9445881522749001294014),(1956,62870636653088118829883534),(1958,16980394148),(1974,6715317451105015078933),(1976,126458870956128),(1981,15033172009),(1982,15033761888),(1995,47834460594201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2604076 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49e46f806111b9 0x1a6c07f850d03f6 0xfc213837b0e16 0x4cc19280630a26) (w 0x38c04a8437042a 0x14b41e18c108253 0x22c59089da82ab 0x3fc28681fb024e)) (q (w 0x85424c812902ea 0x78419280950b0a 0x1dca04ac0e30266 0xd242c6812980c2) (w 0x566099817502fa 0x5c41a487b70251 0x5441ab80fb01d6 0x1634030809a8253))) (q (q (w 0x49c73c8027096a 0x163c2c6850d03f6 0x2540ac81291dc6 0x2560f080e30266) (w 0x31c05ec72d0179 0x378c43e40e382ba 0x38c4df8a1300c2 0xc6403281e109aa)) (q (w 0x289c771858d0b1e 0x4cc07b8437065e 0x1c2c2a440e3812a 0x144c01f8eab06f6) (w 0x113c2aa4129864a 0x189a0b8c0f702b3 0x1d8c4ed809501ee 0x254032843702e2)))) (q (q (q (w 0x5ae030816a831b 0x65609d8641079e 0x3120b5c16b0c65 0x1a41b4812703de) (w 0x6840c6813b02d6 0x5d2062c0e3012a 0x78406281a1032a 0x24d204ac09501ee)) (q (w 0x11fa062c8a903e6 0x190406240e3961e 0x2540998137025a 0x23840fd8920818b) (w 0x54c2ad870501a6 0x3ec0ba80690046 0x1a6062809503c2 0xcbc0948a271151))) (q (q (w 0x3df2094c0f702ea 0x24840fd88e11cf2 0x78406280690252 0x31a0b5c095086e) (w 0x27ec0e78a0502aa 0x15943488ab282ab 0x16147318a1102aa 0x33407f80eb011e)) (q (w 0x24840fd88e102d6 0xc9449e8a170252 0x25421b806503c2 0x139a094c069018a) (w 0x161449181510d22 0x3ac04780f7064a 0x1a4062809501ee 0x1a5c48d406983fe))))) (q (q (q (q (w 0x7fc1ab820b004e 0x23e0948069040e 0x236a0aac06f13b5 0x554471816b8d22) (w 0x199c0f08175040e 0x31404783250bbe 0x562047c12900d2 0x1a40478b9f0eca)) (q (w 0x10dc03281e10252 0x326a034c0c5012a 0x1d1405e408f8e5a 0x31c0ba817100de) (w 0x38c490815d01ee 0x1a40e081e703e6 0x78421b8095018a 0x7ac0d1806980ca))) (q (q (w 0xf2457d8938812b 0x1d5205ec3991286 0x1a447480bd0732 0x25604a8065128a) (w 0x109c6cc81431ca5 0x177c522856102a6 0x1c2c19285db020a 0x8c75f40bd8e32)) (q (w 0x21f446e83d500f2 0x7840d180610402 0x1e609e814300d2 0x1d52062cb45061d) (w 0x3aac06280791356 0x54c2a48403091e 0x1c2c19284750dea 0x14c438c87150316)))) (q (q (q (w 0x25405e850b0ec6 0x8ca03cc76500ca 0x3160a187a500c2 0x38e1198061111d) (w 0x340d7852316dd 0xdbc01f868303aa 0x22c38c87150316 0x5563038eaa8253)) (q (w 0x804093812906ea 0x3bc06280e30346 0x1d9405e80790202 0x2540d0806903c2) (w 0x2f63aa840280f3 0x142c0938afb0432 0x68c1cc8201012a 0x276a062c06500d2))) (q (q (w 0xd3c2fa84270222 0x31422581050bbe 0x31603c8095064a 0x3140a381550821) (w 0x238203cc09500f2 0x23fa04ac8c9040a 0x3dc2062c201040e 0x1a8c4548d6b0b0a)) (q (w 0x156c755848f06fa 0x3b4a071c3250822 0xc9407181018c2a 0x406192810081c7) (w 0x3dc476b848f0d49 0x81407187630202 0x23406280950346 0x11f203cc06900f2)))))) (q (q (q (q (q (w 0x1fc22580ad14ee 0x187c30d8eb50a1a 0x50c0058b4f03ae 0x2e04584211d56) (w 0xdec31d82b51e91 0x2c25e8083007e 0x3aac0a18005064a 0xb0c056400b8116)) (q (w 0x22c293800b056e 0x4940f081f7058a 0x1a403c807b1d56 0x248a005c0690346) (w 0x9c0d181f70d26 0x50c2c2800b1a3e 0x1a403c807b064a 0x143431780108017))) (q (q (w 0xfba03fc147027a 0x152437a80110322 0x1d9428685f30c5e 0x1fc208870b0e32) (w 0x10dc3c18035064a 0x1a4092807b002e 0xd603c81f70016 0x1fe48f80030a19)) (q (w 0x1fc3b281470821 0x49403d8035124e 0xd60fb806900f2 0xe6432b8afb1239) (w 0x112c2f9854e8107 0xd4041850d00fe 0x10dc19281f71252 0x1e4092807b00ca)))) (q (q (q (w 0x1a40d1800b00d2 0x2b5c7a280dc8017 0x2d1c54d87bd0b52 0x358201ac4310ebe) (w 0xc36240658eea 0x214454740699346 0x172c2c7822d047a 0x62412d80a680f3)) (q (w 0x22c0588af3035e 0x87403a889d00c6 0x2dba03dc1350d3a 0x18c03e821d0a4a) (w 0x18e5dc862b1ad2 0x4d403ac21d00e9 0x1fc0c3889c80ff 0x87403187d90376))) (q (q (w 0x2ee43158d6900fa 0x35a2031c06900f6 0x223203dc5e90baa 0x1f0c0d8407d8eaa) (w 0x11ac238841280ff 0x112c12040839116 0x25630c82ae8117 0x1aa053c1470f49)) (q (w 0x40c13e40ad887e 0x31625c83b88163 0x1aa04cc75d0131 0x1ce411d40dd8fd6) (w 0x406192890281c7 0xcc2081c7c3097d 0xe4417941058eba 0x4a63af84a68223))))) (q (q (q (q (w 0x1aa09ec6990fb9 0x233c03540b7816e 0x55638582ba8287 0x1ab2009c4310025) (w 0x1e4426941598f7a 0x5c6182802682bb 0x9a0c3c309004d 0x91c01341898492)) (q (w 0x63617c80268317 0x9a0c8c311004d 0xc5401341958626 0x68617e8026833b) (w 0x9a037c06f004d 0x934013406d80da 0x6be1308026834f 0x9a0d8c263004d))) (q (q (w 0x9ac01341bb84ca 0x72e13480268383 0x9a0e7c24b004d 0x99c01341d384a2) (w 0x75e146802683ab 0x9a0f2c28b004d 0x9ec13b40278526 0x7be2da85fc83cf)) (q (w 0x80622783030ce5 0x229403ec89900f9 0x20c23688790d22 0x82e34888a48407) (w 0x80c1cd83950401 0x83e453846b08e2 0x82c10ac1cb0d15 0xe0c44e876510f2)))) (q (q (q (w 0x11b423584710402 0xe5c00388868433 0x80c10782190726 0x83e39f86728407) (w 0x119c19385df0be1 0x8663c1858f165a 0x20c10c8b2d09d9 0x131c25d846f08d6)) (q (w 0xe0c03e4219854a 0x20c10c8887000e 0x82c0e781bb08da 0x72c105407d90f2) (w 0x1f643c807d113a 0xdda105c41904fd 0xfc210cc75f1a12 0x117c22e82298746))) (q (q (w 0x8ae417822d0f9e 0x8461e385c10421 0x2c9450d83751139 0x1cb429581f1126a) (w 0xeac0cf42338106 0xed467084550372 0x15840b685b30466 0x4407c821f0abe)) (q (w 0x8ac45485170422 0x9c03788af0102 0x1d2c5a08887032a 0x11bc2638203111e) (w 0x1f40e786a90d62 0x1cfc10788790cda 0x1cb43c1847108d6 0x16cc72640118106))))))) (q (q (q (q (q (q (w 0x4641a801080fb 0x223c3a5808f110d 0x44003808309ea 0x11ac100408188d6) (w 0x46008808108e2 0x2274040c7630429 0x22343008879016e 0x223c3d588a51132)) (q (w 0x11c404185b90406 0x20d4236801110fa 0x22a410185108107 0x12ec26384c10106) (w 0x11b434240118022 0x20e44684710d8e 0x23aa047c1cb06e9 0x2de101888f0022))) (q (q (w 0x802041c75b0105 0x2dc238846b0d2e 0x22320dcc879033f 0x122c50040838106) (w 0x84651f8822841f 0x8560ea82730c15 0x8ae0c381cf03c9 0x8ac152832b06f5)) (q (w 0x199402580411cba 0x208c10886970ec6 0x241a025c21513ea 0x1d1c398813b14e2) (w 0x73c0eb42159452 0x6e2115c1951476 0x8e01182338a32 0x270a119c06d0465)))) (q (q (q (w 0x126c10a822b167e 0x28a434387470a0a 0x5c1e286650e62 0x208c10886970ec6) (w 0x1d94422421193ea 0x8ae2258352842b 0x84211dc1d50371 0xa14025c1cb0096)) (q (w 0x201441e81610882 0x44450e88271662 0x7dc4f287010e92 0x35e06b83950776) (w 0x44672c86c71ba9 0x8460c381a10549 0x32ea11ec7bd1381 0x11ec33842418396))) (q (q (w 0x1f3c37942478d62 0x92629086b1032a 0x5e2107c061041d 0x1b46fc424b81da) (w 0x5f409b81b8849b 0x4b4125424f9ba6 0x241c00188fa8497 0xfcc39287a684a3)) (q (w 0xbbc089837506f6 0x29e452487630396 0x93c02781b884a7 0x98600189e884b3) (w 0x1520c4c18903c9 0x5241ba4055809e 0x13744d1426383aa 0x9961c883831372))))) (q (q (q (q (w 0x4ae098812b0371 0x235a098c1a706d5 0x30aa133c13703aa 0x152134c66503a6) (w 0x842002c0050a6a 0x15610a80270656 0x13d210ac01719fd 0x37f4127426b8902)) (q (w 0x9be2818e82849f 0x422020c0410865 0xf40204025804a 0x1060e58232807b) (w 0x112c0ee830306a1 0x8e479180728213 0xdec2c9802684e3 0x6bc152427386ea))) (q (q (w 0x277c5a3832b06ea 0xe0c00389ba84ef 0x9f63b4827b870e 0x61450a872d0e96) (w 0x2d9c50a427f8aca 0x592142c565030a 0x74c0dc41658606 0x22a40e980728513)) (q (w 0x28440e58137025a 0x4c44fd428b822e 0xfcc454893d0286 0xddc089812d0266) (w 0x1d8c192806706f6 0x19e08b8a110396 0xa2c51d8171004d 0x2d044dd8a110396)))) (q (q (q (w 0x19e3a5811700ce 0x1b40dc812d1335 0x72c0338131809e 0x19e08b8a110ec6) (w 0x19c6938393002d 0x15940c28a150e5a 0x2692033c1171422 0x1cb43a5806704fa)) (q (w 0x19e2b28185142a 0x9a0a1c06f02e9 0x2c944d2427d8396 0x1c1c982848517) (w 0xa361968b1a850b 0x6e40b8806d0311 0x1c94393832d0392 0x90413381cb0e26))) (q (q (w 0xa4659280068313 0x9040e586d50ced 0x2694142875b0312 0xb6c0338a170522) (w 0x906096828c8313 0xb6a142c1cb0d0d 0x4c4013428d8396 0x19c50b875f051a)) (q (w 0x9ee13d8e208263 0x2854098828d934a 0x1902098c565030a 0x75409681b91682) (w 0x1d2c13f89a504ee 0x6244dd8067142e 0xa343af876684ff 0x61450a8067142e)))))) (q (q (q (q (q (w 0x61c108827f0aca 0x1d2c64d80678262 0x28540c489bb0e5a 0x28fa098c565030a) (w 0x9cc03941858396 0xddc20681d68313 0x3c4c24e8df484e7 0x72c3df8227194a)) (q (w 0x2be4275837b03aa 0x3af41ec86b7019e 0x4ec3b2819508ae 0x9fe0ca8b7e844f) (w 0xdda146c75d157d 0x10641928759023a 0x9740d78100823b 0x137c11a410187ae))) (q (q (w 0x1ad403287930aa2 0x1b62032c4310eea 0x1d7414681590d8e 0x98a0acc7f10d5e) (w 0x62c11c42358832 0xa460d8803f054a 0x1b1c34687d31895 0x1b3402e86f08527)) (q (w 0xf5c0c5834c80bb 0x1cf428081550e42 0x5dc3ae86cd0c52 0x1b3c0d7821882ab) (w 0x2940718af682ef 0x9bc64840a58d5e 0x5cc11981b918d2 0x89a0b9c04f00da)))) (q (q (q (w 0x6bc60085990582 0x8663b2813b04fe 0x1c4c75e844515a1 0xdec73a81e50e42) (w 0x4ec3b281730432 0x2920b9c195080a 0xf40f240a580ee 0x1e5c05181b10aa6)) (q (w 0x41c39083270372 0x22c31d834b069a 0xf60ca873b04ea 0x6e2045c1bb1cb9) (w 0x28e004800d001e 0x37b20d8c5dd0b9a 0x8443368f4d1c02 0x2bdc04983a90e3a))) (q (q (w 0x34a2049c7390d5e 0x7c4d041e58c2e 0x3d3210cc9b700e2 0xc0c0ae8227992a) (w 0x1abc00b81d084df 0x1acc0c386f283a3 0x88214ec709052b 0xc0c33842218a36)) (q (w 0x186451087e28543 0x1ac415042a38eba 0x2f5c16a42af9d9e 0x117a158c6c7152e) (w 0x3405b42b5845a 0x1e40598009001e 0x363451a83a307e2 0x1c1168b59056a))))) (q (q (q (q (w 0x75a004c1950b1e 0x1d6c088400d8522 0x1ae4377400f8c32 0x124405180798a42) (w 0x93412c400f801e 0x2ce2c7822d0496 0x115c23e818b1d79 0x28a088c1950202)) (q (w 0x1acc0a6424b8962 0x73c3374291839e 0x2da15bc7390d7a 0xcb415dc04f00da) (w 0x15440c5847c857f 0x1d7409d855b0ab2 0x3ac21c418b8862 0x159c12c42c1825a))) (q (q (w 0x3ec11d4259864a 0x1d7c16084390cb6 0x69e0d3835081f7 0xc7a11dc3950385) (w 0x2812161c1d50292 0xe640e142c58262 0x10bc1e987f08593 0x16dc03280a30c46)) (q (w 0x1d740c9818b0f7a 0x67403782388317 0x1a41b88034859b 0xd63de85b10316) (w 0x2354498807b00c5 0x175437240639226 0x9dc08f823d11b2 0x64c031813b1b06)))) (q (q (q (w 0x1ef40f981ff040e 0x24ec0378d9280c7 0x18c2c8806911be 0x18e0f9820703c2) (w 0x1ee122880f1125 0x19242fb850f0539 0xfa444f81b31c3e 0x15cc3f883910b66)) (q (w 0x16c49287bd006a 0x59c0b18258806b 0x113c0b280fb0582 0x12ac78e40fb8ebe) (w 0x1e245d889ef116e 0xef437e86ff0e92 0xd441185b91682 0xd602d80fb0e5e))) (q (q (w 0x50a031c92500c5 0x13cc06688e30276 0x16e45a083ad0e92 0x78410380631046) (w 0x16c07d8391006a 0x28a01ac72f190e 0x1d740c9809900ca 0x17dc68b40638f7a)) (q (w 0xa5441481b31c3e 0x28c74584df113e 0x1ef42b987f10326 0x2402032c75d0eea) (w 0x3ee7428b410e92 0x1ac4d4809900c9 0x4f2032c0fb1046 0xaac26d82cf0742)))))))) (q (q (q (q (q (q (q (w 0x2dd421e8441034a 0x6b444f88431012 0x6bc066848f07da 0x6641398165076a) (w 0x16e4181800b064a 0x47e710805a81f7 0x1d74031882301f6 0x28b2032c59700ca)) (q (w 0xd4164806509e6 0x8e403681b8806b 0x1c143ce81a1001a 0xc0c227833b01ee) (w 0x3de1f589e880cb 0xd616d86d9006a 0x35e48380d7124d 0x208c04989d30361))) (q (q (w 0x3ee3ae80350f86 0x13620b1c4f30ed1 0x32fc4d3407b80f6 0xd423486910206) (w 0xe4465f41678722 0x267c23481028317 0x58c01a81670316 0x8020b3c72f0722)) (q (w 0x1c8c290807f09c6 0x41411082a30146 0x18640b387c30b1a 0x1fe07d8783006a) (w 0xd4234810300b5 0x3ec03f82c91c42 0x13cc4d5876880ff 0xd4030872f00fe)))) (q (q (q (w 0x384201ac6d901ee 0x1fe09d82030576 0x87c00382350482 0x82a07dc99f1236) (w 0x27d44cf8103851a 0x269a082c7c50eba 0x40e3488a1d0206 0xd43e2875d020a)) (q (w 0x41601a8007164a 0x7a467685f71041 0x59e20c82350276 0x1c4d3893f1246) (w 0x1f140ca8b59162a 0x3ec0b389368317 0x1c0c58691133e 0x2c943e28195162a))) (q (q (w 0xb6c0828035000e 0x1f143ae810281f7 0x24044f280628207 0x40c3a68691143a) (w 0x18c0ac89f480c7 0xed421d4063886e 0x269c480820b072a 0x40e3e2875d0d22)) (q (w 0x1a444d381010239 0x2c943e2875d0206 0xd407d859700c6 0x554181824a8207) (w 0x40c04c87c5032a 0x40e01a80fb0b2e 0x40c47c8e2b0685 0xd407d859700c6))))) (q (q (q (q (w 0x1864072406385b6 0x18e07b803500c6 0x8e2072c21f1721 0xcfc120823f0576) (w 0x38424383c700b6 0x19c5ac85b9113e 0x19e03587c5032a 0x7403389e50121)) (q (w 0x18c2798035086e 0x1843e0406781ee 0xd4033813f0a62 0x290402d406780c6) (w 0xc0c22787070222 0x13cc39787c50122 0xd4033800700c6 0xcd411b403581ee))) (q (q (w 0x19e278829680c7 0x9c207bc1a10471 0x1da2026c073009a 0x64411140fb996e) (w 0x1d243a689a68207 0x1a2c24b811a820b 0x23fa088cc590d0e 0x1040c4411b858a)) (q (w 0x199418d81cb0276 0x5565928998823b 0x15ca0accb4112f1 0x1c4c0c7416781c6) (w 0xc4339853b033e 0x212c11f84730146 0x67410e83390a8e 0x23543f68acd00de)))) (q (q (q (w 0x3346d088bb116e 0x1bfc1d688810f12 0x6fc0a287010dfa 0x267c4d289131682) (w 0xef455183910e5e 0xbec2e48051164a 0x59c1e281cb0cca 0x38844784031806a)) (q (w 0x72c0b38031120e 0xc61c88035078a 0x1447428cbf1349 0xd41e281670396) (w 0x30f2018c0310722 0xd4028c3c5164a 0x72c36040318062 0x9f20c5c3c51682))) (q (q (w 0x4b421182bb0422 0x72c52e88391562 0x62c01a418f8d8e 0xc601a80510062) (w 0xac42d585210145 0x1f0c30c8e590e3a 0x61c03c40518a82 0x1c743d88129012a)) (q (w 0x1b1c3ad81cb0d0e 0x1b045a040798f86 0xc4028806100f2 0xc40288979006a) (w 0x6c0514031806a 0x6e36387c50fa6 0x1b1c3e28c57013e 0xc60188035032a)))))) (q (q (q (q (q (w 0xd42025c04b1359 0x22c6bd82a5064e 0x199432a8303089e 0x375a04ac75b00f3) (w 0x1c7451541298eb6 0x9a0c3c75b0116 0x6a0c5c1a10376 0x6543e286c718ae)) (q (w 0xc404a80348037 0x64659289a08063 0xd40cfc1cb0789 0xa7a018c0310322) (w 0x2f9c55581290422 0x1504363875b0c42 0xc404a41298f86 0x1ca41524031806a))) (q (q (w 0x113c1f1865e812b 0x6b62bd8d7a834b 0x27d20d9c3271725 0xc434b8ca9067a) (w 0xc0422041e987e6 0x7cc2dc81ff9682 0xe5c7bd83bd0e5e 0x7fa105c1e90062)) (q (w 0xbac2b641ff877a 0x28c46d870d04b6 0x30744ae8be7083a 0xc434b875d0c5a) (w 0x32a436989370d8e 0x82c1f98697133e 0xe5c2dc81ff040e 0x7fe39781e90062)))) (q (q (q (w 0x7fc34b85af13d5 0x7fe01883970e5e 0x7fe0ff8f7b0061 0x5c349805f1201) (w 0x17e018875d0aca 0x81e22083010ed1 0x36740f780670c91 0x294c4208889099e)) (q (w 0x20044028807157a 0x81c1e0881700a6 0x267c02f801713ae 0xfd40f986930d2e) (w 0xc41cb83f30e5e 0x14e2b281c50b72 0x1a2402281a90349 0x51c42d82cb03ce))) (q (q (w 0x24fc68c82990c5a 0x81c00b83c1076e 0x1a5c4cf83250016 0x15940e280530d26) (w 0x1e0c1f9872f0f3e 0x16e40ff8031072e 0x5c503404583d2 0x1cbc2d789a30d26)) (q (w 0x7fc0188045072e 0x11410a89a4808b 0x26d2022c03103fe 0x1c47840538356) (w 0x14c4de405f9332 0x1a4c34b899f002a 0x11602280158062 0x1d34397841b0061))))) (q (q (q (q (w 0x1446544045808a 0x1a5c4f5803100a7 0x114033c0610062 0x5141de8e3a808b) (w 0xc20a2c017072e 0x59c4fa41a59952 0x5140b3c0310d2e 0x1144cf81a513da)) (q (w 0x90c00a80310d2e 0x11603380310e5e 0x1c343bd839f0145 0x5160b381a480cf) (w 0x1bf400b83bd1705 0x544cf87690e02 0xa0c34b81a50e5e 0x16e401880450502))) (q (q (w 0xa0c0a28e21028a 0x1a5c4f68031008a 0x150400740158062 0x52007c7c30d8e) (w 0x14c20a2c03100a6 0x49c2938693152e 0xba401882f5028a 0x1402093c015008a)) (q (w 0xba46738619001e 0x49c00e8031008a 0xc4654801500c2 0x15044e680a2801f) (w 0xc200ac6c70f86 0x2662007c00f096a 0x28a00ec3910706 0x64c2d280318ba2)))) (q (q (q (w 0x2d02022c75d0b46 0x940bf4105820a 0x17c414381b9036e 0x264740810909c6) (w 0x162c27a84cb01fe 0x9622585350eba 0x2664d281691225 0x27d2093c1d30471)) (q (w 0x1b620a2c99f1c56 0x2f145ef4105820a 0x14a40488169113e 0x19bc12386cd12b2) (w 0x1acc0e782950dd6 0xb6c02288230e7e 0xa6c3e28195001e 0x4140b3c75d1942))) (q (q (w 0x2441c6811e820b 0x208c082802500b6 0x270a012c00f008a 0x6c02289ad165a) (w 0x9a40084105801e 0x162c1b38581025e 0x47e00785350eba 0x25743bd8ecf00cd)) (q (w 0x1c0437e82b907e6 0x1cfc33282fb1682 0x2341c8800f004a 0x5540128105023e) (w 0xa92033c0250036 0x19c0c38be70522 0x3c01286c70eba 0x19540dd809480cf))))))) (q (q (q (q (q (q (w 0x112c046c3c50cca 0x14d43ae802500ce 0x3a0c2314025801e 0x17fc2f786cd0656) (w 0x3cfc0d78bda80cf 0x1b34741406780ce 0x19bc392841d08c6 0x161c03386b3039e)) (q (w 0x11e41b140678eba 0x2dc0e985691856 0x5240a0815b019a 0x1cfc29a80670226) (w 0x64529807a80cf 0x2b245e982a7107a 0x19c1f98b47071e 0x2d0444f87010dfa))) (q (q (w 0x8ec0b483bd040a 0xb6c0b380910db2 0x3c43580451046 0x940cf8731004a) (w 0x10e41f285868033 0x69a033c44b0a6a 0x19c0a081b9020e 0x14cc22583250586)) (q (w 0x1d7400780250032 0x1df4108805c8033 0x14415186cd0f62 0x1d7400c87c30b12) (w 0x1f5400cc00f0a6a 0x62012c00f008a 0x2c944cf40458d2e 0x174c29f4051808a)))) (q (q (q (w 0x5bc27b8d990ef6 0x17240e486b310e2 0x1b4c78a873f0cca 0x246c654800f0a6a) (w 0x21ac02288f902d2 0x9400c800f00a2 0x14402289ec80a3 0x11412b899e80a3)) (q (w 0x32a2012c0250032 0x9400c8045802e 0x14c00c402580a2 0x168c4d64019804a) (w 0x18a431180a3001e 0x42012cb250032 0x168c007401181fa 0x6431486230146))) (q (q (w 0x1440c7882280a3 0x3c40414053804a 0x15dc24b870f0162 0x72c3638ad50d0e) (w 0x14c06b85e510a6 0x188c051875d001e 0x94028879f0c52 0x6c41140258032)) (q (w 0x9602880251386 0x3a028c3f70385 0x18a431180a3055e 0x9601280538032) (w 0x28c59280c500b5 0x3c00c86230c52 0x6430c82da80bb 0x1ee0c787be80cf))))) (q (q (q (q (w 0x1ec041c0c50121 0x20c0278054812b 0x18a431180a3001e 0x25402e81d50032) (w 0x18a431180a3001e 0x13da02ac05d0032 0x188c051800f0d62 0x315a041c0190c52)) (q (w 0x1ebc3d684230422 0x28c04187251532 0x75400c86290c46 0x34408c80da8107) (w 0x2560f6816102be 0x294c42082ad09b1 0x2544488801100a 0x191c2f584af1026))) (q (q (w 0x1cb41de8329072a 0xff409e409583da 0xe3c6cd82ad1c0e 0x2224440884314a6) (w 0x275a05bc1ed072a 0x2dc04a40d1818a 0x1b6204acb410dfa 0x1a44068809506c2)) (q (w 0x24fa04ac0a3099a 0x15404a8691018a 0x28c31685f7001e 0x9400c86290c46) (w 0x159402e8357038a 0x25406282da812b 0x188c0518619001e 0x217a04ac0190c52)))) (q (q (q (w 0x5dc5e2809102d2 0x1f1403d845700ce 0x8d420c81950036 0x94007805d012a) (w 0x162c07f8e7a8037 0x14a012c44b0a6a 0x17634b801b8036 0x32a2033c2d913dd)) (q (w 0x28c007807b818a 0x25600c86290c46 0xa4c411405580aa 0x2de3e280190c52) (w 0x3c02a802511f1 0x6431486230146 0x72c56a402580ba 0x15dc2d1814500ce))) (q (q (w 0x3c31486230146 0x15602e8019004a 0x2b0c0dc870f01e1 0x1b1c0e585e50162) (w 0x5a403380831236 0x1542d189f5028a 0x18a431180a3136a 0x94007801900ba)) (q (w 0x128458f4055812a 0x73c26f80d50e4a 0x395c48d8bc509ee 0x1b3c76786b1048e) (w 0x65405b8c5702d2 0x28c00785a30f8a 0x17400c86290c46 0x14c04a8055004a)))))) (q (q (q (q (q (w 0x188c051800f00f6 0x1744f680190c52 0xaea00cc0190c32 0x3d410140258a32) (w 0x1563e5827e80a7 0x80a02ec13b02e9 0x1bc03a805d01d2 0xde4196807e80cf)) (q (w 0x238a03ac76504c6 0x19e0e581d500ce 0x23a2029c0e900a5 0x7c42cc807b828e) (w 0x11544648171031a 0x23c43b2802b0206 0x47203fc8f303c2 0x26bc48480838ec2))) (q (q (w 0x24fa04ac0191946 0x14a041c9310106 0x1d940c4805d03aa 0x24dc348808280a7) (w 0x20e361809480bb 0x2c64cc8055037d 0x2de3b2811d0db1 0x1045f687cb1045)) (q (w 0x14c75e804f02e2 0x4ec05b821f00ea 0x19c2058c5b90162 0x1acc0e780cf0052) (w 0x182402e802999c2 0x2f1422a83f31a9a 0x199410f89ad0116 0x26640ca80550ec2)))) (q (q (q (w 0x208a062c74700b6 0x1043048d4d00aa 0xfcc20b804f00ba 0x2dc10f807500a6) (w 0x1d1c05880c50276 0x8e01181d6818b 0x98c0ca81cb04fa 0x23c4067c02b0122)) (q (w 0x25404180c511e6 0x2bc442840a818b 0x28cc46a88c500de 0x174088860903e2) (w 0xbec3b081e10e8e 0xfcc014805b0cca 0x26b40458bc508aa 0x65402a87610cca))) (q (q (w 0xa60f0805b1332 0x1740f8816b00cd 0x13c0378233082e 0x4ec05b805300ea) (w 0x1d1c5a080b10052 0xa606281e1012a 0x2d044798bc500fd 0x23c404886651b66)) (q (w 0x2543a380c50052 0xadc0458b3a8053 0x199407187390d5e 0x14e02d89ad0ec2) (w 0x1ce435782b71675 0x28a43328db301c6 0x3a140298afb1946 0x14e01483950032))))) (q (q (q (q (w 0xa400c87fb13c9 0x25c18d802280ab 0x8e0e58665032a 0x19e00c8ca3138a) (w 0x2bec03340758c8a 0xa41ca805300aa 0x1c0437f8d648053 0xe4449489e50776)) (q (w 0x641c8808315f6 0x26b46c580a480a7 0x7f446a40559332 0x2c4c11c84ab00de) (w 0xcfc45b823f159a 0x65402a88f5078e 0x3db447881e31332 0x19e4cf805b1226))) (q (q (w 0x5ca03fc0b711e5 0x8e2041c0190f96 0x17411f85bf057e 0x208c72483c7067e) (w 0x227c2dd80e10106 0x9f202ec1950c7a 0x65402e81cb004a 0x254033807f019e)) (q (w 0x152012c02900a6 0x9403a805b0132 0x9631e802900a6 0x1ce43578f431e99) (w 0x87c22a40299046 0x96592802480a7 0x1d1c3b0811d07bd 0x27f40c880191406)))) (q (q (q (w 0x9601289e90d22 0x1bb202ac13b00f5 0x3e4480405d8d5e 0x79405140679246) (w 0x1d63e482e5073a 0x1ee4dd85b91385 0x16e44fe407f936e 0x185c16f4083943a)) (q (w 0x16242ec80750c22 0x25607682ba80eb 0x26609a8a8b05fe 0x1c8c4e581d30ce5) (w 0x39c464881b90e22 0x4ec3b2861705a2 0x3a415d40af8b1a 0x39c2058c17d02f2))) (q (q (w 0x8e205bc4c10272 0xa12062c1d7021e 0x3b1c04040cf8cca 0x3cda040c7630396) (w 0xaec0ba40d18396 0xdec15f818881ab 0x4206bc7630396 0x291406a401181da)) (q (w 0x35607c81330412 0x287206dc12d0575 0xc48f40e1893e 0x1d8443340e9924e) (w 0x3c611789b881db 0x283207ac2191401 0x7c4d740f181e2 0x94503401f80e2))))))))) (q (q (q (q (q (q (q (q (w 0x944fc40719422 0x644d740fd93f6 0x6450341039346 0x1d40614105943e) (w 0x1f240718092820f 0x43e017878c8127 0x1ef472c8afd0169 0x2d608780190eea)) (q (w 0x6e514801b1419 0x3c1068025142d 0x6e00d80b50a86 0x2d651480191419) (w 0x6c05a81070125 0xe543988d27020a 0x34200dc69712be 0x24e1488269014e))) (q (q (w 0x29e49d80191289 0x41e4e280191371 0x43e0d58023141d 0x41c0878b250205) (w 0x44632281050d2e 0x3f459280930205 0x285a049c1051d0a 0x24e0498a050032)) (q (w 0x280c06881cf0435 0x2c940818657028e 0x4140498129141e 0x1b1c06781028127) (w 0x33e5078e2b0eb6 0x19cc152877f1d9d 0x280c01782910e7e 0x1d84332808b05f6)))) (q (q (q (w 0x55c2568b3881a3 0x1da411f87010dfe 0x40c06880df0436 0x7ac06780191c56) (w 0xe543988093014e 0x44434b83bd020a 0x6e4af86450036 0x6a034c0691359)) (q (w 0xb4c40c401b8d22 0x24e75c87fd0bf6 0x29e00c87f31211 0x8c00d83a511fa) (w 0x6c48088fd11e6 0x8c1c880a68047 0x2972011c01b11fa 0x9f455880811e56))) (q (q (w 0x65447881cb0056 0x24042b28b2511e6 0x1d2c5a080230036 0xe9a00dc6910046) (w 0x178c018402385f6 0x6e34b801a8063 0x27ea040c0f11409 0x7c50b40a781ea)) (q (w 0x7e05a80810032 0x27da040c1851341 0x27ac00d80190c8a 0x27a205ac95f0036) (w 0x832067c9eb00d6 0x7c08340d1801e 0x37e13089ea803f 0x3c64f5801913ed))))) (q (q (q (q (w 0x26e207ac00f1405 0x2d447c40fd827e 0x1ac128401b8036 0x35c09b849a816b) (w 0x61408e85050223 0x46600d8763021a 0x28c1248b410db1 0x16340578765144a)) (q (w 0x41450387470276 0x28e00d81191422 0x11c6c682290569 0x11e00d81950f9e) (w 0x892057c2b11cb1 0x466051873104ca 0x47600c87fb1681 0x1f3c6c68a4d0569))) (q (q (w 0x4744cc8e8f032a 0x22c59280190036 0x46414587610cca 0x2c944d341198146) (w 0x6e2051c0a30232 0x4bc09c82bb01ca 0x1b45c840e58162 0x2c600d80b10c66)) (q (w 0x2be28d861d015d 0x35a072c0e50035 0x1ca08cc01b063a 0x35c017812d0576) (w 0xbe00d81cb031e 0x32aa004c7c70011 0x464364839f03b6 0x1cfc086818501ae)))) (q (q (q (w 0x46600d858f04d2 0x1da208eca430145 0xa4408c8047003a 0x1cfc001874b0e62) (w 0x11e00d80a30262 0x563e180af0029 0x6c0bc809502f9 0x1414088801a812b)) (q (w 0x2bbc10b8081021a 0x1d2c2b28731008e 0x28c00d813100c2 0x26740048a1e808f) (w 0x2544d3812b127e 0x26f4116824d0166 0x127c070858f023a 0x159409880470a62))) (q (q (w 0x5ea004c01b0146 0x44020c13b0082 0x40a023c58b0f02 0x16bc2a186c3005e) (w 0x20659683910e62 0x2c944e2818f1331 0x26ba051c01b0102 0x28c2b2802f013e)) (q (w 0x41a017cb250a86 0x2c940178103021e 0x246406b402f8102 0x2044cc801b04d2) (w 0x1f40de409f964a 0x53c2b580c1094a 0x9c0ba81c10226 0x24c45c788d500de)))))) (q (q (q (q (q (w 0x2e6c44282911436 0xfcc51988c3118a 0x18042b2874708aa 0x65433c8009005e) (w 0x87c07c8b25133e 0x1bc203ec09f0036 0x141c27d82e7088e 0x1b2c0dd86351b8e)) (q (w 0x244c03e8bc50316 0x27c0ca8b250aca 0x35c06d827c80fb 0x27c00d819500fa) (w 0x5d40e0801080fb 0x654095806f004e 0x94c49888d504d2 0x76419988b103c2))) (q (q (w 0x1d1c03e8e4911ea 0x19e4004802f0c02 0x12c04f801b164a 0x392013c003164a) (w 0x11c4cc404b843e 0x5b404b40479372 0x2c40e5801b01ae 0x24ec724891f043e)) (q (w 0x244d181cb07c2 0x2c94023802f0cf2 0x1f600d8081004e 0x24c4724804b1225) (w 0x1404c80110082 0x19e4004807d0b16 0x9c5928047005e 0x18ca017c01b0102)))) (q (q (q (w 0x11c06b809700da 0x6c0408027164a 0x9c59289a30396 0xaec6cc82388097) (w 0xc4738812f032a 0x26b439d855f0aba 0x1407680110082 0xbc025858b0a6a)) (q (w 0x9c59280470cf2 0x26d2013c01b0102 0xbe5d589b70296 0x3c26a8b411389) (w 0x11e5a089b88083 0x102025cb410151 0x18c3c44041804e 0x94c458886100c7))) (q (q (w 0x2d0400e89b700fe 0x1354398860116ce 0x19e4004863d001e 0x10401384030eda) (w 0x9c00784d5008e 0x9c00784d50096 0x25c3648dc6803b 0x26bc0e58185021a)) (q (w 0x745928027001e 0x9c00781968083 0x25c0368636808f 0x9c4d081cb01ae) (w 0x12e00d801d164a 0x1cc455e8a5300c5 0x23c4cf40638b72 0x9b408984a507e6))))) (q (q (q (q (w 0x22044608d071c9a 0x11c2dc806310da 0x9c59284030eda 0x2402080dd0c02) (w 0x12c492804b0cf2 0x6c10f80b0808f 0x100c3e580a48097 0x1644025891f1c92)) (q (w 0x268c0e583e11276 0x6c00e8041008e 0x9c33c80090c7a 0x240138025164a) (w 0x1a44078401d8cf2 0x36c04a4027820a 0x1b62020c01b049e 0xe445b34047803a))) (q (q (w 0x744118047808e 0x7402d404b8006 0x49c0dc407d964a 0x65413382410576) (w 0x12c00e807d1946 0x74013404b8036 0x50c47140278096 0x248c0ea81d90022)) (q (w 0x4cc06a83e10426 0x2f12025c01b003a 0x14e0298375035e 0x21fc53c8d2307e6) (w 0x1bc0b688e3171e 0x1fe300801b003a 0x8e409681370511 0x87c020807f02ea)))) (q (q (q (w 0x24fc724889f00ce 0x5444f781950096 0x12e300801b003a 0x764008814311b5) (w 0xf84109891b03aa 0x4600d813301aa 0x294c0e380870109 0x23042de85b5101a)) (q (w 0x348c6a682a7118e 0x7c402983f31d7a 0xcb406588db0302 0xaec037816d0a72) (w 0x6544f881510076 0x246c10f804101f2 0x180400889371c92 0xee00d804b0d22))) (q (q (w 0x5d411c81d31e5d 0x246c07c821f0076 0x65400889371c92 0x180400d804b0d22) (w 0x13cc02380b3058a 0x6c03e8027003a 0x4600e80031046 0x44013c01d1351)) (q (w 0xee33e80aa8023 0x1e2411b833516cd 0x10616388b110c2 0xd465140478a5a) (w 0x26f201ac01d0022 0x1ec023404b9682 0x1db43c18731136e 0x12c5a086010c7a))))))) (q (q (q (q (q (q (w 0xd4008801d09e6 0x11c0ac82c4808f 0x6c008801d09e6 0x742798b40808f) (w 0x4402384030152 0x2f3444d81f4808f 0x39342628039094a 0x21b444088c1146e)) (q (w 0x3743008ab500c6 0x244fe8cc50106 0x1e0c008801d09e6 0x27a2004c0350eda) (w 0x4600486910022 0x4429685b90081 0xd43b687310c02 0x1a4400440118012))) (q (q (w 0xb14023807d0142 0x382004c01b0022 0x1f402380090f16 0x1b62004c027003a) (w 0x74651801d0d86 0xaea008c0090032 0x4ec3b2801d051e 0x9e004801b00fa)) (q (w 0x391a002c0050f7d 0x2400d822d004e 0x12013c01100fa 0x9408b40058b16) (w 0x7400d800500e2 0x4403e80090aca 0x142c68026800b 0x3c2002c01b0012)))) (q (q (q (w 0x15941c987311a4e 0x1fca004c0050d2e 0x4607880050726 0x37a00dc14d143d) (w 0x150c00286970012 0x1434b8010803b 0x7402b89f48023 0x4600880050d2e)) (q (w 0x135400283931569 0x160048011001e 0xc0c0848153016d 0x9ac29a858b01fe) (w 0x135c0dc4009800a 0x463b083670922 0xc40088ca90011 0x14d413580c70996))) (q (q (w 0x3902004c0050b16 0x26a008c00507ce 0x1400480c70006 0xa9400281b28013) (w 0xbec04582011d9e 0x113c3b086650caa 0x2834411801d800a 0x321a012c9f50d2e)) (q (w 0x9e090880b06be 0xc603480171045 0x241c21b82c9004e 0x1401285650012) (w 0x23429c846c806b 0x22643ad844f04d2 0x38434b80050b92 0x28a401285650d22))))) (q (q (q (q (w 0x38201ac9f5006a 0xf4407440398d22 0x3340fb82a50456 0xc8c0af81bb0e36) (w 0x121425486350d0a 0x6d45e186bf0b36 0x3a5c37c8b231062 0x1a4407086650caa)) (q (w 0xd74181856513ea 0x48421b82c907f6 0x140048907004a 0x27d400a80388083) (w 0x942b28035142a 0xc43ea80411452 0x5600280250aca 0x10a018c3370371))) (q (q (w 0x9400a89c30aca 0x1f2c01e4015800a 0x23f400e8090804b 0xd600480150006) (w 0xa401ec5570455 0x1bdc01d4029800a 0x292c53c876915ba 0xa41da81231076)) (q (w 0x26d2014c74d07f6 0x4448d8029004a 0xa844f7871d0e4a 0x1abc00e8f4d13da) (w 0xc078830300ea 0x1e6a014c005002a 0x97a01dc005007a 0x24c56e8811006e)))) (q (q (q (w 0xd045258803110a 0x210444f82db0d22 0x49421e883b107e 0x141ab800107f6) (w 0x4400e80750db2 0x9d42a882cb076a 0x3d3438e87250076 0x113c18186af0542)) (q (w 0x1a4400d4001800a 0x6418186af0002 0x540048029000a 0x16b42ad4001806a) (w 0xec2a8805b000a 0x1c5c38e87250902 0x1abc00e8f4d0542 0x460028303089e))) (q (q (w 0x59415480f30371 0x6600283250586 0x600a80010021 0xe2008c01506b6) (w 0x5400083030f1a 0x1e32000c0050022 0x1abc3b080230026 0x400a8ca9000a)) (q (w 0x1dc13a84568023 0x14478802b0f96 0x440cd80008027 0x140124001802a) (w 0x4a008c0050606 0x240e180110716 0xfda009c001002a 0x4c1cd80190022)))))) (q (q (q (q (q (w 0x1a2008c0150002 0xe341df83030b4e 0x4447e89ab0736 0x150c00a80030002) (w 0x3cd2000c0050012 0xc82001c0050606 0x23f2004c00507a6 0xfba008c0050136)) (q (w 0x4e00280650192 0x4a00ace210001 0xd2c1a88013864e 0x1c67583030b06) (w 0x43c1844f01fe 0xc200dc00506ae 0x75c11c803f0066 0xc0c22781950cd2))) (q (q (w 0x6c1c58051000a 0x3c200dc357002a 0x3cc1a8401d8d2e 0x52011c00503ba) (w 0x4a00ac01b071a 0x1c312834b0b06 0xc0c000878301fe 0x68c4784013800a)) (q (w 0x10e2009c0050026 0x190479789eb0eca 0x267c47c80ff000e 0x4c34b8005089e) (w 0x326c02f401b802a 0x5400980010e5a 0x6e002801b0e96 0x6c00980050089)))) (q (q (q (w 0x1c36c4013802a 0x40c3aa80008037 0xfc0dc4015802a 0x9611c81d70cd2) (w 0x439685af0029 0x1cc2068512802b 0x58a014c1d503ae 0x439680170032)) (q (w 0x5400b8ca9000a 0x6540124001800a 0x1422783030046 0x66200ac39b07ee) (w 0x19a40dc80150052 0x41cd83030046 0x6002844f0026 0x198c287872f0565))) (q (q (w 0x173c075805d11f6 0x68400681d70372 0x15441e980cd005a 0xa842bd858308e6) (w 0xc0c00086af1e9a 0x32dc5d7400d800a 0x35ec39185870bee 0xc9c1a68351076a)) (q (w 0x1340ce821101a6 0x113c02781390472 0xc0c383807901ce 0x143b6800100ca) (w 0x6e403682708027 0x4c5d58102802b 0xcec3838079002a 0x141818001089e))))) (q (q (q (q (w 0x242474d87548027 0x44006809d0026 0x36000800f000a 0x326a009c7a90549) (w 0x400787fb196e 0x113c0b78ca88033 0x4a011c0050d5e 0x38c0e886cb0aa2)) (q (w 0x1abc01182551952 0x14000844f0032 0x33ac0008461001a 0x77a006c437001a) (w 0x1e400d40138bee 0x1400083030e0e 0xc0c38380790122 0x339a00cc0050002))) (q (q (w 0x13840028019000e 0x1542006c00d0032 0x542bd804f01ee 0x113c19d878d1e9a) (w 0x8c200cc0050606 0x6e3008bab0eda 0x32dc00d8bab135d 0x3c0328019013a)) (q (w 0x6e002800d0002 0x45d58697019d 0x1d5403440238aca 0x8e1cb85650046) (w 0x3444d78e210139 0x159400d83970046 0x140068001001e 0x23c45d580b48037)))) (q (q (q (w 0x1aa00dc00d0036 0x1c4db89c5005e 0x8e0028001001e 0x23ec484814b11f1) (w 0x34000800f0046 0x36002801b00be 0x2b7437b867d0579 0x247441d8a4b0ed2)) (q (w 0x8141da83e7087a 0x280c7158a0107f6 0x381200dc005001e 0x1c9400d83530306) (w 0x1e347a682a113fa 0x113c7158a01150a 0x28b400283030002 0x268457d81028037))) (q (q (w 0x400787fb0036 0x6e00681511d36 0x73400780271405 0x8c7cb89a08047) (w 0x6a011c1511d36 0x340008023096a 0x3a6c00787fb145a 0x6e00681510002)) (q (w 0x8e1c68e211401 0x8c00280010a89 0xe345168001136e 0x400787fb001a) (w 0x12dc0dc40238036 0x9600282d70e56 0x4545d780131261 0x2ec05c81f90eda)))))))) (q (q (q (q (q (q (w 0xed4010810b05ba 0x15ec2c180c504f2 0x244c62e8be30cca 0x75c11c803f004a) (w 0x5442278303032a 0x40df89a1001a 0x4e00289ad0eda 0x34009839b15f5)) (q (w 0x6c4cc800f135e 0x401189a10e5e 0x1f5c6618302801b 0x40118999001a) (w 0xd2a006c0050036 0x14000844f035a 0x1d5c00c80fa8027 0x23ec00389b7070e))) (q (q (w 0x6e34980050002 0x2f740fd82cd11b9 0x24743ed86a90eda 0x194337809d196e) (w 0x26dc22783030032 0x407a88fb000e 0x3640674021800a 0xa9436581d10186)) (q (w 0x404e87c90012 0x27a2004c0050caa 0x82011c6970002 0xfec4fe8665096a) (w 0x26dc07a83870036 0x1400088fb000e 0x6c428d826e8037 0x6447f87c90006)))) (q (q (q (w 0xd4200cc005001a 0x142274021800a 0x9e0028324804b 0x972015c005064d) (w 0x142a8402d800a 0xc60028614805f 0x198a019c0050c81 0x143834035800a)) (q (w 0x5e0028016806f 0x3ba01cc0050139 0x141a4403b800a 0xfe002815c807b) (w 0x1a020c0050605 0x140054007800a 0x10e002833a8017 0x662022c00500c9))) (q (q (w 0x140b24047800a 0x14600282c28097 0x1e2029c0050201 0x6401c4005800a) (w 0x1c8c63640578d26 0x163463f80371af6 0x1cc024804d0002 0x940218015009e)) (q (w 0x18400840498082 0xac010827b0092 0x5402782390422 0x19e400680250086) (w 0x6c02b80590082 0x1fec04440158d26 0x23fc00389bb001e 0x8600d800d0002))))) (q (q (q (q (w 0xe400c80091951 0x31417483b08013 0x1436f8923143e 0x10402280370026) (w 0x4e00387830002 0x7401087a10011 0x5400483870026 0x6c0308001001e)) (q (w 0x400240098042 0x26d4009c697000b 0x5400489bd0ec2 0x840308011000e) (w 0x4c47c40078036 0x240403088fd0ec2 0x8400a801b000e 0xe3457d8a16800f))) (q (q (w 0x44fd8007001e 0x146c01f4009801a 0x1f2400182270362 0x1fec07d40038082) (w 0x1c1c28001001e 0x8a009c0090006 0x159400e838515f6 0x27a2009c0070026)) (q (w 0x406180d900c2 0x3c28580bd002b 0x1c1c280090002 0xe3407d40138026) (w 0x1c000800f0ff6 0x7a001c0090006 0x4c00680a715f6 0x1c00183890aca)))) (q (q (q (w 0xc1c48e210002 0x83c07e4003800e 0x4007850b002a 0x2400380130006) (w 0xdc002805a8007 0x330c00180010082 0x3c48440038006 0x23ec014803c800b)) (q (w 0x12c02380410002 0x1d9413940078006 0x6bc003806b0022 0x1040138039005e) (w 0x9ca004c003008e 0x3d340178717035e 0x10401380011402 0x2e62006c003008e))) (q (q (w 0x40078d530e5e 0x340048003002e 0xcc02181b88013 0x360018041004a) (w 0x2fc1bc840100a9 0x9c00080050386 0x2c21b8047076a 0xc028800d0eca)) (q (w 0x14400680350b8a 0x1c39980030096 0x3400240138012 0x18408d80ad0052) (w 0x33402380410002 0x4c00880030096 0x16001800b000e 0x3c6a983991519)))))) (q (q (q (w 0x2400180170002 0xec0dc4005800a 0xc02580270062 0xb40d781d6800f) (w 0x44db8009832a 0x1400180470082 0x1d9402986d88017 0x140018047002e)) (q (w 0x23cc3c589008023 0x2712009c003002e 0x4c606800f015a 0x2c02580cd0002) (w 0x26e40148007001a 0x11c00489bb0022 0x1e00280030082 0x104000800912f1))) (w 0x440028003008e 0xc00b8ca9000e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h52 h60 h64 h81 h92 h100 h114 h120 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2604076 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3433,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z794,Z4122,Z794,Z794⟩,Z1563,Z2388⟩,⟨⟨(R Z296 u69 69),Z3759,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u52 Z1002 52),(R u114 Z1758 114),Z2613⟩,⟨⟨Z502,Z3933,Z502,Z502⟩,(R u120 Z1217 120),(R u101 Z1988 101),(R u57 Z2922 57)⟩,⟨⟨Z618,Z4035,Z618,Z618⟩,Z1397,Z2219,Z3155⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3563,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z816,Z4158,Z816,Z816⟩,Z1591,Z2418⟩,⟨⟨Z363,Z3830,Z363,Z363⟩,(R u85 Z1066 85),(R u52 Z1821 52),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z522,Z3952,Z522,Z522⟩,(R u57 Z1248 57),(R u120 Z2051 120),(R u121 Z2941 121)⟩,⟨⟨Z671,Z4054,Z671,Z671⟩,(R u21 Z1461 21),(R u101 Z2307 101),(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,(R u65 Z118 65),(R u65 Z118 65)⟩,Z894,(R Z1632 u64 64),(R Z2457 u44 44)⟩,⟨⟨(R u65 Z443 65),Z3882,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1109 85),(R u101 Z1894 101),Z2823⟩,⟨⟨Z554,Z3976,Z554,Z554⟩,Z1314,Z2112,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z724,Z4074,Z724,Z724⟩,Z1515,Z2345,Z3294⟩⟩,⟨⟨⟨Z164,Z3707,Z164,Z164⟩,Z967,Z1659,Z2487⟩,⟨⟨Z478,Z3909,Z478,Z478⟩,(R u85 Z1169 85),(R u101 Z1934 101),(R u120 Z2893 120)⟩,⟨⟨(R Z591 u44 44),Z4015,(R Z591 u44 44),(R Z591 u44 44)⟩,Z1363,Z2168,(R u121 Z3039 121)⟩,⟨⟨Z777,Z4099,Z777,Z777⟩,Z1542,Z2371,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z804,Z4127,Z804,Z804⟩,Z1572,Z2392⟩,⟨⟨(R Z323 u5 5),Z3764,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1018,Z1773,(R Z2643 u116 116)⟩,⟨⟨Z506,Z3939,Z506,Z506⟩,(R u120 Z1221 120),(R u101 Z1998 101),(R u57 Z2929 57)⟩,⟨⟨Z647,Z4039,Z647,Z647⟩,Z1402,Z2250,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3570,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z820,Z4167,Z820,Z820⟩,Z1597,Z2425⟩,⟨⟨Z401,Z3854,Z401,Z401⟩,(R u21 Z1078 21),(R u52 Z1828 52),Z2753⟩,⟨⟨Z532,Z3960,Z532,Z532⟩,(R u121 Z1271 121),(R Z2059 u100 100),(R u121 Z2945 121)⟩,⟨⟨Z698,Z4059,Z698,Z698⟩,(R u85 Z1482 85),(R u101 Z2316 101),(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3645,(R u65 Z128 65),(R u65 Z128 65)⟩,Z921,Z1640,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u65 Z450 65),Z3895,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1128,(R u101 Z1901 101),(R u120 Z2838 120)⟩,⟨⟨Z558,Z3983,Z558,Z558⟩,Z1334,(R Z2140 u44 44),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z749,(R Z4080 u100 100),Z749,Z749⟩,Z1521,Z2354,(R u120 Z3304 120)⟩⟩,⟨⟨⟨Z178,Z3715,Z178,Z178⟩,Z971,(R u37 (R u1 Z1678 1) 37),(R u114 Z2577 114)⟩,⟨⟨Z486,Z3919,Z486,Z486⟩,Z1182,(R u101 Z1939 101),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z596,Z4020,Z596,Z596⟩,Z1367,(R Z2191 u44 44),(R (R (R u60 (R Z3075 u44 44) 60) u64 64) u188 188)⟩,⟨⟨Z781,(R Z4103 u100 100),Z781,Z781⟩,Z1546,Z2375,Z3333⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3505,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z808,Z4134,Z808,Z808⟩,Z1582,Z2409⟩,⟨⟨Z335,Z3810,Z335,Z335⟩,(R (R Z1039 u92 92) u116 116),Z1808,(R u60 (R u52 Z2655 52) 60)⟩,⟨⟨Z511,Z3944,Z511,Z511⟩,Z1225,Z2016,(R u121 Z2933 121)⟩,⟨⟨Z656,Z4044,Z656,Z656⟩,(R u60 Z1407 60),(R (R Z2270 u100 100) u124 124),Z3204⟩⟩,⟨⟨⟨Z87,Z3578,Z87,Z87⟩,Z825,Z1601,Z2429⟩,⟨⟨Z405,Z3873,Z405,Z405⟩,(R u21 Z1085 21),(R Z1840 u44 44),(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨Z543,Z3965,Z543,Z543⟩,Z1288,(R u57 Z2076 57),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z703,Z4065,Z703,Z703⟩,(R u85 Z1493 85),Z2325,Z3258⟩⟩,⟨⟨⟨Z141,Z3656,Z141,Z141⟩,(R u114 Z925 114),Z1647,Z2472⟩,⟨⟨Z462,Z3900,Z462,Z462⟩,(R u21 Z1132 21),(R u37 Z1907 37),(R u120 Z2842 120)⟩,⟨⟨Z565,Z3990,Z565,Z565⟩,(R Z1338 u92 92),Z2154,(R u57 Z3011 57)⟩,⟨⟨Z760,Z4084,Z760,Z760⟩,Z1532,Z2361,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3721,(R Z189 u100 100),(R Z189 u100 100)⟩,Z981,(R u101 (R u65 Z1704 65) 101),(R (R u114 Z2590 114) u116 116)⟩,⟨⟨Z492,Z3924,Z492,Z492⟩,Z1193,(R u37 Z1960 37),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z606,Z4024,Z606,Z606⟩,Z1386,(R Z2195 u44 44),(R u57 Z3112 57)⟩,⟨⟨Z786,(R Z4108 u100 100),Z786,Z786⟩,Z1551,Z2379,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3522,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z812,Z4148,Z812,Z812⟩,Z1586,Z2414⟩,⟨⟨(R Z348 u69 69),Z3820,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1812 u100 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z517,Z3948,Z517,Z517⟩,Z1235,(R Z2034 u56 56),(R u121 Z2937 121)⟩,⟨⟨(R Z666 u69 69),Z4050,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u60 Z1413 60),(R u37 Z2278 37),Z3208⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3613,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 (R u1 Z842 1) 21),Z1609,Z2433⟩,⟨⟨(R u65 Z434 65),Z3878,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1105 85),(R u101 Z1889 101),(R u120 Z2795 120)⟩,⟨⟨Z547,Z3970,Z547,Z547⟩,Z1310,(R u121 Z2100 121),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z718,Z4069,Z718,Z718⟩,Z1507,Z2341,Z3262⟩⟩,⟨⟨⟨Z156,Z3666,Z156,Z156⟩,(R u114 Z929 114),(R Z1655 u92 92),Z2482⟩,⟨⟨Z472,Z3905,Z472,Z472⟩,(R u85 Z1159 85),(R u37 Z1913 37),Z2858⟩,⟨⟨(R Z587 u44 44),Z3999,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1342,Z2164,(R u57 Z3015 57)⟩,⟨⟨Z773,Z4090,Z773,Z773⟩,Z1538,Z2367,Z3321⟩⟩,⟨⟨⟨Z284,Z3739,Z284,Z284⟩,(R Z988 u81 81),(R Z1735 u50 50),Z2594⟩,⟨⟨Z498,(R Z3928 u100 100),Z498,Z498⟩,Z1213,(R u37 Z1970 37),(R u57 Z2917 57)⟩,⟨⟨(R Z614 u92 92),Z4029,(R Z614 u92 92),(R Z614 u92 92)⟩,(R Z1390 u92 92),Z2205,(R u121 Z3138 121)⟩,⟨⟨Z790,Z4114,Z790,Z790⟩,Z1559,Z2383,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3434,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z795,Z4123,Z795,Z795⟩,Z1566,Z2389⟩,⟨⟨(R Z298 u69 69),Z3760,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u52 Z1007 52),(R Z1760 u100 100),Z2639⟩,⟨⟨Z503,Z3934,Z503,Z503⟩,(R u120 Z1218 120),(R u101 Z1995 101),(R u57 Z2924 57)⟩,⟨⟨Z621,Z4036,Z621,Z621⟩,(R u60 Z1398 60),Z2220,Z3158⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z817,Z4159,Z817,Z817⟩,Z1592,Z2420⟩,⟨⟨Z378,Z3833,Z378,Z378⟩,(R u85 Z1068 85),Z1822,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z528,Z3954,Z528,Z528⟩,(R u57 Z1251 57),Z2052,(R u121 Z2942 121)⟩,⟨⟨Z677,Z4055,Z677,Z677⟩,(R u85 Z1475 85),(R u101 Z2310 101),(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3619,(R u65 Z125 65),(R u65 Z125 65)⟩,Z897,Z1634,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u65 Z446 65),Z3883,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1110 85),(R u101 Z1895 101),Z2824⟩,⟨⟨Z555,Z3979,Z555,Z555⟩,Z1319,Z2117,(R u121 Z2982 121)⟩,⟨⟨Z730,Z4077,Z730,Z730⟩,Z1516,Z2346,(R u120 Z3298 120)⟩⟩,⟨⟨⟨Z172,Z3708,Z172,Z172⟩,Z968,(R u37 (R u1 Z1666 1) 37),(R Z2511 u50 50)⟩,⟨⟨Z480,Z3911,Z480,Z480⟩,(R u85 Z1170 85),(R u101 Z1936 101),(R u120 Z2894 120)⟩,⟨⟨Z592,Z4017,Z592,Z592⟩,Z1364,Z2169,(R u121 Z3040 121)⟩,⟨⟨Z778,Z4100,Z778,Z778⟩,Z1543,Z2372,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z805,Z4128,Z805,Z805⟩,Z1573,Z2399⟩,⟨⟨Z331,Z3769,Z331,Z331⟩,(R Z1036 u92 92),Z1774,(R Z2644 u116 116)⟩,⟨⟨Z507,Z3940,Z507,Z507⟩,Z1222,(R u101 Z1999 101),(R u121 Z2930 121)⟩,⟨⟨Z648,Z4040,Z648,Z648⟩,(R u60 Z1403 60),Z2253,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,(R u65 Z69 65),(R u65 Z69 65)⟩,Z821,Z1598,Z2426⟩,⟨⟨Z402,Z3861,Z402,Z402⟩,(R u21 Z1079 21),(R u52 Z1830 52),Z2773⟩,⟨⟨Z539,Z3961,Z539,Z539⟩,(R u121 Z1274 121),Z2064,Z2946⟩,⟨⟨Z700,Z4060,Z700,Z700⟩,(R u85 Z1487 85),(R u101 Z2317 101),Z3241⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3652,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u114 Z922 114),Z1641,Z2465⟩,⟨⟨Z455,Z3896,Z455,Z455⟩,Z1129,(R u101 (R Z1904 u69 69) 101),(R u120 Z2839 120)⟩,⟨⟨Z559,Z3985,Z559,Z559⟩,(R Z1335 u92 92),(R Z2141 u44 44),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z751,Z4081,Z751,Z751⟩,Z1527,Z2356,(R u120 Z3305 120)⟩⟩,⟨⟨⟨Z179,Z3716,Z179,Z179⟩,Z972,(R u101 (R u65 Z1692 65) 101),(R u114 Z2586 114)⟩,⟨⟨Z488,Z3920,Z488,Z488⟩,Z1187,(R u101 Z1940 101),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z598,Z4021,Z598,Z598⟩,Z1379,(R Z2192 u44 44),Z3105⟩,⟨⟨Z783,(R Z4104 u100 100),Z783,Z783⟩,Z1547,Z2376,Z3337⟩⟩⟩,⟨⟨⟨⟨Z35,Z3517,Z35,Z35⟩,⟨Z809,Z4136,Z809,Z809⟩,Z1583,Z2411⟩,⟨⟨Z343,Z3813,Z343,Z343⟩,(R (R Z1040 u92 92) u116 116),Z1809,(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨Z512,Z3945,Z512,Z512⟩,(R u120 Z1226 120),Z2022,(R u121 Z2934 121)⟩,⟨⟨Z657,Z4045,Z657,Z657⟩,(R u60 Z1409 60),(R (R Z2273 u100 100) u124 124),Z3205⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3579,(R u1 Z92 1),(R u1 Z92 1)⟩,Z827,Z1603,Z2430⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,(R u21 Z1086 21),(R u37 Z1873 37),(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨Z544,Z3967,Z544,Z544⟩,Z1294,(R u57 Z2080 57),(R u57 Z2952 57)⟩,⟨⟨Z704,Z4066,Z704,Z704⟩,Z1496,Z2329,Z3259⟩⟩,⟨⟨⟨Z149,Z3661,Z149,Z149⟩,Z926,Z1648,Z2474⟩,⟨⟨Z463,Z3901,Z463,Z463⟩,(R u21 Z1144 21),(R u37 Z1908 37),Z2849⟩,⟨⟨Z566,(R Z3993 u100 100),Z566,Z566⟩,Z1339,Z2156,(R u57 Z3012 57)⟩,⟨⟨Z769,Z4085,Z769,Z769⟩,Z1533,Z2362,Z3317⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3722,(R Z190 u100 100),(R Z190 u100 100)⟩,Z982,Z1712,(R (R u114 Z2591 114) u116 116)⟩,⟨⟨Z495,Z3925,Z495,Z495⟩,Z1196,(R u37 Z1961 37),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z609,Z4025,Z609,Z609⟩,Z1387,Z2196,(R u57 Z3117 57)⟩,⟨⟨Z787,(R Z4109 u100 100),Z787,Z787⟩,Z1553,Z2380,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3524,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z813,Z4149,Z813,Z813⟩,Z1587,Z2415⟩,⟨⟨(R Z349 u69 69),Z3821,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1060 85),(R Z1813 u100 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z518,(R Z3949 u100 100),Z518,Z518⟩,(R u57 Z1239 57),(R u120 Z2045 120),(R u121 Z2938 121)⟩,⟨⟨(R Z668 u69 69),Z4051,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u60 Z1414 60),(R u37 Z2287 37),Z3209⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 (R u1 Z847 1) 21),(R Z1628 u64 64),Z2434⟩,⟨⟨(R u65 Z437 65),Z3879,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1106 85),(R u101 Z1890 101),(R u114 Z2796 114)⟩,⟨⟨Z548,Z3971,Z548,Z548⟩,Z1311,(R u121 Z2102 121),(R u121 Z2978 121)⟩,⟨⟨Z719,Z4070,Z719,Z719⟩,Z1512,Z2342,Z3263⟩⟩,⟨⟨⟨Z158,Z3668,Z158,Z158⟩,(R Z930 u81 81),Z1656,Z2484⟩,⟨⟨Z473,(R Z3906 u100 100),Z473,Z473⟩,(R u85 Z1166 85),(R u37 Z1915 37),(R u120 Z2887 120)⟩,⟨⟨(R Z588 u44 44),Z4003,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1344,Z2165,(R u121 Z3036 121)⟩,⟨⟨Z774,Z4091,Z774,Z774⟩,Z1539,Z2368,Z3322⟩⟩,⟨⟨⟨Z287,Z3746,Z287,Z287⟩,Z989,(R u114 Z1755 114),(R u52 Z2600 52)⟩,⟨⟨Z499,Z3929,Z499,Z499⟩,Z1214,(R u101 Z1985 101),(R u57 Z2918 57)⟩,⟨⟨(R Z615 u92 92),Z4032,(R Z615 u92 92),(R Z615 u92 92)⟩,(R Z1391 u92 92),Z2214,(R u121 Z3143 121)⟩,⟨⟨Z791,Z4115,Z791,Z791⟩,Z1560,Z2385,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3437,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z796,Z4124,Z796,Z796⟩,Z1569,Z2390⟩,⟨⟨Z308,Z3762,Z308,Z308⟩,(R u52 Z1008 52),Z1765,(R Z2641 u116 116)⟩,⟨⟨Z504,Z3935,Z504,Z504⟩,Z1219,(R u101 Z1996 101),(R u57 Z2925 57)⟩,⟨⟨Z622,Z4037,Z622,Z622⟩,Z1400,Z2221,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z818,Z4160,Z818,Z818⟩,Z1595,Z2421⟩,⟨⟨Z397,Z3835,Z397,Z397⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u52 Z1824 52),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z530,Z3956,Z530,Z530⟩,(R u121 Z1265 121),(R u120 Z2053 120),(R u121 Z2943 121)⟩,⟨⟨Z694,Z4056,Z694,Z694⟩,(R u85 Z1478 85),(R u101 Z2311 101),(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z906 u50 50),Z1635,(R Z2459 u64 64)⟩,⟨⟨(R u65 Z447 65),Z3885,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1111 85),(R u101 Z1896 101),(R Z2829 u56 56)⟩,⟨⟨Z556,Z3980,Z556,Z556⟩,Z1331,Z2135,Z2999⟩,⟨⟨Z747,Z4078,Z747,Z747⟩,Z1517,Z2348,(R u120 Z3299 120)⟩⟩,⟨⟨⟨Z173,Z3710,Z173,Z173⟩,Z969,(R u37 (R u1 Z1672 1) 37),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z482,Z3916,Z482,Z482⟩,(R u85 Z1171 85),(R u101 Z1937 101),(R u120 Z2895 120)⟩,⟨⟨Z593,Z4018,Z593,Z593⟩,Z1365,Z2170,(R u121 Z3041 121)⟩,⟨⟨Z779,Z4101,Z779,Z779⟩,Z1544,Z2373,Z3329⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z806,Z4131,Z806,Z806⟩,Z1579,Z2401⟩,⟨⟨Z333,Z3773,Z333,Z333⟩,(R (R Z1037 u92 92) u116 116),Z1782,(R Z2645 u116 116)⟩,⟨⟨Z508,Z3941,Z508,Z508⟩,(R u120 Z1223 120),(R u101 Z2000 101),(R u121 Z2931 121)⟩,⟨⟨Z650,Z4041,Z650,Z650⟩,(R u60 Z1404 60),Z2256,Z3192⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3574,(R u65 Z70 65),(R u65 Z70 65)⟩,Z822,Z1599,Z2427⟩,⟨⟨Z403,Z3866,Z403,Z403⟩,(R u21 Z1080 21),(R u52 Z1834 52),(R (R Z2776 u50 50) u56 56)⟩,⟨⟨Z541,Z3963,Z541,Z541⟩,(R u121 Z1277 121),(R u57 Z2067 57),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z701,Z4063,Z701,Z701⟩,(R u85 Z1488 85),(R u101 Z2320 101),Z3247⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3653,(R u65 Z130 65),(R u65 Z130 65)⟩,Z923,Z1642,Z2468⟩,⟨⟨Z459,Z3897,Z459,Z459⟩,(R u21 Z1130 21),Z1905,(R u120 Z2840 120)⟩,⟨⟨Z560,Z3987,Z560,Z560⟩,(R Z1336 u92 92),Z2142,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z754,Z4082,Z754,Z754⟩,Z1529,Z2358,Z3306⟩⟩,⟨⟨⟨Z181,Z3718,Z181,Z181⟩,Z979,(R u101 (R u65 Z1698 65) 101),(R (R u114 Z2588 114) u116 116)⟩,⟨⟨Z489,Z3922,Z489,Z489⟩,Z1188,Z1958,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z600,(R Z4022 u100 100),Z600,Z600⟩,Z1384,(R Z2193 u44 44),(R u57 Z3106 57)⟩,⟨⟨Z784,(R Z4105 u100 100),Z784,Z784⟩,Z1548,Z2377,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3519,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z810,Z4139,Z810,Z810⟩,Z1584,Z2412⟩,⟨⟨Z344,Z3816,Z344,Z344⟩,(R (R Z1041 u92 92) u116 116),Z1810,(R u52 Z2657 52)⟩,⟨⟨Z513,Z3946,Z513,Z513⟩,(R u120 Z1227 120),Z2026,(R u121 Z2935 121)⟩,⟨⟨Z660,Z4048,Z660,Z660⟩,(R u60 Z1410 60),(R (R Z2274 u100 100) u124 124),Z3206⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3604,(R u1 Z101 1),(R u1 Z101 1)⟩,Z829,Z1605,Z2431⟩,⟨⟨(R u1 Z408 1),Z3875,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1103 85),(R u37 Z1878 37),(R u120 Z2793 120)⟩,⟨⟨Z545,Z3968,Z545,Z545⟩,Z1300,(R u121 Z2093 121),(R u57 Z2953 57)⟩,⟨⟨Z712,(R Z4067 u100 100),Z712,Z712⟩,Z1500,Z2332,Z3260⟩⟩,⟨⟨⟨Z150,Z3663,Z150,Z150⟩,(R u114 Z927 114),(R Z1653 u92 92),Z2475⟩,⟨⟨Z470,Z3902,Z470,Z470⟩,(R u85 Z1156 85),(R u37 Z1910 37),Z2850⟩,⟨⟨Z568,Z3995,Z568,Z568⟩,(R Z1340 u92 92),Z2158,(R u57 Z3013 57)⟩,⟨⟨Z771,Z4086,Z771,Z771⟩,Z1536,Z2365,Z3318⟩⟩,⟨⟨⟨Z261,Z3724,Z261,Z261⟩,(R Z983 u81 81),Z1723,(R u114 Z2592 114)⟩,⟨⟨Z496,Z3926,Z496,Z496⟩,Z1199,(R u37 Z1962 37),(R u57 Z2914 57)⟩,⟨⟨(R Z612 u92 92),Z4027,(R Z612 u92 92),(R Z612 u92 92)⟩,(R Z1388 u92 92),Z2198,(R u121 Z3132 121)⟩,⟨⟨Z788,(R Z4112 u100 100),Z788,Z788⟩,Z1556,Z2381,Z3388⟩⟩⟩,⟨⟨⟨⟨Z61,Z3525,Z61,Z61⟩,⟨Z814,Z4152,Z814,Z814⟩,Z1588,Z2416⟩,⟨⟨(R Z352 u69 69),Z3823,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1062 85),(R Z1814 u100 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z519,Z3950,Z519,Z519⟩,(R u57 Z1242 57),Z2046,(R u121 Z2939 121)⟩,⟨⟨(R Z669 u69 69),Z4052,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1447,Z2299,Z3210⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 (R u1 Z849 1) 21),(R Z1629 u64 64),Z2435⟩,⟨⟨(R u65 Z440 65),Z3880,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1107 85),(R u101 Z1891 101),(R u114 Z2797 114)⟩,⟨⟨Z550,Z3972,Z550,Z550⟩,Z1312,(R u121 Z2106 121),(R u121 Z2979 121)⟩,⟨⟨Z720,Z4072,Z720,Z720⟩,Z1513,Z2343,(R u120 Z3292 120)⟩⟩,⟨⟨⟨Z159,Z3670,Z159,Z159⟩,Z936,(R Z1657 u92 92),Z2485⟩,⟨⟨Z474,Z3907,Z474,Z474⟩,(R u85 Z1167 85),(R u101 Z1932 101),(R u120 Z2888 120)⟩,⟨⟨(R Z589 u44 44),Z4006,(R Z589 u44 44),(R Z589 u44 44)⟩,Z1347,Z2166,(R u121 Z3037 121)⟩,⟨⟨Z775,Z4092,Z775,Z775⟩,Z1540,Z2369,Z3323⟩⟩,⟨⟨⟨Z288,Z3756,Z288,Z288⟩,(R u52 Z996 52),Z1756,(R u52 Z2601 52)⟩,⟨⟨Z500,Z3930,Z500,Z500⟩,(R u120 Z1215 120),(R u101 Z1986 101),(R u57 Z2919 57)⟩,⟨⟨(R Z616 u92 92),Z4033,(R Z616 u92 92),(R Z616 u92 92)⟩,(R Z1392 u92 92),Z2217,(R u121 Z3144 121)⟩,⟨⟨Z792,Z4117,Z792,Z792⟩,Z1561,Z2386,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3439,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z797,Z4126,Z797,Z797⟩,Z1571,Z2391⟩,⟨⟨Z309,Z3763,Z309,Z309⟩,Z1016,Z1770,(R Z2642 u116 116)⟩,⟨⟨Z505,Z3938,Z505,Z505⟩,Z1220,(R u101 Z1997 101),(R u57 Z2928 57)⟩,⟨⟨Z645,(R Z4038 u100 100),Z645,Z645⟩,(R u60 Z1401 60),Z2222,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3569,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z819,Z4161,Z819,Z819⟩,Z1596,Z2424⟩,⟨⟨Z400,Z3840,Z400,Z400⟩,Z1076,Z1825,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z531,Z3959,Z531,Z531⟩,(R u121 Z1268 121),(R u120 Z2057 120),(R u121 Z2944 121)⟩,⟨⟨Z697,Z4058,Z697,Z697⟩,(R u85 Z1481 85),(R u101 Z2313 101),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R u65 Z127 65),(R u65 Z127 65)⟩,Z920,Z1636,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u65 Z449 65),Z3886,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1112 85),(R u101 Z1898 101),(R u120 Z2837 120)⟩,⟨⟨Z557,Z3981,Z557,Z557⟩,Z1332,(R Z2138 u44 44),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z748,(R Z4079 u100 100),Z748,Z748⟩,Z1519,Z2349,Z3300⟩⟩,⟨⟨⟨Z175,Z3713,Z175,Z175⟩,Z970,(R u37 (R u1 Z1677 1) 37),(R u114 Z2574 114)⟩,⟨⟨Z484,Z3918,Z484,Z484⟩,Z1180,(R u101 Z1938 101),(R u120 Z2901 120)⟩,⟨⟨Z595,Z4019,Z595,Z595⟩,Z1366,Z2185,(R u60 (R u52 Z3061 52) 60)⟩,⟨⟨Z780,Z4102,Z780,Z780⟩,Z1545,Z2374,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3491,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z807,Z4132,Z807,Z807⟩,Z1580,Z2402⟩,⟨⟨Z334,Z3774,Z334,Z334⟩,(R Z1038 u116 116),Z1788,Z2646⟩,⟨⟨Z510,Z3943,Z510,Z510⟩,(R u120 Z1224 120),Z2011,(R u121 Z2932 121)⟩,⟨⟨Z651,Z4043,Z651,Z651⟩,Z1406,Z2262,Z3200⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,(R u65 Z71 65),(R u65 Z71 65)⟩,Z823,Z1600,Z2428⟩,⟨⟨Z404,Z3868,Z404,Z404⟩,(R u21 Z1083 21),(R u52 Z1837 52),(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨Z542,Z3964,Z542,Z542⟩,(R u121 Z1280 121),(R u57 Z2070 57),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z702,Z4064,Z702,Z702⟩,(R u85 Z1490 85),(R u101 Z2322 101),Z3257⟩⟩,⟨⟨⟨Z139,Z3654,Z139,Z139⟩,(R u114 Z924 114),Z1646,Z2471⟩,⟨⟨Z460,Z3898,Z460,Z460⟩,(R u21 Z1131 21),(R u37 Z1906 37),(R u120 Z2841 120)⟩,⟨⟨Z564,Z3989,Z564,Z564⟩,(R Z1337 u92 92),(R Z2143 u44 44),(R u57 Z3010 57)⟩,⟨⟨Z757,Z4083,Z757,Z757⟩,Z1530,Z2359,(R u120 Z3310 120)⟩⟩,⟨⟨⟨Z184,Z3719,Z184,Z184⟩,Z980,(R u101 (R u65 Z1703 65) 101),(R (R u114 Z2589 114) u116 116)⟩,⟨⟨Z491,Z3923,Z491,Z491⟩,Z1190,(R u37 Z1959 37),(R u120 Z2909 120)⟩,⟨⟨Z604,Z4023,Z604,Z604⟩,Z1385,(R Z2194 u44 44),(R u57 Z3111 57)⟩,⟨⟨Z785,(R Z4107 u100 100),Z785,Z785⟩,Z1550,Z2378,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3521,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z811,Z4140,Z811,Z811⟩,Z1585,Z2413⟩,⟨⟨Z346,Z3817,Z346,Z346⟩,(R u21 Z1052 21),Z1811,(R u60 (R u52 Z2667 52) 60)⟩,⟨⟨Z516,Z3947,Z516,Z516⟩,(R u120 Z1228 120),Z2029,(R u121 Z2936 121)⟩,⟨⟨(R Z665 u69 69),Z4049,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u60 Z1412 60),(R (R Z2275 u100 100) u124 124),Z3207⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3610,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 (R u1 Z836 1) 21),Z1606,Z2432⟩,⟨⟨(R u1 Z411 1),Z3876,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1104 85),(R u37 (R Z1888 u5 5) 37),(R u120 Z2794 120)⟩,⟨⟨Z546,(R Z3969 u100 100),Z546,Z546⟩,Z1309,(R u121 Z2096 121),(R u57 Z2956 57)⟩,⟨⟨Z713,Z4068,Z713,Z713⟩,Z1504,Z2333,Z3261⟩⟩,⟨⟨⟨Z155,Z3665,Z155,Z155⟩,(R u114 Z928 114),(R Z1654 u92 92),Z2476⟩,⟨⟨Z471,Z3904,Z471,Z471⟩,(R u85 Z1157 85),(R u37 Z1911 37),Z2851⟩,⟨⟨Z577,Z3997,Z577,Z577⟩,Z1341,Z2161,(R u57 Z3014 57)⟩,⟨⟨Z772,Z4089,Z772,Z772⟩,Z1537,Z2366,Z3319⟩⟩,⟨⟨⟨Z262,Z3735,Z262,Z262⟩,(R Z985 u81 81),Z1727,(R (R u114 Z2593 114) u116 116)⟩,⟨⟨Z497,Z3927,Z497,Z497⟩,(R Z1205 u56 56),(R u37 Z1969 37),(R u57 Z2915 57)⟩,⟨⟨Z613,Z4028,Z613,Z613⟩,(R Z1389 u92 92),Z2201,(R u121 Z3137 121)⟩,⟨⟨Z789,(R Z4113 u100 100),Z789,Z789⟩,Z1557,Z2382,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3550,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z815,Z4153,Z815,Z815⟩,Z1589,Z2417⟩,⟨⟨Z353,Z3825,Z353,Z353⟩,(R u85 Z1064 85),(R Z1815 u100 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z521,Z3951,Z521,Z521⟩,(R u57 Z1245 57),(R u120 Z2047 120),(R u121 Z2940 121)⟩,⟨⟨(R Z670 u69 69),(R Z4053 u100 100),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u21 Z1449 21),(R u101 Z2304 101),Z3211⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,(R u65 Z117 65),(R u65 Z117 65)⟩,Z883,(R Z1631 u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u65 Z441 65),Z3881,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1108 85),(R u101 Z1892 101),Z2806⟩,⟨⟨Z551,Z3974,Z551,Z551⟩,Z1313,(R u121 Z2109 121),(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z723,Z4073,Z723,Z723⟩,Z1514,Z2344,Z3293⟩⟩,⟨⟨⟨Z161,Z3689,Z161,Z161⟩,Z959,(R Z1658 u92 92),Z2486⟩,⟨⟨Z475,Z3908,Z475,Z475⟩,(R u85 Z1168 85),(R u101 Z1933 101),(R u120 Z2889 120)⟩,⟨⟨(R Z590 u44 44),Z4013,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1353,Z2167,(R u121 Z3038 121)⟩,⟨⟨Z776,Z4094,Z776,Z776⟩,Z1541,Z2370,Z3325⟩⟩,⟨⟨⟨Z289,Z3758,Z289,Z289⟩,(R u52 Z999 52),(R u114 Z1757 114),(R u52 Z2604 52)⟩,⟨⟨Z501,Z3931,Z501,Z501⟩,Z1216,(R u101 Z1987 101),(R u57 Z2921 57)⟩,⟨⟨(R Z617 u92 92),Z4034,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1393,Z2218,(R u121 Z3150 121)⟩,⟨⟨Z793,Z4119,Z793,Z793⟩,Z1562,Z2387,Z3432⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
