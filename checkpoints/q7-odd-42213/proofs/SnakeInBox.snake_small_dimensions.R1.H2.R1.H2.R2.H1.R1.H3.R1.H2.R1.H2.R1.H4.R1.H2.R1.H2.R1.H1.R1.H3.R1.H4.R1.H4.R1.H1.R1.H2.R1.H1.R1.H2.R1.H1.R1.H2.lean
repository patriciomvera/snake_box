import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2724268 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109964048269376) (lf 57349) (lf 57349)) (lf 35737416605737) (lf 15906513101) (lf 140203907735783)) (node (lf 3422724115) (lf 105015642742935) (lf 522468140014780436) (lf 8523800679)) (node (lf 6936696433977169445004) (lf 9298023808194401697948) (lf 105181121517887267174711324) (lf 141304224686305)) (node (lf 127005875298439) (lf 125908377215173) (lf 15436906723) (lf 1179664))) (node (node (node (lf 11074117765) (lf 139651399532616) (lf 11074117765) (lf 11074117765)) (lf 132504104607917) (lf 16040730831) (lf 62129856946225)) (node (lf 46732801122323) (lf 4228358203) (lf 531476438915366934) (lf 8523833435)) (node (lf 4362346525) (lf 4228309039) (lf 139103053652125) (lf 3195173)) (node (lf 828759099802173604) (lf 12027736546106405347334) (lf 131407143297191) (lf 1867876))) (node (node (node (lf 10134610055) (lf 131956428636256) (lf 10134610055) (lf 10134610055)) (lf 12550840499) (lf 101553901283135817486237712) (lf 974899)) (node (lf 954862087519248530) (lf 68723570860085) (lf 123709622493385) (lf 141304224768221)) (node (lf 29139809902597) (lf 35738289143856) (lf 8523604055) (lf 3178821)) (node (lf 7315365933) (lf 4899528773) (lf 7584129065) (lf 138548935098396))) (node (node (lf 95118293082253) (lf 103915996881045) (lf 5839167571) (lf 1728691)) (node (lf 120407060603027) (lf 106115557187741) (lf 14698569883) (lf 572022031244836926)) (node (lf 1368103) (lf 7121298999747529801888) (lf 53332622835744) (lf 3318163)) (node (lf 7449600047) (lf 745549) (lf 132507057823917) (lf 123157382692916)))) (node (node (node (node (lf 1204357) (lf 125357211287616) (lf 1204357) (lf 1204357)) (lf 62126769446953) (lf 15906611405) (lf 140203907735727)) (node (lf 10134659219) (lf 9076626847213796245654) (lf 119311307530389) (lf 7986798647)) (node (lf 8117414155484147122316) (lf 1564735) (lf 139103053766869) (lf 1157564759124345024)) (node (lf 1384489) (lf 117111747289221) (lf 59930162274341) (lf 123154966773776))) (node (node (node (lf 13221798021) (lf 126458065109076) (lf 13221798021) (lf 13221798021)) (lf 132503030800529) (lf 14966972559) (lf 141303419363505)) (node (lf 46732801122309) (lf 12685107355) (lf 119311441649815) (lf 16980598971)) (node (lf 6510092321) (lf 106115691405495) (lf 1826911) (lf 3227943)) (node (lf 828759099802157192) (lf 127008023060679) (lf 1108012517094375590) (lf 2080894))) (node (node (node (lf 13355901063) (lf 138553766936676) (lf 13355901063) (lf 13355901063)) (lf 12550824083) (lf 132505178595473) (lf 811059)) (node (lf 3691175955) (lf 68723839311925) (lf 1794139) (lf 141304224522429)) (node (lf 10773348923201055662084) (lf 106115691421873) (lf 123710025162959) (lf 3293511)) (node (lf 12684992677) (lf 119310502125765) (lf 925769) (lf 105564391079976))) (node (node (lf 918828891648401540) (lf 846776247694688404) (lf 5839151123) (lf 958549)) (node (lf 119859250954395) (lf 139100906021021) (lf 68725987057755) (lf 9445881521099734106334)) (node (lf 56628540203047) (lf 9445602264933327044768) (lf 123709890961569) (lf 3211625)) (node (lf 16040468655) (lf 1794253) (lf 139104127590605) (lf 138550545711156)))) (node (node (node (node (lf 1409359877) (lf 139650862661696) (lf 1409359877) (lf 1409359877)) (lf 132503030849705) (lf 5436465223) (lf 131407143362735)) (node (lf 10403111059) (lf 101717107974313) (lf 990910679573217476) (lf 17114783927)) (node (lf 4228128791) (lf 35738356211759) (lf 139103322218709) (lf 3187075)) (node (lf 216195324652584968) (lf 1026932878649892996) (lf 129757741858980) (lf 1376296))) (node (node (node (lf 4764852231) (lf 123159664394326) (lf 4764852231) (lf 4764852231)) (lf 1466419) (lf 53331750412361) (lf 9445818464107209818288)) (node (lf 117108525670547) (lf 16845889723) (lf 8191327264458147414166) (lf 1144052860663316666)) (node (lf 106113677893777) (lf 140200686117039) (lf 53332690001999) (lf 3244331)) (node (lf 1532079) (lf 118211393151111) (lf 843877) (lf 105563585773596))) (node (node (node (lf 110512261111943) (lf 139653412798566) (lf 110512261111943) (lf 110512261111943)) (lf 522450545680990244) (lf 132506252353741) (lf 2023651)) (node (lf 5838659591) (lf 33538661785629) (lf 4501428942933745877018) (lf 1153060609606779068)) (node (lf 99517145063557) (lf 141300197744825) (lf 140202699579599) (lf 3244363)) (node (lf 15906218125) (lf 119311039013061) (lf 13282160192310947151912) (lf 125355600674856))) (node (node (lf 113259362508934) (lf 531458844581576742) (lf 14295916691) (lf 8389566517)) (node (lf 33537319477269) (lf 106115557073053) (lf 53332555767885) (lf 9445881518900173848766)) (node (lf 96218610196615) (lf 55531042054213) (lf 8302034753247350751392) (lf 3342701)) (node (lf 12819226767) (lf 5436448837) (lf 1135039063399170220) (lf 116560447045686)))) (node (node (node (node (lf 4630814725) (lf 125357748158536) (lf 4630814725) (lf 4630814725)) (lf 106114751766697) (lf 7449731143) (lf 1144046262788145326)) (node (lf 14161240211) (lf 101717040857256) (lf 990910679573102740) (lf 2056315)) (node (lf 6375858199) (lf 69823350956079) (lf 139103322218653) (lf 3326211)) (node (lf 101716168335497) (lf 56630687899719) (lf 1892455) (lf 1638472))) (node (node (node (lf 9597689991) (lf 138552827412566) (lf 9597689991) (lf 9597689991)) (lf 3959873587) (lf 62128917192781) (lf 958547)) (node (lf 117110136348821) (lf 1548349) (lf 9076798001593970114710) (lf 563017031416119356)) (node (lf 105563922071696) (lf 1144019871287689390) (lf 6510338127) (lf 3178801)) (node (lf 4094042157) (lf 1035941177416278150) (lf 843849) (lf 123155772080156))) (node (node (lf 110512261177481) (lf 99517816152213) (lf 132505178546321) (lf 2056403)) (node (lf 118209782145159) (lf 95507501207548606221221916) (lf 14832853147) (lf 572024230805094494)) (node (lf 125906229436549) (lf 106115557171361) (lf 1144036915530088654) (lf 3293521)) (node (lf 4228259887) (lf 936859236700815496) (lf 68726792429613) (lf 139649252048936))) (node (node (lf 7674638256168252850316) (lf 105015777091751) (lf 981902380739747986) (lf 1040503)) (node (lf 103914654638235) (lf 139100905971885) (lf 53332555702301) (lf 141304359002305)) (node (lf 127004935774343) (lf 11953940561512800755716) (lf 9445746396616225063072) (lf 3342703)) (node (lf 1450033) (lf 7315497029) (lf 69826572574767) (lf 126456051843126))))) (node (node (node (node (node (lf 155655) (lf 116561118134336) (lf 155655) (lf 155655)) (lf 35737416605713) (lf 14832738501) (lf 132507192058063)) (node (lf 5570207763) (lf 7010591510958326464662) (lf 522464291522641940) (lf 8523800663)) (node (lf 8117288054694580748428) (lf 9298023808194401632412) (lf 123709890978005) (lf 141304224686273)) (node (lf 819750800968704134) (lf 117111478853765) (lf 1876069) (lf 85771570872336))) (node (node (node (lf 13221601413) (lf 117661971955796) (lf 13221601413) (lf 13221601413)) (lf 132503030833297) (lf 14966972615) (lf 141303419363565)) (node (lf 29139004465157) (lf 4501284810151336230938) (lf 531472590289027094) (lf 8523833403)) (node (lf 6509830173) (lf 69823216672815) (lf 8265136760400524181660) (lf 3227941)) (node (lf 792726454291169416) (lf 118211393167559) (lf 1108016365720846534) (lf 1884262))) (node (node (node (lf 11208351879) (lf 139653010145376) (lf 11208351879) (lf 11208351879)) (lf 12148170899) (lf 123709085573321) (lf 1007715)) (node (lf 954862087049461892) (lf 68723570860061) (lf 119311374647496) (lf 139105067180253)) (node (lf 55528894308389) (lf 35738289143840) (lf 8523604047) (lf 3227973)) (node (lf 11879686309) (lf 5436416071) (lf 827465) (lf 139648446742556))) (node (node (lf 112710479126669) (lf 846777897163571364) (lf 6107603027) (lf 1126035161941164210)) (node (lf 120409073868947) (lf 139101174472891) (lf 9224371956933029675162) (lf 141304358887615)) (node (lf 30239724216359) (lf 9445602264933595545776) (lf 53332488618016) (lf 3195235)) (node (lf 11879702695) (lf 745551) (lf 139104396091597) (lf 125356405981236)))) (node (node (node (node (lf 1204359) (lf 126456722931776) (lf 1204359) (lf 1204359)) (lf 62126769446929) (lf 15906480269) (lf 132507191861423)) (node (lf 10403094675) (lf 9076653869361651826838) (lf 117112149942421) (lf 7986667575)) (node (lf 8117414157133615890572) (lf 35738356244535) (lf 121510733455517) (lf 1157564758318907584)) (node (lf 26940786663461) (lf 125907840311429) (lf 4280131069392286416932) (lf 126453501706256))) (node (node (node (lf 7231862348606289805445) (lf 131955623329876) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132504104607889) (lf 16040714383) (lf 1153054011731837136)) (node (lf 10182836931262867980292) (lf 16845873339) (lf 122609976533143) (lf 17114816731)) (node (lf 35736342732817) (lf 140200686117051) (lf 53332690034775) (lf 3309863)) (node (lf 163831125229612) (lf 118210990497927) (lf 1108016365720617126) (lf 92369446043676))) (node (node (node (lf 13356032135) (lf 139653278580836) (lf 13356032135) (lf 13356032135)) (lf 1482805) (lf 123709085556937) (lf 679987)) (node (lf 5838659603) (lf 35738221912093) (lf 6376104027) (lf 139104127525053)) (node (lf 99517413531813) (lf 106115691421857) (lf 140202833862871) (lf 3342663)) (node (lf 11611185293) (lf 110514274869385) (lf 925737) (lf 109962437656616))) (node (node (lf 918828892453707908) (lf 846777897163456660) (lf 12470404365078758055954) (lf 958517)) (node (lf 119859250946194) (lf 106115557138605) (lf 53332555816989) (lf 9445881521099734106302)) (node (lf 56628540137479) (lf 9445602263833815416992) (lf 141302345474257) (lf 3342697)) (node (lf 12819226791) (lf 1794255) (lf 139104127590573) (lf 139650057355316)))) (node (node (node (node (lf 4630585349) (lf 116561655005256) (lf 4630585349) (lf 4630585349)) (lf 106114751783057) (lf 6376005711) (lf 1144046262788341966)) (node (lf 12013723795) (lf 106115288719529) (lf 990910679573217428) (lf 16577781975)) (node (lf 6375612439) (lf 4362592311) (lf 123709890928797) (lf 3227907)) (node (lf 97318121824421) (lf 1026937276964839556) (lf 125909249589412) (lf 1474612))) (node (node (node (lf 2617434119) (lf 125358687682646) (lf 2617434119) (lf 2617434119)) (lf 3691421747) (lf 62128917192783) (lf 1153054011731607728)) (node (lf 117110136283283) (lf 12550824091) (lf 9076798002144061571222) (lf 2072701)) (node (lf 123705863938193) (lf 140200551866551) (lf 69825498701911) (lf 3260715)) (node (lf 12483674284) (lf 127007486173319) (lf 6913040425) (lf 109961632350236))) (node (node (node (lf 92918464454789) (lf 138554572243056) (lf 92918464454789) (lf 92918464454789)) (lf 522450545680990228) (lf 132505178579089) (lf 2023635)) (node (lf 5838921751) (lf 68723570810925) (lf 14967087323) (lf 1139548160517701820)) (node (lf 125906229469349) (lf 106115691323553) (lf 1008928926708973774) (lf 3293515)) (node (lf 8707709976289488437388) (lf 119310502109321) (lf 1941613) (lf 126455112319016))) (node (node (lf 113261375774854) (lf 531458844581576726) (lf 14698602707) (lf 7852564533)) (node (lf 51129505521685) (lf 139101174472877) (lf 68725987057749) (lf 9408965512754617893054)) (node (lf 127005338443943) (lf 46734143692805) (lf 9445746397716005191840) (lf 3211631)) (node (lf 16040583343) (lf 6241787981) (lf 1135037413527748780) (lf 117659958689846)))) (node (node (node (node (lf 10000343173) (lf 126457259802696) (lf 10000343173) (lf 10000343173)) (lf 97318390276241) (lf 7449862223) (lf 1144045712428351662)) (node (lf 7748434236364146507923) (lf 105565532897448) (lf 1761367) (lf 8523849851)) (node (lf 423355958903881742) (lf 8523358271) (lf 139103053717709) (lf 3350935)) (node (lf 101716705222821) (lf 47833655336967) (lf 7449927751) (lf 1736788))) (node (node (node (lf 10134560903) (lf 139652339056726) (lf 10134560903) (lf 10134560903)) (lf 3691405331) (lf 62128917192777) (lf 958515)) (node (lf 117110136283269) (lf 35738222026805) (lf 123709622509781) (lf 563017031415988284)) (node (lf 123156108116112) (lf 1144019321196298414) (lf 8523620447) (lf 3227955)) (node (lf 7315267629) (lf 1035945575462789254) (lf 843817) (lf 125354795368476))) (node (node (lf 756683911430455428) (lf 103916265447589) (lf 132506252353681) (lf 2056371)) (node (lf 100065692762246) (lf 95509714830349899919622172) (lf 14967070931) (lf 572024230805094462)) (node (lf 810742502202318980) (lf 106115557105825) (lf 1843297) (lf 3227987)) (node (lf 7449485359) (lf 972888033719779464) (lf 13429734148748914294828) (lf 100067638165556))) (node (node (lf 7674638256168252850312) (lf 105015777091735) (lf 1744981) (lf 974951)) (node (lf 121506572230797) (lf 139100905971869) (lf 68725987057693) (lf 141304358904033)) (node (lf 100617059360903) (lf 117111747322053) (lf 6913040483) (lf 3252619)) (node (lf 35737416622121) (lf 7315628109) (lf 69826438291535) (lf 131953610063926))))) (node (node (node (node (node (lf 141838207991812) (lf 117660629778496) (lf 141838207991812) (lf 141838207991812)) (lf 62126769446957) (lf 15906480325) (lf 132507192058031)) (node (lf 3422740499) (lf 9076653869361651925158) (lf 522468140014665748) (lf 8523800631)) (node (lf 8117414157133615939732) (lf 9298010295745849426076) (lf 139103322218715) (lf 141304224555201)) (node (lf 1035923583082487942) (lf 125907571875973) (lf 7315693637) (lf 109960827043856))) (node (node (node (lf 11074183301) (lf 123159530176596) (lf 11074183301) (lf 11074183301)) (lf 106114751733905) (lf 16040714439) (lf 132507192107217)) (node (lf 46731190509573) (lf 12819341499) (lf 531476438915268630) (lf 17114833147)) (node (lf 4362346513) (lf 8523341879) (lf 9298167940976811278492) (lf 3309861)) (node (lf 828755251310133384) (lf 127007486189767) (lf 1108016365720846502) (lf 1966192))) (node (node (node (lf 13355835527) (lf 126459138850916) (lf 13355835527) (lf 13355835527)) (lf 12550856883) (lf 132505178595529) (lf 1007699)) (node (lf 954862087519248516) (lf 35738221977645) (lf 123159866687688) (lf 139105067180221)) (node (lf 55528894341157) (lf 35738289045536) (lf 123710025195735) (lf 3293509)) (node (lf 12685025453) (lf 5436416069) (lf 827433) (lf 98967321215016))) (node (node (lf 112710479093893) (lf 846777897163571348) (lf 5704933395) (lf 1024117)) (node (lf 102265051635858) (lf 103916399665309) (lf 1810525) (lf 140204578824383)) (node (lf 30239321546759) (lf 9445602264933595545760) (lf 123710025212065) (lf 3228003)) (node (lf 12819243183) (lf 181425459019852) (lf 139104396091565) (lf 126455917625396)))) (node (node (node (node (lf 9798992004) (lf 131954281152576) (lf 9798992004) (lf 9798992004)) (lf 91882494582086001678942224) (lf 8707854109071898083468) (lf 140203773452495)) (node (lf 12013707411) (lf 9076653868811560468630) (lf 121510599237781) (lf 17114783975)) (node (lf 4228128795) (lf 4362592315) (lf 139103053766813) (lf 1157563658807279808)) (node (lf 2751782949) (lf 125908377182341) (lf 130307497435301) (lf 139647641436176))) (node (node (node (lf 1105927) (lf 138552693194836) (lf 1105927) (lf 1105927)) (lf 8855301943827497320616) (lf 8781650092566125265038) (lf 1153054011731837104)) (node (lf 10182981046450943836164) (lf 12819325107) (lf 135804653068439) (lf 17114816699)) (node (lf 53330676293661) (lf 106115691372719) (lf 69825498701915) (lf 3162411)) (node (lf 1433773) (lf 127007083520135) (lf 9076870067985174806694) (lf 98966515908636))) (node (node (node (lf 92918464454791) (lf 131956831289446) (lf 92918464454791) (lf 92918464454791)) (lf 33538661720085) (lf 132505178579145) (lf 4501537042519412064306)) (node (lf 47832446984211) (lf 68723839311917) (lf 6241869907) (lf 1153060609606910172)) (node (lf 95119098552453) (lf 141300197744829) (lf 140202833862863) (lf 3162443)) (node (lf 15906218149) (lf 119311039013063) (lf 7583899689) (lf 117659019165736))) (node (node (lf 113809185431687) (lf 1499191) (lf 14430150867) (lf 8389566565)) (node (lf 1286173) (lf 106115557138589) (lf 68725718605909) (lf 9445881521099733975230)) (node (lf 10847144907794660253702) (lf 1613893) (lf 123709890896033) (lf 3178861)) (node (lf 11745419407) (lf 14631420108) (lf 130307497500845) (lf 105565330604086)))) (node (node (node (node (lf 2483200005) (lf 117661166649416) (lf 2483200005) (lf 2483200005)) (lf 132504104607919) (lf 7449747535) (lf 1144046262788341934)) (node (lf 14161207443) (lf 106115288703145) (lf 972894631594852500) (lf 16577781943)) (node (lf 6375858209) (lf 69823350956087) (lf 139103322218701) (lf 3252619)) (node (lf 101716168335525) (lf 1630279) (lf 1062975421309026468) (lf 1490998))) (node (node (node (lf 4764917767) (lf 126458199326806) (lf 4764917767) (lf 4764917767)) (lf 3959857203) (lf 53331750412305) (lf 1153054011597390000)) (node (lf 99516339626117) (lf 16845856923) (lf 9076770979996205891734) (lf 68727731888189)) (node (lf 123708011454621) (lf 140200551833775) (lf 6510338135) (lf 3309867)) (node (lf 1417261) (lf 127008023044231) (lf 925799) (lf 116558702215196))) (node (node (node (lf 110510650499205) (lf 139654083887216) (lf 110510650499205) (lf 110510650499205)) (lf 522446697188851732) (lf 132506252353737) (lf 2023603)) (node (lf 47832446984199) (lf 68723570810909) (lf 14832853203) (lf 1153060608667254972)) (node (lf 125905424130181) (lf 141300197744817) (lf 1144037465621479638) (lf 3342667)) (node (lf 1433647) (lf 972891882211819716) (lf 68727060930661) (lf 131952670539816))) (node (node (lf 7674566190327676371080) (lf 531454995955236886) (lf 14430134419) (lf 7852433461)) (node (lf 51131384569877) (lf 139101174472861) (lf 53332555767837) (lf 141304359002353)) (node (lf 100616656707719) (lf 55531042086981) (lf 9445746397716005126304) (lf 3244399)) (node (lf 16040452239) (lf 7315529805) (lf 1957999) (lf 123157516910646)))) (node (node (node (node (lf 11074084997) (lf 131954818023496) (lf 11074084997) (lf 11074084997)) (lf 132503030833321) (lf 14027448519) (lf 1974385)) (node (lf 1220629) (lf 105565532881064) (lf 531476438915366982) (lf 8389615707)) (node (lf 1318945) (lf 4228341815) (lf 121510330736797) (lf 3178773)) (node (lf 101716168319113) (lf 56630687948871) (lf 6912794663) (lf 1753174))) (node (node (node (lf 11208302727) (lf 125359358771296) (lf 11208302727) (lf 11208302727)) (lf 11289668611578937106450) (lf 53331750363153) (lf 1007735)) (node (lf 810733704834072708) (lf 68723839311931) (lf 119311441764553) (lf 563017030879117372)) (node (lf 1351717) (lf 1581121) (lf 69825364451415) (lf 3178813)) (node (lf 4094009381) (lf 1035945575865442438) (lf 6912811049) (lf 126454307012636))) (node (node (lf 900799099506311300) (lf 103916265447573) (lf 8855378520966094717072) (lf 1859795)) (node (lf 117657878806662) (lf 95509714816837451367415836) (lf 16846151899) (lf 572024230804963390)) (node (lf 1026915284316102788) (lf 106115288670369) (lf 53332622934096) (lf 3277139)) (node (lf 4228243495) (lf 972891882211819656) (lf 139104396091621) (lf 109963242962996))) (node (node (lf 7674638256168252833928) (lf 101717107859607) (lf 51132995510293) (lf 974935)) (node (lf 121506840682645) (lf 139100905906333) (lf 68725718556749) (lf 141304358904001)) (node (lf 127005875364007) (lf 125907840344261) (lf 194620404039779) (lf 3187075)) (node (lf 35737416622097) (lf 14027432133) (lf 69826438291503) (lf 138550679928886))))) (node (node (node (node (node (lf 1106053) (lf 123158187999296) (lf 1106053) (lf 1106053)) (lf 35737416572945) (lf 13758931085) (lf 140203907735759)) (node (lf 3025491222364862709779) (lf 9076653869361651925142) (lf 121510599237843) (lf 7986798679)) (node (lf 8117414157133615939724) (lf 9298023808193998979228) (lf 123709890977949) (lf 141303419248833)) (node (lf 1035927981531652230) (lf 125908377247941) (lf 6778560549) (lf 117657408552976))) (node (node (node (lf 13221666949) (lf 125358553464916) (lf 13221666949) (lf 13221666949)) (lf 132504104607913) (lf 16040845519) (lf 132507192107185)) (node (lf 46732801187861) (lf 12685107379) (lf 4353854987594686316566) (lf 16980599003)) (node (lf 6509830161) (lf 8523341871) (lf 9298154428528259072156) (lf 3211559)) (node (lf 828759099802173576) (lf 113812943986823) (lf 1071983720075411622) (lf 2064508))) (node (node (node (lf 11208417415) (lf 131956697071716) (lf 11208417415) (lf 11208417415)) (lf 12282388627) (lf 132506252353743) (lf 1007667)) (node (lf 1237015) (lf 35738221977629) (lf 123159866671304) (lf 141304224653533)) (node (lf 55528894275589) (lf 35738154827808) (lf 140202833862875) (lf 3227975)) (node (lf 15906250925) (lf 114912455614661) (lf 6778593321) (lf 100066832859176))) (node (node (lf 112711552966797) (lf 828761849185206420) (lf 6107619411) (lf 958565)) (node (lf 119857237680274) (lf 139100906021045) (lf 53332555817045) (lf 140203773386943)) (node (lf 56628540153895) (lf 9445602264933595480224) (lf 141302345490593) (lf 3309923)) (node (lf 11879702671) (lf 1695949) (lf 132507057627309) (lf 131953475846196)))) (node (node (node (node (lf 1089541) (lf 138551351017536) (lf 1089541) (lf 1089541)) (lf 106114751783081) (lf 1695823) (lf 140203773452463)) (node (lf 14161191059) (lf 106115288719541) (lf 121510330671253) (lf 17114783959)) (node (lf 6375612443) (lf 69823350956091) (lf 123709890928845) (lf 3162371)) (node (lf 3288670247) (lf 954875284611965060) (lf 129757741859012) (lf 1277980))) (node (node (node (lf 1543577607) (lf 139652204838996) (lf 1543577607) (lf 1543577607)) (lf 8855234388183685070992) (lf 1712209) (lf 1085498367919390896)) (node (lf 99516339626131) (lf 12819325083) (lf 9076798002144061571270) (lf 16846119099)) (node (lf 53330676293649) (lf 140200686117047) (lf 6510338139) (lf 3195179)) (node (lf 1532077) (lf 127008023109831) (lf 7584145509) (lf 100066027552796))) (node (node (node (lf 110510650499207) (lf 138553901154406) (lf 110510650499207) (lf 110510650499207)) (lf 270245118056103956) (lf 114912724066449) (lf 2056439)) (node (lf 3691175943) (lf 68723839311901) (lf 6376087635) (lf 1153060609606910140)) (node (lf 125905692598437) (lf 106115691389089) (lf 140202699612375) (lf 3195211)) (node (lf 15906349229) (lf 119310502125705) (lf 598057) (lf 123156577386536))) (node (node (lf 95667176464518) (lf 279253416822489110) (lf 14698586323) (lf 8389566549)) (node (lf 33537319477275) (lf 139101174472885) (lf 68725718605853) (lf 9445881521099197104318)) (node (lf 100617059377319) (lf 46734412161093) (lf 9445746397716005191888) (lf 3309933)) (node (lf 16040452263) (lf 1679437) (lf 1080994217999302828) (lf 109963377180726)))) (node (node (node (node (lf 4630683653) (lf 123158724870216) (lf 4630683653) (lf 4630683653)) (lf 132503030849681) (lf 6375989319) (lf 1080995317645164718)) (node (lf 12013756563) (lf 105565532897460) (lf 990909030104334484) (lf 16577650871)) (node (lf 6375858203) (lf 4362592303) (lf 123709890863261) (lf 3293443)) (node (lf 101716705222823) (lf 47834058006599) (lf 129757741613220) (lf 1572928))) (node (node (node (lf 4765048839) (lf 131955757547606) (lf 4765048839) (lf 4765048839)) (lf 3557187603) (lf 53331750395977) (lf 1007733)) (node (lf 117108525670533) (lf 9224227824150620029082) (lf 9076798002144061472918) (lf 563017031416119388)) (node (lf 123708011454609) (lf 864796144299327662) (lf 69825498701903) (lf 3326251)) (node (lf 3288703013) (lf 963883583378350214) (lf 7584145449) (lf 117658213859356))) (node (node (node (lf 110512261111941) (lf 139654889193596) (lf 110512261111941) (lf 110512261111941)) (lf 522450545680875540) (lf 123709085524113) (lf 2056419)) (node (lf 118209782145171) (lf 68723570745373) (lf 16846135515) (lf 2089087)) (node (lf 125906229502117) (lf 141300197744801) (lf 1144037465621446862) (lf 3178833)) (node (lf 3288719399) (lf 7969930299079227113608) (lf 68726792429645) (lf 138549740404776))) (node (node (lf 7674638247921714299016) (lf 531458844581478422) (lf 14698569875) (lf 2023543)) (node (lf 88521223397525) (lf 103915996946589) (lf 68725987057741) (lf 141304359002337)) (node (lf 127005875314855) (lf 55531042021381) (lf 9445746397715736690848) (lf 3285391)) (node (lf 8781505959783715618958) (lf 6241755205) (lf 69826572574823) (lf 125356540198966)))) (node (node (node (node (lf 13221568645) (lf 138551887888456) (lf 13221568645) (lf 13221568645)) (lf 106114751766673) (lf 14966989007) (lf 62129856946257)) (node (lf 29139004465171) (lf 1531963) (lf 423386199232135190) (lf 8389615675)) (node (lf 2214830097) (lf 8523341883) (lf 139103053717661) (lf 3178789)) (node (lf 6789194545579406164104) (lf 47834057990151) (lf 61029808136231) (lf 1835104))) (node (node (node (lf 13355786375) (lf 126458870415456) (lf 13355786375) (lf 13355786375)) (lf 12282405043) (lf 62128917192721) (lf 974931)) (node (lf 954848892909928580) (lf 33539064504349) (lf 123709622509769) (lf 563013732344234044)) (node (lf 29140078370853) (lf 35738221944865) (lf 69825364418639) (lf 3277117)) (node (lf 7315234853) (lf 1646665) (lf 925797) (lf 131951865233436))) (node (node (lf 86321394720901) (lf 101716973625493) (lf 1728595) (lf 1859763)) (node (lf 6107144219) (lf 106115557187765) (lf 14967070875) (lf 572024230268092478)) (node (lf 1026919682631049348) (lf 141300197695649) (lf 53332622934048) (lf 3178845)) (node (lf 7449468967) (lf 972891882211803272) (lf 132507057823949) (lf 117659824472116))) (node (node (lf 1543675923) (lf 135802102669479) (lf 522468140014780484) (lf 974903)) (node (lf 121506572181645) (lf 7084401006900703232156) (lf 68725718556701) (lf 141304358772929)) (node (lf 127005338427527) (lf 112713432342661) (lf 15504023779) (lf 3219847)) (node (lf 62126769446959) (lf 14832771277) (lf 13503521126143398363182) (lf 139650191573046))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x216609083130685 0xe761ce85310939 0x216e3fc85b50ff5 0xa0e14186550515) (w 0x9aa145c23f050d 0x1b7242ec0b502a2 0x1a14192885f8d36 0x218e23084a090c3)) (q (w 0x21960e481cb0201 0x219e35b864508fd 0xcae19583310365 0x21a631f86450db9) (w 0x127e252863f093d 0x12ba252c40700d1 0x2182435c68f0aa2 0x197c2d2486d8a76))) (q (q (w 0x1b403b486f8caa 0x1ba2035c3ed00d6 0xe42036c6530cb2 0x124424985dd004e) (w 0x1de23786a70d9a 0x3de07b808b01c9 0x40c08582a901d5 0x21ce323827290e3)) (q (w 0x21d6320864b0941 0x21de36686590925 0x34c43cc23304e5 0x21f635286cc90f7) (w 0x12ca43fc4610901 0x1a6c35d48818d1e 0x9a40ce82649107 0x12c432984b6910b)))) (q (q (q (w 0x12de2a483a30963 0x221e05d83830929 0x22260f58279030d 0x1f9c3f485dd0fc5) (w 0x22362ee87a09117 0x223e35286f90da1 0x2024448c5dd10f9 0x224e4078811101a)) (q (w 0x1f643eb88910fa1 0x1dfc3a748918faa 0x225e35286d0912b 0x1e5a44cc2ef111d) (w 0x226e3ca87910526 0xea434981770b51 0x227e1d485a8913b 0x1e743cc889d0f21))) (q (q (w 0x12d244ec7950f46 0x1a6c36c48a18752 0x229611982549147 0x1582453c6450db1) (w 0x19a424248a98a66 0x1e4414a8796890b 0x22b61bd84909157 0x12c2457c6a50d9d)) (q (w 0xc5436e48b18756 0x22c62a588b09167 0x20f245ac6f7112d 0x19e436d48b78b62) (w 0x22ee32a82649173 0x229245ec2190365 0xdec24c48a58cd6 0x2306113836a917f))))) (q (q (q (q (w 0x93a461c3090689 0x1b52127c2570c76 0x19e436e42578bba 0x231e34c86dc918b) (w 0xf9439a87610ea5 0x18240d948c98356 0x23360ba82889197 0x2cc467c24304c9)) (q (w 0x234e113836291a3 0x9aa46ac3ab0019 0xbbc36848d78296 0x6ac38d873691b3) (w 0x236e23684928e6f 0x120a46ec691050d 0xbec36848df88c2 0x238e35481b291c3))) (q (q (w 0x6ca472c51f0925 0x178c36a48e78386 0x1262475c52111d3 0x23b61bd851d0162) (w 0x1e94477c5bf0f41 0x23ce123800c91e3 0xa0a47ac2fb04c9 0xccc0d948f782de)) (q (w 0x23ee27987a691f3 0x237a2b3c5670da1 0x1a8436e48df8cd2 0x23fe2ee862a91fb) (w 0x240632986610511 0x15ba481c6a709c5 0x192c24149058a2a 0x1cd639a81aa920f)))) (q (q (q (w 0x69a484c5f70dc1 0x1464470490b82f2 0x243e212861a921b 0x1a541d688f30511) (w 0x38427148f382ee 0x87431a40e188ee 0x21a425049118bca 0x245634b82889227)) (q (w 0x69a47ac23f11e9 0xb5435d4917844e 0x135c331491989f6 0x247628e88be9237) (w 0x247e342831504e1 0x198a490c3810b25 0x192c12949238d5e 0xf9444a8772924b))) (q (q (w 0xd12493c5ff112b 0x24ae09489298636 0x1c4a496c6a50dd1 0x14398892f8ef6) (w 0x164c0e685f09263 0xbe40d949338b1e 0x24bc3a8493585ce 0x942497c3e5000a)) (q (w 0x1dec3a849378466 0x1a0c299849c9273 0x24f62f4858e9277 0x198a49fc5e90b21) (w 0x9c24a0c2490d52 0x251634289438466 0x251e17482fd0365 0x26a38cc71b0e31)))))) (q (q (q (q (q (w 0x914331471b8486 0x11fc1b6858e9293 0x233e05788ce9297 0x1ada4a6c2450365) (w 0xc544a2494f8d36 0x25463538662928b 0x13d44a9c0a70901 0xc9436e49558cea)) (q (w 0x2566194836492af 0x18b420e85e707d9 0x71c315495b8c66 0x1a2c43d495d8c66) (w 0x18ac4ae85f290f7 0x78c0cb818292bf 0x258e35681b292c3 0x158a4b2c2c9068d))) (q (q (w 0x1c4c0024967885e 0x19bc35d47138e2a 0x7ac0f183628e2b 0x954325848092d3) (w 0x7ac0f1836692d7 0x18cc20085f292db 0x11cc491496f8c5a 0x25ce164871492e3)) (q (w 0x1fba4bac7370ef1 0x1ada1b8c7f706e2 0x2534143497787f2 0x274242497982fa) (w 0x25f611f826292f7 0x25e412282b10cc5 0x6ca4bfc17d0366 0xdcc40c498182e6)))) (q (q (q (w 0x24c40d5498386ee 0xb2432382529263 0x94a4b9c66f12e6 0x92433149858cde) (w 0x1cc639881aa930f 0x262624086450d6d 0x6ca3a8c75107c9 0xb940d9498b85be)) (q (w 0x191435d42e585ee 0x9924c7c47f131b 0x17ac2c849918392 0x265632386dc9327) (w 0x124cbc4f108fd 0x157a387c7110e1e 0x31c24f471189ea 0x266e1b6847e9333))) (q (q (w 0x9da4cec245056d 0x1baa4cfc68b0626 0x190413749a18d4a 0xc3c4ba426f84ee) (w 0x1b6436e81e10bfe 0x268e1c6859284ef 0x269633685d50d6d 0x269e12986470d75)) (q (w 0x198a4d4c38d0931 0x1f224d5c471048e 0x21fa4d6c7ed02ee 0x26be053867509ea) (w 0x94a459c6851165 0xc4c4a149b1814e 0x26d6091855e9367 0x198a4dbc46d0965))))) (q (q (q (q (w 0x1ec2159c2b50566 0x191424e42b585aa 0x262e175898a9373 0xc0618081af060d) (w 0xd0a183c01d07bd 0xc6c36e49bb823a 0x18b24dfc541137b 0x98a4e0c6330802)) (q (w 0x71c367865b0386 0x27162fb86d89387 0xce24e3c4ff0901 0x16a24e4c1ad035e) (w 0xcb40d949cb8afe 0x1c06e49cd8652 0x183c0d949cf8012 0x274e2a484ae93a3))) (q (q (w 0x27562398545095d 0x1a5c06b84750969 0x276609a810a93af 0x1a5c197854b0dd9) (w 0xb8417881b293b7 0x1a6c27f86ba93bb 0x57413149df8cde 0xa224f0c1af0482)) (q (w 0x18624f1c0490096 0x17f446449e5884a 0x15fc2d249e78bf6 0x27ae2a0886093d3) (w 0xda2253c64b094d 0xcb44ee49ed842a 0x25624f7c36906d6 0x88410a81b313ba)))) (q (q (q (w 0x112c2bc495993de 0x15da4f9c51513e3 0x15ca4fac4470a92 0x16b24fbc5450a0e) (w 0x196c13249f9872a 0xcb411081b293f7 0x27f61b2836b0652 0x220a4ffc17d0509)) (q (w 0x146405f4a018cca 0x280e38286d10a22 0x217a502c3290365 0x28262a08a078cf2) (w 0x282e348832f0509 0x9aa4dbc4bb136d 0x168a506c01b003a 0x1bfc4ed4a0f8bea))) (q (q (w 0x1184332848093b7 0x16ec40d4a1189fe 0x17743674a138b9e 0x242633c8908942b) (w 0x239a1ccc3990945 0xfc2d448e783ca 0x9ac12088e6942f 0x218a473c36b04ca)) (q (w 0x17dc4514a198cfa 0x28762a08a189437 0x1a342d686570dd5 0x288632f8262943f) (w 0x99a511c68d0b51 0x11543194a258cbe 0x1c6638c8004944f 0x12c2514c5450961))))))) (q (q (q (q (q (q (w 0x17144234a2b8a96 0x6041444a2d8b96 0x28c634189be945f 0x23e2519c2a50671) (w 0x56413348f9866a 0x28de0f78284946b 0x1a4435283350dd6 0xa2c0f582889473)) (q (w 0x111c3194a3b847e 0x1aa451d81b2947b 0x1a544ff4a3f8c9e 0x290634a828a93ff) (w 0x28ca521c3950939 0xf72519c28b1476 0x26441334a45875a 0x22062a588809323))) (q (q (w 0x277a523c2ab0cc5 0x8408549df859e 0x1a0c34d89be9493 0x8fc5198264937f) (w 0xcbc348828a9467 0x29364b186ea9497 0x1254527c38102b9 0x11541ee4a5184ce)) (q (w 0x2c00380be94a7 0x295e288849294ab 0x29662ef837d0b1d 0x296e17982e30365) (w 0x271a52ec395141d 0xc124e3c675014e 0x1baa52fc1ad0362 0x15fc2d14a618cb6)))) (q (q (q (w 0x29961d68a5294c7 0x1bc4376860912c5 0x213c16787bc94cf 0xf9449c874294d3) (w 0x172c40e493986f2 0x8841b54a6b8b9e 0x195c2ca4a6d85d6 0xd92538c6cd14df)) (q (w 0x1bc2473c2ef11ce 0x572377c6ef0c9e 0x1292378c0210396 0x12fc25b44a58046) (w 0x292e1478a4a896f 0x242a458c4bf1161 0x1a1c1ce490b80a2 0x267e069899e873b))) (q (q (w 0x25e24e1c2f91385 0x1a1436e49798d2a 0x29d627d89b494e7 0xe624bfc69512fd) (w 0x1c5c00243998d0e 0x1a1e39681aa800b 0x6aa38bc72f0355 0x1cec11e41ab8e66)) (q (w 0x1cb63a683e4847b 0xf92397c74f07c9 0x1d541f247338ea6 0x1cee3ad846a87cb) (w 0x15f2235c75d08d5 0x1d8c2be474d8eca 0x15f63b3857c8e9f 0x1cb2343c77d0d0d))))) (q (q (q (q (w 0x1dfc390472d8efa 0x1c5e3bf87168e43 0x1d3a397c77f0e5d 0x1dec391474f8efe) (w 0x1ca63bd87288e47 0x1d1a3a1c77b0e85 0x1dec11e47478ef6 0x1cee3bd873a847b)) (q (w 0x6aa3a6c77b0e99 0x1d843a241ab8eee 0x1d263b087488e8b 0x123a9c7610eb1) (w 0x1d8439940058ec2 0x1d564bc82828e67 0x1aa03bc3e900ed 0x181c1f6406b800e))) (q (q (w 0x1d6e189887a8eb3 0x323aec54d07d9 0x126423887618706 0x1f023b1c5110926) (w 0x20623b2c2c70592 0x24c23b3c5cf0b8a 0x5043bbc237046a 0xf7a3bdc24f04a6)) (q (w 0xf7a3bec4550702 0xd1a3bfc455070a 0x34c1394979858e 0x1a542d44a778626) (w 0xbfa53dc17714f3 0x1b3431a86a9043a 0x18aa53ec5dd0daa 0x1d7253fc5df08a2)))) (q (q (q (w 0x73c3684a818a8e 0x57a542c5ef1507 0x5e448581a50386 0x2a26192887a950f) (w 0x1ab44c8830304c9 0x8cc12943038cb6 0x54c12182669517 0x237647c88dc951b)) (q (w 0xb1c547c31b0685 0x2a4e300862c9523 0x24b437681f3066d 0xe6c38943378d4a) (w 0x2a56250849f08d2 0x99a105c20b0689 0x170c4254a9782a2 0x172440c4a999042))) (q (q (w 0x170c3f74a9b8b7e 0x170c4094a9d8fee 0x16fc4294a9f904e 0x16fc4264aa19092) (w 0x2a143664aa38b62 0x19943338848950b 0x2a96223856e8ccf 0x1a9424884051509)) (q (w 0x207a553c51110fa 0x1692554c8490b86 0x2ab63008aab82ee 0x942557c6910afe) (w 0x2812558c1430ce6 0xdac1b28213043e 0x28161968368843f 0x2ace10f8a5b0426)))))) (q (q (q (q (q (w 0x1a642d685f50db5 0xae41a34ab58cae 0x2ae60128262956f 0x6cc4f0c9e10482) (w 0xdac1b289c303ca 0x1bc408548e791ce 0x10e42b14abb84d6 0x10240e685ee957b)) (q (w 0x195436786d104c6 0x71c4714abf8c9e 0x2612471c6d50da2 0x1bb238ac7150c8e) (w 0xbbc47349858d4a 0x940e6815c91cf 0x1b4432d826304ca 0x27841324ac18daa))) (q (q (w 0x14ec2af49e18482 0x2b1618483609587 0xf9247ec52d11f9 0x134221cc4330872) (w 0x2bc0064ac78d42 0x2b2e32c84b49593 0xd1a566c52f0abd 0xfe42424acf8412)) (q (w 0x2b4e11d827295a3 0x11fa56ac4e71599 0x14b42af4ad789ce 0x2b6e347898495b3) (w 0x1b4256ec28f12f9 0x6ac39f4adf8d52 0x2af216ec2dd0e7f 0x13ac56c4abd89e2)))) (q (q (q (w 0x2b66014839089d7 0x2b86192853b0dc1 0x2b8e28f80b90925 0x21aa572c4090da1) (w 0x146c4564ae78746 0x2bae323827095d3 0x2bb602f805500f9 0x1202577c6f91309)) (q (w 0xa3c1434af189ca 0x2bd618f86dc95e7 0x1ef257bc6a30a76 0x158a57cc7b30752) (w 0x1cf416c4afb89e6 0x14e42b042d98d0e 0xe4257ec4390e7b 0x42c24b84070046))) (q (q (w 0xc5c1a24aff8172 0x2c0e34f86ba9603 0x76c36d4b058586 0x76c3704b0783b2) (w 0x1be44574b0983b2 0x1b6c2fa86309617 0x9a411f829a961b 0x2bac5834b0f84d6)) (q (w 0x1d5a575c1d903ae 0x12ba3abc4410e5a 0x992588c6930752 0x12ca589c23f051e) (w 0x24b258ac46d097a 0x1bd456d4b178dea 0xd8c1758a669633 0x2c6e37e828f065e))))) (q (q (q (q (w 0x36458ec0d70019 0x2c860dc86be963f 0x2c4a581c2bd1605 0x18043194b2385de) (w 0xa3c177897c964b 0x1fb438187fa964f 0x196c3684b298ffa 0xbbc596c2691657)) (q (w 0x2cc639b8770965f 0x2cce18786a31189 0x2cd637a86f91019 0x2cd4408870310a9) (w 0x203c37e8856966b 0x1bba59acb3510a6 0xea42d14b378c02 0x1b6259dc6011673))) (q (q (w 0x2cf629b8561082a 0x32579c23f15e5 0xc341a14b3f8052 0x5f41464b41857a) (w 0x2d162f2815c9687 0x1c32590c1bb1641 0x1c3637686f30c02 0x2d1e23684bd1141)) (q (w 0x2bca5a4c53b140d 0x2ec0064af38d2e 0x2d3618486dc9697 0x157a5a7c0c70961) (w 0x1dd42ff4b518232 0x1254201852496a7 0x2d5e303892c96ab 0x2d6617c85e5115d)))) (q (q (q (w 0x219a5adc6f5112d 0x2b0a5aec3f107ea 0x1dbc2ed4ac389f6 0x1de42ff4b5f8e66) (w 0x2d8e279855e96c3 0xd125b2c69d0d75 0x5f42d24b678632 0x1bd45ac4b698c0a)) (q (w 0x2c6c1108a6696d7 0x2c6e37e8691065e 0x1b7436f86810bfd 0x2dbe32b86f296db) (w 0x90c059899114a1 0x36425a4a51910e 0x1bb25b8c6970756 0x1a9437a8b5911f2))) (q (q (w 0xc3c3518b6c96e7 0x2db639788c90ee6 0x1b7a5bac46308fd 0x1b4a31ec6e10c7a) (w 0xcac53346df8d52 0xcac52646e18dfa 0x293637e8221042a 0x2c4e17680b91625)) (q (w 0x180452686011381 0x11b45884b778dfa 0x7bc0d94b11897a 0x195c35485a90b46) (w 0x2de636a86d10bca 0xf725bdc6270d9d 0x100c1c84b7d8752 0x2cc5bfc493092a)))))))) (q (q (q (q (q (q (q (w 0x1aa43674b818012 0x2e1620a87569707 0x157a5c3c6050b55 0x14b43994b8989f6) (w 0x118c56b4b8b8a6e 0x2e3634286da95af 0x157a5c7c5f50c79 0x10943794b9189ca)) (q (w 0x88410a81b29727 0x2d665ac832a972b 0x2e5e25c865d0b51 0xfb25ccc4f30ff9) (w 0x1bc40804b9b8746 0x85c03c4b9d84d2 0x2e862368886973f 0xd1a1bfc37f07bd))) (q (q (w 0x2cc5a54ba3859a 0x13c22c83dc9697 0xf7400f83d4974b 0x2ea61c983d4974f) (w 0x9925d5c0b30929 0x7cc30b4ab99572 0x2b6e56d892d0c2f 0x1ac25d6c03b07ad)) (q (w 0x3642584baf89ae 0x181c4af4bb18756 0x2ed630486ea9767 0x2ede2f1851b10f9) (w 0x2ee605c82e504c9 0x1b3c55c8b4504c5 0x18625ddc64f0caa 0x7f45804bbd8842)))) (q (q (q (w 0x2efe20283909603 0x1dba5e0c4310e79 0x1d162ed83790e8a 0x2f0e24081c1002e) (w 0x19b42eb837510cd 0x2f160c381a290cf 0x1a24188816904e1 0x2f1e2a784ae8d13)) (q (w 0x1ae259dc68f1675 0x140c1f64bc98592 0x12445e6c50f1797 0x108c25583b6979f) (w 0x2440754bd18092 0x2f5629a855e97a7 0x15da5ebc12d0e21 0x1a0450d4bd98886))) (q (q (w 0x10a402080729437 0x2f6e21183bc8853 0x26825eec54110c5 0x15942b34bdf8d22) (w 0x2f8638086cc8acf 0x1b325f1c5110931 0x2e545024be58bba 0x27f64fe82e314b6)) (q (w 0x2932517c695145d 0x285a526c68d0c02 0x177c31a4a17807a 0x2fa632284a097cf) (w 0x2fae3e885bf0fa9 0x296c1b186271615 0x29d25f6c9a10c12 0x1be44d04bef8a76))))) (q (q (q (q (w 0x27f638189fc97e3 0xd925f9c43b0ac1 0x28625faca6d0656 0x34c50c4bf78a6a) (w 0x1f2c2dc87d297f3 0x2afe5dd8abe97f7 0x1282527c383149d 0x1d041bc4bbb8cfa)) (q (w 0x49c2af47418e1e 0x48c29d8bf297fb 0x300629a855c97ff 0x1642601c2b91401) (w 0x1f52602c5e102ae 0x14d42b04c078b92 0x1642605c1291813 0x1a0c42f4c0d8afe))) (q (q (w 0x28de0f98a36981f 0x1262608c46d0969 0x2d645f64c13949e 0x3056023818497db) (w 0x305e17a851f111d 0x12424e2c6811389 0x28dc4b14c1988da 0x306e47c86ef0dda)) (q (w 0x307626083810921 0x236a609c4c11825 0x304c13348db8976 0x30860f18184983f) (w 0x144436a4c238506 0x309e22a8634984b 0x2b22559c1371565 0x2c841a34ac9816a)))) (q (q (q (w 0x1a6c45c4c29859a 0x12fc22a85769173 0x230614a88c09857 0x30b6119867f04e5) (w 0x124a617c57f0cc5 0x2cfa618c491004e 0x125c13582650486 0x30d6119864c9867)) (q (w 0x26d261bc53317ad 0x30ee27d8c398a6a 0x30f622a84bf0add 0x30fe05b83830931) (w 0x1c04620c45b0ae9 0x31161d285a29887 0x1ba2623c68d0c1a 0x21c2624c68d0c02))) (q (q (w 0x110c2b8406580ca 0x1a4c59c4c4b8a92 0x81c0928928989b 0x181c2a686ee989f) (w 0x314e163825298a3 0x19a41198c55814e 0x31660e6815a98af 0x16b262dc2f50da9)) (q (w 0x1a4c4504c5d8c1a 0x317e17a86d09143 0x31860a9829504d5 0x1252631c58d092d) (w 0x147c3694c658702 0x2ea65d38ba898cf 0x309c22a84bf0bc6 0x1a9417986ce98d3)))))) (q (q (q (q (q (w 0x1a944864c6b8bd6 0x12cc21184b498db 0x124c201849498df 0x2d565aa849298e3) (w 0xd12639c1290abd 0x1a6c4594c75840e 0x31e609a857498ef 0x31ee25780490965)) (q (w 0xd1263ec4050bdd 0x32061898c7f8252 0x164a641c5dd0b21 0x96c2c84c85871e) (w 0x17742f18390990f 0x1ba430b86ec9913 0x322e11486328c2f 0x94a646c53318ed))) (q (q (w 0x314a647c2330ce2 0x12f45744c538466 0x19fc4394ae988da 0x324634c88c490e7) (w 0x288a649c44507bd 0x288e1d6857f02f2 0x3256327865918f5 0x22e264bc44b0ae1)) (q (w 0x89c31a4c998bee 0x29de33f8a769937 0x18aa64ec09d11bd 0xe0424c4c9f83d2) (w 0x328e23884929943 0x18c25c1c5dd1705 0x7442f84ca583ca 0x32a62388c64994f)))) (q (q (q (w 0x240a655c57f0b25 0x1c1446c49038a8a 0x32be18a8340995b 0x32c62a386ab09c5) (w 0x32ce20f84210ddd 0x1b3265acc7b0019 0x10042488cb78cb2 0xea42d54cb987fa)) (q (w 0xc541394cbb8d26 0x73c2f84cbd8466 0x33062398c7a997f 0x95a661c2c904a1) (w 0xbec50a4cc585f6 0x11143194cc78d4a 0x332e2bf858e9993 0xe041ea4ccd8702))) (q (q (w 0x165a667c3a3088a 0x182c3164cd1827a 0x3356096897899a7 0x18ca66bc41f07ad) (w 0xee42574cd98c0e 0x32ce659863099b7 0x11fa66ec1790349 0x4a41a14cdf89e6)) (q (w 0x30661c08c1899c3 0x163a671c4730965 0x31642c74ce58cba 0xf7a62cc65d0b26) (w 0x14d424e4ce788aa 0x33ae0bb81a499d3 0xa32676c70104ad 0x1bd43664cef8d2e))))) (q (q (q (q (w 0x1242678c6a50bba 0x1bdc43e4cf38a22 0x5dc1444cf58a22 0x2a460908a9099ef) (w 0x1b4a67cc67d0939 0x8fc1334cfb89ca 0x2d5e2a68b5699fb 0x99267fc1cb02b5)) (q (w 0x54c67e4d018522 0xb241a14d038522 0x2e9c20283929a0b 0x111c5d94d0787aa) (w 0x9d25d9c6fb07ce 0x18c0814d0990ea 0x7a430c4d0b8a2e 0x54c12082629a1b))) (q (q (w 0x22f610788bc9a1f 0x251c30282110c59 0x8440d34d118daa 0x1a541424d1382e6) (w 0x345e23084a29a2b 0xf7c212803f0779 0x123c1c94d1987aa 0x1a342d14d1b804e)) (q (w 0x169c34983b69a3b 0x132c1f24d1f8b4a 0x1a4c5a34d2187f6 0x252634a8948968f) (w 0x348e300868d0b55 0x29ea692c02902b5 0x251c36f4d278afe 0x2a438c46df8366)))) (q (q (q (w 0x13cc4c74d298142 0x141423989029a57 0x110c22583ec9207 0x16e42e4884c9a5b) (w 0x2f7e47c8bde9a5f 0x34c6345887504e5 0x1b340e782a50365 0x1ddc1294d338da2)) (q (w 0x1a3c2398bc68eef 0x34d616986ba978f 0x10f621e81270ac1 0x22b24e5c3a91395) (w 0x6fc35f48ad8a1e 0x128a69bc2d304a2 0x34e606a8275006e 0x244a69dc4110741))) (q (q (w 0x244a69ec3150a66 0x34fe2a086790636 0x233254bc0bb152d 0x4841a148cd81b2) (w 0x12f45d04d41859e 0x350e0968b889743 0x3726a2c2b9151d 0xa1415b81750122)) (q (w 0x27a60be89e89a8f 0x11fa3bac7470ee9 0x19a443f4cfb99f6 0x352627a89b490ff) (w 0x13d46a5c53b1369 0x229e45384a09a9b 0x1b3a6a7c57f1675 0x264a6a8c5150bde))))))) (q (q (q (q (q (q (w 0x21cc5394d5382ae 0x12f46324a73864a 0x1a344d04d5588da 0x15fc59c4d578c02) (w 0x3566272855c9673 0xe3a6adc1e910dd 0x14cc36c4d5d880a 0x176c35c4d5f8d36)) (q (w 0x2e1e0b98b869ac3 0x347a528c47114a1 0x25ba68fc5a7083a 0x343a4b7c6fd0c02) (w 0x27b2687c29505be 0x2fd4536898b0656 0x169421283b693db 0x2fd61c0849694db))) (q (q (w 0x2f52536ca6d14f5 0x181c6644bd589ca 0x5e41d685a89993 0x35960a681a89ac7) (w 0xa126b3c4010b1d 0x13944cd4d69848a 0x35ae32c84969337 0x296a6b6c51f0da1)) (q (w 0x107c2bc4d6f8c12 0x35ce299855e9ae3 0x15e2280c3f30a01 0x24ea6bac4550982) (w 0x35de59e84110c8a 0x15824f4c69513d1 0x19fc4d94d79885e 0x35ee33f82749367)))) (q (q (q (w 0x18d26bec029071d 0x295a6bfc5e308a2 0x23aa6c0c46d0976 0x102c6534d8385ea) (w 0x346e2018d1a994f 0x355a635c6f918d5 0x12f460c4d578dea 0x360e3818d829833)) (q (w 0x2ab23bec4c10ef9 0xffc65c4aad8d1a 0x312e25f8c4a9973 0x331a466c6971199) (w 0x4cc6854cc78dea 0x333e25e8cce9a17 0x2b8203bc50900ed 0x13043b14ae18d0a))) (q (q (w 0xc0e35283028ec7 0x2c02433c4fd10cd 0x2cd44494b01824a 0x2a1e0038a869127) (w 0x263a553c6f7154d 0x1a445b94d858cde 0x2dde3468b7696e7 0x2632575c68515d5)) (q (w 0x1a3c56d46398c72 0x27b637e89ec95b7 0x2aca5acc6fd16b1 0x19f468b4ab38e0a) (w 0x34e63458d389a2f 0x2d7255ac64f1569 0x1a4460d4b5d8cde 0x34263458d089837))))) (q (q (q (q (w 0x1c32453c683114d 0x1bf45f6470d8d1a 0x307e4c88c1e97db 0x34f2634c70118d1) (w 0x240624d3d8d0a 0xfac2ab40c18182 0x19442d540c58aaa 0x11c45c045558b4e)) (q (w 0x169e3418d5e8aaf 0x2a2a2d5c051150d 0x13f45ae4a878cd6 0x16ec2e288449517) (w 0x2e060a188a496bb 0x357e2018407020d 0xf926c3c14b164d 0x33126c4c4e709e2))) (q (q (w 0x19646314cc58a32 0x318e36886d5165a 0x362e05c82fb0a3e 0xf44319860b07d9) (w 0x5742f783910336 0x9940d98029080a 0x1a9c0e68493092e 0x1b5432c865b0d52)) (q (w 0x2e417d88e1165a 0x284c5fd4d8d8a3e 0x363e335825297f7 0x24b26c8c14704a9) (w 0x1bec6204d938dee 0x1a9c28688e09883 0x365e2c086629b2b 0x1b523b7c7530edd)))) (q (q (q (w 0x100c6be4d99880a 0x1a9434886629b37 0x179417c86d49b3b 0x368628a83ec9b3f) (w 0x13042b74da38a0a 0x4d42bc4da588aa 0x1c1c22a84c10a26 0x36a61e484929b4f)) (q (w 0x12e26d5cb4b092e 0x9d26d6c68f08e6 0x11fa6d7c0cd0476 0x2aa4bbc4fd12ee) (w 0x20ea055c70f0e3a 0x20726d8c53b0a6a 0x2a6e54d88470b86 0x36ce33e867f0fe5))) (q (q (w 0x34c2a083251225 0x48c09387829227 0x1a344e885ac8f07 0x35c66b8857293a3) (w 0x36d606680d50155 0x36de22885170ae9 0x11aa6dcc4bb19e5 0x8fc680446b899e)) (q (w 0x2cc54685569a03 0xec01f84b08aaf 0x1a4c1d489d4951b 0x1a8429e86d89b77) (w 0x21ce43986da8d43 0x23226dec74b0741 0x1b326dfc53d0a7e 0x125a6e0ca850bd6)))))) (q (q (q (q (q (w 0xfcc2af4dc38cba 0x10c446443f38ac2 0x190632089949b8b 0x2656002872b02d9) (w 0x371e3fb85b10ff1 0x23226e4c31b19c1 0x1282101c7570406 0x21bc1444dcb81a2)) (q (w 0x2aae2bf8aaa9b9b 0x373e0e681c30c5d 0x1c960a480050e49 0x18aa6e8c53f0c79) (w 0xfb26e9c5e3089a 0x326eac5210a1a 0x375e1318a0d0486 0xcf43c888ab11a5))) (q (q (w 0x37642d987a29bb3 0xbbc37c8b591aae 0x134c1f64b598f42 0x1a345f889850c1a) (w 0x2c2c44c84090df2 0x28545ac4dd985de 0x2d6617786a50df2 0x2d646edc5b50f49)) (q (w 0x1e3a6eccdd90f46 0x31ac4774ddd936a 0x2d643d28dd90656 0xcbc43d879496b3) (w 0x35c2594dd98612 0x36626efc4750d2e 0x1a9c2914d998806 0x2fc26f0c6cf0daa)))) (q (q (q (w 0x15c0064d6f9ade 0x6826f1c90b034e 0x21426f2c1a7003a 0x42a6f3c6790cf6) (w 0x15526f4c1d1039e 0x543924deb9302 0xd9a392c25104a6 0x12726f6c1cf038e)) (q (w 0x37be33c853f072e 0x37c6335814504a1 0x2aa6f9c29112f9 0x14ac3a840ab80fe) (w 0x76c2ff4df58a62 0x23740b7894c9bef 0x29c4d34df98506 0x23e437949a789fe))) (q (q (w 0x315633a8c549bf7 0x33da6fec36f125d 0x13cc6394cf78d2a 0x380600d83d69bff) (w 0x2a5a701c3830932 0x5842d24a978522 0x381e34a8aaa9c0b 0xeda704c4f30901)) (q (w 0x12c2d14e0b807e 0x1d1c1d04e0d8b4a 0x14a45fc47478ea2 0x8cc0b382709c1f) (w 0x9ba709c67b1c23 0x30541434e15864a 0x4dc2bc4c15850a 0x244e33e89129c2f))))) (q (q (q (q (w 0x36f270cc68d0dd5 0xe544cc4dbd8e32 0x9c1c74999851a 0x1644692858e9c37) (w 0x387e06684a09c3b 0x24a25f8c68d17e1 0xc6c1a04e218242 0x9c045800c9c47)) (q (w 0x389e32082709c4b 0x30c26dcc46d1b71 0x12ca714c51108da 0x4a45f949019202) (w 0x37c61628df09c57 0x1b4a716c4e508fd 0x8fc1424e2f9336 0x38ce1188a769c63))) (q (q (w 0x1cda71ac1e11191 0x1d2a71bc2bb058a 0x1bec31547198e32 0x1a7427686b69c73) (w 0x38f632a82629c77 0x1ae271fc13d04a1 0xc5431e4e418d36 0x391609e824e9c87)) (q (w 0x942723c02502b5 0x17ec36c4e49846a 0x115c2b845378a6e 0x1cc40b287129c97) (w 0x39360b38d0882cb 0x237a727c049076d 0x1c5c3934e5186da 0xc3c39a472782da)))) (q (q (q (w 0x11844bb4e538632 0x146462d4e558cca 0x2dc4d44e578e0a 0x39661e585969353) (w 0x18c272dc1130685 0x4941a14e5d88b6 0x24ae104892a9cbf 0x29da730c4151191)) (q (w 0x398e29a80d310ea 0x9425fbc0d317ed 0x8cc1a089430316 0x2c0421a88c88317) (w 0x4be0978c74886b 0x2c0662a864b12a9 0x315618481611285 0xd02732c0a90e25))) (q (q (w 0x34ea078c34501e2 0x1c0448647198e32 0x127420c88a2921b 0x34ec24e4e678a7e) (w 0x19a42768b649cd3 0x39ae2ec86b896cb 0x2c8c5938025017d 0xbbc3828ac09cdb)) (q (w 0x1a8633e86a09cdf 0x39c636986990db1 0x3582662c7011989 0x1ae26b0c76d0d3e) (w 0x1a943e14e738d3e 0x39d612b8be505f6 0x39de0a182c7049d 0x93a16dc73f05b5))))))))) (q (q (q (q (q (q (q (q (w 0xa3239fc2c5028a 0xd9c32788e312da 0x39aa73cc7050da2 0x1bdc6364e6b859a) (w 0x1e7c3d4878f0f4e 0x11541ea4c6d8f26 0x39f62ee86349cf7 0x155273fc54707d9)) (q (w 0xaf47394b8f971e 0xdcc1cb892e9ce7 0xbbc382836a872f 0x3a062088c0a925f) (w 0x1e4c3d38b590f51 0x3a0e20c8e7096b3 0x16a2742cb590f2d 0x2d341434e878302))) (q (q (w 0xa1a5a6c64f0d32 0x2c8c3ca4e89939a 0x4fc162824e9d17 0x3a3e0ef87309d1b) (w 0x39e257ac6a315e9 0x3a2c3c94b2b9656 0x1a8c15086dc9cf3 0x18042bf8d1c8d47)) (q (w 0x3a46399857c9d17 0x1d42749c6910519 0x1eea74ac4fd09da 0x165a74bc83d0a32) (w 0xb047244e998bba 0x120c1fb87409c93 0x296c4474e9b8902 0x5044524e9d8f4e)))) (q (q (q (w 0x191c35b4e9f8152 0x1fa467887e69d43 0x29c2751c7eb0fc6 0x177412b82b91c8a) (w 0xdbc1cd83969d4b 0x24b415288ca872f 0x163c0e4865114ce 0x1a9450a85dd1d32)) (q (w 0x860108cfe9d4f 0x2bbe348832f15dd 0x93a67fc0d10945 0x3862754c13f05a2) (w 0x18042d24eab8c02 0x1bb2756c68d0afe 0xd1a757c691065e 0x33fa08ac341022a))) (q (q (w 0x195c2c74cff8736 0x1a343078d929d63 0x2b4e0668ad29d67 0xe5e00b83971b79) (w 0xd0a75ac5eb02b5 0x1e52079c0f501e6 0x13cc43f4eb7851e 0x19a427f86be90ff)) (q (w 0x1bfc37e88409d73 0x3af635583ec9d77 0x34e275fc4050be5 0x3b0e6948ec18466) (w 0xd941b582190655 0x53c2f085909d8b 0x53c2f085969d8f 0x1a4447c8a669d93))))) (q (q (q (q (w 0xcac45e83689d97 0x343c3548d509d9b 0x83c4e188bd11c6 0x24be177892f1182) (w 0xdac1b283291179 0x296c45e8a049387 0xcda502c9c305c6 0x1bca6a8c6550482)) (q (w 0x3b3e32d82411196 0x37e40d982451a8d 0x11847614d478d22 0x3b0e16486be9bf3) (w 0x1cd2768c64704a1 0x1aea15dc2bb058a 0x36846994ed39da2 0x364c4c2860f0c1a))) (q (q (w 0x368637b86a50d1a 0x128a76ac5e907d9 0x1bd4753439b8736 0x1e3c05387929d4f) (w 0xc4c43d87929daf 0x158c21f878090f7 0x225e4a38896887f 0x32aa76cc229034d)) (q (w 0xb9446b4edb82a6 0x1e0246bc33511f2 0xbc47664edd824a 0xb8637f8ec505c2) (w 0xb82178c6f7112d 0x8740d948978526 0x1c7c0a44ec58422 0x225e09a88968e3f)))) (q (q (q (w 0x270a6f9c1531be5 0x3b36149813505ea 0xd8c10782191a8d 0x37c1f24d47865e) (w 0xc6018839f0236 0x26144d084270aa5 0x18d40f4893481bf 0x178c2268dd30d9e)) (q (w 0x3b1430486308237 0x1b3c1ff82e7126a 0xe7e35285e30d9a 0x31566918c551aad) (w 0x23e276fc1c90da9 0x2b243c74ee192ba 0x134634e84d09dc7 0x18b2772c1f91185))) (q (q (w 0x33da773c601043a 0x7fc1a24ee9847e 0x33dc32f8a7a9dd7 0x5b60ee816c9ddb) (w 0x1e9a0eecdaf15a6 0x345273cc7971cf2 0x197c1424eef82ee 0x24be382892e9de3)) (q (w 0x3bce1138d19144d 0x236250ec0d31439 0x6ca4fdc2ef13f6 0x1c147664ef5856e) (w 0x343c45e81a89d9b 0x222c3164ef782a6 0xdcc6fe488b8fce 0x213c47a87bc86e7)))))) (q (q (q (q (q (w 0x24d40f2819e9bfb 0x1f40e5815e9df3 0x2aaa77dc1a315da 0x2aae34a8d2713ca) (w 0xd0277ece531171 0x3bea6fbc6db1bee 0x15d277dc05908ae 0x256277fc701088e)) (q (w 0x177475849598e0e 0x3b343c74f0197ca 0x3c043d04ecd8f4e 0x682781c7a70f4a) (w 0x3bb2782cde502be 0x83c4ee48f391e6 0xf624e1c9c313de 0x329c01549ef86da))) (q (q (w 0x13fc27987b88057 0xa0c0f989e49e0f 0x5dc7768cf710de 0x26447448a329e13) (w 0x70416c4f0b847e 0x98477c4f0d83c2 0x3c3e70581a69df3 0x3b62788c14f1325)) (q (w 0x18142d24ed980b2 0x3c5629a8c729e27 0x3c5e1088171034d 0x84478cc60b0c61) (w 0x2f7278dc9350d96 0x1c045f24bdd81a6 0x3c7e2f581b29e3b 0xd82790c403071d)))) (q (q (q (w 0x35742c843618262 0x3c9601b8dbc9e47 0x164c2c880271ab9 0x33760288cdc9abb) (w 0x2e1a793c1d50365 0x6ca1e7cd13079e 0x99413582410296 0x38263378e089e53)) (q (w 0x141c795c51707d9 0x3cbe337847e9e5b 0x270a798c155071d 0x111c78d49c3826a) (w 0x18241088a269e37 0x177c1be85969e67 0x31845108d5c9e6b 0x3b14304888a98c3))) (q (q (w 0x187435982e9128e 0x10947628f0e9117 0x33dc776824510de 0x17d42aa4cf782ee) (w 0x3c3e30683b69ddb 0xac0aa83850b2d 0x164a015c155070a 0x105c7924f378ca2)) (q (w 0x1184251886304ea 0x278e4f1800c90c7 0x3c9627e84ed1191 0x176a562c2b91589) (w 0xd546b44b319662 0x10947054f39917a 0x39a6734855c9e77 0x18d279ec4510af1))))) (q (q (q (q (w 0xa4c4e14f3f889a 0xb8609a82e09387 0x37d27a0c4ff0f1d 0xe547764df58e52) (w 0x2aac0f982829ddb 0x120a7a1c1771c0e 0x19d412a8e9b0032 0xbc628c82f09d37)) (q (w 0x3d1678e86571905 0xfb27a3c2b90215 0x3d2e2238f4988a2 0x29f678e8a7d0d4e) (w 0x17a41be8eb10d99 0xb6e0de82da9e9b 0x89c2f289cd06c5 0x1a946a34f4f8526))) (q (q (w 0x251c5bc4d478526 0x14146994b79970e 0x1a944c28da11d66 0x3ace05387c29b43) (w 0x238a7a8c13d0b25 0x31ac1954f5383ca 0x109c4c24f558dda 0x2b027abc6a50dd6)) (q (w 0x3d6617788e70ad2 0x30527adc2b9049d 0x1dea7aec28512d2 0x19d461a477b9d52) (w 0x3d7e3018554986b 0xcaa1c9c39307b1 0x179447c4f618bca 0x180c3194f639aae)))) (q (q (q (w 0x3d9e301862a9ecb 0x34941c782f31b31 0x17742c785910052 0x78c2aa4f698afe) (w 0x163c75a85929ed7 0x355c7b0862c9d6b 0x164a7b6ca4d0c02 0xe3a7b7c38502b2)) (q (w 0x3dce0ac8f719b32 0x1a9c7bac60307d9 0x8847bbca150c5a 0x163c1be8d2505e6) (w 0x1e942bf85dd0b22 0x1e442e285cb0f42 0x19f45ee889a9a4b 0x2f743ca4f798312))) (q (q (w 0x27f633e89fd17bb 0x2734454842f1221 0x5dc6f18247050a 0x47450e87950d2a) (w 0x2f72454c22713fa 0x289c3028a5b1e9e 0x3de4454879f184e 0x3492454c67d044e)) (q (w 0x1e8c3cc824b1ef2 0x2734107836293fb 0x1b5c50e87951556 0x27341238d1497bb) (w 0x26046f18a1d0f2a 0x27f45ee82e3117a 0x16fc3d0857f1e22 0x1e6469288a90f4a))))))) (q (q (q (q (q (q (w 0x22ba454c24b0f46 0x3a7452d84d31daa 0x26145f88f570c1e 0x16fc3d08c6b0656) (w 0x1ea43468f6d0f4a 0x22a635987a31152 0x12047348d290e95 0x1d2e334867d08c2)) (q (w 0x17143d585190f9d 0x111431a49fd9d2e 0x1a9c5ca837d07da 0x171441e4bdd8b1e) (w 0x28b45f54c6b8f9e 0x39a653587ca97d7 0x1efa74bca1d0fe9 0x164a74ec7ab0b96))) (q (q (w 0x391646f836d1c8a 0x2f727bdc8bd034d 0x177450a8b830cae 0x1f642e5885497bb) (w 0x2fc63078bf09efb 0x1e827bfc60f0b49 0x1e445ee8f818b8a 0x17143e24f838f32)) (q (w 0x10641cb4f858fc6 0x3e1e2e587a4872f 0x172c3e24f898f22 0x3e0c7c44f8b8fce) (w 0x2e54302862c9f07 0x3e147c58a5b0bba 0x22a47c182e305de 0x13d477189fa9f07)))) (q (q (q (w 0x23626b9cd7309ca 0x6cc1f686a90a0a 0x289c48886030c0a 0x35cc3cf84551afe) (w 0x230408e87991216 0x22a43c988ab044e 0x682460cf830312 0x54c78888bd1302)) (q (w 0x23c46b9c57f1a1e 0x23040c487931156 0x1e4a460cf831152 0x22a44608f8385de) (w 0x2fdc3ff48c18f46 0x22a44608e849f0b 0xbbc7b948a98d66 0x17747b485910b1e))) (q (q (w 0x2fec3ea87d10afe 0x5547b8858e9183 0x1e842bf8c830bba 0x23043d187a508f6) (w 0xefc2e785c90b86 0x22343164f7188f6 0x1e941138a5b0c0a 0x170c4608f710f46)) (q (w 0x22a41df85cf0b92 0xd438c488d88f6 0x28642ae807f014a 0x19a423084811276) (w 0x213238cc4f50a66 0x3e22426c7d30b96 0x230644688a98e06 0x223437c87a91ef2))))) (q (q (q (q (w 0x3ce40498de29ee3 0x5dc78489cd050a 0x5546554de38d2a 0x28743ca4cab870a) (w 0x1ea47b88de31e13 0x23c42bf8f110df2 0x23043cc888d0e06 0x15542fa8ae09183)) (q (w 0x230646087a29bc7 0x230479cc5c90f49 0x1e82446c88d0e06 0x23063cc87a517ba) (w 0x1e924aac9551081 0x16d42d888c10e06 0x26bc3cf4f71911a 0x1e3c45e85dd184e))) (q (q (w 0x1e643c887a50f42 0x16ec7b882f505c6 0x1e4c44685b10b6a 0x1f9a7b9cf7105de) (w 0x1c0c38287bf12aa 0xbd417785b51ee6 0x255644684611ee2 0x285427286571295)) (q (w 0x25524a5c5dd04ae 0x2672446c88d0b72 0xcac5f849558d52 0x27325f8ca5b05e6) (w 0x115473e4f719b0e 0x22942c388de9cfb 0x3dce3028a268b0f 0x3c16149816f1e09)))) (q (q (q (w 0x211e42385b51089 0x3de6316860514b5 0x31827c6cb831729 0x3dda630c29502a6) (w 0x163c0e481c31b32 0x17742bf85911c3a 0x16ec404880d1016 0x3dde0c485c50b96)) (q (w 0x3d7a446c88d0f2d 0x17947734f5f874a 0x6cc4c08f7e9dcf 0xdf449e4f7f8d1a) (w 0x3d927c7c3ed127b 0x11143154f65888a 0x1a9c0d983ed0c0a 0x3e462ee8a151706))) (q (q (w 0x18ac31683c71ed5 0xdf47c889350c0a 0x202c2bf8d530b1e 0x17742e785bb1002) (w 0x3e4628686d09ed7 0x1b547c9c5e50365 0x1b4432b86a916d2 0x1b7c32b8b689f2b)) (q (w 0x37327cbc6950da6 0x180c6224dcd8d2a 0x3e660f1862c988b 0x251c17e860917bd) (w 0x3e76305862a9f37 0x16427ccc1ef1f31 0x1b4a7cfce1d0386 0x3bb27d0c6a70a1a)))))) (q (q (q (q (q (w 0x2da40d94fa382c2 0x18aa7d2c6570d52 0xcdc30483ed083e 0x251c17485210a1a) (w 0xba62ee87ff0f5e 0x2f7a290c6a707d9 0x79c1164fa78c1e 0xaea0f3c07d00ea)) (q (w 0x1aa478f422d800a 0x1b3432b8e1c9f53 0x3eb62008a849f57 0x251c3688fa90da9) (w 0x3ebe2728d329f53 0x22d46e082a505fd 0x3eb43664fb18d4a 0x17ac76f89929f5b))) (q (q (w 0x3b7e0ff82ba9327 0x9427d9c60f13d1 0x138423c4fb5827e 0x252415b80998132) (w 0x12fc6dd44e1848a 0x36b62a78dac9b77 0x2ce254bc23f152d 0x12ec7144b398d26)) (q (w 0x3ba61488ee89c53 0x35fa5abc6f716ad 0x1a2c6d74d7f8e02 0x3ede33c88a29b5f) (w 0x2b4a4a7c665129d 0x1a1465e4ad38d16 0x39f63808e7c997b 0x34d25b4c69516d1)))) (q (q (q (w 0x19cc6c84d358ce2 0x37ee3488dfa9b23 0x24025cbc693172d 0x1a0429b49018d2e) (w 0x3bde14a8ef68a6f 0x2562497c295125d 0x19c45e44959826a 0x3b0e3388ec29793)) (q (w 0xaa1cfc6f5073d 0xa4c502402b80ae 0x3cce37d8f32940b 0x3e6a7dcc6fd1ed9) (w 0x19bc6954f9b8dea 0x34de3388d369a57 0x25aa4bbc66f12ed 0x19c44d3496b8cea))) (q (q (w 0x3eee3428e26934f 0x3b3a6a8c23f1aa1 0xa4446b4ecf8caa 0x3d3e3818f4e91af) (w 0x1aea634ce7d18d1 0x196c5a64fbd8cca 0x3be612e8ef8969b 0x3d620eec00303b9)) (q (w 0x1be46a34f598e0a 0x222e37a888a9a8f 0x3c6a6d0c68d1b41 0x3dac7bb4f1b8e02) (w 0x21ce33c88729ed7 0x384277dc1331df5 0x3c5c2f74e118d0a 0x124c202839107a6))))) (q (q (q (q (w 0x7340ae82410366 0x125c2c68c33000e 0x99432d86d30cc2 0xbec05c826b0a3e) (w 0x30ce6c58d8c8b1b 0x35ca4d3c2d5134d 0x1a2c0ee4d73852a 0x222e17d888a83bb)) (q (w 0x218a6c5c6f71b41 0x23843c748638d16 0x2b02470c4e509ea 0x28526c6c2fb0a32) (w 0x3e4a643c5dd190e 0x368636886d50d52 0x182c3194f17928e 0x34643154f77888a))) (q (q (w 0x3efe32b86d29f27 0x349c67b84251c9d 0x3ac43694cf79c0e 0x354a727c4e506da) (w 0x2e0c50a81b30cae 0x3ac631581e9126a 0x24d23bac7750bfd 0x11446cc862b0c0a)) (q (w 0x30342c78159071e 0x3f062ee87010afe 0x39f2572cae5115d 0x297431e4eb19d62) (w 0x13847d981b29f87 0x3ab27e2c8f90afe 0x134c3774fc783d6 0x46c316852303ca)))) (q (q (q (w 0x18246638be50bba 0x1bd43528a15126a 0x3ace75987ea8237 0x24d4762816f034d) (w 0x1cda680cd0105ce 0x3ca27e4c20503fe 0x1d9c3e54fcb926a 0x27f42998c729f9b)) (q (w 0xb724fec88d09ca 0x2bd43c881fb0402 0x4742a08929151e 0x1acc37889fd0216) (w 0x2c3c076867d0496 0xb76446833d05f6 0x55c2c7899b1f2d 0x118416e85dd0afe))) (q (q (w 0xcf417d8b0f0cd2 0x16c43e942dd911a 0x12024cdcb5d0fa2 0x19a423088df1c9e) (w 0x1f3c2dd883e93fb 0x31ce2dd87a2961f 0xb7616e8e4f8f22 0x30dc3d585c50f75)) (q (w 0x3e947174c6b98d6 0x30346a9858f04b6 0x38be2ee86950afe 0x30dc3d585bb0f79) (w 0xb746358e2f161e 0xa6c14e866908c2 0x266a16ec88d067a 0x23e46ab8bfb0236)))))))) (q (q (q (q (q (q (q (w 0x3e043c84c6b96d6 0x38bc2ee89fc9c5f 0x1ea416e809d04ba 0xcf414e829b18d6) (w 0x1f5216ec47b111a 0x3f123eac5b50b76 0x3df43528fb3126a 0x1f54426857f1aa6)) (q (w 0x172c4204c6b97d6 0xb747c44f978f9e 0x2dac47c8d5685bb 0x3f342e187d09f9f) (w 0x3e9464347d18ece 0x321e34a857f1aa6 0x3f363ec85bb10a1 0x321c5fd84551d61))) (q (q (w 0xa743808e2f0bba 0xb74446833d0536 0x29ac6038e6885bb 0xb7616e8f8894d7) (w 0x301e2308e811275 0x1d2c27884e70e8d 0x19f423084a1006a 0x14cc49d8c0709cf)) (q (w 0x3e8c31e474b88c2 0x301e299893b1f76 0xfb47d08eb311bd 0x173c4108c45127a) (w 0x7242c7836d0fb2 0x1774606857f1c3a 0x39c420c8276990f 0x19f423085331276)))) (q (q (q (w 0x9de3698699111a 0x39a62bf8c451f1d 0xfb2738c6991461 0x193c3538e81988a) (w 0x17743348cfa9d63 0xf1c1fe838e99f7 0x3f4618d863c9f1f 0x115449a86090c55)) (q (w 0x1a9437a811b142a 0xe5c4fe4fd38bba 0x23f431e869919f6 0xc5445980cd05f6) (w 0x30dc2ee87f90f7a 0x14cc250893b006a 0xe5e33e8461111a 0x17ac459cfa107d9))) (q (q (w 0x3ecc35289471f8a 0x14147d889849f8b 0x3e5c37b83ed0a8e 0x311c7e28e9d135e) (w 0x223419e847b0936 0x2fac535857f127a 0x3e2c3ea884d0d2a 0x29c1638e449f2f)) (q (w 0x14a45218d1c9c8b 0x1f1c2e587fa9487 0x16a40b0899e9f63 0x3f160698d17072a) (w 0x15fc7be8fd58d1a 0x22345f587d5109a 0xc546034fd79f62 0x3e7c5498c869fb3))))) (q (q (q (q (w 0x3e7e717857f0bba 0x354c49a8fa519f5 0x1a542ee858f06da 0x3e7a7edc57f16d2) (w 0x33ea643cc870dea 0x387464381c90c9e 0x163c1b68c0d08c2 0x321e71785dd0afe)) (q (w 0x2f947cfc64f1e25 0x11fc49a84e51f32 0x15fc2c7836d1296 0x173c40b4fdd8bba) (w 0x210c3e7811b1fbf 0x33ec49e8eb08237 0x1f0c2e782fb1042 0x3f7427a86f50fb2))) (q (q (w 0xdb4643811b08fe 0x118423d857f0b1e 0x46e71785dd0cd2 0x1fc01a83f10e81) (w 0x14a4250849d0aba 0x11fc00b836d1d4e 0xefc67884e50902 0x46c5fd8b0f1f9a)) (q (w 0x160c334867d08c2 0x39a47ef411b9c5e 0x9dc32786a70f9e 0x18740da81c919f6) (w 0x11fc2728c0d0b32 0x17742bf858f06da 0x19a408d84611c5e 0x1d1c17d8e82836b)))) (q (q (q (w 0x13c425080350f5e 0x24ec7ec871915ae 0x11fc27285990a66 0x19a433e888d08c2) (w 0x3e8445d8e6884ef 0xc5407987b905f6 0xb741df82770fea 0x237c04e866908fe)) (q (w 0x3f6c08d858f06da 0x17742bf81b51c3a 0xfc6230888d1c5e 0x3f6413b85cf0f8d) (w 0x17742bf858f06da 0x11844468e2f1fb6 0x9dc7ef87ce84ef 0x15fc0da8e1d07e2))) (q (q (w 0x6d608d8e2f0bba 0x10642cd84e70fc9 0x194432f828684ef 0xdb40e48cfa87e3) (w 0xfc42c785911c3a 0x1f1a278c5dd169a 0x13c418a87f90b76 0xb7413b863d0612)) (q (w 0x24ec5fd83bf1c5e 0x2c3c29984a1018e 0x1184446811b036a 0x9844fe44f18cfa) (w 0x163c3288f0b013a 0x38bc2ee82dd1d32 0x14cc25080c70dae 0x118408d81b5161e)))))) (q (q (q (q (q (w 0x1eaa38cc4f10cfa 0x27417d8dfd0b76 0x1c641b688df19f6 0x38bc16e86b3169a) (w 0x14cc25080c7186e 0x223408d81b5161e 0xb76278867d08c2 0x16ec2cd8e430f8d)) (q (w 0x24ec27882dd072e 0x46c0da8b0f0a66 0x46e717888d08c2 0x18ac28285150eb1) (w 0x2fec7e6845519e2 0x3dd20dac7010bba 0x3ac43158be10a0a 0x163c7e0837d08aa))) (q (q (w 0x11ec0da857f190e 0x46c3808e2f0bba 0x30340e48e1c836b 0x7e471142dd8afe) (w 0x177416e8bfb1cfa 0x327c73e43978572 0x3f7449a8bfb08aa 0x1c040da894b072e)) (q (w 0x118471785dd0236 0x3ec208dc88d0cd2 0x22347c58f970eb6 0x3f0c24e41b58236) (w 0x1a541cbc31b0a82 0x19f438cc46109e3 0x21342bf81b51efa 0x46c4468beb0faa)))) (q (q (q (w 0x252e50e8fb08e83 0x46c0da8f7d0e82 0x1d061d6800c836b 0x11ec0da8c6b1fad) (w 0x1c620dac11b0936 0x2fac3ea884d0afe 0x223433e81b50236 0x46e08d81b51296)) (q (w 0x302c24e841109cd 0x212c3f58db10b86 0x6d633e84610936 0x1bd46ab8ee711f1) (w 0x6d60da884289cf 0x1c66762895b1efd 0x1bd43008a431891 0x223423081b50d4a))) (q (q (w 0x36f24a5c67d0b32 0x1fc1e08017081e 0x134c240847f0aa6 0xd45c38d3309ca) (w 0x14a4250849d072a 0x6d437a8d571892 0x126c4a586510cae 0x166408d888d08c2)) (q (w 0x34ca0dac6690cfa 0x12741ca8b871b46 0x31243468b570a52 0x1c043d486a51aae) (w 0x46c33e8461036a 0x212c2d88850836b 0x1f8c2d887e49297 0x22de45b883e8fc7))))) (q (q (q (q (w 0x1e84521c5b10f45 0x18f20dac1b515af 0x197c2fa828d0612 0xe5406385a90aaa) (w 0x14cc34a893b0942 0x19f423087e1161f 0x2c3c41e4c6b82ee 0x11fc690858a990f)) (q (w 0x9341f2864306ea 0x1a8431e8dd10db6 0x265457581df195e 0x3b0456980a91a52) (w 0x1fd418a89450b0e 0x19f42cc84610e96 0x1f821bac5c30cd2 0x1fda2c3c7db1fb2))) (q (q (w 0x161c1ba883d1fb2 0x1d2c3cf437588c2 0xdd22c5c5c30b32 0x46c0da818918d6) (w 0x162c6434643911a 0x11841ba81770c86 0x6d408d81890cfa 0xe545bc4375911a)) (q (w 0x15043c7849d0a32 0x1c0408d84611522 0x1e4c34a888d0cfa 0x6d47848375036a) (w 0x37e43fa41b595ae 0x16642e8874b0ed6 0x26bc4a387c286eb 0x2da47d2884319f6)))) (q (q (q (w 0x3c442308695155e 0x15fc2c7836d0236 0x33c47c2458b8bba 0x19a4230847f09ca) (w 0x3ab40c98a928c87 0x1dae2ee8c0d0dea 0x1fac2c586431085 0x17742bf858f06da)) (q (w 0x162e08d81b50ed6 0x3a5c49d83c31815 0x118446f84f106ea 0x162c3c981890cfa) (w 0x46c30e8583111a 0x17742bf858f06da 0x14646884375836a 0x3d9a278c7010bba))) (q (q (w 0x14541c783ed08aa 0x1c042788a7d0a0a 0x30342c7815506ea 0x223419e847b0afe) (w 0xdd60da85dd0236 0x1ffc1ce8df91b11 0x11fc2728cf110a2 0xdd40da846111be)) (q (w 0x2a411644f18cd2 0x3b0434482510142 0x21443ff8233114a 0xba2116c66908c2) (w 0x33c445782b9126e 0x4f4328822d0dea 0x13c41b68e990b1e 0x177419e8669135e))))))) (q (q (q (q (q (q (w 0x8b64468375036a 0x3c52174ce3f1905 0x1ea467884f189ca 0x1ee22c5c88d036a) (w 0x22bc7cd84e512a6 0x162c42186f519e2 0x6d42ee866908c2 0xcdc15289848b17)) (q (w 0xae417485290ca2 0x1bd4457823317f2 0x162c11688430fea 0x1774446833d0cd2) (w 0x259c31a422d836a 0x4b4174c34703f2 0x222c27282b90f5a 0x3a8c3f086f5115e))) (q (q (w 0x2234359822d0fd6 0x18740da85dd0b06 0xf0c13b422d8236 0x24ec18d8c0b0c7a) (w 0x9de44684610a66 0xdb4127813d1d31 0x11844fe84830572 0x127219bc5dd0cd2)) (q (w 0x150431e83c38b36 0x118413b883f0636 0x8b41ba888d0cfa 0x3ea41088e7c845b) (w 0x1c043c787990a32 0xcdc05387a30b72 0x8b41ba81b50236 0x139c3d441b58f26)))) (q (q (q (w 0x109c26d83ec845b 0x1bd45b9839f17be 0x16044a58d9d16d6 0x1e7c4708f1484ef) (w 0x1a9437a81b5111a 0x118458743378f52 0x1e7c08d81770cfa 0x3f643ca4375866e)) (q (w 0x223419b879f08c2 0x16c43dd437586ea 0xdd61ba8ad68b17 0xcdc3cf8c370f1d) (w 0x195c1b68cfb05f6 0xdd40a98c831d32 0x6d408d888d08c2 0x8b6116811a866f))) (q (q (w 0x6d4116823f04ed 0x3ebc240422d8236 0x345c1ca8b87156a 0x1c04334867d08c2) (w 0x3ba40638695066e 0x5dc11f8d150612 0x9de08d81b50522 0xe5404e8b871f95)) (q (w 0x1a540638d1704ee 0x46c0da82911dd2 0x2b7c0d9422d845a 0x8b456b4277926a) (w 0x170c2d8881a845b 0x20642dc884486eb 0x8447b9437586ea 0x1e62344c2770c87))))) (q (q (q (q (w 0x1e842e182770c86 0x118424084e51b3e 0x1c040da811b0cd2 0xe7c5404643866e) (w 0x1c043d486a51892 0x3d940fc80f0873f 0x145428c83ed0f1e 0x244434487010a0a)) (q (w 0xc542e1879908aa 0x190c1cf87950f42 0xcdc38081b50236 0x3c656b822d111a) (w 0x18146898e0b1bd5 0x3c6c1f6422d8362 0x141428a8657142a 0x3c40a98f451906))) (q (q (w 0x46c0da83370e02 0x6d6551884681e3 0x34ca19bc6570da1 0xe7e35286f71472) (w 0x1efa321c0f111e1 0x2aaa344c7bb0b7e 0x1184674476b83e6 0x46c69383950cfa)) (q (w 0x376c3d147ad8c86 0x1e7c07887ad0fc3 0x211e1ca8ce88f5b 0x222e3f385b50fc9) (w 0xfb40068477130d 0x311c7bf88e19446 0x24f43ff86a50d1a 0x17243f7874b1956)))) (q (q (q (w 0x1664078888d0ff6 0x190c08d857f1e22 0x1d2e44687ad1cc6 0x32ac49e8c4711c1) (w 0x1f74352868d1efe 0x1f9c2c385c90fd6 0x223407887ad08c2 0x190c08d857f1e22)) (q (w 0x1d2c3ad87f48b0f 0x161e44687ad0b0e 0x1d2e445875b10b5 0x3c444687ad0b0e) (w 0x362c1cb87a88b0f 0x14a434a857f0b0e 0x349c1ca888d093a 0x19f423086430236))) (q (q (w 0x1eb607887a4872f 0x1eb43f3c5b50f45 0x1ea21cbc3970f5b 0xbc242dc3971e12) (w 0x3f143d78f7f0362 0x161c722885b0d1a 0x15fc788888d072e 0x1faa2c3c6430236)) (q (w 0x161c3ed8a1d1faa 0x22341cb86430afe 0x22341cb80f10e96 0xe5c7288eda872f) (w 0x1eb42c3c11b0c86 0x27468187948e97 0x190c08d83970fb7 0x1e7c7ec87a890b7)))))) (q (q (q (q (q (w 0x1d2c446846110b6 0x190c2bf885b1faa 0x3c43f0888d0e96 0x161c50e87da81e3) (w 0x1d2e08d8643072e 0x1acc63680f510b1 0x1f6c3a5855b0496 0x2234334846108fe)) (q (w 0x161c76d836d01e2 0x1eb408d8643072e 0x20742da881a81e3 0x93c0a3877681eb) (w 0x127208dc6730e7e 0x1d243998d3b099a 0x3ad40128be2828f 0x15fc1c089210982))) (q (q (w 0x177416e8cec872f 0x142428d83ec899b 0x2c423888e48b0f 0x19ce1978f568c87) (w 0x14a42998aef0f51 0x1e0417a821e8e97 0x47409181270f1e 0x1dde28f8c5a843f)) (q (w 0x18ca3d6cbf1111d 0x9452447db8c0a 0x147c1c089211d6a 0x9424c481d8afe) (w 0x1f6a42dc38d1346 0x35d47ca8a5b06b6 0x1c14288869508aa 0xd9c10988e29117)))) (q (q (q (w 0x223634a8f948427 0x21f2470c5331699 0xa3243ec6a51506 0x351436848e38462) (w 0x30340a187a091cb 0x1b4c15c81c9049e 0x10545b641c98bca 0xd1447e863d03f6)) (q (w 0x18740e487550612 0xfcc27288e50e16 0x14cc470855f0ac2 0x3a342ad867d0f52) (w 0x2e4443e41c98f2e 0x355c62488f90a52 0x35b43c747558d4a 0xd1c4bc82b911c3))) (q (q (w 0x1e443aa87a50412 0x239635280f10f36 0x239647286f51f11 0x4a43cb87910392) (w 0x106471a41c98f2e 0x127c453846710d2 0x14cc59983f30942 0x23943d449118cfa)) (q (w 0x72406381291222 0x1e4c3cb829d1d1a 0x5f447141c98f22 0xbcc52d8253139a) (w 0x3e22472c6950572 0x1394454888d911a 0x724472874b0abe 0x1e3a488c7930cd6))))) (q (q (q (q (w 0x223428f89538246 0x1e6c33588e512cf 0x19cc2c3497981e2 0x244445489788ce7) (w 0x1e540e48793018e 0x21a43518e349153 0x10443d687a9114e 0x157c1f9856109ca)) (q (w 0x1e6a488c4a108ce 0x229a4b3c0f112ce 0x259c37c87a9141e 0xae43d0857f1222) (w 0x954129813f0286 0x22a424f8875072a 0x19ac34a81c90e96 0x19f43c987910f2a))) (q (q (w 0x22a60fd8b668393 0x24461a18edf0689 0x25fc2f285eb17d5 0x1b4432c865b0512) (w 0x144434a8c25066e 0xaec0a0800492cf 0x25e62bf89208283 0xdaa4bfc0bd0925)) (q (w 0x259a4c2c3651ea6 0x5f419c4967853a 0xa1c144839f054a 0x259c15c82530462) (w 0x1e5434a87930cd6 0x1e6c0e4879f0a22 0xce6063829d01e2 0x18f412a85f90281)))) (q (q (q (w 0x28c42a083410c8e 0x24a406880cb0222 0x1ea43d282090cd6 0x1e4419c86f70e02) (w 0x1e5c0e4879f0f26 0x82408a88748197 0x50c3d084cd0f4a 0x14443358253049e)) (q (w 0x7243cf80f10f36 0x32c3cb87910f26 0x28c42a08be8822b 0x22d469f87a88283) (w 0x1e5c06581150572 0x1e7c078879b0a22 0x1c1444640cb8392 0x3c43cd879f0a22))) (q (q (w 0xe5c1cd8798822b 0x192c0a1877b0f42 0x93c3c780c703aa 0xbd44728a5b04a6) (w 0x19ac06581150572 0x1e443ca879b0f3e 0x3c433e81c90f26 0x4560f281b28197)) (q (w 0x50e0bb869514d9 0x91c53d8c310e81 0x296a0e4c65f0cc2 0x89c67b82f31e0a) (w 0x1a54149888b1f2a 0x268a0f2c7050a22 0x266219cc57f02aa 0xc242fa855510de)))))))))) (q (q (q (q (q (q (w 0x2c3c32288690db2 0x381a1cbc6950a66 0x21f47d3439b8ed6 0xbc628886f705e2) (w 0x2b1a15dc2bb0235 0xe421cfc53d08ce 0x2fc46a345f987fa 0x1dee090878e8ed7)) (q (w 0x222e3ca87a905e2 0xce460e84710019 0xf741c18740911b 0x115c02c864307be) (w 0x49409087810f1e 0x222a321c7990982 0x1d06078879b1a7e 0x222e69383ad1119))) (q (q (w 0x94c08d8031094d 0xd1c10281ff0e6e 0xa7c1f785e90f42 0xae43c782ff07da) (w 0x1e94294854d0a8e 0x33d445a82f110fa 0x1ea427386f71b16 0x1e5406587411a7e)) (q (w 0x1e5c3c9866b0cfa 0xc6078879b0a22 0x3c43cd8f390c85 0x7e477d878e8237) (w 0x1e041a18345058e 0x72414683090416 0x3ce43cc84c11116 0x5dc34a87a50236)))) (q (q (q (w 0x14443c980cb0f2a 0x46e06380f10f36 0x19ac12986471461 0x46c3808f950572) (w 0x14443c987950d2a 0xa3208dc0f10f36 0x21f417f88f9048a 0x1ea437b88b505e2)) (q (w 0x144401880c70236 0x32c3ca81770d2a 0xc63cb80f10f36 0x94a08dc177072d) (w 0x10ec60541c9846a 0x26ac00642058f3e 0x1a542bf83391446 0xb1c3af85008417))) (q (q (w 0x10cc23382530e5a 0x2eec43a855f07e6 0x1e9409485351816 0x1acc08d87a909ce) (w 0x1e7c33e80f10f2a 0x19f408d42f18cd6 0x139c10287a48237 0xc5c77542058f52)) (q (w 0xfcc21981470576 0x34429a8c0b0abe 0x1e64094820b0f42 0x1a9427387a5040a) (w 0x1e7c178811b0f52 0x32c2cc87970062 0x19f4078879b0f2a 0x197c68a40318f26))))) (q (q (q (q (w 0xe542fa83090b5a 0x128424f88a710d2 0x19f40bb85410d2a 0x126c3b587a90526) (w 0x17d44fc8cf8828f 0x197c2a0863d10d2 0x31c14182890612 0xa4c3b587a9028e)) (q (w 0x5dc34a849b0062 0x244c018c0cb0f2a 0x51e7d188a68197 0x1e5a102c0b10019) (w 0xaee3c980310eb6 0xfb2178ca890f25 0xbc43d442ff93e6 0x3c43cd85110f5a))) (q (q (w 0x161a178c2bb0062 0xce66ec87ad1eae 0x1e6c06587a90d1a 0x32e3c982bb01e2) (w 0x129e2998869180d 0x35413a8037093d 0x1ca40ee45018d16 0xc8c39a8731000a)) (q (w 0x36442808b81094e 0x17243cc89790f42 0x1e943d485330d46 0x6f406587030df2) (w 0x1e7c452813d150e 0x1a2c2cc82bb05e2 0x1e4c11980f10f36 0xb1c47040318062)))) (q (q (q (w 0x3b146bf40cb8572 0x1a9c2d2860307da 0xaee32786570d52 0xfb2178c4c11941) (w 0x10645a94387870e 0x1a0c24f88a7152a 0x140609a8984894f 0x37a425289cd0425)) (q (w 0x1b446b582f50216 0xbd438281351cae 0x78443442138a3e 0x1a0c25388a70942) (w 0xbd43828500894b 0x1b440b982ba894f 0x144438182f51e2e 0x140614c84a68577))) (q (q (w 0x1402321c0e107d9 0x23aa109c2130576 0x119c25042bb9f36 0x194c32e8a1688cf) (w 0x13043b1849314ca 0x1c7405645018f32 0xbc4478470f8e1e 0xc404e8f390f32)) (q (w 0x1ca6078879b0a22 0x32c387801504a1 0x190434c807f01a2 0x2a4418d8a310282) (w 0x19ac34180f10f36 0x84a065c5410f26 0x133471740d18a22 0x1e6c288849b03ca)))))) (q (q (q (q (w 0x1c04065879701e2 0x50601887a90e52 0x5043ca80d30949 0x1ca430e85410b32) (w 0xc43c780a30f52 0x1e5c06885010f26 0x144439487010196 0x1e6c018809d0f3e)) (q (w 0x387a065c7a901e2 0x46c7c440d188d2 0x1e520a0c7a90196 0x1ea40a081e59512) (w 0x1c0c69241418f26 0x18f447e8b848427 0xc6c60583f3025e 0x1e6410987970252))) (q (q (w 0x1a0c08d87910b9e 0x5040f2861d0a66 0x32e3c987a90196 0x23e43c881771d25) (w 0x12843ca85c1018e 0x1e84330845f10f6 0x10142f487a5092e 0x151c3cb83ed0bc6)) (q (w 0x1eb443e85290a9a 0x33d428886f71b16 0x3c43cd8031013a 0x1e5a097c67d0196) (w 0x126c3b581419816 0x305c0a041e58876 0x1e7c21d80f10f36 0x33520a0c0cb025e)))) (q (w 0x1d2c6ac42138412 0x1e3c10987970f5a 0x10ec0f287910282 0x1e4c097879f0196) (w 0x1e6c10588f08283 0x7963cc86a501e2 0x1a3437c86730f59 0x417)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,222652312633348),(16,98967322140813),(21,76171182104311845520310405),(24,1139537711398051860),(50,544759511306622050728527675525),(53,4422080338314117699579800034803847),(54,1153061708313116883),(59,77380587593325485431103688),(76,117661972979867),(85,1918587497101152796676),(96,116560313417877),(98,139653010940118),(101,1144053409076641879),(104,531476438915145747),(111,633902378470275643323539177662),(112,9224371956933029240979),(120,16979255381),(121,418870503634346005),(122,131956832010312),(123,102265387180181),(138,105015844151468),(141,8523220013702877814871),(151,1139537714418712663),(160,76473081310645044552327241),(161,69823804974946435258982534),(163,69820151979125755559075862),(178,143617668984422448746939432964),(182,10847144917140509089798),(197,292188910518474554870438731817),(213,220455974060076),(218,16108011748),(228,522450546083667988),(238,10847144930335655264275),(242,631425893449112153005016932424),(243,4868293345967529398097962876371080),(257,18611017558423014092934938014148599854),(258,959353042293014660),(261,9408979015305484837047),(271,77380587377133459648290849),(278,4888632707463334726620412426682537),(286,14646976032994075500562),(295,32988905898004),(299,9445872508951536042172),(311,34088551759894),(315,9445872497403442348204),(321,855785096552431766),(325,9076653869361651949718),(345,1108009767241474203),(346,7084252354570109820981),(349,77380661434357069687218333),(364,19345063877848428137775132),(365,37479061866046405432614940),(366,8707903660211597377704),(368,9408852893623251181725),(370,103915996954781),(372,633898146602046584692788396064),(376,8449622216635707891860),(383,633901772974222062692798636192),(384,1135012671898681500),(385,77078282130749907755303060),(387,7969930299079092641925),(405,140200686117036),(411,1153060608063275196),(412,5192928284428498101628880145801269),(432,58337681405931764137042065),(440,8412616117598292582454),(441,27203967239142594794635270),(442,15436906696),(447,7969930301278451204229),(451,1031444175731146949),(457,564564738657337360201624387716),(459,69822218338743177586679895),(460,463918595878494230),(461,76775645023141754001875113),(462,463924093772251215),(463,572007736318550042),(481,4353931557585250082898),(487,609139345632412030344365465769),(498,224306412503116),(504,1022421581367271574),(505,53332622811168),(532,122607224676495),(538,240187571441019951737509085201),(540,1837530776884428881),(542,53332622778385),(543,648580475258634272),(563,531476439183843350),(565,14757823148216879308818),(578,50583239688212),(591,51682885550102),(595,9335065932172424052893),(600,999917878962077846),(603,1013428127551529110),(616,4612109407376003186714),(624,5071174397523272421231499501068471),(627,9408979020804250853545),(629,572010485097168925),(632,121502545141825),(656,139105066926284),(667,572024229798355023),(682,130857387475110),(683,65289853472986468395065491),(691,9335178524913900683425),(702,222108194734179),(707,139103053717710),(709,125354795393052),(710,1139527816062607517),(723,572025879535558743),(725,69823878703367138647023751),(764,1026935627428962436),(779,633902378359595187678180262094),(796,68725651431484),(798,69826371108926),(800,69825297104947),(801,75566055071188231870718099),(819,16913301621),(835,213858904293420),(836,131956697432092),(848,69826371084375),(849,572022030170824763),(879,9335115471767049961629),(880,9408947495606255362220),(887,1153061708313116862),(888,125355601207437),(902,631425591586592153365460287678),(903,3099179116718851145732),(904,436900846605959197),(905,218254266122244),(906,4612100396326377136148),(907,216057927548972),(908,42540468476325277654113990845044048041),(909,7748447747163028619411),(911,14315123785353289572356),(912,3219749),(913,3252517),(914,2353007120167293719528285115924486),(915,30829748429675369062522886),(918,213861052039244),(919,216060075294796),(920,217707194990636),(921,222657145061452),(922,222105241501740),(923,224854020571180),(925,14647120165776485146642),(926,53331683303456),(927,454899300049461268),(929,3252549),(930,277331515718200808123054522372),(931,30830929165428868883472390),(932,3318087),(934,218259904036963),(935,216060880781411),(936,217709342736460),(937,3318097),(938,633902378470253129171343253536),(939,33853243727977340482420752),(940,1148550412171428044),(941,47833118335029),(942,1148541615004664012),(944,959377234770149510),(945,9335065928324669931654),(946,1134992872366907445),(947,15302459433),(951,2990417),(954,12064675088394053337134),(955,9445872506201683009693),(957,10469515297),(958,8892362091552025682056),(959,72846230253995843654844549),(961,85771571437601),(982,1148557008704340161),(1000,15302459560),(1002,16107503719),(1005,9445818460257039810735),(1008,1966310),(1009,126459139489844),(1011,1884273),(1038,42041521170357328725487368332272468125),(1059,896281203543040082),(1062,131956831748198),(1068,35738154885149),(1069,8449626720235536687237),(1070,6936804533563372576901),(1071,572025880072405054),(1072,69827377741879),(1073,2069021206831636285093404989341700),(1074,6383316631413488566420),(1075,68726255427661),(1076,69825297276990),(1077,9408812373322977894598),(1078,69827377766455),(1079,130857387319462),(1080,66498963579883003948712076),(1081,572017629976780822),(1082,51682885394454),(1083,77380587570808037050065044),(1084,531458844581601302),(1087,563003285574426644),(1088,9408852906269715611798),(1089,572025879938170940),(1090,6936791021115222950025),(1091,7969952822025367494789),(1092,1035932930072174726),(1095,1148557007965921468),(1096,633891797232867035849656401960),(1097,66498004196050639363276864),(1098,201766424133708),(1099,9408852893623184072861),(1100,1148557007965921461),(1101,101709120978984),(1102,8338387735762541396008),(1103,9076838540038265970854),(1104,8523368657784919367830),(1105,572025880072536158),(1106,30240126828564),(1108,571992889958408224),(1109,101716972797992),(1110,8302007727800893153481),(1111,1153061709319864508),(1112,9408852905719019782279),(1113,9335115464072481964189),(1114,1148557008301686972),(1115,126459139850336),(1116,69827377872958),(1117,1112492474403037332),(1118,106115355779241),(1119,8117540287063462060180),(1120,77380587377135653906841672),(1121,105007722922016),(1122,69827176415294),(1123,1130473333377974334),(1124,3320765255823988736044),(1125,1148550412171165868),(1126,7932928714643804070023),(1127,846777897163399315),(1128,959370087072440467),(1129,77380144655278989490192553),(1130,968384434159108228),(1131,77076068480927015890034836),(1132,9445872513898734166197),(1133,1013430876867567764),(1134,9408668240540568223894),(1135,47834460618772),(1137,9076653868810755031091),(1139,633901773084789919550507647136),(1140,9445872508950931939516),(1141,9445872508949925167261),(1142,7969952819276588228755),(1143,1867889),(1144,1966308),(1145,69822882502625414171771012),(1146,9334881264245931221140),(1147,7010591510958125162646),(1148,140200551833772),(1149,138544975421525),(1150,572022030372397118),(1151,9445872508952140095696),(1152,67103352950426848959185046),(1153,1139534415481462938),(1154,77380587521269540660576461),(1155,522464290582978580),(1156,572019281996005438),(1157,8523301086745796616327),(1158,9335178533710127866013),(1159,1144045712428294318),(1160,14905478154053499658272),(1161,8523538487),(1162,7932928714643804045462),(1163,8892199939422498898056),(1164,4612235521360111509533),(1165,9076816019291618558130),(1166,7969952819276588228756),(1167,571992890495352870),(1168,1031448573777617060),(1169,9076816018191502762162),(1170,522463190534496276),(1171,33854018585810625662386222),(1172,69823350833184),(1173,572019281593114665),(1174,9445881522749001547998),(1175,9335065917328211648672),(1176,2140029502323630850052),(1177,9298240002969432588484),(1178,139100905971886),(1179,522450545815232548),(1180,30226466255621554296102916),(1181,572010484829143110),(1182,1139536614974398665),(1183,1139536614974398628),(1184,9335160511064274591891),(1185,531458844581601318),(1186,571992890495377446),(1187,139100905914525),(1188,9224412492627606724791),(1189,139653413634174),(1190,100617327853740),(1191,69827377856604),(1192,9335160511064878760114),(1193,10469777441),(1194,9334908288592877379738),(1195,572024230804963383),(1196,8892344059559383851165),(1197,77380144857956366622785709),(1198,1153054011731607725),(1199,77380550699847784177729740),(1200,833265998501306502),(1201,140204578291884),(1202,562985691106377760),(1204,9445602263833815408807),(1205,414377898519330836),(1206,9445602263833211363488),(1207,631425591254550762235765325996),(1208,9076816018191838306482),(1209,4612100396326712680468),(1210,201764276387884),(1211,563017029335531597),(1212,1040457422299799716),(1213,81919790981188),(1214,846777897297813668),(1215,544758907139085341219582263428),(1216,1040433780048076967),(1217,1026930671908069381),(1220,4612208495363965493268),(1221,106115557138606),(1222,563013731270418492),(1223,4612208486567402569788),(1224,828761849185280148),(1225,9445872502354264948909),(1226,30829305680793252013326340),(1227,4280081520999218651204),(1229,15436906664),(1230,9224227824150620070042),(1231,47833118335014),(1232,9445881522749001547966),(1233,1031448573777313925),(1234,563017031214735452),(1235,68725181423645),(1236,8449599696438547423365),(1237,9224480046622218576019),(1238,8523260544995784310824),(1240,4280027464057848479773),(1241,35737819324454),(1242,53332622934045),(1243,9076811516241478590614),(1244,554007631661555782),(1245,88515048620092),(1246,572024230804963393),(1247,69827377684545),(1248,1153054011731583152),(1249,9445746381770603176093),(1250,572024230469492830),(1251,562996688168853533),(1252,139650863194285),(1253,9076838541687533412518),(1254,106115691372716),(1255,14362534021),(1256,77077544414117043620905126),(1257,74357239914028594649227462),(1258,9076811514592278274246),(1259,972895730301067411),(1260,68010194790013415992754316),(1261,9408965501208202059959),(1262,106115557081245),(1263,572025877857574941),(1264,8412562077158187901096),(1265,74356280539203979342659716),(1266,1144046262788087982),(1267,38387490413869084560539692),(1268,1071983720276615343),(1269,69827377684535),(1270,9408924951217289207968),(1271,936859236700323909),(1272,77379554481080115515695264),(1273,77380587521266241387438240),(1274,77380144799408473029337248),(1275,77379554476576516559077533),(1277,77380587498735597457416340),(1279,8523251547150365376687),(1280,69827377725500),(1281,626473226044032464683850154116),(1282,9445872482560169549984),(1283,69827377741886),(1284,69827377684542),(1285,9408708773487305965734),(1286,846777897163235461),(1288,562997787881611284),(1289,15436677161),(1290,9445872513900143747260),(1291,1108012517093875847),(1292,51682885672982),(1293,572025879736934494),(1294,69824827531319),(1295,77380661366797577248817318),(1296,1022420481855627428),(1298,1022418282630906004),(1299,9445818464106471563440),(1300,8302021240249378193558),(1301,9408852906269715513494),(1302,16107995177),(1303,8523224525002509566087),(1305,628947895979257966596365402260),(1306,8449437547608159715461),(1307,9076874545743393079471),(1309,9076626847213997645974),(1310,9445818464106471612592),(1311,76473819184913246393303190),(1312,8523251547150365401238),(1313,1884261),(1314,8523368653936024158343),(1315,9076816013242291151026),(1317,1148524020133961878),(1318,1148550411634352305),(1319,7859218307238809895077),(1320,65289853477490068022427795),(1321,8892344072204908544136),(1322,116558702747783),(1323,9335065929974743187604),(1324,1085493419445952713),(1325,139101174472878),(1326,1108012517093662791),(1327,1135011022027219100),(1328,9445881518900173586611),(1329,1108016365720871110),(1330,72846304040972138493051015),(1331,77380661402831873436532908),(1332,9298194926832661831741),(1333,16107765928),(1335,1130533264211607716),(1336,77380587570812985120686244),(1337,69825297047574),(1338,68725987065885),(1339,47833118335026),(1340,1040455772025577638),(1343,9445818464106740195533),(1344,140202833862860),(1346,77380587633869427754893516),(1347,32989040254996),(1349,68725181653069),(1350,999917878961578119),(1351,69823350931488),(1352,69823350874141),(1355,959367338091946117),(1356,139653279187070),(1357,16107995336),(1358,125357748830262),(1359,125358554284116),(1360,138554573095036),(1362,77380144799411771899838671),(1363,631425893449098665299034153170),(1364,138553767559292),(1366,9408924972110828724393),(1367,9408924972111030050985),(1368,454896551270432809),(1369,9335065917328413089937),(1371,103908211294240),(1372,846777897163571333),(1373,4624934140076169162931527503552660),(1374,508960089911697440),(1375,633901773785923822537653264552),(1376,633901773084911518939671339176),(1377,572025878662610973),(1378,7121271971551084273725),(1380,99516339626118),(1381,9261373529272213880982),(1382,53332488708128),(1383,508942496047636512),(1384,490942942623146004),(1385,47832917008403),(1386,53332421550112),(1387,1884388),(1388,1026932878649893029),(1389,633902378470248625024578281678),(1390,869298094457921700),(1392,69826371133495),(1393,9335025395928627847325),(1394,9445881522749269713084),(1395,9408812373322977894601),(1396,1139528917520589001),(1398,62871559003799854209179781),(1400,995359295028215828),(1401,7932969250889076744342),(1402,69826907979835),(1403,69826908004411),(1404,7932996253789706584092),(1405,563003285440167968),(1406,15053052124237241376800),(1407,4624934147632914851794182187778205),(1408,436895897461628957),(1409,563013731270271035),(1410,563013731270221853),(1411,572024230804594735),(1412,572022030170726447),(1413,1148557009039663292),(1414,5192893616968061177324143782051902),(1416,1040453574143418569),(1417,959372835784401053),(1418,9076798001594171465878),(1419,9408979023553701462238),(1420,9408979020803647135934),(1421,9408924967160811806901),(1422,968374535333134468),(1423,118209782145156),(1424,563013731270139949),(1425,1139516820879220884),(1426,9445881516150924902576),(1427,1139516820879220900),(1428,9482446177196128600118),(1429,42540427871886547525338012640223690902),(1430,77380587498732848476881044),(1431,77380587498735597255950484),(1432,33853944789819433645621292),(1434,1157494381789184064),(1435,9445881516150925017278),(1436,1071983720276877513),(1437,9408924972110828986569),(1438,4686022498754461556768),(1439,108312969494662),(1440,68723839295520),(1441,74357461157846294518423702),(1442,76473450488747290592059524),(1443,1040449725718405270),(1444,69827377766462),(1445,117110136283270),(1447,999917878962077719),(1448,436899745617936407),(1450,623989487689483388551901184148),(1451,9408979023553701355727),(1452,106111328813108),(1453,1148557009375428796),(1454,15436906537),(1455,33853944789827131569438764),(1456,15053047628335000698926),(1457,563003286044188704),(1458,68725584339004),(1460,1085494518957400239),(1462,2576143346645639595222488381243436),(1463,9408947493957323702462),(1464,7969961829224622252167),(1466,522468140417458244),(1467,1148550411634450625),(1469,77380587633869978248642737),(1470,8523368657784785150088),(1471,68916741670855888258367620),(1472,454893802491289620),(1473,9445872508951535780027),(1475,9076883578782177681577),(1476,563003286043754525),(1477,1824027674583752780),(1478,572024230267830327),(1479,8523287566048020906046),(1480,121502545199136),(1481,77078245480477032680317118),(1482,132504104681649),(1483,8523395679381877997718),(1484,9297978721614351212598),(1485,981902929958609095),(1486,4624854909797813294788254985568404),(1487,72845455265533976401526924),(1488,968391031363379333),(1489,562985690770808864),(1490,8892303531561723240583),(1491,972891882211819653),(1492,68916741666351189388239046),(1493,7969952822025031950483),(1494,65289669010057028514799751),(1495,1144052860663341242),(1496,8191327264457543311495),(1497,9408974517204422500559),(1498,77380661420849022000152751),(1499,9445881522748665798861),(1500,7859141737249454276765),(1502,1144046262788169902),(1503,1067478469435760772),(1504,53331616145440),(1505,157909629654286698483545790378371950616637),(1506,569507430690105025281710424198),(1507,1148538315999994054),(1508,563017030878896181),(1509,1013431426489106636),(1510,123709890928846),(1511,8302007727800893161668),(1512,122608969900183),(1513,119859250946199),(1514,121502545141792),(1515,436900846606229533),(1516,77379554490087314904653984),(1517,1035950524204638342),(1518,77380587593330981982445756),(1519,9445881522748464226476),(1520,9335178533710866424028),(1521,9335065929974743072916),(1522,9445872513900143747292),(1523,9445818459157528420528),(1525,16107995304),(1526,77078356160951919358443701),(1527,69827377766429),(1528,1148557008704118973),(1529,508960090515644448),(1530,8449599694789079015572),(1531,53332153114679),(1532,51682885673015),(1533,15436677288),(1534,53332622934033),(1535,572019281593180189),(1536,53332488675408),(1537,103912372674652),(1538,1085493419445756077),(1540,53332153073696),(1542,129757876101284),(1543,572025878461734974),(1544,9076770979996407218326),(1545,557139516457718221803860828308),(1546,609136019573626447386241253544),(1547,1148557007496159389),(1548,1031445275377049801),(1549,77380661294714143680905388),(1550,8449622216635707965641),(1551,4564086918821627727067571132104852),(1552,1035925232349929606),(1553,569509848836932696514374058118),(1554,9445872506202488479932),(1555,9445818463006959935664),(1556,4612208486566060204064),(1557,77380144799411771564171424),(1558,34088551882774),(1559,9224480049372071608498),(1560,990910679573217413),(1561,1153060607123431581),(1562,36876591371247083512586293),(1564,53332488675357),(1565,68725987008541),(1566,77380144799411771899830473),(1567,8117540287063193264261),(1568,77077913344508114605703313),(1569,76473450434700800018350225),(1570,9076883578784056991945),(1571,1148544913740783817),(1572,9445881521099398504670),(1573,8302025743298712903840),(1574,1071983720075550921),(1575,69823350775825),(1576,9445881516150522241214),(1577,4279937389316521828372),(1578,631425893486005649395350429749),(1579,382841706145816605),(1580,8449559153044570308740),(1582,77078097838972647616594086),(1583,9445872513898734166173),(1584,69218825493250814065942697),(1585,633901773121805020831254225044),(1586,8449581680390569533588),(1587,9335178530960543547549),(1588,626470505961037424157638836400),(1590,567521729212481564),(1591,9076770979996205965462),(1592,972894631594926228),(1593,1884201),(1594,292768063391268881),(1595,572025878461554743),(1596,77379554490089513994952861),(1597,9076798002144061571207),(1598,1080994217999245484),(1599,53330676531248),(1600,53330676473904),(1601,1139543212245663908),(1602,69219342056134121580953732),(1604,9335137999112780685444),(1605,9445818464105330450577),(1606,4686035998007800373303),(1607,562982942461566996),(1608,137997232881726),(1609,8892303534860459868296),(1610,1130525566757953671),(1611,68010268698602297154412704),(1612,572025879736934462),(1613,9445818463005819019433),(1614,81919455436868),(1617,990910679572709523),(1618,77380144857966262831538351),(1619,138554573168781),(1620,8449581680389965119635),(1622,9335178524913699397813),(1624,9408852908469007302810),(1625,633902378027517763353822347440),(1626,74357129233564152391417988),(1627,1153060608667254995),(1628,9445872495206566863053),(1629,1071983719337238694),(1630,571992890495377430),(1631,1135039063399170237),(1632,9076798003793396162695),(1633,4612208471721847963684),(1634,9335137994716411764893),(1635,9408979020804116619421),(1636,9445881516149314232496),(1637,129757876101316),(1638,1062976521022120137),(1639,8892362086054467592393),(1640,129757741613093),(1641,9445818463005751771311),(1643,67405584369311056089612424),(1644,9445881516149381390512),(1645,4990042282019735149658621567631494),(1646,8523301086745326813319),(1647,4612208489316181753924),(1648,53330676531260),(1649,9076798003793396162710),(1650,129757741736132),(1651,8892344072204908527752),(1653,8523224525001905701000),(1654,9335137994716412084412),(1655,7932955736241568268438),(1656,1148557009375502556),(1657,9335065929974743187652),(1662,828762948898160788),(1663,531472590289051655),(1664,626470504448260277880801624200),(1665,1031424932129874068),(1666,562985691710398496),(1667,71637267500358471861739718),(1668,423386197419933718),(1669,8301958157414907936913),(1670,1144046262788145329),(1671,1031430430090764457),(1674,8523251547150365376678),(1675,47834460635158),(1676,72241804197143180798927044),(1677,125359158239381),(1678,1148548762367180998),(1679,71939609680760917881831558),(1681,1148550411634393254),(1683,1040457421293019305),(1684,1842018980395655174),(1685,563003285440069692),(1686,123709689569481),(1687,16108011593),(1688,423386197889835030),(1689,9445872513898734149806),(1690,563017029805056045),(1691,563000534513369133),(1692,391858251249369095),(1694,4685909891719199383574),(1696,68723839320093),(1697,563003286044024861),(1700,53332622876701),(1701,69825498677277),(1702,69825498619933),(1703,9408924972111030313161),(1704,77380661434346623454322867),(1705,1139536614974202029),(1706,1031442526463664276),(1707,1148557009375518910),(1709,1040429932092973222),(1710,8449626715836416032917),(1711,7564052382712339865754),(1712,7869884446289650759458763491991596),(1713,9076838540037326184583),(1714,6789194547778630516869),(1715,1031448573509214404),(1716,9076653871010986516646),(1719,77078356160951919358492861),(1720,9445746396616225054880),(1721,9335092958717990576297),(1722,77380144799410671918325920),(1723,38387748641262869798314016),(1724,114905475432480),(1725,30239925518358),(1726,954875284611965093),(1727,1139543211977056432),(1728,1139534415213011092),(1729,1139543210634780829),(1730,563000536661000252),(1731,9334921796642577686697),(1733,1148557008704381150),(1734,633901773084934034738583503005),(1735,32988906012692),(1736,454892702778163205),(1737,9408979023553500029150),(1738,1153060607526084765),(1739,9224480048822248685746),(1740,1153060606586691772),(1741,995412079304810661),(1742,9408979012556504359090),(1743,9445872508950931742893),(1744,9445872508950931800238),(1745,139103322218702),(1746,77380144799411771899814089),(1747,8892344070555641061533),(1748,66498779337646440900501652),(1749,66498779337646440900370566),(1750,1148538315932745878),(1751,47832447107091),(1752,139652338819167),(1753,14362787959),(1754,26296165952668867930267652),(1755,77380144799411770892746909),(1756,1139534415213011140),(1757,1040455223679312073),(1759,38386900045993434027507756),(1760,77380587633869427217891501),(1761,1022438075987951764),(1762,240187571441019956135555612716),(1763,126459139506230),(1764,69825498456124),(1765,531476438915366919),(1766,8781690611767021191318),(1767,1085498366040055973),(1769,9445872508952139899081),(1770,139103053660317),(1771,6936804533563036868742),(1772,1148524020670062645),(1773,1966183),(1774,85768417296476),(1775,999917878961954963),(1776,633901773380077451713015414940),(1777,8523287566048020930615),(1778,828759099802173573),(1779,17047535735),(1782,9445800424966601416864),(1783,572004986935435337),(1784,454899300049502253),(1785,1031427681043259561),(1786,1328615222764298316),(1787,60814756975272601977334515503026651196),(1789,9408965508355497320620),(1791,563003286044188737),(1792,65289669010057028514783365),(1793,66498890031625530464845957),(1794,1108016365720846375),(1795,1071983720276615337),(1796,563003285440184340),(1797,963883583378350217),(1798,1108016365720846471),(1799,122601385664567),(1800,4685936899572397154345),(1801,463904850171043881),(1802,69822679662614),(1803,77379554481080115716956305),(1804,9445881521099197178046),(1805,954875284611965077),(1806,8707894651362471149736),(1808,69823350833181),(1809,69823350931504),(1810,108312298430598),(1811,4686004471159463534630),(1812,1139534415213011077),(1813,508960090515644481),(1814,995359295028215876),(1815,1867944),(1816,9076653869361651949734),(1817,98412129689655),(1819,1842007985816510510),(1820,9408924975959790854352),(1821,563013732344225877),(1822,1112492474403037348),(1824,572025879938302012),(1827,810742502202318997),(1828,563013729055580196),(1829,68010268698602296885641361),(1830,3800452665381587591190),(1831,1884328),(1832,108307734503444),(1833,1819524072808636460),(1834,563017029469773901),(1836,8707894637619850805385),(1837,427877702889340951),(1838,77380144857966263972266129),(1839,35738289143825),(1840,33551012273072582468943916),(1841,53332152950839),(1842,14647097629632178044934),(1843,4686036009552672604239),(1845,4612235521360380043309),(1846,76472380379407893694480530),(1847,626466576952146184164456439976),(1848,137997232824385),(1849,563013732344012859),(1850,633901773564567414844750282780),(1851,3726535066004918345748),(1852,666600918867165236),(1853,8892344072204908544196),(1854,9335137994716411928752),(1855,1148541615004565708),(1856,74357830277398995616235721),(1858,69277554573364),(1859,9076838540037124972679),(1860,74356059178275094828253334),(1861,1148550411634647238),(1863,1783486479226732583),(1864,3763586205431351590988),(1866,1783494178157273166),(1868,1139543212245418148),(1869,2028451434957481429006239620284422),(1870,131952670900252),(1871,382836208453361669),(1872,563013732344234035),(1874,633901773564567414845756317716),(1876,238715522013962260),(1877,9445881521099398504638),(1878,1148550411634647206),(1879,9445881521098123124919),(1881,9371756723147742289941),(1883,106115288703030),(1884,563009332753956893),(1885,1157565304919687264),(1886,140204578554060),(1887,1135037413527691436),(1888,391858251249393671),(1889,563009333223759925),(1890,132503634845865),(1891,1085493419445690537),(1892,1085493417432424617),(1893,9445881516150320717996),(1894,8301904128514037088284),(1895,77077913330979720920457388),(1896,554006529867948068),(1897,4612208486565724725284),(1898,1139541013222342862),(1899,98966516178965),(1900,8892235968219517862033),(1901,1040457421158785193),(1902,9664208929),(1904,77380661380312225092722871),(1905,99515802632220),(1906,105015239254048),(1908,1040432131384615062),(1910,127004733988935),(1911,8523251547150365376681),(1912,9076820505846466666662),(1913,348489191385925354324619846342153684394153),(1914,75564874335436931207626906),(1915,1031430429688012936),(1916,626455393059973521956687487112),(1918,14905541237436853002284),(1919,76473450434700800018735264),(1920,9445872508951536042180),(1921,9445723865417773875300),(1923,1008892086827327573),(1925,76775866172376166591283348),(1926,274855634311405921422960656412),(1927,77077839584549018143350918),(1928,1139536614974136489),(1929,9076883578784056729766),(1930,53332488675393),(1932,77380144848943670346776751),(1934,9335178533710396661980),(1935,1139541013222080686),(1936,995412079304810628),(1937,69219342056131922356371588),(1938,37782363340203724858834988),(1939,12483657775),(1940,6936804533563708219540),(1941,1013431426824650909),(1942,123709890871453),(1943,563000536661114948),(1944,69218825511269061470003365),(1945,9408924968810616053929),(1946,1085493418036633764),(1947,135805055565988),(1948,1966153),(1949,1076477972109123721),(1950,77380144799410672119685280),(1951,9445818463005617758384),(1952,85770296336469),(1953,628946084029577244935070228630),(1954,9335137994716412084388),(1955,8117288054694178029629),(1956,1085491219885859022),(1957,132506252427473),(1958,9445872502353862172873),(1959,76473450488728050480898217),(1960,125909249589285),(1962,633902378470293669817414828225),(1964,626466576952132673365574328488),(1965,103907405889556),(1966,42540285907390561996526975170991505576),(1967,1085494517682479270),(1968,9408979020804653588671),(1969,9408979020804653899959),(1970,9445818460256972906672),(1972,42540427911503954656738780763856994472),(1973,77380587593330981377409065),(1974,9445881522748665946305),(1975,1031448572972146821),(1976,9334921801040758481065),(1978,1085498917339742412),(1979,9445818447062430515375),(1980,633901773564598946090261651632),(1981,7121280983148990349448),(1982,139654084231294),(1983,9408879933363091505321),(1984,1867817),(1985,139101174472756),(1987,1966121),(1988,1966248),(1990,77380587593330981445533873),(1991,954878033323925636),(1992,9445872513898667016349),(1993,5192893616968873014255206624993476),(1996,1153054011597119655),(1997,9408979020801432281245),(1998,9445818463005819134127),(1999,9261351019521152245926),(2000,1139540462795194525),(2002,76473819464168312483012780),(2004,9445872502353861918877),(2005,633901773380099974107588034728),(2006,77380587633869427754893521),(2009,1148544913941913775),(2010,4279914870218672152617),(2011,69827377872990),(2012,1148557009375518913),(2013,572008833883758630),(2014,68727664771132),(2015,1139540463332327612),(2016,626470506182461410584500437173),(2019,9408924972111030116527),(2020,1842034374364053553),(2021,9334881263145949929620),(2022,139653413142654),(2023,9408979020804250853557),(2024,69826371108929),(2025,77078356138427325427032245)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2724268,get4 s2724268 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2724268 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e940a081e51f11 0x4a43aa41418196 0x82c3cb81410dea 0x1e7c06580f10f36) (w 0x1be419c412f825e 0x50634680f10f36 0x8cc0a08a770f2d 0x32c3c9812f0f2a)) (q (w 0x5061048e20825f 0xff40f2c42107d9 0x84e73886d08417 0x33ca19cc73716c1) (w 0x8cc55843918722 0xe046728c6488d3 0x28c6c844a58bba 0x14242378490899b))) (q (q (w 0x1a9450a8ad68a03 0x1b2c65983ec8b83 0x2a1c04e84930a12 0xcac3048d6f0ca6) (w 0x170415c82f314b6 0x1e422e0cbb7044e 0x14d406985c11c9a 0x3d841b145c18f46)) (q (w 0x17043cb46739616 0x1ca634887948b83 0x1d06179832b1ade 0x1794195872901bd) (w 0x1d044478b0b0a12 0x154a394c55b0936 0x1bbc28486cb1966 0x1e5c2e087288aa7)))) (q (q (q (w 0x1d0621183b68b83 0xa1216ec5dd05b9 0x18c23a5c6530cc2 0x1ca2224c78d0892) (w 0xf4424b809d150e 0x35bc2a986330ca6 0x126c52d832b0c12 0xf4617982b90ab6)) (q (w 0x126c3d284c5044e 0x33241f645538ab6 0x1e9426282270e53 0x146c284855b0936) (w 0xf422a9c553111e 0x4ea1e8c2e3172a 0xa6433983650456 0x179419580df0d22))) (q (q (w 0xf444478b0b0a12 0x126c2628c170496 0x37e2a987a50ab6 0xd8a14cc6b31d09) (w 0x98a1b2c227052a 0xcea1e8c2950296 0x35ba19dc1ad035e 0x18c22a9c2f30656)) (q (w 0x19ce20f85e5038a 0x28523aac64b1275 0x514498475f8cae 0x3c0435383868ed7) (w 0x14241f6478d97ca 0x35c403b8f4890f7 0x14441ac8d750af2 0x125c04e8ea490fb))))) (q (q (q (q (w 0x3bfc21386309117 0x2e5478c488d888e 0x24b2171c2e314b6 0x181c3488bdf0ce6) (w 0x229e2a38c488ce7 0x238606983251a61 0x178c60f8ad904cd 0x295c43b8be30cc2)) (q (w 0x296c6d048778a22 0x3b1466981b291cb 0x177432b86a91e22 0x89c6698a5a9263) (w 0x2616489879492cf 0xe462888c310721 0x16b23c6c9310f19 0x24c6308817f0766))) (q (q (w 0x15ba07acd2f01e9 0x22405e49878886 0xf442f78c249333 0x1444542865b05de) (w 0x1304225856e935f 0x27f60b78a5a93f3 0x1b442f186590721 0x21f6288887d184a)) (q (w 0x3eb4507c3590af1 0x283c6cc4a238da2 0x19641c884911972 0xe46288887d1446) (w 0x33ca43ec61b0c61 0x14441c38ed5196e 0x29dc3258398941f 0x367c13b439981a6)))) (q (q (q (w 0x28c67e08f689447 0x18743e780df0b81 0x37723e7cf6d067a 0x13e42b14a3989ca) (w 0x4bc3d144f9886e 0x29b612582989493 0x29de272851f1bb9 0xe82470c53311c1)) (q (w 0x167c0ef84190eea 0x18f432082711276 0x34f418a80d510d2 0x35da06ac5330cfa) (w 0x4843dc44198cfa 0x1dd61bd83ec8b3f 0x1f243ec87cf0531 0xbcc1778faa8f9f))) (q (q (w 0x26d253dc5dd04ae 0x1f3c2998a7b09ca 0x17743e487770f56 0xb747e647cf9c5e) (w 0x224c678825705de 0x224e2c1861d0d66 0x187406f49b597aa 0xb742e0879701bf)) (q (w 0x1f0a53ec5dd115e 0x224c28f8a7d0246 0xa665368299136a 0x18c2171c2e30b0d) (w 0x1a6436c85f51f1a 0x14cc2ee82e3142a 0x1574217867d0f2e 0x3dac53d84e50a66)))))) (q (q (q (q (q (w 0xa6671787cf0532 0xb74445838117f5 0x95c5f286590496 0x29c4130849685bb) (w 0x7e4103844885c7 0xb8c1c3860b068e 0x1fac5118e75025a 0x160c30e86b31122)) (q (w 0x1a9c32c8cf10bba 0xb8e12b82b917ca 0xb741718e7117c9 0x1e7c717829909e2) (w 0x85e10b81b28533 0x30e216ec29917d5 0x305c44787ab09ca 0x112661c87b085c7))) (q (q (w 0x125c0e68a4f0989 0x1b42305cb2f0926 0x13c642a86a509e2 0x1f645f887d50fa5) (w 0xa643d247cf8f92 0xa643e785cb1117 0x1f2417187d88f9f 0xb8e3e782991f0e)) (q (w 0x27c3258dcb0e25 0x4fc75482510146 0x13ac0ea87511192 0xbd415c87bf14b6) (w 0x2bd42e5853307e6 0x14cc2b084190cd6 0xbbc3c887930cfa 0x4fc17a8952827f)))) (q (q (q (w 0x4fe3cb829905c6 0x271404e80310fa5 0x1b4432c869917ea 0x1f2c125855f09ca) (w 0x1e8a018c53317e6 0x1f2e3688699138a 0x14cc36b80cb14ee 0x3449883ec8197)) (q (w 0x182c3e7c0b30176 0x193c32c86a704ee 0xcdc3e585eb0bd2 0x14cc24d86d50da2) (w 0x4fc14c87a50196 0x30cc51c82dd05c6 0x14cc14c87a50196 0x32e3cb813f05c6))) (q (q (w 0xfcc27584190e65 0xd0c1008e530ac2 0x1e4209fc533068e 0x222c15c80cb159e) (w 0x84a171c0cb0252 0x13c4299855f09ca 0x4a4065829905c6 0x30cc40e42138196)) (q (w 0x15fc6238586866f 0x29ac352884d0da2 0xb7414c8f7d0faa 0x1a9c3e744f185c6) (w 0x1b4463182770c9e 0x1f145c8860b8afe 0x73449e85330062 0xe042bf858f12f2))))) (q (q (q (q (w 0x4b419b8e9c8063 0x29ac4268031023a 0x84c278892b0faa 0xa6416e80cb05c6) (w 0x32e0908ab68063 0x1582018c0310f3d 0x13ac5b642138832 0x4fc10982cb1152)) (q (w 0xfca09fc12d0a66 0x17fa109c533025a 0x21a414cc6d903c2 0xd43a342cb8c8a) (w 0x202a01ac49d0942 0x1c0c2ee8801199a 0x1e442dd85cf1f12 0xb76717855b0062))) (q (q (w 0xbec571865918cd 0xcde127879285c7 0x208409fc213027d 0x4fc3de42138f66) (w 0xe042c7857f1f9a 0x1e442e785bb0426 0xc437a861d05ba 0x4fe71785dd0ab6)) (q (w 0x2fec26282e3025d 0xbf40ad42138936 0x370c63380b70172 0xe0474c858f0cae) (w 0x177409f851f0426 0x2fd209fce2f0ab6 0xfb2109c66304b2 0x1b1c109825988de)))) (q (q (q (w 0x4bc49e858f188e 0x1a942bf868d12f2 0x29ac385884d0702 0x156c018813f0faa) (w 0xc616e833d1c5e 0x214406fc0df0b81 0x239209fc703067a 0x10bc27286330c0a)) (q (w 0x84e38185610abe 0x37e381833d01bd 0x1c9a16ec7031935 0x30b413a83110616) (w 0x139415c82e885c7 0x1a9467886f5142a 0x23843d442e98bba 0x10663a4872a85fb))) (q (q (w 0xd92250c38107b1 0x13c61778f710e06 0x259c781844d10f5 0x23042ee838105ba) (w 0x1acc3818ad70f32 0x16e42d885b50b32 0x17066ed87970062 0x29222ffc5c91041)) (q (w 0xba456b45c18b82 0xba66ed85990b82 0x1b1e3fd85c90fdd 0x1ea2174c2e91491) (w 0x16d42dc879501aa 0x35652482e90b82 0x1e82174c6d714d9 0xe0474c45c18b62))))))) (q (q (q (q (q (q (w 0x212a385c1530f32 0x1c2c2e0472b91c2 0x2082385c5b90062 0x54c74c838111c2) (w 0x2f72395c0310e56 0x371c59487ef05de 0x1acc174872b0fda 0x16e42d885990c3a)) (q (w 0x1c2e38580d48e57 0x3a1411385330425 0xc435987a30f2e 0x84e38580d50496) (w 0x84a385c8e110a1 0x2482109c7951cc6 0x54c17782951442 0x6d407a880d0e93))) (q (q (w 0x3d23e5c5990b6a 0x1f2c40581b50e92 0x1f2e6b9880c8e93 0x1f2c2e48d731001) (w 0x1d263a4815312f2 0x1e943e5c5c90f31 0x54c3f089790f9f 0x354109803111e2)) (q (w 0x202c2d8880881ab 0x37c470894a8427 0xbf23e9c7e30426 0x16e43ee880101be) (w 0x202c470813e81bf 0x11643c1413f8fca 0x1e5c38182dd0eee 0x1f4c2ee813f01be)))) (q (q (q (w 0x1cac38540df8062 0x1e5406a80df05d2 0x20242e1880081bf 0x22ac2c68952827f) (w 0x354018812f0312 0x37e06a812901be 0x1f82174c5c30f75 0x37c47842fd81be)) (q (w 0x17fe2ff88548e17 0x1cae3d985c90f7d 0xbf43858749025d 0x35409480df0062) (w 0x202c2dc880081ab 0x1dc65c81e481bf 0x89c38182dd0c5a 0x79626280df0bba))) (q (q (w 0x273414289fd17b9 0x197c3cb82930e06 0xe04764858f0ca2 0x126c56b85dd03ca) (w 0x79606a80310ab6 0xb7651182110fb5 0x4bc278811b1021 0xc406a81e509ce)) (q (w 0x22bc33985868237 0x7962ee86f519e2 0xbf642885b91041 0x19ce3f285b90fb9) (w 0x1e8c385c5b90f31 0xfc40ca828c8e93 0x1e4a3ddc65f0ca2 0x3d6a3dfc7a91522))))) (q (q (q (q (w 0x195c6e186d3013a 0x1f4c28f878e8fa7 0x4f40f287bf0f26 0x1d241c08e990b1e) (w 0x2b5c2ee811b01aa 0x3b140b781a083cb 0x54c6f982e7126a 0xc456b81e50522)) (q (w 0x1efe09781e581aa 0x3be47d2862916f5 0x27242aa81a71a02 0x1a5400680490076) (w 0x8fc68a8ee909ce 0x155c273c1770522 0x155e54b8291098a 0xf3c5c383cb0929))) (q (q (w 0x11c40598d011f96 0x2a5c148869509ce 0x156c24d87bf0aae 0x3540f2811b067a) (w 0x22c05e411b8062 0x79608d87e08117 0x4ba08dc11b11e1 0x4ba1e5c97902a6)) (q (w 0xf2c1db80491dd2 0x46c7038d27084a 0x126c01880d503ca 0x1a9c7bb85588063) (w 0x35646c8899042a 0x3e4a08dc0310f3d 0x11544cd85dd0702 0x46c3808bfb0982)))) (q (q (q (w 0x32c45a41e58936 0x30cc288878f0f52 0x7946ed40cb8412 0xf7c01f83d483cb) (w 0x7960f287a28413 0xf3e222844d07d9 0x3c72273c1331c95 0x155e38085110f1a)) (q (w 0x79401887e10f3e 0x34b41ef403195ae 0x18a6194899c83cb 0x358a3c6c12f0061) (w 0x32a3dfc65d0ca6 0x1e443d287a90dee 0x1e940a0878e8197 0x24d2065c0cb0f22))) (q (q (w 0x197414d8b2d16d2 0x130452b88771826 0x50638085111b3e 0xb7214dc1b11445) (w 0x68a3e9c70108aa 0x15541168e0b04b6 0xb747628605088e 0xa6c4c086d11446)) (q (w 0x8b638085111b3e 0x193c32b8f1304ed 0x367c14d8981045a 0x26ea116c7010a22) (w 0x1a54718429b8572 0x1d8216ec1770522 0x295c5f184710f7e 0x97c0d147d58982)))))) (q (q (q (q (q (w 0x110c5538d0d1216 0x1443df83dd0aaa 0x343e983ad02f2 0x14443ea80b30176) (w 0x8b43c647bf8982 0x2a6c08d80310936 0xeb45a5422d8fa2 0x50431981e30aaa)) (q (w 0x115451180d50c0a 0x14445f587011b4a 0x8b424d878d0f7e 0x1c3a06ac0310236) (w 0x17ac305414180fe 0x1c1417786d50bd2 0x46c3c685110f2e 0x3e7a116c03101aa))) (q (q (w 0x15fc78e85dd1f32 0x32e065878c8c17 0x35408d85110c16 0x24d417d822d0062) (w 0x1c04065460b8f1a 0x8b43c682fb0c16 0x33b453540cb8236 0x35408d85110196)) (q (w 0x21bc0f481a28197 0x344c081b3142e 0x8b632a82430482 0x46c06585570f9d) (w 0xeb41ea40cb81aa 0x1404059800d1a5a 0x46c28884c11826 0xf2c2f5878d02b2)))) (q (q (q (w 0x32c4bc83810b1e 0xc601880d50afe 0x12ba065c3091a29 0x6ca06ac54b097e) (w 0x1ab45b485a312b6 0x293470c86570d56 0x46e19786fd0c02 0x12ba17dc4f31f79)) (q (w 0x298a1e5c46d0976 0x1c1c63c460b8c06 0x1efe49284808f1b 0x56a20fc41f1c01) (w 0x58c0b247d38bc2 0x1f562e98bc882cb 0x1d4474a84ef0e1d 0xfe42ed44ef8e26))) (q (q (w 0x168c02581828e1f 0x1bdc56d47db8b4a 0xaa407c80e48fc7 0x207636887e58122) (w 0xfa41f5807708b9 0x115460e8fac80ef 0x11bc28286a700ee 0x2136078879c80ef)) (q (w 0x164c15c813d066d 0x19441e386d11f5a 0x236425984b11dae 0x11542b98139103a) (w 0x1b4219bc56f08ae 0x240c19b80f981f2 0x15cc353884d08e6 0x2c1dc43378a0a))))) (q (q (q (q (w 0xaa43f280e50962 0x21a663d83b88fcb 0x240a3f2c7e50da1 0x1414353857301f2) (w 0x21de2e187a081f3 0x3c7419b888b8f32 0x338a447c5050d4e 0x1f963f28693103a)) (q (w 0x1174099884d1206 0xfa41f58337111e 0x14142b9856f0d4e 0x1a9c1f587e4866f) (w 0x3e448185050ae6 0x1de03b879a81f3 0x1f7c27182e701ed 0x1a9c018846f14ae))) (q (q (w 0x1a9c368879b0a0a 0xcdc07c85050ae6 0x30c404584e281ef 0x92c3cd846f14ae) (w 0x1a9c03b813301ee 0xcdc28285730ade 0xcdc22b80768117 0x1de282856f0116)) (q (w 0x1e74045c0310f35 0x3e6025828c81ef 0xcde07282a90da1 0x2d0c0d947df8d4e) (w 0xbcc36847e5939a 0x25c25c83b90fca 0x1f7c005809101c6 0x240c28283eb026a)))) (q (q (q (w 0x12fc23986a70d2e 0x2076382854500ee 0x223e2f282f30da9 0x25c25c83b90fca) (w 0x1f7c005809101c6 0x1a5c1f483eb08ba 0x1f941dc445d88e6 0xfac00580e3012e)) (q (w 0x3941548b2a812f 0x12a46e089cd012e 0x310c353869707d2 0x1dc25f857508ba) (w 0x151428287051206 0x12e406b8336812f 0x1a5c48186a7012e 0x1c142a2850508e6))) (q (q (w 0x141438286a718be 0x22a04bc79d103a 0x25e04b80e381e2 0x3aba19bc0e30f39) (w 0xa3c473445d8a8e 0x22450144a9940a 0x25a414282830c9e 0x27341b18f8d045e)) (q (w 0x8fc177870502ae 0x2acc5918b27004a 0x377c736422f851e 0x3d6428885651046) (w 0x8bc2548d8d1cde 0x8be0458705051e 0x36e46128b47177d 0x6b417981850f36)))))))) (q (q (q (q (q (q (q (w 0x1a5c06b8e890512 0x91c00580090e0a 0x12ba254c08b0f3a 0x2f452b47df8746) (w 0x1f9623684bb1c52 0x1e6c28884a70f3a 0x8be117808b0952 0x2dc45cd89d70019)) (q (w 0x12ec714839115d2 0x1e7404b870508da 0x8be045822f0f36 0x32d21c8c549130d) (w 0x38a450785491bbe 0x1e7434b846d0976 0x1e6c253c705012e 0x129a117c08b045e))) (q (q (w 0x36644d744a78116 0x12a638282ef09e2 0x15241a58d9907d9 0x91c06b8ddf050e) (w 0x12a44e18a050fca 0x3dc34b84bb1b72 0xa4c04b8705094e 0x35c744422f845e)) (q (w 0x129e11f8d871cda 0x129a117c22f0f35 0x3a2253c6970526 0x35c143809b0652) (w 0x26e34b824708ea 0xa4c1a588f714b5 0x22f41ad895481d3 0x5dc3f0434b86a6)))) (q (q (q (w 0x2402254c2931bca 0x196c2b386d10ad2 0x364466817501d2 0x3a63828a050526) (w 0x18c22b3c2931bc9 0xfb425887e5884a 0x14542b285690ada 0x39c1a58f4f0daa)) (q (w 0x11ec25380c10136 0x3b340768293045e 0x1c1450280970d66 0xd8c2b382810952) (w 0x1c1450280e70696 0x30404d80e9001a 0x3b4117847b094e 0x25c14986b31d9a))) (q (q (w 0x296c0b78de48503 0x2814073834b0502 0x26c074800d0e0a 0x8bc23d84a70182) (w 0xa4c3598ecd01da 0x8bc078879d012e 0x16440e58e1c8137 0xa0633c883a81d3)) (q (w 0x1f7a1a5c84d045d 0x1b52253c549097e 0x2e9c00644a986b6 0xe8c5d88ddf0acf) (w 0x15b62a484bf0886 0x2fea3efc09b0fa1 0x11ec3828a6b1462 0x8be117809b0fbe))))) (q (q (q (q (w 0x1f7e25f854917b1 0x2fac2f184a91afd 0xfb428a89f31e9a 0x26c04b87050ada) (w 0x25e1a5822f097e 0x364a04dc65d095d 0x10741f6422f8d1e 0x12a61198d7a8697)) (q (w 0x1da40ec3251285 0xc9443c48918a8a 0x35634780d49127 0xfb42a48a8d07b9) (w 0x22445cd800d1a5a 0x1e8244cc705097e 0x1e543c887931702 0x1e6c09a80971dae))) (q (q (w 0xbbc1ad815f033e 0x36641be82f306b2 0x2ba401d804707ae 0x12fc38289f30896) (w 0x193c56542f38756 0x1e54543879286b3 0x1e6c76b86d10572 0x32b44f98135012e)) (q (w 0x1c1428a8ae906b2 0x3417983ab097e 0x1c06d42f39132 0x3a82454c2f31133) (w 0x18dc35f463b8c76 0xebc68e46378d7a 0x1d0437746bd8c1a 0x12723a0c6fb1d16)))) (q (q (q (w 0x36fa45ac8a31dda 0x68a460c2cd057a 0x23860aa8593003e 0x239e745804b1d59) (w 0xfb41c3850f0921 0x240e1698fb49203 0x24960ac8a251345 0xf92495c5d30c6d)) (q (w 0x7fc3ab493189d2 0x2e446d475783fa 0x195433084ae91b7 0x25561898ce09297) (w 0x2e524adc2c91b91 0x30541b48967848a 0x26be04480dc930f 0x4f432387d50b2d))) (q (q (w 0x1f56164824f04a6 0x209607880311049 0x3524dac6651985 0xd024ddc54b00da) (w 0x177460649c58592 0x27f61848e5a93e7 0x21ca117c54b045d 0x1bd450a4873862a)) (q (w 0x145c64b4a038d4a 0x28960508e64941f 0x27c2518c4650901 0x18e424049f18a1e) (w 0x28e62fb8ae08c73 0x13cc4c4c6651311 0x295e1928e10949f 0x227a31cc6690c71)))))) (q (q (q (q (q (w 0x144c46d489f8d26 0x329c7a386b891b7 0x7bc30c4a638ba6 0x3ef2536c5a90b46) (w 0x31ea538cd8f0c8e 0x151463d4a778a92 0x1ab438c8d1c94fb 0x312430086570d56)) (q (w 0x5d40cf47198df6 0x1bdc03b4a838522 0x2a166b3893280ef 0x116c70b4a8987aa) (w 0x11c5054a918e0e 0x2a4e11f828f1496 0x34254ac2cf0c6d 0x3ca20eec1dd1bea))) (q (q (w 0x158a551c2651ab6 0x182a21bc43709ee 0xe0462c460b875e 0x2aae2ef858e954f) (w 0x26d2553caa718c9 0x25347444ab18466 0x109421384b0929b 0x147428583ec884f)) (q (w 0x1a4c1d789d29567 0x2ad62878f3c93a7 0x2ade0e081bb068d 0x3bba563c30910f1) (w 0xa4c0bb8f7b048a 0x22404881009597 0x2b6e26c80ea95b3 0x11c45d54adf8216)))) (q (q (q (w 0x2bbe68f863295d7 0x1102585c2c102c9 0x2c3e2b1855f0826 0x2ca64f98f311995) (w 0x39ea595c54519c5 0x142c2494b2d8752 0x11c40598492965f 0x2d0e1778cbe9667)) (q (w 0x236012808d0019 0x2c925a6c12518e9 0x2a2c2b14b538df6 0x179c79f4b6189e6) (w 0xf9c1f5852496cf 0xfa428b806496d7 0x1ce0fa807280cb 0x2f20fac1f30365))) (q (q (w 0x4cc2bc4b73800e 0x15e42a28f4a96f3 0x73c0fa4b7b8ae6 0x7d615286350c66) (w 0x2dec4fa8ab51795 0x85430d4ab58976 0x27741b34b7b8c56 0x2e1e11c8164970b)) (q (w 0x18d24b3c96706c5 0x17d44514b7b96f6 0x169402589609757 0x297424e49618b46) (w 0x29762a0867d1f6e 0x3e325ddc44d17cd 0x182a5e5c21514b6 0x177c665460b8d26))))) (q (q (q (q (w 0x1ca5ecc38717ab 0x55449040738856 0x3a2c47383b68857 0x2f8e34886e097bf) (w 0x192c232816504e9 0x192e37e8c4888cb 0x21aa5f4c3251171 0x21ae210841d00da)) (q (w 0x332a5f5c3151719 0x188c3684c078bc2 0x14ec7e846d18da6 0x2f2e3818bca9817) (w 0x3d52609c0171271 0x120260bc6f90d1e 0x16a2609c47f1826 0x1a4c1d4857f03de))) (q (q (w 0x1f8a309c6130c32 0x1a3c58b47e38a96 0x307e22c8c8a962f 0x2c5a61bcd7f1735) (w 0x265a621c6070aa2 0xa6436e436f86de 0x1adc7868fb68533 0x1a6c5038a010542)) (q (w 0x316e34786e0932f 0x1a5c12380d70511 0x1441d384a098bf 0x11c4058849698c7) (w 0x14bc46444978702 0x31ae05b82048a5f 0x138a5b9c00b16e5 0xfb263cc4911c4a)))) (q (q (q (w 0x322e2a28c878a92 0x185a64bc6651c81 0x1bf459b46178d56 0x2ede37a8bb6966f) (w 0x1bb469981f31259 0x327e37a8c9b8d4a 0x452465c8cb1bf5 0x7cc30c4ca1855e)) (q (w 0x8c203838e994f 0x32ae01d800c8047 0x3b12656c0890036 0x32be31986e90d5a) (w 0x45615281c50229 0x12bc515847501b5 0xa320e2c68f0a96 0x5dc437855517a2))) (q (q (w 0x19f41404bd18d2a 0x32ce4f587948503 0xa6435181e112e9 0x1a6c29e86a1181e) (w 0x108c5c949758d06 0xc343434b93876e 0xeb47434cb5862e 0x11dc48d4cb78d2a)) (q (w 0x214c2e587d69237 0x16440e785e11be6 0x248a65cc57f02ae 0x329c2d2492388ee) (w 0x1384132827911f2 0x1c6a65fc23f0d2a 0x1c6e11f826504fa 0x5f44f481f30519))))))) (q (q (q (q (q (q (w 0x296465f41f38d2a 0x109415283ed076e 0x15fc34a8a79051a 0x19640d7800b047e) (w 0x254047847508e2 0x9e41324cbf88ee 0x17c2661c23f054a 0x10141c78ccd9d02)) (q (w 0xb9c12d85930b22 0x15fc34a84e11482 0x11c432c81af0012 0x96e23b809508ea) (w 0x96c6618cbf0b49 0x96e2bf8695011e 0x35c1f68a59076d 0x1694146842513ca))) (q (q (w 0xac4357800b14f2 0x8fc12d866312c6 0x6bc0d886950afe 0x16442028ccc88ef) (w 0x290412f8d5d0b26 0x11dc38d80b30112 0x1aa415586af0562 0x6bc12d86630566)) (q (w 0x96e11f857f0d2a 0xace1f58c470d61 0x3c1c40182cf0f69 0x15bc33286b90d6e) (w 0x1c2453683c9078e 0xfb426b84dd0d56 0x32e433186990566 0x2bc059808f1aba)))) (q (q (q (w 0x73c2f0826915ba 0x164c2c884050ba6 0x5f40d981571aa6 0x96c11f857f0d2a) (w 0x16442f08ca6815f 0x198c0d9825f0dca 0x23c0f9828d0512 0x109412d823f0112)) (q (w 0x15fc05785a514f2 0x73c134408f8d2a 0x148212fc1570b22 0x127c41d42b3927a) (w 0x20c21e3cdb11f6e 0xf1c4218807137e 0x20b468b8838878f 0xf242b783c7878e))) (q (q (w 0x13746d589331f1e 0x1c243588baf07d2 0x2541db86630566 0x7cc14780c701ae) (w 0x6cc7d98f13146e 0x10942fa808f04be 0x2bc53c85a5072a 0x1a54004800b04b6)) (q (w 0x28d2047c23f0afe 0x2560ac8f6f1aba 0x278c2d481810019 0x8fc2bf8695012a) (w 0x11e45234095811e 0x17841f582690366 0x3dbc2c883b71aba 0x163a057c00702b2))))) (q (q (q (q (w 0x17747d286d11e42 0xecc0f98619126a 0x60453c85a50092 0x354c11f8695196e) (w 0x96e047800d0afe 0x35740f9893504d1 0x96c0ac8f6f139e 0x208212dc23f0afe)) (q (w 0x22e4159c7d90b9e 0x60414683090f4e 0xa4411f8695196e 0x277c3d943c9818e) (w 0x1f6223bc8011042 0x173c3e487ab13be 0xb943d3879b08ee 0x5647b78d5d04d2))) (q (q (w 0x7cc1e48477801a 0x2541e38291018e 0x96c047823f0afe 0xf264df8796878f) (w 0x349c0be818108ed 0x1a541e383950b52 0x96c047823f0afe 0xf1c1478094878f)) (q (w 0x17c417381b2812b 0x35741c5825f04d2 0x3dbc05785930b22 0x27a40c0800d02b2) (w 0x15fc34a85a50b46 0x3bd2057c08f047e 0x183c47c8099126a 0x354c12d8d9d0d4a)))) (q (q (q (w 0x266057823f0afe 0x56459f8cb7071d 0xfa42f889330b22 0x1a544b1866308f2) (w 0x264047823f0afe 0x3212dc0af0c02 0x164c0138d5d196e 0x8fc2bf815704be)) (q (w 0x18942b743c7811e 0xfa41c7858f0c46 0x198c23c84db09aa 0xa3426180950562) (w 0x60453c804913ca 0x8fc2bf8695196e 0x3405785f5011e 0xf1c12d81b3011e))) (q (q (w 0x136c26a856e88ef 0x188c312866307da 0x130c2f882ab0c06 0x35741c58269012a) (w 0x5647b785930b22 0x1a540d9825b08ee 0x2bc2fa823f0afe 0xeda04ac3c70132)) (q (w 0x29e4024800d1ede 0x2540be861103e6 0x2bc047823f0afe 0xe1c55583ec812b) (w 0xa34158866308de 0x8fc2d083b70092 0x15fc5b48c050366 0x2663018695012a)))))) (q (q (q (q (q (w 0x604057c1590019 0xac64d1800c84b7 0x16a412dc18104b6 0x2542bf808f0132) (w 0x56415840998d2a 0x96c2d242b1801a 0x1a5404a808f0afe 0x97c245859284b7)) (q (w 0x1b9447c866302ae 0x1240f9828d13ca 0x15fc158818114f2 0x1a5404a808f047e) (w 0x3dbc006409584b6 0x96c04a8099196e 0xac204ac08f0afe 0x3a1a04cc57f011e))) (q (q (w 0x17c20f9c695076a 0x16441f682e70c06 0x9c59f838b04d2 0x164a013c57f001a) (w 0x6cc4b88027015e 0x16a42d1817d078e 0x264047823f0d2a 0x9e2bf809503e6)) (q (w 0x5f478986c50be1 0x25c423981b30cc6 0x35741c5826907da 0x340ac85930b22) (w 0x23c11f8695078e 0xea42bf81f30132 0x9e04a8027075e 0x2742047c47312a1)))) (q (q (q (w 0x22e43d340958d5a 0x262c0ab8adc8133 0x36451740af939a 0x264446e8a3284b7) (w 0x21343cd438b847e 0x1d9415a880e876f 0x1e2215ac66b04a2 0xe1c2c743c7824a)) (q (w 0x103223cc5ed08ef 0xecc62e40218042 0x2dca0c0c1810d2a 0x11bc24a84910a16) (w 0x118c27684d08767 0x1e8c0bb88b488c7 0x118424e8fb70b36 0x132c493448b8cfa))) (q (q (w 0x1b6c0ed86210836 0xfec33c8341118a 0xb24441869b1792 0xe0460341db8cca) (w 0x134622683de892b 0xfd446444d586f6 0xd1c1a186bf03b2 0x5b226dcc291606)) (q (w 0x27ca0b6c3a10832 0xe862ee8ccb1b36 0x225220cc647123d 0x280435c8df707f6) (w 0x132c34d86790cca 0x106c332869b0d76 0x3dfa270c8b9140e 0x3102290c6570d5a))))) (q (q (q (q (w 0x13a46e2459b8266 0x17b61f9855f0ac2 0xb341a081bb0d71 0x303c0f088a28c23) (w 0x10c0f681828c33 0x168c2aa842d0d2a 0x1de2a380768c43 0x27e21e8c2eb07a1)) (q (w 0x1a2c06846238a1e 0x1a2e05d892481a3 0x1172357c4c11159 0x12fc1c8445d8d56) (w 0x1afe2398a7c8723 0x21aa362c4bf1659 0xcb405746d18aa2 0x1c263378e3a815f))) (q (q (w 0x239238dc70317b9 0x1a4408d47658e06 0x1eae33889028237 0x7d2032c00900c9) (w 0x195c04a41f5822a 0xde01b816c812b 0x22320b6c64f1f49 0x1c0c53d47d98e02)) (q (w 0x22362ee8b2890d7 0x377244ac6711da5 0x18fc16548ad8a6a 0x1d0647387408597) (w 0xe5a472c6950b45 0x1d5c10143978d06 0x1d5e05888be8407 0x240e40f85b9109d)))) (q (q (q (w 0x249642785b11091 0x16e43838a270f31 0x26040f787a30fc2 0x343c45e82eb1316) (w 0x260622a8b5292a3 0x27463f785b90ff1 0xb845de89ef11bd 0x14423d809d017e)) (q (w 0x83c16f8aa3001a 0x5e44858f7b0aaa 0x14477b81b5075a 0x682485c295001a) (w 0x343c13188bd12a2 0x242c12188f102a6 0x3bdc478490b852a 0x3a6a485c90b00ae))) (q (q (w 0x1e541198ec1019a 0x160c23080c71e86 0x43a349518fc2 0x345c50c84171272) (w 0x1e4c276859912a2 0x23c42c187a70fc2 0xb8446f848107ee 0xefc230866901e2)) (q (w 0x242c23d80c1013a 0x2b4c08b80d085c3 0x34e474d80cd010e 0x1e4c44d85830466) (w 0x274170846111e2 0xefc19e81891216 0x34607887a6810f 0x4f435a8a630b2d))))))))) (q (q (q (q (q (q (q (q (w 0x1e5409a88a5150e 0x2844478878f0f26 0x12041b684e501a2 0x21c33480f10906) (w 0x218a08bc4611216 0x284054823301a6 0x1e543d285b50f26 0x45e48583bf022e)) (q (w 0x32dc00680931a29 0x15fc7a181770736 0x1e8401587a305c3 0x1e9444b85bf0b6a) (w 0x282a1fbc2931dae 0xb8465b800d0126 0xa4c2bf88f302ee 0x412170c1170fc2))) (q (q (w 0x345409a89c3069a 0x1a2400680910126 0x28442d588f302ee 0xa4c1708aa1036a) (w 0x45c1fb848109ca 0x1184078890b010e 0x5344e640938cd2 0xac0da8ceb1596)) (q (w 0x45c149809300ae 0x21e7c4808701e2 0x24e3348e510fa9 0x3b0c44a85d319a1) (w 0x45e164836d08fa 0xa32049c0930f2d 0x127412380c713fa 0x32dc1ca800d0946)))) (q (q (q (w 0x15fc69381770d2a 0xd363ad879485c3 0xac3cb82c905c2 0x3442308093013a) (w 0x19f407880871f12 0x97a015c8f10fc2 0x237c2f8809d1c66 0x16441b6837d0f2a)) (q (w 0x15fc0a98edb004e 0x3c43cb87e10f26 0x23c401580871f12 0x2d4c34689608057) (w 0x99a043c7a90c02 0x325a049c36d193a 0x237c04e82690572 0x174c04980870f4e))) (q (q (w 0x3dbc606836d045a 0x54c76d8027180a 0x15fc015845501e2 0x1e4c34d8c34810f) (w 0x3c433e87a70f2a 0x14fc397409388c2 0x122c72a84c9045b 0x1e9c1d2869b07da)) (q (w 0x1d3c07880931a4e 0x18740c485d10ed2 0xefc04385990b06 0x39fa12fc02b1e6a) (w 0x97c3d48719188e 0x97e015857f1e6a 0x24c2458e550459 0x3c43d387a90d36))))) (q (q (q (q (w 0x24c29e848a845b 0x3c43d387a9045a 0x2d4c0c98eac8127 0x1d3c22a825f0126) (w 0x18740c485d10ed2 0x16642c183bf0056 0xa4c0d04087810e 0x238c3264093844e)) (q (w 0x22e468b8309018e 0x1184334867d0d36 0x8b472a8e90845b 0x127429f86a10d36) (w 0x3cd212fc4610cfa 0x342010c5df0042 0x15fc230869514ba 0xfde2a0803485c3))) (q (q (w 0x105e79b87d31995 0x2f5223eca1d0ff9 0x3c423e448b86fa 0xefc1fb42e185c2) (w 0x399c34d8e550b32 0x25d223ec67d08c2 0x11f45b287090382 0x118433e82e11cce)) (q (w 0xb862cc802b0c3a 0x2d943848bc316e9 0x19a423083e109da 0x188470787fe87c3) (w 0x3dd41f683a5188e 0x21c2bf802b08aa 0x78c3ed447d85c2 0x11f2251c62f0b4a)))) (q (q (q (w 0x120223ec02b0916 0x180471c453f9d66 0x8427285170a7e 0x31141f6837d0bbe) (w 0x19a423e80270d2a 0x15fc015845508c2 0x229a010c2e1010e 0x1ea4043c6fb0d56)) (q (w 0x86170802b0042 0x13fc72a8e671825 0x19f43d3878f0d36 0xb86230866901e2) (w 0x1ea223ec9eb0f4d 0x141c3c6453f930a 0x6cc68787928b57 0x89c31a85e1138e))) (q (q (w 0x1e3c2dd87911e66 0x1bec22a85ab0f46 0x167468b45ab8a8e 0x1e5c3d180d3133e) (w 0xac010853f0b56 0x1e5407887a708c2 0x47471685748a7f 0x16ec3e445ab868a)) (q (w 0x165c1b685ab1016 0x309c0fc821d0386 0x1bb418488f90bc2 0x1a4422e86ab0a8e) (w 0x1ea22d5c4550df6 0x13242c183bf05c2 0xac010853f0b56 0xf22170c66908c2)))))) (q (q (q (q (q (w 0x26fc44d45d192b2 0x1ea42dd826d0ba2 0x19a423085ab05c2 0xac010853f0f4e) (w 0x399c1fb42e181e2 0x21442e8c69b1caa 0x19f42d587a705c2 0xefc230866901e2)) (q (w 0x14fc26480210056 0x279c4608d6085c3 0x1ccc77e85fd0e5a 0xf0e1e188a28993) (w 0x23e46b4453f8a82 0x1e4c55887968b57 0x54c09e82270f2a 0x1bec3d446219e6a))) (q (q (w 0x1ea2350c02b0d13 0xac5dd86b58e52 0xd12394c6a105c2 0x15343778309024a) (w 0xfb43cb87810c0e 0x89c11486210f52 0xb84015872903f2 0x18863c886a101a2)) (q (w 0x89c2a08bab144d 0x184426446a18e0e 0x1a843cb8c77062a 0x399c3ca87a30f22) (w 0x188434d83e11caa 0xefc23086690cfa 0x842c1802b0c3a 0x13260108c7301a2)))) (q (q (q (w 0xfb2010c0210f45 0x309c30381c31e6a 0x188622a85e112ba 0x35a476246a19d96) (w 0x3cd45dd81930336 0x1e4435086910eba 0xac3d4862111f2 0x842dd84c905c2)) (q (w 0xd2010c02b0d12 0x395473385410786 0x19f4010869b07c2 0xac30e83bf08c2) (w 0x2dd2010c0d10b06 0x13b438483e10b0a 0x8456b419b8cd2 0x4944618e1885c3))) (q (q (w 0x29343c085210f2e 0x2d4c60f895d03f2 0x132622a86010df6 0x219c0cd859907ed) (w 0x399c30e80210f42 0xac17084c90f52 0x19f423080f10f4e 0x860108e2f077e)) (q (w 0x1692015ca4d16a5 0x1a3432b896303c6 0x21c7a5895c85c3 0x1bb2264c6fb0c02) (w 0x6a40c3888904fe 0x7c35585470346 0x11441c7800707da 0x3b240a78635088e))))) (q (q (q (q (w 0x2fec1ba821d0bc2 0x9fe37d81ad0992 0xae41648df30ce5 0x202c3c58125068e) (w 0x2f9c0fc82270452 0xdd442783ed08a2 0x1d043e844c997f6 0x1f72290c60117a2)) (q (w 0xd1c15c82c91be6 0x8a44008785024a 0x11445f381f9044e 0x13242dc881f07da) (w 0x151c2908bfb06ea 0x126c76588f90a9a 0x8413f86fb01e2 0x2fe44e844c988f6))) (q (q (w 0x2fe454e45218042 0x14a42a6852117be 0x148626480210936 0x1bbc3e88fc712c5) (w 0x1bec30087191892 0x1a26223842c8c43 0x18cc2ef81931909 0x3b5c45246a18c56)) (q (w 0x141c09e81530f26 0xfb41c78cb10b26 0x194434486a108a2 0x12c02182af0dd2) (w 0x61c0d98963000e 0x1bbc036847b03d6 0x141c15a40438df6 0x1e5a344c23301e2)))) (q (q (q (w 0x19cc11987a7136a 0x3cdc350c13d02a6 0xfb41c786ab0dd2 0x2fec078844708a2) (w 0x132431089d106ea 0x148437d86ef0656 0x1c23d802104fe 0xe3c35085928e33)) (q (w 0x18ac65785df0ca2 0x2fec07880070e32 0x132431089d106ea 0x148437d86ef0656) (w 0x1a8623d802104fe 0x18cc0f8822900dd 0xad2037c447085a 0x190a0f8c23301e2))) (q (q (w 0x19cc00681f10d12 0x2fec09e815302aa 0x841f689d106ea 0x32847168cb083e3) (w 0x164c1b6838f11c2 0x1aac374865103e2 0xeec53f806f07da 0x1b419580430d42)) (q (w 0x1184334849b0dde 0x27441ba8bfb0df6 0x11ec13f85210c42 0x1ef2021c0210992) (w 0x203a036c7b30b72 0x3c4036875b138e 0x8c084406f88c2 0x32c432e8d5d0b26))))))) (q (q (q (q (q (q (w 0xad615282af0a0e 0x357432e8af11961 0x1bc3398269013a 0xdd42308669056a) (w 0x181c1f684c913a2 0xabc19585210c42 0x18240d982ad054a 0x8423d827f0086)) (q (w 0x1a40618108855b 0x2c03786890b36 0x54c0aa81f10ce6 0xabc15282ad027a) (w 0x27441ba8bfb0656 0x18244b181b30992 0x1884021860707da 0x8423d827f0a42))) (q (q (w 0x1be261856e80d3 0x8423d849b09b2 0x2294053806c8187 0x18940618cb10a0e) (w 0x554339838f0b1e 0xdd45fd813d02a6 0x181c1f684c913a2 0x194c32886210086)) (q (w 0x11ec13f806914ce 0x30e37d80210a42 0x7c31380071789 0x30c79b8591071e) (w 0x1bec0348a670ca2 0x18841ba8bfb0992 0x8423d827f0a42 0x1ba021c0430c12)))) (q (q (q (w 0x10c37d84510936 0x1a6010847b0a42 0x54c33980a71149 0x100c0368597027a) (w 0x10c2ef80690a2e 0x18845fd837513a2 0x11ec13f84c90a42 0x4f44b540438042)) (q (w 0x207c2e4885280d3 0x1f2c02187a480df 0x27ac36340438042 0x15fc535849b0286) (w 0x3c403780f51536 0x426748864c8187 0x15fc76d81531e45 0x9fe2a088b483e3))) (q (q (w 0x17fc06182ad82f2 0x19f453580f500de 0x8b2037c46101e2 0x381c34a83950bea) (w 0x34a446f40c39a4e 0x30c3f783e506e6 0x22d472a8e670a7a 0x8dc324864708c2)) (q (w 0xb407887a70cfa 0x97c3d340c382f2 0x381c34a83950bea 0x160c2cc80f11a4e) (w 0x22d429e8732845b 0x3954326857d1bde 0x8b43f787fd0d36 0x3c433e87a90186))))) (q (q (q (q (w 0x160c2cc84610cd2 0x840218a1d02f2 0x1fa2061c0430f52 0x7c406187eb04fe) (w 0x3c423d867d02f2 0x1c010804308c2 0x207c2e787d68187 0x8406189eb03e3)) (q (w 0x9c3ee422d81e2 0x9c3e242378fde 0x8de11b85cf0f8e 0x237c1b6841714b9) (w 0x3c40f8857f000e 0x97e11b824b08c2 0x1de414c853d07c9 0x8b411b825f1a52))) (q (q (w 0x19f434d8e551cce 0x10c037861d08c2 0x30c0f8802d0b32 0x30c15980f10042) (w 0x2a62016c0430042 0xb43e88aa9055a 0x8423080f10cfa 0x66c1fb402d8086)) (q (w 0x39542cc806f0c3a 0x10c54c8e670d36 0x118401080f11552 0x34d42ed40c38cfa) (w 0x34a42778771129e 0x8b634d80a90142 0x345c084808506e5 0x237c24083c109da)))) (q (q (q (w 0x395423086690cfa 0x21dc06140858b86 0x19f42308cfe8187 0x20841f085d08213) (w 0x118433e810904bf 0x84021806f0c3a 0x42606185830b32 0x1184733869b0109)) (q (w 0x10c3d440858cfa 0x8dc0a1879484ff 0x126c4f58085045a 0x15fc2c185990c3a) (w 0x1a6c72a84611cce 0x424016827f0cfa 0x84021806f0186 0x1874230867d04be))) (q (q (w 0x1664010804300de 0x215a037c0c30b06 0x50c3fe8043143a 0x15fc010849b03e2) (w 0x3c4037802d0186 0x1be2dc87a2805b 0x14fc40d4085805a 0xb417e8903010a)) (q (w 0x3c423080210086 0x6fc49b402d8cfa 0x10e33282d3192e 0x21654d82270fa1) (w 0x182c6dd837d07d9 0x132c35d40c38d8a 0x111c1f641098d3a 0x7c607888268287)))))) (q (q (q (q (q (w 0xa12116c5e70819 0x201211bc28f139a 0xce212fc803005a 0x279c0f0861f082a) (w 0x9fe5038fb70aba 0x272a14cc3850b25 0x29bc50a42ad8d26 0x31ea159c7030bba)) (q (w 0x309215ac68f0a96 0x2c465143738e02 0x54c7c784a28777 0x15fc34985a302b2) (w 0x31d21f0cccb181a 0x1674431412b8256 0x103622d8b9e87ef 0x20d407880311051))) (q (q (w 0x12bc22583b8882b 0x193c1f3856f192a 0x3b1c0d943b98cb2 0x112e1f888f7082f) (w 0x105a22dc2c91cbd 0x319a20bc65f048a 0x91422544a3928e 0x14cc5b1444b850e)) (q (w 0xf542018ba88993 0x14862898c3e89df 0x307229eca0f1735 0x359229fc46f0a06) (w 0xdbc0ee457d80ae 0x2b4c68b859d006e 0x19f423080cd1b5e 0x3360aa81a8806f)))) (q (q (q (w 0x3a2a0eeca5f12d1 0x1140fb436f908e 0x2c920bfc17f0aaa 0x36ac723459b8dfa) (w 0x34b45d3459d97ea 0x174629c87328b47 0xf7230fc23f1229 0x8045d14621874e)) (q (w 0x74420585f28403 0x2804077899683a3 0x14cc274839f0abe 0xe7e299861881df) (w 0x399a205c6fb1b49 0xe2424c46198d06 0x189e51b8c148713 0xf7a10bc223042d))) (q (q (w 0xdfa111c38500ae 0x74490437f80ae 0x39aa321c65d18b2 0x10c42b046498cda) (w 0xf942ed87088cdb 0x258c4a446738ee2 0x168437946898366 0x8c0e945a18972)) (q (w 0x1a862798f148047 0xb3c26dc4db0ac5 0xfd435b471989f6 0x1282394c4f70aba) (w 0x332250c45900b2 0x4b46da40cd80ae 0xc44343472d9a2e 0x1c6609687188e5f))))) (q (q (q (q (w 0x61a04dc09b1899 0x11445f34741807a 0x185e1f586168e8f 0x1eda29ec4bf0a79) (w 0x2e523a7c8311a92 0x89c1778bcb13c2 0x1d7612b8ac08eb7 0x23fa3b4cdb110bd)) (q (w 0x6e473047718e02 0x23f457a83f30ac2 0xd145478c0b1612 0x39f20dcc31b0252) (w 0x45431847799796 0x153430384470dde 0x2854282851507da 0x1e163528f1d0bba))) (q (q (w 0x1f6a3c5c2d5150d 0x1e3634686010afe 0x20d23e2c98b0f25 0x115401547c79aae) (w 0x1f2622a8ef28057 0xc540b384191719 0x1f4601887a68833 0x1f4e35f8a7707d9)) (q (w 0x20b23ebc57f1809 0x12fc04d47db89ea 0x241204dc6930752 0xc40f847dd8e02) (w 0x23240ff8b5e83e3 0xc0e181879283ff 0xdaa11dc23b170d 0x12121b5c2ef0eb6)))) (q (q (q (w 0x38446a47e98e1e 0x15ca070c6ab0a9e 0x1d123f5c1350a26 0x18dc2c483f987f2) (w 0x2a47978d37112a 0x13cc17d87150c8a 0x16243a247158466 0x22944c484850032)) (q (w 0x1ffe06388928e8b 0x206e347854f19c5 0xf52410c50f117d 0x15fc5444827874e) (w 0x211e27d88ac905b 0xf5a429c28f0f25 0x17ca025c04b007a 0x309c066837f0afa))) (q (q (w 0x1c1c04b8293044e 0x152c76540cd88aa 0xa0c0ee894c86ff 0x7764e6869715e6) (w 0x297c18282a71829 0xc164b38f5c854f 0x15f63d38c970f51 0x12fc22a84ab174d)) (q (w 0x25c383895903ba 0x21de20485f290c7 0x2226383835b184d 0x18ca44bc3a9174d) (w 0x228e22a856d0c36 0x15241c883cb0a4d 0x243c1f383eb0723 0x152421648a78c36)))))))) (q (q (q (q (q (q (q (w 0x229c31848ad8746 0x27341968349039e 0x1a5c22a8707012e 0x8541ad89868693) (w 0x1c1c4448368914f 0x21dc4318c3c9113 0x218e04b8707039e 0x1c1c1a488a71111)) (q (w 0x189a1a4c9590d2e 0x152c4ed86ef0cb6 0x33f2313c697065e 0xa9c0ac877f0036) (w 0xc141a481cf10c6 0x189c4ac8697012e 0x12fc0668455112e 0x2e5445142a78e0e))) (q (q (w 0x189c1538329065a 0x12fc44b80cd0e0e 0xb543c742a788aa 0x325a1a4c57d0f4e) (w 0x3cac2bc457d85aa 0x4d44fb89f50c4f 0x28043d446ef8e0e 0x1e4c431c78f05aa)) (q (w 0x1bbc27280970f4e 0x266a444c455097e 0x115425f88971776 0x222461e854507da) (w 0x1c1c14784bf019a 0xe8c1c84889854e 0x1e9a1c8c3e707d6 0xd742bc84e510c6)))) (q (q (q (w 0xa9c14787931112 0x115425f86ef0722 0xa9e04b87070d2e 0xfb4431c22116cd) (w 0xe44153845d06fe 0x25c25f86970dde 0x20d2153c4550e0e 0x1e721c8c67d0cf6)) (q (w 0xa9c010c79b0042 0x15645bb83bc8ddf 0x1304311850f1c06 0x1c1c1f383e90dde) (w 0x1bbe153800708aa 0xcbc22e8c5107d9 0x6c673445d8e0e 0x13041f685030932))) (q (q (w 0xe9473d48898706 0xd4c1ae8c229147 0x1e9c4a787a886a7 0x273c1a986310ba6) (w 0x10942bb8da509ca 0x1c22a870717b6 0x228c066809708ba 0x2e9c26083831112)) (q (w 0x15e2066c4550982 0x821a9c57709a6 0x1e9415386ef019a 0xa9e1b68cd0819b) (w 0x1bbe3db802d0f69 0x174c7db85f50c55 0x193c3144889992e 0x39c2cc8b95060a))))) (q (q (q (q (w 0xa3c528833906c6 0xb5c16a87931f6e 0xc2419382a10572 0x1e3c2a08a071112) (w 0x115438380970f4e 0x1ea42078da70982 0x1e8c1c085c081cf 0x89c5138f651a32)) (q (w 0x115438383ed01ce 0x39e01084c108ba 0x73430d81770125 0x289c61385f3035a) (w 0x24e3838097044e 0x16c0058add12fd 0xd243c9430587ba 0x73c18283ad1b56))) (q (q (w 0x369c2e985f3039a 0x14fc049809708de 0x13042818a9107d6 0x18a45ca409388aa) (w 0x11740498c2706b6 0x137422a84c106a6 0x1c1c2818da509be 0x2dec0d685f28127)) (q (w 0x25c4af80930c36 0xfac22e84550e0e 0x1e7401080e70a7e 0x2e6a049c0cd0f4a) (w 0x12fc06b89d71656 0x12dc1f640e78d2e 0x1a5c25f80d90d7e 0xc14073800c860b)))) (q (q (q (w 0x18c2049c0cd0126 0x100c202857906ba 0xa1c0bd804b0c36 0xf9c22a870719de) (w 0x198406c88b10d2e 0x21f2025c4bf16e2 0x27341968b950bce 0x22c4025817b8652)) (q (w 0xf9c22a870701b2 0x5ee1f3817a8097 0x6c45dd86b11b2d 0xfa404b81851842) (w 0x12fc440817b19de 0x35c383845508ea 0x1664025800d048e 0x5ec14382930d2e))) (q (q (w 0x91c06b84751102 0x1c1c2cc804b001a 0x5ee34b84bf08aa 0x25c4ac886303b9) (w 0x4d457c41b18e0e 0x10244eb857d0af2 0x21445bd800d0ba6 0x115404b804b109e)) (q (w 0xdfc3c984bf07ce 0x6c4147870710c6 0x3401e8cee8097 0x22845be89d70cc2) (w 0x218c4e6804b0752 0x2c7c25f84550e0e 0x1304410404b82f6 0x20d4016882882f7)))))) (q (q (q (q (q (w 0x156454980dc8363 0x188c0bd80891332 0xfa41f387071b4e 0xc1658d879283bb) (w 0x82193c293122d 0x11c435741dd83ba 0x5ec2ac8a4b017a 0x7740108da70c46)) (q (w 0x24c1f383e90096 0x1e643d28707019a 0x24e16a86388097 0x118a066c53b10bd) (w 0x157c394827f021a 0x1a6c29d8a070d46 0x19e4334894f0382 0x2b7c080410d89e6))) (q (q (w 0x776589879282f7 0xa3c27882ef0eb9 0xa4c46943498e06 0x325c0df824e87d3) (w 0x1dbc2ed41bf85a6 0x265a1f5c3f50882 0x13cc332833d0a76 0x1e4c3c78b130f36)) (q (w 0x253c394827e87eb 0x280416b82c301de 0x3be27d869b0cca 0x345a580d71e15) (w 0x11b45d084bd16e2 0x1a5c09187110f36 0xfd429d80ef0f3a 0x1b5c3c9828f067a)))) (q (q (q (w 0x281c5628a0081df 0x13cc27d87b484ff 0x1e6407787a68587 0xb5e2728bf481df) (w 0x3be02580ef0f3d 0xd8c1b28a4d1841 0x4ec22c863286cb 0x262c1ad860907eb)) (q (w 0x2a4c505836505da 0x210c1978ebb13da 0x27b2220c23f051e 0xbb414786fd07ea) (w 0x262c0f782df172a 0x27344ff816f1f9a 0xbac11f828f1316 0x1a5c61c883a83df))) (q (q (w 0x215c3e1823709f6 0xbb417581ef1416 0x7be220823f051e 0x1bf454983651415) (w 0x3bc0f787a9065e 0xa3c3cc804b0f4a 0x32077c793047e 0x278c22c83d7009e)) (q (w 0x3784468848d0276 0x2afc0ae85e516ce 0x2ae438d80fd1a36 0x2c8c1b5875b0692) (w 0x1c0c27882ef164e 0x1e4c147823f01de 0x13e3cc804b0f4a 0x1ea2077c4590275))))) (q (q (q (q (w 0x3d942fa8de70db6 0x1a9c1e783ed0c62 0x2d9c18486cf0d32 0x27342f28329172a) (w 0x296c3d287990e06 0x8ac3c040fd865a 0x57608e812706ce 0x1e720f7c01b0019)) (q (w 0x2094418422b8062 0xfa438d8e2e846f 0x1e943cc80fd0e06 0x10422c8070851f) (w 0x197c0fb8633051a 0x2da4302817d1eca 0x352c3c740718d2a 0x5f6272879f0f52))) (q (q (w 0x266c10a870300e1 0x35e4318407194b6 0x7c60f8883285bf 0xa3c07e80710f31) (w 0x5f443540718f4a 0xa3c17a804b00e2 0x3b6409d40718f4a 0x1c41498a0502de)) (q (w 0x12c14782f514b6 0x1c63d287030f32 0x1a2207ec92307d9 0x11e41f6417d9f66) (w 0x1cda177c9630d56 0x3c43db4349859a 0xcd44ff43658f6a 0xfa608e8c0886d7)))) (q (q (q (w 0x15521a9c3530c4d 0x22821fac603075e 0x21fc3d34441963e 0x14645bc445d81e2) (w 0x11e60e785f288c7 0xe22233c52b08cd 0xf721c4c3ed1566 0x82e1ed85550416)) (q (w 0x25140638161172d 0x8ec13744dd997a 0xb4c585423b84e6 0x2cba26fc0a10152) (w 0x285c52244f188de 0xec023820a8a57 0x201416787b68417 0x200c07888048ab3))) (q (q (w 0x18342a8892c8af3 0x3f612480fc8bb7 0x323a232c63f08c9 0xc4c68245e78592) (w 0x188e28983ba8be7 0x792313c3151a09 0x18820f2c3810a7e 0x1fda310c3ed1a5a)) (q (w 0x16be3fd87f90b5e 0x337a1e1c6810785 0xc2c397462988c2 0x185e34786168617) (w 0x1a9c2848c790925 0xbb617687928c73 0x98a31fc3870921 0x1bb2351c15705d6))))))) (q (w 0x175c3a846b1958e 0x28c69c87130e4a 0x18dc322869d013e 0xb5469b8fbd150e) (w 0x388c6650466 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,222652312633348),(16,123709421158601),(17,584371778990724007074964283556),(19,127008962437301),(21,9408924972110761763009),(22,15100207189),(24,16980287575),(26,2393576901411988894337161191063624),(27,287231408775450196212516716563),(33,572025875844210733),(37,1013416031312281672),(39,869295340913229876),(50,8301958159064376705157),(52,743144521755697172),(53,4422080338314117699579800034803847),(54,126457260245020),(55,1884233),(56,9372085506265330876488),(57,16040190086),(59,1148557008301678808),(66,125357748920497),(67,1148550411634614491),(69,16979255380),(70,98417364869254),(71,9335160511064878801074),(73,4612100396325907177492),(74,9408970008105223291046),(75,139103321989303),(76,138546988826686),(77,8781690634309627207881),(85,1918587497101152796676),(87,1031430430359216309),(96,116560313417877),(97,8892371100951109099721),(98,139653010940118),(101,8523224525002509697087),(102,572025880072429630),(104,8322211925),(106,9408852905719624179910),(111,126457260539968),(112,631415919036265033522105000068),(113,2072663),(115,8302003219252859297939),(116,8707894651362471116941),(119,8892339564756990173340),(120,16979255381),(121,418870503634346005),(122,16108011720),(123,16980295764),(124,74356280566225577106915463),(126,9076816011044274528403),(132,563013731471810620),(134,572025878663045181),(138,12819341489),(139,69215615241799853479993365),(141,1148550411634352311),(149,292768063391244305),(151,139103724535895),(159,125357748912192),(160,3099179117818564100100),(161,1085491219885859020),(163,69820151979125755559075862),(174,77380144655278989489479713),(178,17531453724441157293981700),(182,9335183037310157906092),(189,56826376431345253139759244),(190,77077544427643237276508332),(191,8781690615065086386311),(192,9408879933364500881543),(197,292188910518474554870438731817),(205,4612190471619271630920),(213,220455974060076),(216,1035951623716372582),(218,16108011748),(220,572022030372421697),(223,572025875709927444),(226,77077323008161509486805126),(228,522450546083667988),(232,138554371768461),(237,4686036000755103023157),(238,959372835784204340),(242,8449622214436684636296),(243,4868293345967529398097962876371080),(247,81923415285894),(248,139103523487844),(249,1040455773166428295),(250,1153054009718202557),(255,2211030262009598127979195036737580),(256,562985690569449504),(257,2271852729299684337516471925555249),(258,959353042293014660),(260,972891882211803271),(261,69823509836049005923197063),(265,126459139588160),(267,132503634845841),(271,77380587377133459648290849),(273,8449581677641186222213),(277,16980295893),(278,72845898136035275568423052),(279,1148557009174143191),(283,139103255052384),(285,35665599322618872151064580),(286,14646976032994075500562),(295,32988905898004),(299,9445872508951536042172),(300,117112150016204),(301,8523364137141049639047),(303,1013427578131185728),(311,34088551759894),(315,9445872497403442348204),(319,477900472245833618766617624668),(320,17047404663),(321,855785096552431766),(325,9076653869361651949718),(327,76776124467328344084316232),(332,1031448572972007557),(333,103914653884478),(339,129757740572709),(342,1040457422434017446),(344,8449626716384896630918),(345,76473450452700903064961188),(346,9408852906269715611783),(349,77380661434357069687218333),(353,954848891298914397),(357,110621398472192531379150926),(363,8449568167941815566429),(364,19345063877848428137775132),(365,37479061866046405432614940),(366,1040435979809628329),(367,633898146676459607517467230240),(368,9408970011955728621740),(369,19608181904555911388413609633325957126),(370,103915996954781),(372,125354795147292),(374,106115556941876),(375,77078282297406185860087982),(376,8449622216635707891860),(377,76472860093842898354847876),(381,563017030140862524),(382,139653413404798),(383,633901772974222062692798636192),(384,1135012671898681500),(385,77078282130749906077515828),(386,9408924967160811806772),(387,7969930299079092641925),(389,1751935993403334700),(403,8892199938872743084168),(405,140200686117036),(411,2072790),(412,33854018585804027250196524),(413,139650796011693),(420,15089999637986056552494),(421,119860794851527),(422,100061397131317),(425,77379554463061319026475165),(428,1130522268155822230),(432,58337681405931764137042065),(434,1139528367697264668),(437,9408879910273146044591),(439,631422266339602872852506402898),(440,8412616117598292582454),(441,9335137998564702724284),(442,15436906696),(447,77380661380305078736838828),(451,1031444175731146949),(452,65894427121817113412665477),(453,74356022284786947610296468),(456,15436791927),(457,564564738657337360201624387716),(459,8523220012053610373207),(460,463918595274448951),(461,76775645023141754001875113),(462,463924093772251215),(463,4686036009553343733807),(464,76473450461726246140805320),(473,8080646798915438805127),(475,16980295892),(476,5192918373956085552022920585994445),(477,990910679572783251),(481,4686036001306805198930),(483,1008885487811174433),(484,105561640116311),(485,9076811516241478590662),(487,132505782591689),(488,869294245831614633),(496,4888650045273899197649841059971253),(498,224306412503116),(500,88517196308560),(501,277331515718223329419927584784),(504,1022421581367271574),(505,53332622811168),(506,1085494518219399334),(507,14457078637262096629574906081605468164),(508,33853944789817235360546820),(517,77077913344508114606137545),(518,72846082454832482526281868),(522,139103657705574),(523,8892362068459999576233),(524,4685968447310448222249),(527,552186547153396171486105084037),(531,1076479072627450006),(532,122607224676495),(533,8449626716386238996613),(538,240187571441019951737509085201),(539,563003284903239712),(540,1837530776884428881),(542,53332622778385),(543,648580475258634272),(544,69823436044574059461533828),(548,7084252339178826293312),(549,609139345558503447513672261782),(557,562985691710398481),(558,53332153114644),(561,77380587521266241588404369),(562,210474894029341685010047090692),(563,531478088451285014),(564,454896551404675113),(565,14757823148216879308818),(571,8707894651365021622478),(572,1135037413527748797),(574,138546988638263),(578,50583239688212),(581,1085494519158907081),(586,8892371100950303678637),(587,8449599694788474675347),(591,51682885550102),(592,72846230199944401588134033),(593,9335178530960543432861),(594,76473450452711899523522708),(595,9076811512392852299977),(596,30240126844950),(600,999917878962077846),(603,1013428127551529110),(612,4686035998007800537120),(614,454892702778236933),(616,8892303533760948240520),(618,8892303538159263228040),(621,2535588431865418743148354831089696),(622,571995401465826033167269027893),(623,309510701745762383706624155669),(624,38388006963242141405921340),(627,68010268698602296885616785),(629,572010485097168925),(631,68916926151808524284928198),(632,986407079945412756),(636,436891499951816733),(640,1139531116745236676),(656,8302007727800288780421),(661,74357461319994025059098759),(663,29319956358351318570876972),(667,572024229798355023),(670,557140121105158536195325821085),(671,1031448024424554697),(681,9408979023553701093565),(682,130857387475110),(683,9335137994716412027049),(684,7896071240446439505981),(691,7969930299079226704006),(694,1013428127551529143),(700,1139528367697559616),(702,572025879400980509),(707,139103053717710),(709,125354795393052),(710,1139527816062607517),(717,9408924972109620846768),(718,38053614036881952986953939160868888710),(719,1008892084880941089),(720,42374213577181429352227435052864430230),(721,8302016736648811298949),(723,572025879535558743),(725,77078097640791172657283238),(727,1080990369708425270),(736,1867879),(744,1824011181775077452),(749,77380661434359820211380431),(755,562985691240636436),(758,309514329740787404001386004512),(761,562985691240636448),(764,1026935627428962436),(767,139654084493438),(773,1085494519158989007),(776,4612235521357964099629),(777,76775645059170552631640265),(779,77380661375804228358594775),(780,572025877991931983),(783,7932928714644005372054),(784,68010121106628711629783175),(785,1013428677709635731),(787,4686035980413466746912),(788,4612208489316315996228),(795,68726725247036),(796,76472749431401102286930054),(797,68726725247027),(798,69826371108926),(799,69219120722233432773116110),(800,69825297104947),(801,567040921078029975302104744073),(804,563017030409134125),(805,9408965510005369061569),(819,16913301621),(822,436900846203641888),(825,1010196855121254340687550840876),(835,213858904293420),(836,77077544414123640489361580),(837,1031441425005715589),(848,563003285574426689),(849,8449478081654275063981),(855,1013427028241260745),(856,5192928283521803696333275554816022),(858,77380144767876677628199038),(862,1148544913740849359),(863,9076811514592278274183),(866,8892371098751414640836),(867,131954818596918),(872,9445881502405955821775),(879,9335115471767049961629),(880,9408947495606255362220),(887,1013427578130890780),(888,125355601207437),(900,68726725238869),(901,1638503),(902,631425591586592153365460287678),(903,13429734148748914237484),(904,309512818325280985032323039261),(905,218254266122244),(906,309518863323345474196097916981),(907,216057927548972),(908,37783211944480909438754845),(909,9335137994714801250492),(911,14315123785353289572356),(912,3219749),(913,3252517),(915,30829748429675369062522886),(916,4612235521360111845453),(917,131954818383900),(918,16118654228998587932967902911433711620),(920,217707194990636),(921,222657145061452),(922,222105241501740),(923,224854020571180),(925,14647120165776485146642),(926,53331683303456),(927,454899300049461268),(928,1035927981531652233),(929,3252549),(930,20771459291821579207615637477575196692),(931,9445818459158669271216),(932,1884360),(933,950363987329343654),(934,218259904036963),(935,8265105201110352314453),(937,3318097),(938,572010484829044787),(939,66498890031623881197068435),(940,1148550412171428044),(941,9335137974922451001521),(943,9445872508951536099516),(944,959377234770149510),(945,9335065928324669931654),(946,1139543211641413806),(947,15302459433),(948,76774685324018380354363454),(949,250081419315593285390900969476),(952,9335137999664482885840),(954,981901830581199045),(955,9445872506201683009693),(956,9335137994716411928769),(957,10469515297),(958,8892362091552025682056),(959,72846230253995843654844549),(961,85771571437601),(962,9445881522748665929953),(965,562980193548083220),(966,77077913371533558110601384),(981,562979093835259945),(982,1148557008704340161),(989,8375677594009993519254),(991,4280059002999605207060),(994,106115557081140),(995,77078356138419077612617814),(996,42540184495352216104079567238062416041),(997,1638513),(999,1966280),(1000,14295203927),(1001,74357239914028594649202823),(1002,69218234859628143854395412),(1003,1085494519158710445),(1004,626470506366910834173971660960),(1005,9298113844446847803421),(1006,76473450434700799750308045),(1007,9445746393866841956512),(1008,1966310),(1009,77078356133924276428005582),(1010,77380144848943670346965168),(1011,1884273),(1012,901254202544546668358113001492),(1013,77379554490087315307241629),(1023,680113370640605237),(1037,1148538315999994006),(1038,572022027553513510),(1043,7969930302377963323527),(1046,623994323872435741428867973316),(1059,702630267856805917),(1062,16980295765),(1065,106115288719412),(1068,35738154885149),(1069,8449626720235536687237),(1070,6936804533563372576901),(1071,572025880072405054),(1072,69827377741879),(1073,9445818445962919026861),(1074,6383316631413488566420),(1075,68726255427661),(1076,4990042282019735149658621567631559),(1078,69827377766455),(1079,130857387319462),(1080,66498963579883003948712076),(1081,572017630178107414),(1082,51682885394454),(1083,1135037413527888044),(1084,531458844581601302),(1085,1139532216055480524),(1087,563003285574426644),(1089,572025879938170940),(1090,6936791021115222950025),(1091,7969952822025367494789),(1093,1867976),(1094,626470506182461403437137985705),(1095,9445872508950931841197),(1096,9445872500154771898583),(1097,572022027553513494),(1098,563000534983155748),(1099,8523368657784785150085),(1100,100065692762245),(1101,101709120978984),(1102,8338387735762541396008),(1103,1040455773166575782),(1104,8523368657784919367830),(1105,72846304040972138896236740),(1106,30240126828564),(1108,626465669888761023325329875090),(1109,101716972797992),(1110,71939388270291888180371598),(1111,1153061709319864508),(1113,9335115464072481964189),(1115,126459139850336),(1116,69827377872958),(1117,1112492474403037332),(1118,106115355779241),(1122,69827176415294),(1123,1130473333377974334),(1124,3320765255823988736044),(1125,77078245457959033134047404),(1126,7932928714643804070023),(1127,846777897163399315),(1128,959370087072440467),(1130,968384434159108228),(1131,77076068480927015890034836),(1132,9445872513898734166197),(1133,1013428127954018461),(1134,9408668240540568223894),(1135,47834460618772),(1138,1071983720075411639),(1139,1148550411634647175),(1140,9445872508950931939516),(1141,9445872508949925167261),(1142,7969952819276588228755),(1143,1867889),(1144,1966308),(1146,9334881264245931221140),(1148,140200551833772),(1149,138544975421525),(1150,572022030372397118),(1152,69219305189674169868632270),(1153,138553901777020),(1155,522464290582978580),(1156,572019281996005438),(1158,9335178533710127866013),(1160,14905478154053499658272),(1161,8523538487),(1163,8892199939422498898056),(1164,4612235521360111509533),(1165,9076816019291618295955),(1166,7969952819276588228756),(1167,571992890495352870),(1168,1031448573777617060),(1170,138553902006396),(1171,33854018585810625662386222),(1172,69823350833184),(1173,130300517253180),(1175,9335065917328211648672),(1176,15053106167432971141196),(1177,9298240002969432588484),(1178,139100905971886),(1179,522450545815232548),(1180,30226466255621554296102916),(1181,572010484829143110),(1182,1139536614974398665),(1183,1139536614974398628),(1184,9335160511064274591891),(1185,531458844581601318),(1186,571992890495377446),(1187,139100905914525),(1188,9224412492627606724791),(1189,999917878962077875),(1190,74356059178275094559817878),(1191,69827377856604),(1193,10469777441),(1194,53330676514871),(1195,572024230804963383),(1197,572025878662881333),(1198,1153054011731607725),(1202,562985691106377760),(1204,9445602263833815408807),(1206,9445602263833211363488),(1207,631425591254550762235765325996),(1208,9076816018191838306482),(1209,4612100396326712680468),(1211,563017029335531597),(1212,1040457422299799716),(1213,81919790981188),(1214,846777897297813668),(1216,9408924972110761762992),(1217,1026930671908069381),(1220,563009333223923732),(1222,563013731270418492),(1223,4612208486567402569788),(1224,828761849185280148),(1225,9445872502354264948909),(1226,30829305680793252013326340),(1228,810733704968315012),(1230,9224227824150620070042),(1232,9445881522749001547966),(1233,1031448573777313925),(1234,563017031214735452),(1235,68725181423645),(1236,8449599696438547423365),(1237,9224480046622218576019),(1238,8523260544995784310824),(1239,117657878831238),(1240,4280027464057848479773),(1241,35737819324454),(1242,562985691106394148),(1243,9076811516241478590614),(1244,554007631661555782),(1245,77380661366794279854874822),(1246,572024230804963393),(1247,69827377684545),(1248,1153054011731583152),(1250,562985691710398512),(1252,139650863194285),(1254,106115691372716),(1257,8523409190731657134287),(1258,9076811514592278274246),(1259,972895730301067411),(1260,68010194790013415992754316),(1262,106115557081245),(1265,74356280539203979342659716),(1267,38387490413869084560539692),(1269,69827377684535),(1270,9408924951217289207968),(1272,77379554463064067738771616),(1273,1139543212379906212),(1274,77380144799408473029337248),(1277,77380587498735597457416340),(1280,69827377725500),(1281,1148557009375502524),(1283,69827377741886),(1284,69827377684542),(1285,9408708773487305965734),(1286,846777897163235461),(1289,15436677161),(1290,9445872513900143747260),(1292,51682885672982),(1293,572025879736934494),(1295,77380661366797577248817318),(1296,1022420481855627428),(1297,9445872508950931742894),(1298,1787975784867209222),(1299,9445818464106471563440),(1300,8302021240249378193558),(1301,9408852906269715513494),(1302,16107995177),(1304,522468140014272531),(1306,8449437547608159715461),(1308,572019281996030007),(1309,9076626847213997645974),(1310,9445818464106471612592),(1311,76473819184913246393303190),(1313,1884261),(1316,139100301344855),(1318,1148550411634352305),(1319,563009333559468052),(1321,8892344072204908544136),(1322,116558702747783),(1323,572013781216305193),(1324,1085493419445952713),(1325,139101174472878),(1328,9445881518900173586611),(1330,72846304040972138493051015),(1331,77380661402831873436532908),(1332,9298194926832661831741),(1333,16107765928),(1336,563000534983155732),(1337,69825297047574),(1338,68725987065885),(1343,9445818464106740195533),(1344,140202833862860),(1345,55315034761450421757214855),(1346,9298240002969432629444),(1347,32989040254996),(1349,68725181653069),(1350,999917878961578119),(1351,69823350931488),(1354,563009333223759901),(1355,959367338091946117),(1356,139653279187070),(1357,16107995336),(1358,125357748830262),(1359,125358554284116),(1362,77380144799411771899838671),(1363,567041827846181653771925487748),(1366,9408924972110828724393),(1367,9408924972111030050985),(1368,562985691240636452),(1369,121510330744989),(1370,9445818456958974992544),(1371,59927746158624),(1372,846777897163571333),(1373,4624934140076169162931527503552660),(1374,508960089911697440),(1375,633901773785923822537653264552),(1377,572025878662610973),(1380,99516339626118),(1382,53332488708128),(1383,508942496047636512),(1384,490942942623146004),(1386,53332421550112),(1387,1884388),(1388,6936696433976968110220),(1389,121508518387858),(1392,69826371133495),(1393,9335025395928627847325),(1394,9445881522749269713084),(1395,9408812373322977894601),(1396,1139528917520589001),(1397,972894630655205523),(1398,62871559003799854209179781),(1399,5192893617573372862578966175989894),(1402,69826907979835),(1403,69826908004411),(1405,563003285440167968),(1406,15053052124237241376800),(1407,4624934147632914851794182187778205),(1408,436895897461628957),(1409,563013731270271035),(1410,563013731270221853),(1411,572024230804594735),(1414,5192893616968061177324143782051902),(1415,831929559901807477600748306448),(1416,1040453574143418569),(1418,9076798001594171465878),(1419,9408979020804720935127),(1420,9408979020803647135934),(1422,968374535333134468),(1423,118209782145156),(1424,563013731270139949),(1427,1139516820879220900),(1429,9076811514592278274198),(1432,33853944789819433645621292),(1433,990910679572979859),(1434,1157494381789184064),(1435,9408924972110560370878),(1436,1071983720276877513),(1437,9408924972110828986569),(1438,4686022498754461556768),(1440,68723839295520),(1441,8855504620655411175605),(1442,76473450488747290592059524),(1443,1040449725718405270),(1444,69827377766462),(1445,117110136283270),(1446,35738288988177),(1447,999917878962077719),(1448,436899745617936407),(1449,9408924972110761820336),(1450,623989487689483388551901184148),(1451,9408979023553701355727),(1452,106111328813108),(1453,1148557009375428796),(1454,15436906537),(1455,33853944789827131569438764),(1456,563003285440143392),(1457,563003286044188704),(1461,1135030266232430748),(1462,2576143346645639595222488381243436),(1463,9408947493957323702462),(1464,7969961829224622252167),(1465,98966516703367),(1467,1148550411634450625),(1470,8523368657784785150088),(1471,68916741670855888258367620),(1472,454893802491289620),(1473,9445872508951535780027),(1474,77378373754329416970010781),(1476,563003286043754525),(1477,1824027674583752780),(1479,8523287566048020906046),(1480,121502545199136),(1481,631424986976031819071848169606),(1482,132504104681649),(1484,9297978721614351212598),(1485,981902929958609095),(1486,4624854909797813294788254985568404),(1488,968391031363379333),(1490,8892303531561723240583),(1492,68916741666351189388239046),(1494,65289669010057028514799751),(1496,8191327264457543311495),(1497,9408974517204422500559),(1498,77380661420849022000152751),(1499,1148557009375371469),(1500,7859141737249454276765),(1501,9445818459157327061168),(1503,1067478469435760772),(1504,53331616145440),(1507,1148538315999994054),(1508,563017030878896181),(1509,1139543212245393585),(1510,123709890928846),(1511,8302007727800893161668),(1513,119859250946199),(1515,436900846606229533),(1516,72846304058987637320040653),(1517,1035950524204638342),(1519,77077913371533560258347208),(1520,9335178533710866424028),(1521,9408924967160811806892),(1522,9445872513900143747292),(1524,69827377872951),(1525,572024230267854903),(1526,77078356160951919358443701),(1527,69827377766429),(1528,1148557008704118973),(1529,508960090515644448),(1530,8449599694789079015572),(1531,53332153114679),(1534,53332622934033),(1535,572019281593180189),(1536,53332488675408),(1537,103912372674652),(1540,53332153073696),(1541,69826371133505),(1542,129757876101284),(1544,9076770979996407218326),(1545,2353007129840065493153653249900616),(1546,609136019573626447386241253544),(1547,77078356178959722744570049),(1548,1031445275377049801),(1549,77380661294714143680905388),(1550,8449622216635707965641),(1555,9445818463006959935664),(1556,4612208486566060204064),(1557,77380144799411771564171424),(1558,34088551882774),(1559,9224480049372071608498),(1560,990910679573217413),(1561,1153060607123431581),(1563,626470505961050936605788397744),(1565,68725987008541),(1566,77380144799411771899830473),(1567,8117540287063193264261),(1569,1148557009375387855),(1570,9076883578784056991945),(1571,1148544913740783817),(1572,9445881521099398504670),(1573,8302025743298712903840),(1575,69823350775825),(1576,9445881516150522241214),(1577,4279937389316521828372),(1578,631425893486005649395350429749),(1579,382841706145816605),(1580,8449559153044570308740),(1581,9408924967162288283820),(1583,968375087236694163),(1584,69218825493250814065942697),(1585,69218862422775455957721223),(1586,8449581680390569533588),(1587,9335178530960543547549),(1588,626470505961037424157638836400),(1589,117108525670534),(1590,567521729212481564),(1591,9076770979996205965462),(1592,972894631594926228),(1593,1884201),(1595,572025878461554743),(1596,5071152112789361040432389019574406),(1597,9076798002144061571207),(1598,1080994217999245484),(1599,53330676531248),(1600,53330676473904),(1601,1139543212245663908),(1603,1013432526336352460),(1604,9335137999112780685444),(1605,123710025162956),(1606,4686035998007800373303),(1608,137997232881726),(1609,8892303534860459868296),(1610,1130525566757953671),(1611,69827377856572),(1612,572025879736934462),(1613,9445881522749001416924),(1615,9408979023553701331164),(1618,77380144857966262831538351),(1620,8449581680389965119635),(1621,83022926913668),(1622,10134659209),(1625,100064081977431),(1626,213859374194732),(1629,1071983719337238694),(1632,9076798003793396162695),(1634,9335137994716411764893),(1635,9408979020804116619421),(1636,9445881516149314232496),(1637,129757876101316),(1639,8892362086054467592393),(1643,67405584369311056089612424),(1644,9445881516149381390512),(1645,4990042282019735149658621567631494),(1646,8523301086745326813319),(1648,53330676531260),(1649,9076798003793396162710),(1651,8892344072204908527752),(1654,9335137994716412084412),(1655,7932955736241568268438),(1656,1148557009375502556),(1662,828762948898160788),(1665,1031424932129874068),(1667,71637267500358471861739718),(1668,423386197419933718),(1669,8301958157414907936913),(1674,8523251547150365376678),(1675,47834460635158),(1681,1148550411634393254),(1685,563003285440069692),(1686,123709689569481),(1691,563000534513369133),(1696,68723839320093),(1697,563003286044024861),(1700,53332622876701),(1701,69825498677277),(1702,69825498619933),(1703,9408924972111030313161),(1704,77380661434346623454322867),(1706,1031442526463664276),(1707,1148557009375518910),(1710,8449626715836416032917),(1711,7564052382712339865754),(1726,954875284611965093),(1727,1139543211977056432),(1728,1139534415213011092),(1729,1139543210634780829),(1730,563000536661000252),(1733,1148557008704381150),(1736,454892702778163205),(1738,1153060607526084765),(1740,1153060606586691772),(1745,139103322218702),(1746,77380144799411771899814089),(1748,66498779337646440900501652),(1749,66498779337646440900370566),(1750,1148538315932745878),(1753,14362787959),(1754,26296165952668867930267652),(1755,77380144799411770892746909),(1756,1139534415213011140),(1757,1040455223679312073),(1761,1022438075987951764),(1763,126459139506230),(1764,69825498456124),(1766,8781690611767021191318),(1767,1085498366040055973),(1769,9445872508952139899081),(1770,139103053660317),(1771,6936804533563036868742),(1772,1148524020670062645),(1773,1966183),(1775,999917878961954963),(1777,8523287566048020930615),(1782,9445800424966601416864),(1784,454899300049502253),(1785,1031427681043259561),(1789,9408965508355497320620),(1791,563003286044188737),(1793,66498890031625530464845957),(1794,1108016365720846375),(1796,563003285440184340),(1798,1108016365720846471),(1801,463904850171043881),(1802,69822679662614),(1805,954875284611965077),(1808,69823350833181),(1809,69823350931504),(1811,4686004471159463534630),(1812,1139534415213011077),(1813,508960090515644481),(1815,1867944),(1819,1842007985816510510),(1822,1112492474403037348),(1828,563013729055580196),(1831,1884328),(1834,563017029469773901),(1836,8707894637619850805385),(1838,77380144857966263972266129),(1841,53332152950839),(1849,563013732344012859),(1851,3726535066004918345748),(1852,666600918867165236),(1854,9335137994716411928752),(1861,1148550411634647238),(1863,1783486479226732583),(1868,1139543212245418148),(1871,382836208453361669),(1877,9445881521099398504638),(1878,1148550411634647206),(1879,9445881521098123124919),(1883,106115288703030),(1884,563009332753956893),(1885,1157565304919687264),(1886,140204578554060),(1887,1135037413527691436),(1889,563009333223759925),(1890,132503634845865),(1892,1085493417432424617),(1893,9445881516150320717996),(1895,77077913330979720920457388),(1896,554006529867948068),(1899,98966516178965),(1902,9664208929),(1904,77380661380312225092722871),(1905,99515802632220),(1906,105015239254048),(1908,1040432131384615062),(1912,9076820505846466666662),(1927,77077839584549018143350918),(1929,9076883578784056729766),(1930,53332488675393),(1935,1139541013222080686),(1938,37782363340203724858834988),(1939,12483657775),(1942,123709890871453),(1943,563000536661114948),(1946,1085493418036633764),(1947,135805055565988),(1948,1966153),(1949,1076477972109123721),(1951,9445818463005617758384),(1952,85770296336469),(1954,9335137994716412084388),(1956,1085491219885859022),(1960,125909249589285),(1967,1085494517682479270),(1969,9408979020804653899959),(1970,9445818460256972906672),(1975,1031448572972146821),(1979,9445818447062430515375),(1980,633901773564598946090261651632),(1984,1867817),(1985,139101174472756),(1987,1966121),(1988,1966248),(1992,9445872513898667016349),(1997,9408979020801432281245),(1998,9445818463005819134127),(2000,1139540462795194525),(2004,9445872502353861918877),(2011,69827377872990),(2012,1148557009375518913),(2013,572008833883758630),(2014,68727664771132),(2015,1139540463332327612),(2020,1842034374364053553),(2023,9408979020804250853557),(2025,77078356138427325427032245)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2724268 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c447de84111371 0x3522208c67f05aa 0x12f43ab47258a52 0x1614609472f8a3a) (w 0x1d462308e550d6e 0x1d4432383f704e9 0x117401b8d17002e 0x199433f84f30c52)) (q (w 0xfde55c8792806f 0x436279810d1401 0x1e4a220c8970881 0x14ec0dc47579156) (w 0x236c3c941b98cf2 0x2e605c87928ebb 0x1baa3b7c4510fb9 0x1e4a3dac609194a))) (q (q (w 0x13a42af42438486 0x2086381888e8ff7 0xd1c5e481b71da1 0x2096162866b156e) (w 0x1e4a17bc2f70f25 0x98c3c9414b8296 0x99e133879284c7 0x1e4a145c28b0f25)) (q (w 0xbac3c9426584ca 0x9a6134879285d7 0x1e4a135c26b0f25 0x92c05e484390ba) (w 0x2d605a8792817b 0x1e4a059c0b30f25 0x2ec3c9425d84ba 0xa5614a87928177)))) (q (q (q (w 0x1e4a0a8c1510f25 0xa443c9485d910a 0x8fe11f87928523 0x1e4a120c2410f25) (w 0x54c3c942e785ce 0x55e0ab879282a7 0xa720acc1590f25 0x92c14b429d8496)) (q (w 0x56e125815a852f 0xc020afc24b02bd 0x9843c943018496 0xbe617c879284c3) (w 0x1e4a435c8f50f25 0xb943c9487d92fa 0x2206506879285cb 0x1e4a442c9910f25))) (q (q (w 0x28ec3c94889926a 0x225e51a8792911f 0x1e4a453ca210f25 0x2c9c3c948ab95c6) (w 0x22d657f87929163 0x1e4a443c8870f25 0x2d2c3c948bf9772 0x230e5f687929183)) (q (w 0x1e4a469cabf0f25 0x2e743c948db9576 0x238e4f6879291c3 0x1e4a46cc8d90f25) (w 0x92c62c48f3998e 0x23de5d0879291eb 0x1e4a47fcd030f25 0x36ac3c9490599fa))))) (q (q (q (q (w 0x243e66287929217 0x1e4a48acd950f25 0x92c06049239866 0x24b654b87928183) (w 0x1e4a49acdd70f25 0x28fc3c949519c7a 0x2436486879292b3 0x1e4a4afceb70f25)) (q (w 0x3b3c3c949619aa2 0x259e1258ed692c7 0x1e4a4b5cee30f25 0x37cc3c949759dd2) (w 0x24be497879292fb 0x1e4a46bc8d70f25 0x22ec3c9497f93f6 0x233e46787929177))) (q (q (w 0x1e4a2c6c58d0f25 0x3dbc3c9498598c2 0x262e7e78792930f 0x1e4a4c8cfd30f25) (w 0xf443c9427784ee 0x4be125812e87a3 0x292216ec2dd0f25 0x288c3c949978496)) (q (w 0x1a2e34587929337 0x2662074c24b01d1 0x2ccc3c949998496 0x26e65a18792933f) (w 0x1e4a4e1ca830f25 0x23443c949c795d6 0x2be057879291a3 0x1e4a1c5c38b0f25)))) (q (q (q (w 0x92c1d942b18562 0x272e56487928767 0x1e4a4e7c24b16e5 0xf843c94027804e) (w 0x187e30f879287c3 0x1e4a321c24b0c85 0x92c553475b8eb6 0x1f5e3eb87928497)) (q (w 0x3642351c6a30f25 0x26c21bbc377120e 0x15fc14c47938466 0x24e27f80928533) (w 0x1418e83210e69 0x18d41fe8596800b 0x13ec38843fd8bbe 0x14c4208855c8e23))) (q (q (w 0xeea208c4fb0e22 0x15f44a7878f09ca 0x130465487a10baa 0x1e9400587630f4e) (w 0x13944d2457d8f52 0x1e843d2857d133e 0x1ea434d84c11952 0x15f600587630f4e)) (q (w 0x152c0e28a8d0c41 0x1f8c21283e71122 0x71611786f7097e 0x175635682410cc5) (w 0x2df2388c8d705b9 0x7b403d4763897e 0x1ee172813303c6 0x30ac6968dbb0c2d)))))) (q (q (q (q (q (w 0x18fa30bc54b0aee 0x319231fc4bb08da 0xfc46082b10cba 0xfe4e383d507be) (w 0x196c1228f1f0945 0xd2615e83488563 0x128e23684bd15cd 0xbc423889cf03dd)) (q (w 0x102a0f2cc1d03ca 0x11b435742f18a96 0x2dc4618800c8fc7 0x39a483c4bf08da) (w 0x202a483c9070fc6 0x2144383811d0c4e 0x11541788da50ae2 0x36ec3fc8545097e))) (q (q (w 0x18e442781b5120e 0x12fc3e989d51216 0x36ec2a28c1908da 0xeac52981b485e3) (w 0x193c2498c79151a 0x12fc6dd854505e2 0x213a178cc1908da 0x21cc45c880b05e6)) (q (w 0x10445683250bea 0x1fe42498089001a 0xe8c42880c71c06 0x128c25b844313a6) (w 0x110e483846d097e 0xbc622182f107d9 0xbc2221ccab07ad 0x3042178c46d0d5e)))) (q (q (q (w 0x22406d4627975a 0xfb2357c9b70c73 0x30c44cc84b718f2 0x1f8c23684bf0c9e) (w 0x12fc1d58ba4934b 0x1c1c09c800d1363 0x14a422a8da50ae2 0x6d425f899f11ee)) (q (w 0x274617885991832 0x27444e789a50d5d 0x12d2357c9070a52 0x1f4c06d8b2b1736) (w 0x28a41f644b5897e 0x27461d584bf096e 0x15c438389b10271 0x15c625f84551b4a))) (q (q (w 0x16fc42588611091 0x16be3d285990b5e 0x286c31e83250ff9 0x31f436985ae9097) (w 0x39607281af0552 0xbcc3d2884b0f51 0x6b40f4806b0272 0x312c45685f50c2a)) (q (w 0x39427183ed1a5a 0x12b401d80410ae2 0x30c4248800d13a2 0x12fc25a864f0d1e) (w 0x16644838c1908da 0x10635787e305e2 0xfb42a289a519c5 0x2c4cf8089096e))))) (q (q (q (q (w 0x10602087e3097e 0x1ae3ca88930f51 0x1a3c3f189d1018e 0x241c020875d0cee) (w 0x2c425f8c3f001a 0x10405884b50082 0x124c3f1890708da 0x309a020c46d097e)) (q (w 0x1e9a072c707044e 0x216440842a99402 0x11e407282a90f86 0x252c529885d0572) (w 0x31c253867700d6 0x2e6c251854908da 0x355425f84e50a26 0x140c1f684b70112))) (q (q (w 0x104288850f01ce 0x59c70a87a880d7 0x128c063806b0f22 0x143c28183ed096e) (w 0x274c0738dc70082 0x12dc04484bf1aaa 0x104287850307da 0x12fc4e987a308da)) (q (w 0x104287850307da 0x12dc044857d08da 0x143c28183ed0946 0x2a340f7406b8082) (w 0x11b41c08c6507ae 0x2e6c2a489d3036a 0x11b425f83ed1a5a 0x1ac020850f0a06)))) (q (q (q (w 0x36c01d8a5281cf 0xe8c25b80e700d6 0x11b42538697097e 0x104281850f07da) (w 0x141428a8b9a8083 0x34240a3849e80d7 0x51e489882281cf 0x274c25b84751151)) (q (w 0x153c37441ef897e 0x9a2154c68f0d56 0xacc201865b1c36 0x1c0c12b8a150e36) (w 0x90c25a42b39f06 0x36e2178c6550cc2 0x1041b98e291912 0x36e00480da85e7))) (q (q (w 0x1d121b9c6131671 0x1efa1d1c98915a2 0x89c3a343d78cea 0x11e60b389448807) (w 0x85637e821506c5 0x1c7a1e7c3cf07bd 0x2a467089370616 0x268408a862c895b)) (q (w 0xb2408b8d2a896b 0x250a08bc4f312e6 0x78633f81df03c2 0x1e1a25bc1210f6d) (w 0x1a6448c44e3824a 0x144e1ff85248a0b 0x15c616a84fb14e1 0x15f63cf87830ac5))))))) (q (q (q (q (q (q (w 0xf54217845508b2 0x1eba2d7c4e50702 0x1a5445287fd0ae2 0x319404e808d185e) (w 0x4f4292846f09ae 0x2dac1de89790916 0x156c2d7849b0062 0x185604e857089af)) (q (w 0xe04574850107d9 0x1e3c30a87a7199e 0x135e26b879d1aaa 0x1e7a11bc511046d) (w 0x1c1c3e4461589ae 0x319400d805a8cab 0x19542bb8643026e 0x1df422a838117b6))) (q (q (w 0x190c632405b8e0e 0x190e1c080570036 0x228c02d87d50f2d 0x32a41f687a7013a) (w 0x14fc2878643001a 0xe0411b86150efa 0x16e26b866b0b5e 0x135c02d80410f3d)) (q (w 0x29643be852480b7 0x1294125865d00a2 0x1c4e783b318ca 0x2f202dc38100b6) (w 0x126432e847110b6 0x16e1c0805b0922 0x29640288c9307d9 0x197423788f5001a)))) (q (q (q (w 0xe0424889a90776 0x111463140bd80b6 0x11c41f688f5001a 0x111441342378702) (w 0x814632424b87da 0x1474285824b046e 0x8161c0805b017a 0x142c1028643079d)) (q (w 0x16e1c0805b017a 0x197412589870019 0x2e448e8c6509e2 0x2f61c0805b138e) (w 0xe0402d89c70019 0x92c2268208840b 0x261c32e88868497 0xe0412582048767))) (q (q (w 0x15f2102c05b0766 0x139429f80bd085e 0xecc006820908b2 0xe0402d8491138e) (w 0x1e0202dc20508de 0x81622c80bd824e 0x10bc1028c090f39 0xb5a102c05b097a)) (q (w 0x1f54125c895013a 0x93a16bc3810592 0x2c45fa424b8496 0x8143cf43b38a16) (w 0x2eea102c05b0982 0x92a1ddc2270dfa 0xec146424b8592 0xfb21e7c3d9007a))))) (q (q (q (q (w 0x111632b86ab14b2 0x165a07cc04901f1 0x1e7a0abc5e102ae 0x1e72252c05b0982) (w 0xf6226bc05b097a 0x244c26b4525875a 0x134c4b186628afb 0x1e5c1f689b50d32)) (q (w 0x13942cd863b0d6e 0x9642ce81e303d6 0x3a2c3c6868d1d5a 0x174c3328c4711ce) (w 0x12543d3813d0f52 0x15fc4bc848b1996 0x15f410283811c9e 0x2dba2cec03104da))) (q (q (w 0x16743ce45af8ca2 0x54a2cec05b097a 0x1e5a30ac13d1562 0x1bac37e86439cc6) (w 0x195c32884d7094a 0xcac32146558c0e 0xe042ce8ec90c87 0x195632a84a509ae)) (q (w 0x2dc1ec80510019 0xecc24f8dc3072a 0x1e9c61d878f0a16 0xc42ce82050702) (w 0x129426b85350cba 0x3cd432a83ed01a6 0x1bf40ae43b389ae 0x398c29a87970abe)))) (q (q (q (w 0x370c27282510572 0x19ac11988a5013a 0x190c1d9813d02a6 0x16741c08ec9094a) (w 0x5762be87a909ae 0x1ad211bc46f046d 0x89c37e8bf50a16 0x22943cb878f013a)) (q (w 0x8dc3d386150822 0x10ac09e87a902a6 0xc40ae892114b2 0x15f42ce818909ae) (w 0xc044ce415d894a 0x134c26c8be31196 0x94647c86ab0a16 0x4f4180c92b0b2d))) (q (q (w 0x13941c0824b0592 0x1e7401887a7090e 0x1ad2125c05b097a 0x1b5c12886fd0776) (w 0xece11383811d92 0x14cc2af811d04fd 0x226c11383b30f52 0xc43d3824b0f2e)) (q (w 0x16c25e879d0f2a 0x624272815d094a 0x9443ac86ea84ff 0x1e5c3d48dd90dfa) (w 0x1e7412587a7129e 0x195c2e985e10f2a 0x3cd474c89210b2e 0x57425e83811e6e)))))) (q (q (q (q (q (w 0x1ea2125c05b09ca 0x9462fa86070b4e 0x741ec83a51c9d 0xfb41288dcf02b6) (w 0xb543c7851d0a16 0xe043ce87a7112a 0x13942528205097a 0x92c09e805b04fe)) (q (w 0x1b8c14e8c148497 0x8ac12542518dfa 0x1e52115c05b097a 0x6e43d4424b82ba) (w 0xece33286b684ff 0x12942728f150f39 0x13c3cb805b097a 0x1e541df861d0456))) (q (q (w 0x181c2d7415d82ba 0x94431a422b97b6 0x165c32f81c31b9e 0x3b2424a85e10b1e) (w 0x1a441028381035a 0x3e41e741ad8496 0x7dc02283d88387 0x1824108816f00a2)) (q (w 0x91449081b302b6 0x8141c081c30cbe 0x92c0d688f90d22 0x654046828c808b) (w 0x23e4348815b0896 0x1144d7824b035a 0xef2046c05b097a 0x1bf45da41958456)))) (q (q (q (w 0xf640cc829d030a 0x197c1f8828d032a 0x26bc04689210cae 0x16c25e8381008a) (w 0x6b447c8691040a 0x6541ec40458496 0x1c012801b1242 0x16c25e8381008a)) (q (w 0x92c0d688f9040a 0x6c2bf817c8037 0x16c244824b035a 0x1165c4878e8037) (w 0x1d5412a408d8f4e 0x1e741ca817d8cd6 0x12843c1808c832b 0x2c43ce8533032a))) (q (q (w 0x4f402d84bd013a 0x129400d87a90bba 0xe042c785e102b6 0x940068921004a) (w 0xc9c402408d9242 0xe540be883905ae 0x2340ba805107b2 0x1ea42ee85e102b6)) (q (w 0x24842c7813d004a 0x92c25282050702 0x6c244809d0cd6 0x56a046c05b097a) (w 0xc240638dcf0f76 0x1b6436e88750bea 0x95432384d70a66 0x274335824b040a))))) (q (q (q (q (w 0x23402d84bd0502 0x6c3d48025027a 0xc240e1417d894a 0x1e3c05886dd001a) (w 0x197c328809d0ae2 0xa0412582050d36 0x5f474c87a7011a 0x12f43ce85330702)) (q (w 0x6c3d484a500b6 0x2dc2b8878e8037 0x27425287a70036 0x6e1c0817d1d32) (w 0x24ec41a85bb0f99 0x2f6c2128dfb0f52 0x1c00e83d9072a 0x8dc0aa85e1188a))) (q (q (w 0x194c32c845f04b2 0x2fd4490858f14b2 0x12f41c0801b1b86 0x574252820500b6) (w 0x17d404c401b8496 0x1ea40628039085a 0xe9c18488f907b2 0x9642ee800d0386)) (q (w 0x29644c3865308e2 0x13046e18bf50b1e 0xe040ab815d040a 0x12f4125801b047e) (w 0x9847df408d80b6 0xe042ee8e990b1e 0x266046801b02ba 0xc2447c87690f51)))) (q (q (q (w 0x14dc1668b6c818b 0x1ef43d8839f0a66 0x13a427d84f70ab2 0x174c34d894f192e) (w 0x1944348858f0f52 0x70c460415d8722 0x55c10280c502ba 0x9c1c8823f0702)) (q (w 0x129404680b9097a 0xefc30e801b009e 0x2643d3805b0496 0x1b247ce88888037) (w 0x2bc429828280b7 0x23dc059800c811b 0x1bec62840999aaa 0x55e29687fa818b))) (q (q (w 0x350a0aec1e10db5 0x1a742b187190826 0x15ba0bec4fb0d76 0x2d408541959a5a) (w 0x1c042ba419980be 0x78605383d68387 0x12bc2b783b90695 0xcc43c41f78cb2)) (q (w 0x34dc25642059286 0xb244b9866f0466 0x8de4bd82688457 0x3b0c69585891129) (w 0x251a125c4f30592 0x11342f188eb0f6a 0x2a6054837684a3 0x36d450c8531006d)))))))) (q (q (q (q (q (q (q (w 0x65201bc0d108ba 0x12fc2a586f700ee 0x65628a88e880ef 0x71428a860d07d9) (w 0xfb203bc077045e 0x1dc22a8c430fba 0x1c1425f854b1122 0x1de13687a9066e)) (q (w 0xbfa117c031076d 0x96625f88910fbe 0x15bc139806b169d 0x242436d85290c8e) (w 0xc942fb84bf0d0a 0x224403b87a51a5a 0x9863828337097e 0x3941138c371a0d))) (q (q (w 0x1c1425f88910082 0x23a2072c77908aa 0x12fc4488b9b00d6 0x19642b284ae80d7) (w 0x341c36786d50c9e 0x1e447098f8300d6 0x98422a877901ca 0x96419284bf0082)) (q (w 0x1ae03b8705066e 0x178c613835b1b31 0x3e0a03bc7050d8a 0x19a436a82b90f26) (w 0x3942f488f081cb 0x7bc1f6851500ee 0x4d43c7806b0f46 0x12fc3cd889104b2)))) (q (q (q (w 0x1c1413683370082 0x1de004889880d7 0x124c20e89990961 0x11b425d87eb0ade) (w 0xc43ce85491c52 0x1e92072c7050a22 0x17243d087a30c16 0x1e641db85c30b72)) (q (w 0x28f2072c0e500d6 0xdd454d80850c06 0x2a6c0428d7e83df 0x12ec448890107da) (w 0x1ac3cc408588da 0x1e94201888c84b3 0x1ac38287a30f42 0x1e442e485c30b72))) (q (q (w 0x20da130c2590b9e 0x21401881f10aae 0x170c2e4879104c2 0x39403587050b9e) (w 0x259c3cd408584b2 0x267c3e9800c81cb 0x36e471484bb1b32 0x2364327865901ee)) (q (w 0x3e0c382879b0a22 0x274c0fb40f7810a 0x7c632c864f0a92 0x14a433f895716b1) (w 0x1acc1f684010ade 0x1c1436a88d90d32 0x23640f880851f06 0x7c63828891010a))))) (q (q (q (q (w 0x14543828891190d 0x109c31941f783e2 0x28545a286ce84b3 0x1b0c3f284ae84c3) (w 0xa541ae82610c9e 0x11d47c1826504d2 0xd74469429d8486 0x12cc3278a1504b2)) (q (w 0x89c31942599f06 0xa74044842704b2 0x27d4223808508ea 0x7c428a81f707da) (w 0x98212cc7051122 0x252c1328269052a 0x2fc0068c950762 0x11ec0428f8304b2))) (q (q (w 0x7dc1f6851901ee 0x1c1444881f10a2a 0x18cc1ae875a817f 0x27d405f8077084e) (w 0x21413683ed088e 0x7c428a87051122 0x1dc0358a6a80ef 0x1dc4c281ee80ef)) (q (w 0x22440f8851507da 0x21423d8f830e0a 0x69a03bc06b01ee 0x22f413b805d12d2) (w 0x196c35483d107ee 0x15a44bf88d914aa 0x24bc14a8135026e 0x21423d8f830e0a)))) (q (q (q (w 0x1de03b806b01ee 0x1dc05fc5cf0f21 0x3dc426806b0f32 0xc03f82e280d7) (w 0x572001c67f0466 0x2b3a03bc3230d0a 0x1e5c3d287a70592 0x39641e989d680ff)) (q (w 0x5764668b1c81ef 0x8fc34888d70509 0x1f8401388f083df 0x1ea41e487a683e3) (w 0x1e620fbc49b045e 0x8be56b85b90036 0x24b40ae42598f46 0x9c717829112ea))) (q (q (w 0x1e820aec23f04b2 0x2ffc3cc4261804e 0x1b4c3d2865917ea 0x48c5c88a5b0eca) (w 0x9de04b879f0a76 0x3ea407583570209 0x9dc3c7851f1f42 0x296c19787a90652)) (q (w 0x4164e685eb065a 0x195c08581cb0b21 0x17ac36a86d306ae 0x53c2bf81848397) (w 0x11d462f81d30cc6 0x3ac07d800b048e 0x2ff43c040fb8d2e 0xd5c07d810100c2)))))) (q (q (q (q (q (w 0x14ec360835106aa 0xcbc3d480970f3e 0x72c27285eb1f42 0x27341968a5b076e) (w 0x324436740fb8652 0x296c18480fb0397 0x25c3cf853b065a 0x27342f5832f0f52)) (q (w 0x3ec6a4878e81f7 0x25c3cf853b0f36 0x2fca07dc32f0f52 0x1e940858061017a) (w 0x2fd43b283570f32 0x1e3c238851f0eee 0x296c07d8277020a 0x25c3cf853b065a))) (q (q (w 0x27342f5832f0f52 0x23340748106817b 0x3407586570f3a 0x2c463382b10062) (w 0x2c67d080b70a3e 0x139407f806903a5 0x2c43cd8c910da6 0xc241a8835506ae)) (q (w 0x14ec1968a5b0652 0xcbc3d480970f3e 0x2744e685eb015e 0x296c18481cb017a) (w 0x25c3cf853b065a 0x27342f5832f0f52 0x38c637879c80d3 0xfb42ca80251332)))) (q (q (q (w 0x1a9c28d848f091a 0x1b5432786570cb2 0x9606085eb0d9e 0x31bc257841f1331) (w 0x306428085871736 0x11b425e8ae90702 0x2ffc3ce87990d2e 0x9438187a50062)) (q (w 0x2f4034878f0182 0xcbc3d489cd015e 0x25c3cf832d14b6 0x9438188f0804b) (w 0x87c2e3889a80d3 0x208414784e50abe 0xcf413688f10c3a 0x1ea404b879f0a76))) (q (q (w 0x296c01280690f42 0x964e6832d065e 0x104034c5c30f31 0x28243ce40af8f42) (w 0xcbc3d48309015e 0x1e7a057c0250f4e 0x19e405780b1819a 0x1e9c19787a90612)) (q (w 0x32643d240af804a 0x3065a487a8817b 0x26dc5e7838d163d 0x1e7423684bb13a6) (w 0x1ea450385290a82 0x306060879f0d2a 0x11b425d88690795 0x18c43ce84470d2e))))) (q (q (q (q (w 0x281c2fa85290a82 0x2e542f0801b1172 0x1e8c05e87a90e0e 0x943d380af0182) (w 0x1ea41848329139a 0x2c43d340bd865e 0x2f43d487a30d02 0xcbc18480af0182)) (q (w 0x1e6a057c0250f4e 0x1e9c05780b1821a 0x2f619787a9004a 0x17d42fb8b390f45) (w 0x1e9c34d87a50db6 0x187402540c18cf2 0x3061df80210182 0x178445c85f50c59))) (q (q (w 0x943d38707172a 0xca44e6832f0f52 0x3ce405e879f0612 0x2f43cf80c10f32) (w 0xcbc3d48025015e 0x170c02540bd8612 0x1e84478861d0183 0x38e086879e819b)) (q (w 0x2bc3cd80bd019a 0xcbc3d480250f4e 0x115425f8440804b 0x170c44e87990cba) (w 0x1e742cc826d0b8a 0x6e43cf802d015f 0x2f601287970f4a 0x193411e80810901)))) (q (q (q (w 0xaf439889e7099e 0x17f42eb85d90592 0x281c45c894f1402 0xc2405e87a30af6) (w 0x943cb866504da 0x290a040c6790d36 0x13cc3cf802d015e 0x9a040c7a50102)) (q (w 0x1e02057c59903b6 0x88c02a8791169a 0x377c5d8800d0efe 0x14a438584bf08aa) (w 0x1a6c016879d118a 0x1e943d080af0f46 0x1e5c184808101c6 0x9643d24081804a))) (q (q (w 0x8ba057c0810f36 0x166405740bd8b32 0x7dc0ae879c815f 0x2043cd80af03b6) (w 0x943cb83090f4a 0xe6c7c440818dae 0x20430e88f10fc2 0x25f43c840818dae)) (q (w 0x3366a0878e815f 0x1e6c01081170f3d 0x53c3cc889f12f2 0x3e242e4857f02ee) (w 0x187447881f10fc2 0x1ea447c80250f2e 0x1a843cf40e38102 0x2cec01080e98f3a))))))) (q (q (q (q (q (q (w 0x2abc3c885cf0f32 0x3a2075c79b0afe 0x348c3cc89810752 0x38bc2e181771d8a) (w 0x3a63cd80eb0f42 0x1e644c08ce10f3d 0x1e8471785c31d8a 0x2abc05f879881d7)) (q (w 0xb2407480eb035a 0x52c15c88a6817f 0x38bc0758291155a 0x3205fc0bf004e) (w 0x23340d480e981ee 0x14407440eb870a 0xe1407582790346 0x27408b88fe81d3))) (q (q (w 0x1e7401088df0f3e 0x1e6c3cc836d01d2 0x3b140a78ec90bc2 0x2b5c05e85b9082e) (w 0xc2405f87a31c9e 0xccc19a80250f2e 0x1e9404087a911f2 0x2f04297408181c6)) (q (w 0x152c3cf40bf8bda 0x3a64cb847c81c7 0x11fc01980f30155 0x191c322891f0906) (w 0xce18a887317d6 0x1f02055cb990fe1 0x16a2075c2c30fb6 0xeca079c5a51e1e)))) (q (q (q (w 0x35207bcf2f0c8a 0x25c3f940d58752 0x1a644de40fb80d6 0x1e14140883b17ca) (w 0x3fe07d88050e02 0x3fc082c519096d 0x3fe29480fb100a 0x2012085c1f91251)) (q (w 0x1e1441d80fb151e 0x70a0aec2b90e02 0x3fe0ae845101fe 0xfb43ec821709c5) (w 0x2f9435386a901fe 0x177407d88050e02 0x20140ae810502ba 0x4740ae40ff81f6))) (q (q (w 0x42c58640ff81fe 0x1edc22381210636 0x285428c8da30d32 0x20ec14080ff19da) (w 0x201438087850bba 0x6a43c840fb81f6 0x416176826a81ff 0x99a085c1530f21)) (q (w 0xba43d941538486 0x6a612082b682bb 0x3420d6c0150321 0x196c13241c38c52) (w 0x1ee408f87888397 0x13ec31b411f8f06 0x6943c841d385aa 0x85e48b8790834b))))) (q (q (q (q (w 0x2f7c526841d0c65 0x87e37e8e8b0c02 0x154435e86570c95 0x3b944e0422387da) (w 0x181465d422f8dd6 0x9de20d8338847b 0x9e6323864117d6 0x170c41b80fb1065)) (q (w 0x540a042818b92 0x50633f8c2d040a 0x8fc142816f05c9 0x1304290428f8522) (w 0x18456c817a853b 0x188a0bdc1af05ee 0x2440d441af8982 0x210c0e581b3001a))) (q (q (w 0xa2c147816f02f6 0x1a444b588d703de 0x270a0d4c2910f1e 0xa1447c821b0296) (w 0xa440d48175009a 0x48409287811c9e 0x136348811d047e 0x1e4402680271459)) (q (w 0x19c228822c8353 0x2f4c5408d5f0a2e 0x23e419986e905ee 0x1242d68a1f0cae) (w 0x21c37d80dd008e 0x1a4408e81a90c02 0x3cb42b94067809a 0x130c0c086e70dc6)))) (q (q (q (w 0x278c66e88a711ca 0x22fc05a89cb0296 0xdac46b88f905ca 0x8fc033829105ba) (w 0x19e0268691023a 0x23e4172886504d5 0x9aa05ac27b066a 0xdac1728ad90de2)) (q (w 0x2243888027047e 0x6062d785a481bb 0x15341f68d0b1db9 0xb9430781810a8e) (w 0x2d406e827d11c2 0x19c04480910e22 0x9c348811d047e 0x79a033c77b009a))) (q (q (w 0x1bec46d88810ad6 0x8fc1b58c1b05ca 0x22602f8711004e 0x2b6c30686ad0de5) (w 0x17c0cc81011e5a 0x2541d783ec816b 0xb9430786f30d56 0x5ec044827d016a)) (q (w 0x25ac3c080650102 0xcf4092800d18da 0x13434886d7023a 0x36406b854b0ab6) (w 0x196033877b0242 0x194033c1290f3d 0x226094859e80cb 0x25d404ac0271c5d)))))) (q (q (q (q (q (w 0xf1a032c04d00ca 0x10343d240b58252 0x220417285bf03da 0x26c60a40dd80be) (w 0x78c03984291086 0x115c576807500f6 0x17c3d080dd00d2 0x35c06c800d112e)) (q (w 0x1e9c040828b050a 0x1e0408e823f10d6 0x7dc3ce8697024a 0x17e033833d00ca) (w 0x256448685b70f49 0x1e4404089c90f4e 0x36446687a30516 0x1a5c02f896b04b6))) (q (q (w 0x8fc03381f70f3a 0x1dec0768065067a 0xa4404a8e4e80bf 0x1c040ca405f80be) (w 0x1a607e800c80cb 0x232203ac6a515c9 0x4a41628e3715fa 0x2cf40ab8b6c80f7)) (q (w 0x34ac15c8236812b 0x1324068409b89e6 0x2de05b838881af 0x2f6206ec6711c91) (w 0x13044f840fd87ce 0x48634685da8203 0x8520abc4bf0c2d 0x2d8c068417b8662)))) (q (q (q (w 0x65600d89908303 0xe7a0ccc6a5182d 0x18140bf41a98d06 0x72e37d837e82ff) (w 0x31a20f1c67f0409 0x66c06841e78082 0x2a633a80a88337 0x1682079c68d01e5)) (q (w 0x1bd425a41ed8d1a 0x16e365805a83df 0x7920ddc1bb03fd 0x8643c841e58982) (w 0x7fe10e879083ef 0x1e420a6c14d0f21 0x83c3c8414b8296 0x83e1128790840b))) (q (q (w 0x1e4210ac2270f21 0xa543c842198526 0x87611487908437 0x1e420c9c1930f21) (w 0x65c3c842118422 0x16602c8790832f 0x1e42029c0530f21 0x5443c8405180a2)) (q (w 0x896148879082a3 0x1e420b7c16f0f21 0x5cc3c8417182e2 0x5e60bc879082e7) (w 0x1e420bbc1770f21 0x5543c8414f829e 0x15e02b879082ab 0x1e420cec19d0f21))))) (q (q (q (q (w 0x6843c8417582ea 0x67e0cf87908343 0x1e420d3c1a70f21 0x6240c141a38346) (w 0x6160c481848307 0x3420adc18902b5 0xc842f641898ea2 0x466088831d0232)) (q (w 0x164a113c4e91599 0x7340ad42298216 0x16a2116c5930b1e 0x2984142427b82ee) (w 0x7ac0c1427d8d22 0x9ee34a827a83d7 0x9e2145c21906d1 0x9cc137823903be))) (q (q (w 0x104c08484da8473 0x9be2af81098ac6 0xc545f586490471 0x19a451842398d36) (w 0x8740bb81a284e7 0x67462f800c84f3 0x86410b401d803a 0x34540a689cc833b)) (q (w 0x3e420a6c219034a 0xd8a10bc6a705ea 0x8440d9428f8436 0x1bd415d429183fe) (w 0x5dc10c8a0a8527 0x1f401c8078852b 0x1f605c81048073 0x522045c08b0f4d)))) (q (q (q (w 0x8d406e8253002a 0x37639087170582 0xa0a082c31b03b5 0x1e52129c17501b2) (w 0x31c6164097812e 0x108429585668563 0x1a4c59c857f0c26 0xcbc14542b78752)) (q (w 0xaee5598c3e8517 0xaec5e3850b01c1 0x4742f940e18946 0xeb40bc85548587) (w 0xb7610e80fe85af 0xb8e2bf81551345 0x532174cc311331 0x8140af81b3048a))) (q (q (w 0x5dc0d381a503ee 0x2d610e80b4829b 0x3fa122c37d09a1 0x42c48242f783fe) (w 0xc9e0bb81a685ff 0x37320e4c2c10391 0x16aa194c60102ee 0xfec598432d8d22)) (q (w 0xa1408a81a08663 0x14e02982dc822b 0x16e4420801b102d 0xb7641f88b70b6a) (w 0x612199c68f0aa5 0x884196894d008e 0xd8c0bd8215172a 0xffc3da4185865e))))))))) (q (q (q (q (q (q (q (q (w 0x178c03a86cd1112 0x143464d42218d4a 0xaa2196c68f0a9e 0x88444483ed0c12) (w 0x200a19acc430d1e 0x139428481e183c2 0x33c46ea87b10572 0x280c19a83331886)) (q (w 0xfb45db81e08673 0x1ec415c84e50672 0xccc6218cf11baa 0x6120f0ca03066a) (w 0xf346d641858432 0x13d41eb43359036 0xd2e0a5832a8673 0x316c01d85e10725))) (q (q (w 0x23541f6854f1b5a 0x1e312800b000e 0xee197821904a5 0xfb216bc60105ad) (w 0x1b4431943518552 0x5bc13e43558c0e 0x6c481427d8c12 0x1c6c1d04357924a)) (q (w 0x2f2c2ee8f7904ae 0xd760b98f1286b7 0x163c6418d7f1af9 0x2f9415586570522) (w 0x2a9212bc5dd04ae 0x1d7c64142ab8a92 0x56a02dc10b00b6 0x18d2014c9930052)))) (q (q (q (w 0x336a0adc5e103fe 0xad6347854b056a 0xfb45cd86071375 0xd8e61e85170a0e) (w 0x2574170436b8a96 0xdf63008b5306ef 0x1bb21bfc21b0d45 0x1a3c2a580c51d7a)) (q (w 0xe2609a8b84870b 0x50a02ec17100b9 0x21c10a859b1382 0x259c04941438c02) (w 0x5fc57740938f1e 0x5fe2bf860502e6 0xe360a785e11819 0x5fe10a817f0711))) (q (q (w 0x15dc2b985031a59 0x4060808a810982 0xe140c3834f0341 0x316c43181cd000e) (w 0x3324613802b0a96 0x115410a86330c12 0x17ac0a78590800f 0x71c0e680fe869f)) (q (w 0xe160a5887c839b 0x8940ba80d90c3d 0x89417c83848713 0xe167e483e485f3) (w 0x8ae12584f30455 0x9ba1c9c2c912a9 0xe6e33482c909e6 0x1e9a1cfc22107d9))))) (q (q (q (q (w 0xf141f543a78456 0x9c4118863b0136 0xc441a281fd03ae 0x158c20986730e6e) (w 0x2c0c2af8b611852 0x2fa04dc66909e6 0x2fe1a181d91682 0x75e64d8b571b45)) (q (w 0xff41f6844719b1 0x75a0ecc6fb0216 0x75e347854b0df6 0x6120fec6d716b1) (w 0x1a3c3d387950666 0x9f44ee43118dfa 0x1e543c7832f030a 0x9f637e833d1136))) (q (q (w 0x25c3d34333934e 0xebe03587a6812f 0xc4634783330621 0x310c196825107d9) (w 0x94634786a50dea 0xcb61198d370745 0xd1a199c4330e79 0xc5c186807b070a)) (q (w 0x2af419987331222 0x19c03dc7a515aa 0x3b2a199c79f0f2e 0xfb436a854f0bca) (w 0x3e6c37a8c431baa 0xa4e3ca87a70526 0x2c04033878f0736 0xe6e199879f0f2e)))) (q (q (q (w 0xe9a03dc12900f5 0x1ec62b878f04a2 0xe6c3cf87490f2e 0x9466218da280f7) (w 0x315c161836b0f81 0x2b5c0ad81ca8587 0xb0c37d84550f2a 0x1bec61e857704a2)) (q (w 0x12fc2a587e108aa 0x1e6c3cb874900f6 0x19ac2d884ac80f7 0x20dc08b80d084a3) (w 0x45c42742c39082 0xb0c2da883f082a 0x3e6c50141b5836a 0x1edc3f981170f4e))) (q (q (w 0x13cc08442c39066 0x9421b5c0d10302 0xb0c5438937036e 0x2c04335834706d6) (w 0x280c41942518252 0xae416480d10f4e 0x9462d882510587 0x213c12581171089)) (q (w 0x6d43cf8251082a 0xb43ce41b580f6 0x6d603d81b504a3 0x5c49c8a8b1801) (w 0x66c0e1845d073a 0x13cc230866b077e 0x201c2da85b10f4e 0x202c12f8579100a)))))) (q (q (q (q (q (w 0x1e6c03d8749036a 0xfdc0b7888880f7 0x237447c8b1f050a 0x1a3c11f822505f2) (w 0x153c4b0808e836b 0x654110858107da 0x23e3478c430dea 0x71217bc14b05ed)) (q (w 0x14f20e2c749036a 0x139c09983dd0a0e 0x4ce25f845700b2 0x16441b6865f046d) (w 0x71211bc5d30b2e 0x71603d8749011e 0xbe62a586fb06c5 0x4e40a580530019))) (q (q (w 0xe240e582251bbe 0x156475c40538a96 0x5bc17241cb8dde 0x8fc08580af022a) (w 0x19c04d42e5844a 0x42c17283638f2a 0x1e8c56b867b0b62 0x1e9c3f3868f0f3e)) (q (w 0x1ec3a487e1011e 0xb3c0848bd68737 0x1e7c044878f09e6 0x23c3d386690736) (w 0x1e5c03d87490fc2 0x13cc4c68e08811f 0x206c31c82688737 0xbc429381f50d7e)))) (q (q (q (w 0x42c0ad8f3514ce 0xbe422a84bf0d1e 0x2b5c2a586fb187a 0x1bec17c815700a6) (w 0x1d2425f807b0fc2 0xb92029c08f038a 0xdb4180408f8d22 0x16c441941c59b0a)) (q (w 0x3c420a88f303eb 0x42c1b1879e85e3 0xda180c61d0b06 0x66c0e1845d002e) (w 0x7d441a43638cd2 0xe7645b8dc706c6 0x18741c883bf0602 0xb9456b430181da))) (q (q (w 0xbc43d383010d22 0x1f84029807b0e92 0x10540ca81f485cb 0x26c3ca419581e2) (w 0x160c08580890f3e 0x2263d3861d0722 0x3ac167812d04dd 0xefc04488b7073a)) (q (w 0x2263d3861d0cd2 0x1e7c3ce82b906d5 0x26e02f8669015e 0x424167858b14d1) (w 0x26c45b80eb16c6 0x6543d3808900be 0x1ec3a487e105ca 0x1fb2044c0530cd2))))) (q (q (q (q (w 0xefc076808f06c6 0x84c2da84f30892 0x15e44028807101e 0x1ec3a480891016) (w 0x1d24029802100a6 0x24c3d340538f36 0x226107836080f7 0x23e107805901fd)) (q (w 0x1fe2049c783087d 0x8da04dc67b0cfe 0xac419a40eb8572 0x316c376815b0612) (w 0x2eec1f6854f0d56 0x1a3c37e82151992 0x1f843a4879515ae 0x2fdc3cf40ed80a6))) (q (q (w 0x3b6076879d0f2a 0x3fc0d08051030d 0xc42084c21502f6 0x56c370417b84da) (w 0x60457d8529085e 0x1e9c56b879f0dfa 0x6142a9817b0f3a 0xcbc1b4811d0d22)) (q (w 0x8643f082150dfa 0x55a076c05301da 0x3b4128804b000e 0x1bf430e8749077e) (w 0x1e3cd80530fc2 0x854147834b0211 0x1874027821b0dfa 0x289c07740ed877e)))) (q (q (q (w 0x238c3e286090c66 0x3b4077c2ed0dfa 0x1f8400382150436 0xa62003c74900a6) (w 0x11cc4a0800d02aa 0x24f41a783ed0366 0xab40b981790afe 0x11d4105800c80a7)) (q (w 0xea406a8a2b0b46 0x1e7406ac4bf1b76 0xccc01680070f9e 0x4261d08cf081db) (w 0x1fd20adc9b30ff9 0x5840ad89b3022e 0x3b40848ead02ee 0x2d4117415b800e))) (q (q (w 0x1bd415483ed1382 0x1e9c05ac6a51886 0x5e600386010d1a 0x1fd41b880ab131d) (w 0x20f20bdc6b30cd2 0x61611588170b86 0x21bc2d784ab19dd 0x5dc0408d230b4a)) (q (w 0x5e4164818502f6 0x3b4300868d02b6 0x7bc457415b800e 0x180434686f51ec6) (w 0x12a408c827082f3 0x19fc11984f31a6e 0x4240b089ad101e 0x200400380ed1d5a))))))) (q (q (q (q (q (q (w 0x4642e188088233 0x4660ad8801100e 0x1a344d980b50ff9 0x46465d817702c2) (w 0x2d600380ed0c02 0xb243ca87150f3d 0x5dc1df861d016a 0x3b408c86011976)) (q (w 0x20ca05ac797000e 0x1e9c40a81090b86 0x222a08cc00701a2 0x3b43cf8119022e) (w 0xae4670415b816a 0xd941f6850d16b6 0x1fcc62a8c57074a 0x374c18481791b66))) (q (q (w 0x1e9c41886f51aae 0x5ee003860101a2 0x1e7c08b824b0f41 0x2d4076815b02f6) (w 0x1af47a440b58f2e 0x152c624865706fa 0x9440adc0870df6 0x2d600380ed016a)) (q (w 0x1d42a78dd50a45 0x4845f881990f5a 0x197c13d40758df2 0xea43ca80ed852a) (w 0x2d403a87a68243 0x2d203ac8f1000e 0x2d42090c0070242 0x9d4138817b8222)))) (q (q (q (w 0x19fc27982ad02c2 0x1d409088f10466 0x1d63cf80070f9e 0x3ca090c0d10f39) (w 0xcbc14180ed0092 0xa5432f821902ee 0x3ce05a80070d8e 0x15c0c2c1f7034d)) (q (w 0xeb4307800d0d12 0x1d2c32f824710de 0x8640bb829501da 0x1c0798795065e) (w 0x1e72076c075016a 0x3b43cf80f397ee 0xaa4111407580ea 0x192a076c6010dfa))) (q (q (w 0x1adc2ae86990a52 0x10bc2e987a709e6 0x1e7c2cd862d1f72 0x1d410a86fd0c02) (w 0x1d605a8669000e 0x9440a180d50f9d 0x1c05a80750dfe 0x1e540da87a680eb)) (q (w 0x311c02940b580ea 0x3452029c68d0afe 0x8940c3c1770102 0x1d40038795047e) (w 0xdb407b40b5816a 0x3de2c885930ba6 0xd420cac57f0216 0x66662186f50442))))) (q (q (q (q (w 0x35740d9824104cd 0x15fc3eb810b06ba 0x330406d8ce2834f 0x24fc1f6838f0a9e) (w 0x15fc08585930d7a 0x131c1368a9b0d1a 0x1e9c0038075016a 0x14402b800c81b7)) (q (w 0x36c02988ee836b 0x14e3d387a5000e 0x1c06dc19511e1 0x1e7c02984f300ea) (w 0x18040cc87a680a7 0x80c2b141ef8d1a 0x37fc56a8c810a72 0x13cc0ca888a83eb))) (q (q (w 0x13cc03381f483ef 0x7dc1df87a110ce 0x187433481951606 0x1d43cb81ef09e6) (w 0x1e7c0038053016a 0x26ba090c12100a7 0x4540d2826b00a2 0xa2468a88f90296)) (q (w 0x1a3411f822502ee 0x36d4233803683df 0x4b4167836a806f 0x13cc06d41f586c6) (w 0x1e7c03a80070242 0x7e448a86b481b7 0x14a409483450e9e 0x4641108c490612)))) (q (q (q (w 0x201435286f51aae 0x1a3436b80d10f4e 0x1c06d805300ea 0x1244d788848233) (w 0xca468a8d2311f2 0x2a7411f822502ee 0x13cc0038075032a 0x311c03481b28093)) (q (w 0x42c245829906ba 0xb5c346857f0fae 0x7bc35087f280d3 0x14c03a80070092) (w 0x158a024c11901b6 0x4861e283c10e5a 0x206401b85851529 0x70c22e89830242))) (q (q (w 0x1e7433484f30cfe 0x7d201bc4f3032a 0xdc1df879d0cd2 0x187402980750092) (w 0x1e5c08c800701b6 0x26e413540378f3e 0x16442c98d5d080a 0x12610d857f0216)) (q (w 0x1d401b80539536 0x270407640db800e 0x46610a86fd0c02 0xdfc0e682430369) (w 0x16442c984050be2 0x1e8410d857f0216 0x1e940fe86b30b7e 0x1c03a803701b6)))))) (q (q (q (q (q (w 0x1e9c2178afa81b7 0x238c461859b023a 0x86c06d82150f3e 0x1d4003868d006e) (w 0x36e2a58d8a806f 0x9d418480c703d9 0x196c330816104e2 0x7c13481a30462)) (q (w 0x17c40e381cf071e 0x16442c98d5d080a 0x19fc003857f0216 0x7c06a8a9a803f) (w 0x152c06a80db016a 0x7e01b8075000e 0x7e00f8251006d 0x2d637d8b57073d))) (q (q (w 0x7640348197034d 0x1a6043868d1d5a 0x8bc08e81070395 0x18ac2e9802d04be) (w 0xabc15286fb08a2 0xa4443b8eab03a2 0x27044ae837d0c56 0x1a45d983ed08a2)) (q (w 0x1bec0ad80b50f4e 0x1a3400f8601010e 0x7e01b8075000e 0x9440a180d500a5) (w 0x1d401b801f0dfe 0xe12003c79b000e 0xc34265853909ee 0x33845f98563068e)))) (q (q (q (w 0x1c7200fc1290876 0x5405681410616 0xa9c24240038006 0x172c003401584aa) (w 0x28413940378f4a 0x1e8c2dd800680a7 0xb0434f82fa80d3 0x2862ea81b280eb)) (q (w 0x8ec18e83210e61 0x2d61208970815b 0xd1206ac12912c9 0x1f1c3d340db80be) (w 0x284c6ab881e820f 0x48600385cf006e 0xdc5ae8d571091 0x1e3a0a0c0070b8a))) (q (q (w 0x1e7c3d38b190e4a 0xc2401b879d0526 0x784427419581a2 0x16ec09081411a9e) (w 0x187436b8b35000e 0x353c41e4197806e 0x353c3fb41a3902e 0x37fc11385d08397)) (q (w 0xd1c166873516c2 0x72c3fc41298252 0xc5c09441cb8fde 0x4a63cf8195061a) (w 0x46c4048d4f1001 0x16ec2e785c50f46 0x65601b80070f2a 0x4440c041298252))))) (q (q (q (q (w 0x4a43ce85351432 0x1c3c31b41118f3e 0x442094c4f31a56 0x65c3ce41818626) (w 0x65e184818101a2 0x14c74f802f0009 0xcb2002c2330f56 0x6442e78715049a)) (q (w 0x1eac0b284a9000a 0x3a7c119807500a6 0x1fa4527400589e6 0x5c1fc402f89e6) (w 0x13cc1cd8d2b0c6e 0x3cbc5b08378802f 0xb6423287430246 0x13cc190817b015a))) (q (q (w 0x5c00282a10cfe 0x14e33485cf0b8a 0xb643b680a5005d 0x4c0c8402f8d0e) (w 0x440d640138032 0xbc0b18013090a 0x13cc00b82a100a6 0x17142e780050cd2)) (q (w 0x3ab465d8766800b 0x9d40b087a30c02 0x1aec323801182f6 0x19a433f84f3006e) (w 0xda009c0070b76 0x16ec33f84f30022 0x4c0e0863b000e 0xdc30e800509e6)))) (q (q (q (w 0x65c0c08111000e 0x163cf811101e6 0x180475583771301 0x284a008c4550df6) (w 0x56c3768b5d088a 0x1bec003868f0a96 0x2052009c037018a 0x173c00981b10022)) (q (w 0x4601b80070b76 0x161848005005a 0x4e0028c7f0f3d 0x5e75688e703d5) (w 0x667de81c10d6d 0x16ec0028c7f107d 0x353c0a0402f800e 0x207a029c0370242))) (q (q (w 0x212203acd4f0212 0x173c01b807502f2 0x982052c0070b8a 0xbc0d180a501aa) (w 0x173c2dd80370396 0xd12017c0070b8a 0x1fe40688117009a 0x16ec41a8b5d107e)) (q (w 0xdc1618340809b 0x2b600385c5000a 0x3443d3898b0fe5 0x1fcc0558f14818b) (w 0x31435980db0fea 0xdc017804d015a 0x3af2017c007000a 0x2ddc7458eab0846)))))))) (q (q (q (q (q (q (w 0x1fb43fb86fd166e 0x1c3434c8188809b 0xe5424e85290a62 0x202427981c31d16) (w 0x344026811b100e 0x1fda026c0f108c2 0xdbc40440ab802e 0x134055811b100e)) (q (w 0x17142e786690336 0x1e74230867d000e 0x1a401b861d032a 0x1e9a017c02f009b) (w 0x229440484df1f72 0x5840c68ead126e 0x1c2e280051286 0x4c017867f0cd2))) (q (q (w 0x3b2002c03700d2 0x353c1f088010bbe 0x173c01b87a10c02 0x3cc056c0070b8a) (w 0x4c0348005018b 0x16017826d0f3e 0x3409c80550efd 0x55c0258bb11bbe)) (q (w 0x1fe42a582f9097e 0x18740d88b5d1426 0x1bec00385cf0b76 0x3b82009c005006e) (w 0x21c05588151a5a 0x173c009860102b6 0xdc37d80070b8a 0x4e002802d0022)))) (q (q (q (w 0x56c017c0171065 0x44009826d00d2 0x1c2e28005005a 0x10c43394005806e) (w 0xcfc5b08563161e 0x1cdc3a9876d0252 0x13cc58187350d0e 0x5ec25440118cd2)) (q (w 0x81c0fd80108027 0x4633484f31642 0xb7a02ac1790f4d 0xfb40c585e3067e) (w 0x2c5c15483090a52 0x1bd46218d570332 0x2ae300868d03f2 0x166401b80a50395))) (q (q (w 0x29600385c50b9e 0xdc05280550fe5 0x1d4055884880ab 0x1664017810680eb) (w 0xc244a180ac805f 0x19fc017805300ea 0xdc068805504da 0x17142e780690cd2)) (q (w 0xbe0038005031e 0x171401b861d0021 0x1340178007000a 0x19fc0098942809b) (w 0x1341368011018a 0xdc30e802f09e6 0x140c785c500d2 0x1e8a002c79f000e))))) (q (q (q (q (w 0x1401b85bb02b6 0x1e6c0028251000e 0x21c53f83ec800b 0x327a003c6010df6) (w 0x1a3c5db8c4310f6 0x4e167817c8023 0x4a00fc2c9003d 0x71c0d04013825a)) (q (w 0x9240d9814f0b22 0x1b9414b800d185e 0x12e42d283b50c1e 0x30b44a180c702c2) (w 0xb8c33f846d0d1e 0xbe184857f000a 0x143f08b110f9d 0x1e5c00f87a4806f))) (q (q (w 0x23b45cd401f8f3e 0x12f415d80e111aa 0x19ac009404d8946 0x14c00185e680a7) (w 0x1e9a001c7971562 0x15600280370022 0x242c121891b16a9 0x160446a88c1009a)) (q (w 0x6c47b8c7b095e 0x44236868f097a 0x84c1c98dc680d3 0x441ab87490036) (w 0x1d600282dd006e 0x31c5cd86ab0d61 0x2c5443184af1b8e 0x1b843a484bd0036)))) (q (q (q (w 0x11b434780750dfa 0x1d601b80050136 0xdc03a80690e91 0x6dc0014069800a) (w 0x1d63ca8ab112ca 0x4642cc847b00ce 0x1a402a8005006e 0x5cc177870c8137)) (q (w 0x3ab42bf860b005e 0x1fb440085c31012 0xdc08c80110136 0x1e7c00280691622) (w 0x1f5c0b980a0805f 0x11b44458ead0afe 0x2c44017868f000a 0xbe002803700d2))) (q (q (w 0xb2441280bf068d 0x19c3cc843700d3 0x1414757409b80aa 0x9b43cb86fd04fa) (w 0x1a3c02a809b0cd6 0x1563cf802f006e 0x10bc2b184fb0f1d 0x28637e828a8137)) (q (w 0x47c3d3809b0f3d 0xe0c02b83df08b2 0x12bc6ef800d009a 0x1a3c02a84bd18f6) (w 0x1401b801108da 0x2043d34055805e 0x18040bb85a50b5e 0xdc008868f00aa)))))) (q (q (q (q (q (w 0x2c7a008c02f000a 0x23041c5826702a2 0xc141c48225047e 0x1a3c002802f0022) (w 0xa441aa4011806e 0xad430386e90d5a 0x1bec02084bb02b6 0x11b434780370022)) (q (w 0x7c3cc4011800a 0x1e642e78010803f 0x2c4400d8b5c805f 0x1401b8011005e) (w 0x1e5c029878e8023 0xde00d8f80805f 0x143d38bb70f9d 0x442a8854f07da))) (q (q (w 0x38ac3d24053877e 0x1d202ac79f0f2e 0x1e5c3cf80670b72 0x442a5805308f6) (w 0x1cc3194057800a 0x18c098803900f2 0x85421e878108a6 0x14a402240398dfa)) (q (w 0x153c1f6803912a6 0x14c00885290aa2 0x42022c0571e72 0x116022805781c6) (w 0x7e008854b003d 0x21c44ee816f18bd 0x49c3c080630112 0x31ac5f98219023a)))) (q (q (q (w 0x153c1f685291566 0x1e9401d80110aa2 0x114029801f065e 0x1e3a00fc3bf000a) (w 0x44294801f14ea 0x442a5879f00a6 0xee0f98748803f 0x222a031c06700d1)) (q (w 0x1e5a033c74901fa 0xfb41f7854b00c6 0x14c00885510a9e 0x2e2413e406380ae) (w 0x4640508057023a 0x9b400f8063042a 0x44294868f008a 0x14a402a401f80a6))) (q (q (w 0x19a022c0110a96 0x153c1f68045077e 0x11600280110aa2 0x157c27d80390f1d) (w 0x14a479c88e3023a 0x15442a783ed00a6 0x7c022821b0022 0x173c008854b0f3e)) (q (w 0x1e9c5748798803f 0x1ce421c820c8073 0xd0c18b8cb50e6e 0x2d044128435068e) (w 0xe43cb82270592 0xfbc29480050ac2 0x442a8854f07da 0x2a1c3ca4045803e))))) (q (q (q (w 0x23c41d4882c80a7 0xe400240558fc2 0x442a8854f07da 0xdec02a4039803e) (w 0xfb40028799097a 0x7c00885510a9e 0x14a02ac0390d66 0x1e3c04e80a105aa)) (q (w 0x16402684990276 0x3cfc26a83d510ee 0xdec22688630036 0x1bf410a8799097a) (w 0x11401c86b300aa 0x153c1f6854b000a 0xe600f80110aa2 0xe43cc8ae900fd))) (w 0x15442a783ed003e 0x1e62022c0050022 0x1400f8037806e 0x22c039008a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,3894532159742129513322549462007848),(2,2089172),(3,9408924972111030395086),(8,17114579159),(9,563013731605815325),(10,584376913825931430271773982740),(11,77077913371533558714646569),(12,563017031415988269),(13,132506520821961),(14,64986515060305552884154408),(15,17114521673),(16,123709421158601),(17,584371778990724007074964283556),(18,12953575607),(19,127008962437172),(20,5192923325414048123108663245578281),(21,9408924972110761763009),(22,15100207189),(23,864776898751504437),(24,16980287575),(25,2576153255001472644240422918848516),(26,2393576901411988894337161191063624),(27,132505445924905),(28,9408807804841627025440),(29,1017931726708990087),(31,69218973125758446107918388),(32,123709488275657),(33,572025875844210733),(34,9408807857071382241312),(36,594281042772628935630511308840),(37,1013416031312281672),(38,9408807868623234850973),(39,869295340913229876),(40,110510113611816),(44,110510650499112),(45,5192923329040936266926642786893864),(46,60452748093337568881442856),(47,100609676443681),(50,1139543211977056444),(53,139103321989175),(54,126457260245020),(55,1884233),(56,9372085506265330876488),(59,572024226576769071),(61,138548934778933),(62,7859182271294428389428),(64,12819292285),(66,1139534413735321653),(67,1148550411634614491),(69,8322211924),(70,8449478081103512387636),(71,7416460413525399052328),(73,702640714291093596),(74,1416267481563275576100336475891001785844072480),(75,123708011151414),(76,8449577176790337634356),(84,55531041890309),(87,1031427681042202664),(88,116556756394081),(89,117107988783156),(90,9076816018191838306356),(91,8043753310768690602117),(92,117108525670452),(93,117107988668468),(94,16174981223),(96,1013416031312281701),(97,8892371100951109099721),(101,8523224525002509697087),(102,85770296107070),(104,8322211925),(107,572010484829167648),(110,973058654090266867435919736872),(111,126457260539968),(114,116558701961237),(115,8522967770889374326806),(116,572013233607991349),(117,69217054195936639607873588),(119,631422265232636137881849954356),(122,16108011720),(123,8449626689443103211605),(124,9076694405056833142919),(125,9335137994716412035158),(127,828759099466383400),(128,9445881507353623863456),(130,572025878998425653),(133,125905154768936),(134,69827377766485),(138,609123627862609962203474067496),(149,292768063391244305),(151,139103723774005),(153,68010268676076049458667560),(159,125357748912192),(161,77380661380308377942892584),(163,963886877013344311),(165,95118829191208),(166,571997214042835696264117919784),(167,125905692565544),(168,90718635196456),(169,828752501322965044),(170,125905155432488),(172,125905155432500),(174,125357748617244),(175,1026915284114505781),(182,9335183037310157906092),(183,100617059360808),(184,96218475716648),(185,127005338427432),(186,100616522227752),(187,127005875298344),(191,42540184497829305440448280950574653480),(193,819750800901324841),(194,7121271969902220083240),(195,8523224525002509361192),(197,292188910518474554870438731817),(201,97317987590184),(205,504453191883726920),(206,8892199938872541511720),(207,6789194543930004275240),(208,828759099600830504),(210,828753601908244520),(211,4990069519421162123987203521937448),(212,572025878663061551),(213,220455974060076),(215,1013427027636887699),(218,110510717607976),(220,8523620417),(221,269901155030468521481835331633),(223,572025875709927444),(226,8449347444823514849340),(228,563013729055580180),(233,563009333559205917),(235,1148557009375469783),(237,4686036000755103023157),(238,959372835784204340),(241,34088551882759),(242,69219305198679719050182709),(243,76473450434696950452895920),(248,16107626548),(249,1040455773166428295),(255,132503030833192),(256,562985690569449504),(258,106114751782952),(260,972891882211803271),(264,132503030849576),(266,132504104607784),(267,1153060607526183069),(268,106115288719400),(269,106115287646248),(270,132503030603816),(271,77077913371533560258298049),(274,101717106917416),(276,1031448572635545640),(277,37782510914149167508398120),(278,8449626707035758698537),(284,2576175540341027697636788979294230),(286,8892371093252916764838),(287,12282388532),(288,12550823988),(289,12013690932),(290,8892362086603686486152),(295,32988905898004),(296,15101247573),(297,7932955736791659372584),(299,5192923329040936284947638702899240),(300,16175120597),(301,8523364137141049639047),(302,103916265185332),(305,846777896962129972),(306,846777896961998900),(307,828760198978109492),(308,846774597487591476),(309,846777896022474804),(315,33854018585813373099032620),(316,72846303851792363083071528),(317,1040455772025577512),(319,17046446145),(320,1139534415144861769),(327,77378373754336014173110312),(328,132503634845736),(330,9408879915220948369448),(333,103914653884478),(334,1013427027636887685),(341,77380144799410672119767247),(345,76473450452709699157786676),(347,628946084029577262529404018834),(357,110621398472192531379150926),(363,9408924972109150609448),(365,37479061866046405432614940),(368,9408970011955728621740),(369,1040457422299242536),(371,139100906020916),(372,544758907139085328025107210293),(373,106115557072948),(374,106115556941876),(377,9335137992516717682876),(379,8892159400976323084328),(382,139653413404798),(383,8449437548705657290792),(385,77078282130749906077515828),(387,7969930299079092641925),(403,8523224525002375233576),(405,140200686117036),(408,33853944789828779494457388),(411,2072790),(412,3579051189256885346324),(413,139650796011693),(420,1842040971433844782),(422,100061397131317),(423,1139536614974136360),(425,77379554463061319026475165),(428,1130522268155822230),(429,77380587593332083373277377),(430,9076883578784056729640),(441,76775645023141755612676297),(442,15436906696),(446,77380661425349872177651920),(451,1031444175731146949),(452,968374534258720808),(454,1085494519158644776),(459,8523220012053610373207),(460,463918595274448951),(464,76473450461726246140805320),(471,123708011151415),(475,16980295892),(481,4686036001306805198930),(484,105561640116311),(496,4888650045273899197649841059971124),(500,88517196308560),(505,53332622811168),(506,1085494518219399334),(517,77077913344508114606137545),(524,4685968447310448222249),(545,534852968530387177593239650436),(557,562985691710398481),(561,77380587521266241588404369),(564,454896551404675113),(565,14757823148216879308818),(571,8707894651365021622478),(572,4685936901221664596009),(578,50583239688212),(581,1085494519158907081),(587,8449599694788474675347),(595,9076811512392852299977),(600,999917878962077846),(614,454892702778236933),(622,571995401465826033167269027893),(624,38388006963242141405921340),(629,572010485097168925),(631,68916926151808524284928198),(632,986407079945412756),(636,436891499951816733),(649,9298167940976811319452),(658,8523332621290378952839),(671,1031448024424554697),(682,130857387475110),(694,1013428127551529143),(700,1139528367697559616),(707,139103053717710),(710,1139527816062410804),(717,9408924972109620846768),(736,1867879),(764,1026935627428962436),(767,139654084493438),(773,1085494519158989007),(776,4612235521357964099629),(780,572025877991931983),(784,68010121106628711629783175),(787,4990007617582904262690735348285575),(798,69826371108926),(799,69219305198682468769243342),(819,16913301621),(822,436900846203641888),(837,1031441425005322292),(858,77380144767876677628199038),(866,8892371098751414640836),(879,9335115471767049961629),(900,68726725238869),(905,218254266122244),(909,9335137994714801250492),(913,3252517),(915,30829748429675369062522886),(916,4612235521360111845453),(917,131954818383900),(919,7933059331129169125523),(920,217707194990636),(921,222657145061452),(922,222105241501740),(925,14647120165776485146642),(927,454899300049461268),(928,1035927981531652233),(932,1884360),(934,218259904036963),(939,101709120962600),(942,1013428127953821748),(944,959377234770149510),(945,8523409190181431484552),(946,1139543211641413806),(949,250081419315593285390900969476),(951,9335137992517187469517),(952,9335137999664482885840),(954,981901830581199045),(957,10469515297),(965,562980193548083220),(994,106115557081140),(997,1638513),(999,1966280),(1000,14295203927),(1003,1085494519158644788),(1007,9445746393866841956512),(1008,1966310),(1011,1884273),(1023,680113370640605237),(1038,572022027553513510),(1059,702630267856805917),(1071,572025880072405054),(1078,69827377766455),(1079,130857387319462),(1083,1135037413527888044),(1087,563003285574426644),(1088,846777894210412596),(1089,572025879938170940),(1090,828760199582089268),(1092,139100905914420),(1093,1867976),(1095,9076626847213594787892),(1096,9445872500154771898583),(1101,101709120978984),(1102,8338387735762541396008),(1104,8523368657784919367830),(1106,30240126828564),(1107,1022420481855488052),(1109,9335025395928627650612),(1112,1139516820879081524),(1113,9335115464072481964189),(1114,4624934147632914851794180778467380),(1116,69827377872958),(1117,1112492474402766900),(1119,7859141735599918260276),(1120,117107988676660),(1123,1130473333377974334),(1124,3320765255823988736044),(1127,846777895552704564),(1128,959370087072161844),(1130,968384434159108228),(1132,9445872513898734166068),(1139,1148550411634647175),(1142,7969952819276588228755),(1143,1867889),(1144,1966308),(1147,968391031362986036),(1149,138544975421525),(1150,572022030372397118),(1153,138553901777020),(1159,9335137994716411568180),(1161,8523538487),(1162,1153060607525888052),(1166,7969952819276588228756),(1167,571992890495352870),(1169,1153060607123234868),(1171,33854018585810625662386222),(1172,69823350833184),(1176,15053106167432971141196),(1177,9298240002969432588484),(1178,6936804524215376068660),(1179,522450545815232548),(1183,1139536614974398628),(1186,571992890495377446),(1187,139100905914525),(1188,9224412492627606724791),(1191,69827377856604),(1192,1112492474402897972),(1197,572025878662881333),(1199,106115287662644),(1203,85767611654165),(1204,9445602263833815408807),(1205,81922609283100),(1206,9445602263833211363488),(1207,631425591254550762235765325996),(1211,563017029335531597),(1212,1040457422299799716),(1216,9408924972110761762992),(1219,1031448572971753524),(1226,30829305680793252013326340),(1227,139095066730549),(1229,9445872508950931685428),(1231,990910679572701236),(1235,68725181423645),(1237,9224480046622218576019),(1239,117657878831238),(1247,69827377684545),(1250,562985691710398512),(1251,972894630654926900),(1259,972895730301067411),(1260,68010194790013415992754316),(1262,106115557081245),(1269,69827377684535),(1273,1139543212379906212),(1280,69827377725500),(1283,69827377741886),(1298,1787975784867209222),(1308,572019281996030007),(1323,572013781216305193),(1330,72846304040972138493051015),(1337,69825297047574),(1346,9298240002969432629444),(1347,32989040254996),(1351,69823350931488),(1356,139653279187070),(1357,16107995336),(1359,125358554284116),(1369,121510330744989),(1370,9445818456958974992544),(1377,572025878662610973),(1387,1884388),(1392,69826371133495),(1396,1139528917520589001),(1402,69826907979835),(1403,69826908004411),(1410,563013731270221853),(1411,572024230804594735),(1423,118209782145156),(1432,33853944789819433645621292),(1443,1040449725718405270),(1455,33853944789827131569438764),(1464,7969961829224622252167),(1467,1148550411634450625),(1471,68916741670855888258367620),(1472,454893802491289620),(1473,9445872508951535780027),(1477,1824027674583752780),(1479,8523287566048020906046),(1481,631424986976031819071848169606),(1485,981902929958609095),(1492,68916741666351189388239046),(1497,9408974517204422500559),(1503,1067478469435760772),(1504,53331616145440),(1508,563017030878896181),(1510,123709890928846),(1519,77077913371533560258347208),(1520,9335178533710866424028),(1524,69827377872951),(1527,69827377766429),(1529,508960090515644448),(1535,572019281593180189),(1537,103912372674652),(1541,69826371133505),(1544,9076770979996407218326),(1555,9445818463006959935664),(1558,34088551882774),(1572,9445881521099398504670),(1575,69823350775825),(1577,4279937389316521828372),(1589,117108525670534),(1592,972894631594926228),(1593,1884201),(1595,572025878461554743),(1605,123710025162956),(1606,4686035998007800373303),(1611,69827377856572),(1622,10134659209),(1625,100064081977431),(1637,129757876101316),(1643,67405584369311056089612424),(1651,8892344072204908527752),(1674,8523251547150365376678),(1681,1148550411634393254),(1686,123709689569481),(1700,53332622876701),(1701,69825498677277),(1702,69825498619933),(1706,1031442526463664276),(1710,8449626715836416032917),(1727,1139543211977056432),(1728,1139534415213011092),(1729,1139543210634780829),(1745,139103322218702),(1748,66498779337646440900501652),(1755,77380144799411770892746909),(1756,1139534415213011140),(1757,1040455223679312073),(1761,1022438075987951764),(1764,69825498456124),(1770,139103053660317),(1772,1148524020670062645),(1773,1966183),(1777,8523287566048020930615),(1782,9445800424966601416864),(1784,454899300049502253),(1794,1108016365720846375),(1798,1108016365720846471),(1808,69823350833181),(1809,69823350931504),(1811,4686004471159463534630),(1812,1139534415213011077),(1838,77380144857966263972266129),(1841,53332152950839),(1849,563013732344012859),(1851,3726535066004918345748),(1852,666600918867165236),(1854,9335137994716411928752),(1861,1148550411634647238),(1863,1783486479226732583),(1877,9445881521099398504638),(1878,1148550411634647206),(1885,1157565304919687264),(1887,1135037413527691436),(1912,9076820505846466666662),(1938,37782363340203724858834988),(1939,12483657775),(1947,135805055565988),(1948,1966153),(1949,1076477972109123721),(1952,85770296336469),(1954,9335137994716412084388),(1960,125909249589285),(1967,1085494517682479270),(1970,9445818460256972906672),(1979,9445818447062430515375),(1984,1867817),(1985,139101174472756),(1987,1966121),(2011,69827377872990),(2013,572008833883758630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2724268 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x172c3d18b770f49 0xfb401c80450b76 0xe600885510a9e 0x1cbc05b84431821) (w 0x1e043c7844f009a 0x49c09184bd06f6 0x1a3c00280390f32 0x442a8854f07da)) (q (w 0x144c3134039803e 0x124405c88c111aa 0x2ba41bd8c71138e 0xe43cc84bd11ee) (w 0x152c002846d0d1e 0x442a8854f07da 0x5dc691401f803e 0x152c00f879e8073))) (q (q (w 0x7e3d480118022 0x11645282db150d 0x13600881b9105d 0x682029c1b9003d) (w 0x5dc1938055803a 0x1f3c3a48253042a 0x226c3cb8795004a 0xd7436f405780a6)) (q (w 0x18e1d085dd069e 0x19e2ee834f0dbd 0x1a4c2bf806310ad 0xbf42ff8a990456) (w 0x18e0dc80570022 0x203a033cdd500cd 0xd74305806710da 0x17242bf8693101a)))) (q (q (q (w 0x7c400813f01be 0x3eea031c05700c6 0x2b8419285f51c0a 0x1a62bf80678a76) (w 0x1ce07a8a9b0d26 0x222c3d3870306b5 0x18c039874910da 0x3d42031c057003e)) (q (w 0x29c24288a506da 0x2a6c395857f09ea 0x1774481407381ea 0x13d405389a7002a) (w 0x56335837500da 0x540348d4d02b9 0x1a4c00f823300e6 0x8cc0318073002a))) (q (q (w 0x1540ce401580ae 0x1344018219042a 0x1362bf817703e6 0x15fc02680670fe1) (w 0x16e441588290d26 0x20bc4098a9f0b92 0x1e9a00ac011002a 0x8c2cb404d821a)) (q (w 0x8e0ff85e1029e 0x1562ee848b1165 0x1dbc44882ab07d9 0xba424940578e02) (w 0x19e47d879a80c7 0x1a62a285490c7d 0x1cc2036cf410f35 0x15a039c2c105a6))))) (q (q (q (q (w 0x15e25d851100d2 0x22446bf8b9b03cd 0x1c4a034c4bf0e02 0x1e3a03ac0cf0192) (w 0x3fa03cc0e518a6 0x1e3a03fc1a10e82 0x532044c0e51cee 0xa541238219036a)) (q (w 0x5dc778827a8137 0x2e4a050c6950432 0x169443780f90cae 0x19746d48dc2814b) (w 0x18040bb8d230b4a 0x6c3d040a78d22 0x8241de40ab8f32 0x21b43ca40ad87aa))) (q (q (w 0xc7c08782a2816f 0x19e4160823515ea 0xebc04b40bf8d36 0x7cc32f825a812f) (w 0x8640ce81a1003a 0xa4200ec177042a 0x17e45f086350d52 0x14447148057177e)) (q (w 0xefc14087011b72 0x1c041d0825680af 0x33e0bb8396818b 0x1cec23583e30595) (w 0x22e413b885e81ab 0xe6052803881b7 0x29638381351569 0x13ac5c5866d0e65)))) (q (q (q (w 0x11439a812309f2 0x5841fa83ec808b 0x1d94138851b0a12 0x11206fc1d50646) (w 0x8cc3d380df15ee 0x443d486790f2a 0x21b479c8797003a 0x743ca80110f52)) (q (w 0x3ce43d1879d0f2e 0x2943c5878e808b 0x1e54022879f012e 0x1e8c3ce8797003a) (w 0xc2406d40459e72 0x1ec03b813506ce 0x21438381c90d36 0x1e6c00a879f012e))) (q (q (w 0x85430e83bf008a 0x19ac3ca8a870572 0x7400887a90cf2 0x3ce43d1879d0f2e) (w 0x4393881c808b 0x1dc03987230292 0x2a1c3d381c90d36 0x19ac452813d13e6)) (q (w 0x1ea433c87a31e72 0x63ca879d0022 0x1ce54381bd1149 0x1ee09e89f30f4d) (w 0x743ca80730089 0x1e743d18f390f2e 0x14e029879e808b 0x1ce00881050f51)))))) (q (q (q (q (q (w 0x6cc00684751291 0x27cc1a7815502da 0x401d80730f4e 0x222c2bf835d0b86) (w 0x1a4c79c83bf008a 0x1e82000c7a30f3a 0x1cfc12781bf00f6 0x11400082c51e72)) (q (w 0x1e7400887a90f46 0x11dc28487648003 0x182c2bf85dd06ba 0xee381835b0d26) (w 0x1d34326808301a9 0x6cc14f87310356 0x1874335847b071a 0xa7c13b40458cf2))) (q (q (w 0xc240d988b910be 0x2774383817f0046 0x11400a80e50f3e 0x19ac03b80dd0ee6) (w 0x433c861d077e 0xd7400e87950466 0x1e9c34d86930afe 0x1ea479c87a30076)) (q (w 0x222c2e1879d0022 0x1e9a011c797077e 0x8c445803b0086 0xefc3cb801d0f2a) (w 0x443d487a31e72 0x6e43cf40238f3a 0x1e7400887a91b02 0x60118001013a)))) (q (q (q (w 0x400a80c50f3d 0x222c3ce87a31e72 0xcc45e44001877e 0x28040ed8319061e) (w 0x43d3869b0592 0x8c79c85c30c3a 0x63ce80110f52 0x1e7c3d380570189)) (q (w 0xb1418d8dc903b6 0x1ea4011888b0002 0x3ce41df879d0022 0x3cec43740018f46) (w 0x941938d150142 0x8543ca889b02ee 0x1e8c24d80e90f2e 0x5600083bf1e72))) (q (q (w 0x10bc6f683e90f3d 0x3764316896f0286 0x180410f86fd0b36 0x126c3cb8215132e) (w 0x41df8f390f46 0x8c00a87a88047 0x265c4df87a6802b 0xe2011c001002a)) (q (w 0x180434681770102 0x5401187a9069a 0x424d89970f4e 0x16e479c83bf0f46) (w 0x332c6d180288003 0x182c2bf89f30bba 0xc6c27040158e02 0x62e780008047))))) (q (q (q (q (w 0xa617184970019 0xe641b801110a9 0x13740b08529171d 0x29a01dc315128a) (w 0x3d7c16b8ab318d6 0x182c02a404382ee 0x156002882e808b 0x1dd202bc4f71261)) (q (w 0x2f32039c0ad0a8e 0x1de00d840b1766 0x25e42bf83070459 0x19ac036888280f7) (w 0x4401187a88107 0x91464540238b62 0x21625f80590266 0x1e84042845b0f01))) (q (q (w 0x1e94041831b0046 0x1ea400087990082 0x1f7c1a940238022 0x1e5c042c707026a) (w 0x443d480830046 0x1e9422a84bf0082 0x1e3a011c0010f32 0xb2416a8797010a)) (q (w 0x1e6425f84550046 0x1ea2011c7a50002 0x8c3cf801112b6 0x1ea400e80b68107) (w 0x6c56b879f0022 0x8c3d280010f32 0x1ea405880830f2e 0x1e74011879f0022)))) (q (q (q (w 0x1ea47118796803b 0x1941f640238022 0x224428c89470556 0xb1c01140658e02) (w 0x7e410880650f1e 0x25c25f80690f2e 0x8e3d380010f32 0x1963cd80e50671)) (q (w 0x1e7c0088dc90f51 0x1e743d2801d0046 0x3d942c3806280d3 0x43cc84bd168e) (w 0x2bdc3b5406388da 0x27c0b4816b126e 0x1e8c5438fbb0146 0x35243cd80ab00c6))) (q (q (w 0x19e4000866b0f1e 0x443d483250a76 0x1d947bb83ec8107 0x360c381851f042e) (w 0x28940a28e8e810b 0x2a1c49b8af715c2 0x2143cd8fbb03c6 0x20c17a871b0f42)) (q (w 0x1c0c3ca853b064a 0x1a43cb821500e2 0x443d486790cd6 0x1e7c3d380010f32) (w 0x1e743d2801d0046 0x133403a873080d3 0x1e8c7dd8169185a 0xc946a4879b00c6))))))) (q (q (q (q (q (q (w 0x1e543d082330a76 0x85403887030e36 0xafc16382d10f2e 0x1ea400087990f1e) (w 0x8c3cf87a70022 0xae43ce87a5003a 0x8c029406380d2 0x77c2d8899480a7)) (q (w 0x30b40548ae10192 0x1e6c1928fbb03c6 0x1c6c04287950f42 0x14c3cb821500e2) (w 0x1a415c80630a76 0x743d380230f3e 0x1ea400087990f4a 0x1e3a00ec79d0022))) (q (q (w 0x1ffc3ca402380ca 0x6d423a89d71142 0x36ec1d48d2d0ec6 0x12fc00887a90cf2) (w 0x1f843ce80010f32 0x32a029c01d0c3a 0x17d4605863d1136 0x22740bb865f0aaa)) (q (w 0x14c3cf853b0f2a 0xea42cc80110f52 0x18e00087990f3a 0xc947dd81611bc5) (w 0x43cc83a900c6 0x1ea4029879f0a76 0x18743f0879d0022 0x29943b0401d803a)))) (q (q (q (w 0x14e26081b519ce 0x18402c815f04f1 0x4943bd81030f02 0x2f344d78091023a) (w 0xa3418d82c90686 0x20412387971ebe 0x1e54025869502ee 0x14c004800b13d6)) (q (w 0x1e643cf80210036 0x1e9c30e849b0002 0x39a004c01d025e 0x14cc067879501a6) (w 0x4e2004c01d0012 0xfb4080821d11da 0x260426080531766 0x6c04386fb0056))) (q (q (w 0x26c021802e8017 0x2c3cf801b0f4e 0x43cc812f000a 0x37c4001402b803a) (w 0x1ad2001c2330f2e 0x37645bb8eab0d56 0x1e5400186fd042a 0x2ac005879f0056)) (q (w 0x243d4800508f6 0x742cc812f0f4e 0xf22001c0010f32 0xb404580010096) (w 0xb4045861d1966 0x2ecc03940098f3e 0x6c00487a900ee 0x8422a84c10062))))) (q (q (q (q (w 0x1e6400e849b0f3e 0x962004c0030002 0x11841e1402b8006 0xac3cd402f81a2) (w 0xc3d18533005e 0x12004c01d0012 0x1e8c00487a9017a 0xa40f240038006)) (q (w 0x24cc696850f0412 0x13042bf83810a7e 0x7424d80210062 0xc47880010f32) (w 0x26001879f0fc2 0x1e3c01480510a49 0x2a142e9840903a6 0x15fc1c0858f1266))) (q (q (w 0x1e6435980090006 0xc47840298002 0x4343d440298052 0x2401480050f36) (w 0x22a001c0030fc2 0x74001800981a2 0x13b42a181ba8007 0x281c4e280bf07f6)) (q (w 0xc6c5478c971402 0x1e6c00182c90b8a 0x1ea400087990082 0x313c3c0401d8022) (w 0x104001808908c6 0x1ea40008799097e 0x7a430d40298022 0x5473e87710ada)))) (q (q (q (w 0x1e9c38080290f42 0x12c22a8797003a 0xc00087990f4a 0x1e7c00185cb0022) (w 0x101c4ec8796802b 0xae45d4803b09de 0xea4362809d12ce 0x16cc3d18b8108d2)) (q (w 0x1e6c25f80030f42 0x115400887a90082 0x1e8a00ec0010f32 0x1e6400e80c314ae) (w 0x443d480030002 0xadc23a84a6803b 0xa625f869306e6 0x543ca801d1f0d))) (q (q (w 0xa00ac79f0006 0x1e6400a8021006e 0x1ea00ec79f0002 0x1e8429f8d2d0702) (w 0x8400184c10b8a 0x1e7c0008799002a 0x1e8c00e8dda802b 0x3e040014015802a)) (q (w 0x862e28002803b 0x1c4015c1b90f2d 0x6c058402f8002 0x1e940008799003a) (w 0x1e7400887a9002a 0x1ea40178014806f 0xdc3d3879d0022 0x1e8c15c8044805f)))))) (q (q (q (q (q (w 0x1e418a84790316 0xc00087990036 0x19ac00887a90cf2 0xae417a80228077) (w 0x1e5401d87970e36 0x6c01b87a7005e 0x43cc879d003a 0xd200dc7a5002a)) (q (w 0x1a6c2dd861912ee 0x1ea40cd84610a66 0x8405580050f36 0x1e9400d867d0012) (w 0x172c00a80030002 0xdf462440018006 0x1bec00384470a9a 0x1e00080b48007))) (q (q (w 0xd7411483870366 0x1a4c2bf87d70c16 0x54c00640158002 0xeac02883da8037) (w 0x41c08099097a 0x7400a8748803b 0x743e780310f3a 0x863d380310f3a)) (q (w 0x42c1c08f370229 0x40578225047e 0xbe51c87a28047 0x1e943cf80b3056e) (w 0x2ac0208d55097a 0x442c187a90f32 0x12f45b840358002 0x11b43cc87950132)))) (q (q (q (w 0xd62e780350002 0x1e9c018879d0042 0x40858f448043 0x41738b82806f) (w 0x1e7c3ae80cc8077 0x6e4000879d0042 0x82020c797062a 0x4dc02e404397de)) (q (w 0x1a2c0d0807f01fe 0x5410a8707156a 0x410d801d0216 0x1e3c021879f0f9e) (w 0x74020821b00fa 0x4085826d0f3a 0x34b401f40159226 0x41c0853f0982))) (q (q (w 0x27ac01a879c803b 0x6a00ac021002a 0x68407f803d1182 0x408582150d16) (w 0x1adc1a480568037 0x75431785d30d72 0x2e4c0c1869905c2 0x1a34300840f083a)) (q (w 0x3a2c75688e7002e 0x5e00087d717be 0x23c3c784fb0125 0x398c3cb875700fa) (w 0x160c3cc80ab0f4a 0xd6000810b0042 0x443ce8e630f3d 0x1f3a01fc0150f52))))) (q (q (q (q (w 0x6e3cb87570036 0x1e7c01a83bf007e 0x543d480110f3a 0x743cc40358002) (w 0xc1cc87a2803b 0x1f3c008879d003a 0x6c3d4801d077e 0x5401a801d077e)) (q (w 0x2ac7c3401b8002 0x1e5a01ac01b0b06 0x16f43d1821f002e 0x1ea4008866504da) (w 0x17343d24017877e 0x843cf8035002e 0x7200ac01b002a 0x5600d80150b9e))) (q (q (w 0x1e3c00888470f39 0x90c0598266802f 0x410d807c8037 0x6e000801a803b) (w 0x1e6446081750045 0x43ca822505fe 0x1e5401387488043 0x860008021077e)) (q (w 0x1e52011c02b0f3d 0x2ac0f8402b802a 0x8201ac0010b06 0x5401580350b9e) (w 0x714075894e802b 0xae002827e8043 0xaa010c0010041 0xacc3cb402b802a)))) (q (q (q (w 0xae401e8934806b 0x85450080ff0342 0x42c3d380670f2e 0xd400080150eae) (w 0x1ea4000810b002a 0x1e9a01ac015000a 0x5400287a90162 0x1e5c7c1871a807b)) (q (w 0x1e6201ec001007a 0xd601a803d0b9e 0x69201ec86d0f4d 0x6d400681b302e2) (w 0x90c120834f130e 0xf47c18263114e 0xba01fc0010216 0x1e543ab803f0092))) (q (q (w 0xd43d280050f52 0x400a802b0f2e 0xac01a87a50b96 0x233c440800c8057) (w 0x3572017c00105da 0x229c07f802f00a2 0xbb410a821b04d6 0xbe000810b002a)) (q (w 0x16a01ac0150f35 0x1c0401b8da3088e 0xde000802b0f3e 0x99201fc00104cd) (w 0x417540418002 0x11600082688087 0x2e2024c00104d5 0x4059404b8002)))))))) (q (q (q (q (q (q (q (w 0x166000825c80af 0x90a02dc0010175 0x411f405d8002 0x18e000815880c3) (w 0x1d5a032c0011f05 0x43e240678002 0x1c6000888480d3 0x223a039c0011111)) (q (w 0x445540758002 0x1e6000830280ef 0x22d203dc0011161 0x445f407d8002) (w 0x21600088d88107 0x243a043c00111ed 0x448a40898002 0x23e00089228117))) (q (q (w 0x257a048c00112a1 0x473c40938002 0x26e000896a8133 0x266a04fc0011175) (w 0x43ae40a18002 0x296000899e8147 0x2302053c00111a1 0x401340a98002)) (q (w 0x2ae00083e0804f 0x1f5a027c001009d 0x40ee40ad8002 0x2ce000858c8163) (w 0x23205ac00105d9 0x4114408d8002 0x2e6000810a816f 0xca05dc0010435)))) (q (q (q (w 0x40a840338002 0x17e000805e817b 0x52a05fc0010449 0x405740c58002) (w 0x32600082fe815f 0x3ba065c001051d 0x417b40cf8002 0x356000838881a7)) (q (w 0x1e92000c001034d 0x1e7a01bc7a7006e 0x2263d3802b0112 0x38843c081f91cb9) (w 0xc5420c85f50256 0x1e3c04b87010f2e 0xac2ee80890f3e 0xde3d280370f4e))) (q (q (w 0x1e7c1db81d70f51 0xdc3d3802b002a 0xd406880370072 0x3c945af8e72806f) (w 0x184401084fd09da 0x160c45c85fd0bf6 0x143d4869b0cde 0x1ea405c8315002a)) (q (w 0xd401b8015000a 0x1b460189688043 0x85401781a100fe 0x843cb80670e0e) (w 0x166400a80050f52 0xac01b879f0172 0x3c9a010c7a50b76 0xac3cf402f800e))))) (q (q (q (q (w 0x2ac30281b28057 0xec3d18015015a 0x3442ee870101f6 0xb3413b40378f4e) (w 0x138450388b9057a 0x13f401788c88073 0x253c3848e7307da 0x31dc2e985df0836)) (q (w 0x22e42fa80ab0c22 0x15fc3378015062a 0x1a4c305869b015a 0x540338000805f) (w 0x38344b681828003 0x36dc1f6403b8b4a 0x3edc0d98529000e 0x2d401d85f50c0a))) (q (q (w 0x1e3838693026a 0xfbc45c83231661 0x332c055838f0bea 0x3dc00c85d300c6) (w 0x1e3c0368b05129e 0xbc3cb8001000e 0x1a6c061860b0d26 0xc01687a90f3a)) (q (w 0x19bc3d1857f015a 0xd400a8583006e 0x1e543d2802b0042 0xe05a80408003) (w 0x112003c7e70001 0x5cc48f80730462 0xcc2fa85a502c2 0xdb41c78797001e)))) (q (q (q (w 0xa405b8d5d127e 0x54003857f0d26 0x2e436b80010c3a 0x19a401587a700d6) (w 0x1e8c2fb8be9006a 0xa43e540078002 0x1b5c000861d000e 0x172c00040078056)) (q (w 0x540a34001800e 0x6000802b04a2 0x54003c0050f51 0x452000c7950002) (w 0xd4068879d0d2e 0x1843d3807302de 0x405780bf0172 0x544418006801f))) (q (q (w 0x13fc00080af0572 0x2fc06480d50136 0x3c01a866f0002 0x1e7c06b8006801f) (w 0x3c3ce8015005a 0x66000805f006a 0x1e5c3d185b9009d 0x8600c8001004e)) (q (w 0x400a807b0af1 0xa600780190172 0x5bc0cf8cad0119 0x544018069040a) (w 0x2fc06480af0172 0x20fa00ac0190002 0x9c3ce85b510fe 0x405f80c9013a)))))) (q (q (q (q (q (w 0x3c01487a70042 0x540078251002a 0x3c0138c72801f 0x2f401f40018002) (w 0xf43ca400f80b6 0x5605d80b10166 0x21436987030bdd 0x161a00cc00100ca)) (q (w 0x31400c848f19ae 0x12c41ac809f0122 0x29c46a81b51822 0x8604380bb00ca) (w 0x62013c0bb0309 0x14ec33c84e5118e 0x84023855f004e 0x12f457481b5001a))) (q (q (w 0x2ec03280a7010e 0x48c3ca83250a76 0x21200cc0150f1e 0x1b746a5869909ca) (w 0x1e645f987a50e06 0x14ec19281230032 0x1e5400a878f0cf2 0x3405e80488033)) (q (w 0x62010c0a70152 0x1e9c032802101aa 0x543c78bef0176 0xa00ac0230f36) (w 0x543cf40038096 0xd7c25e807c802b 0x2cc04780770a3e 0xf400080b508da)))) (q (q (q (w 0x2f0449340198f1e 0x2d1c3cc83f317fe 0x31c0b381630f46 0x2b8453988fd1c4e) (w 0x19e429d8123064a 0x26200cc0230032 0x48c06c80a91586 0x9405882870f1e)) (q (w 0x1e5404980610d2e 0x8c19e879b0032 0xfb200ac79f002a 0x1c0c6c18f650116) (w 0x1e3c4788ad7042a 0x14ec6a4804d0002 0x8f200cc0011116 0x6400a402582e6))) (q (q (w 0x3e0200ac79f0046 0x1e7400a80198002 0x52011c913002b 0x42e040278012) (w 0x2fc04082848053 0x1e540bb869500c2 0x8c01380290f46 0xae3e88014804f)) (q (w 0x34401581b91005 0x32343ca402b802a 0x1a0c1008094805f 0x199434d87290352) (w 0x17c01740338a66 0x9c3cb80150066 0x19845bf40158056 0x1e542e1804e804f))))) (q (q (q (q (w 0x9a015c0010f42 0x740258003017a 0xaa001c0010176 0x1e8200ac0150046) (w 0x8e2df801d8002 0xbca00ac79f002a 0x2ad2013cd8100b2 0x1c0419b82f30536)) (q (w 0x28c3ce402b8f4a 0xbc18a80cc805f 0xc5401587a7002a 0x2c7c03a402b802a) (w 0x38a401387950d2e 0x1e9438080a10f3a 0x332013c7a70a22 0x1e7400a80a30636))) (q (q (w 0x9e00a802b004e 0xea401284ef0141 0x2b5c38084bf08aa 0x9c00a87a51116) (w 0x742e280010f4e 0x16c401c40258f3a 0x19e418d8929160e 0x17c013c01d0d36)) (q (w 0x44c2d882388057 0x19e400e8c77004e 0x1e52017c025004f 0x96012802f0056) (w 0xae021833b0195 0x2b5c6138ebf0d89 0x1b5c10a802b1116 0x5404b86b30e0e)))) (q (q (q (w 0x1e942e2800104da 0x74012879d0f2e 0xac06087948057 0x9400e80150f2e) (w 0x2fc0138794803b 0x9600e800900ce 0x180c7af81930c5d 0x6c0388bcd10ee)) (q (w 0x14c02e8057014a 0x2b5c35984550982 0xb4004879b1116 0x7400a80250002) (w 0x447787a50032 0x2400f879c8013 0x663d38031002b 0x1a00dc0090f51))) (q (q (w 0x26aa003c0090032 0x20c054800d00f2 0x1a44142816f02ea 0x2fc00780810f52) (w 0x32007c00900c2 0x247414e81b50c42 0x1e3c02581af09e2 0x14731879f0982)) (q (w 0x1e7c00588f0801b 0x199c01487a30026 0x1401887a7001a 0x6c00a87950002) (w 0x12005c0011116 0x242c08851001e 0x18400381870002 0x2c19e8029017e))))))) (q (q (q (w 0x34c19540078f2e 0x33c01080cb00a2 0x85437e80bb0f32 0x1e9402a801b000e) (w 0x36011800b8012 0x1e9c2628003002d 0x443ce8031000e 0x341df855b0036)) (q (w 0x1ba001c00900aa 0x6c75d879f0286 0xc00580070f4a 0x11ec00240038046) (w 0x47c0801b0006 0x0 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h52 h60 h64 h76 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2724268 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4067,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1193,(R u101 Z1934 101),Z2837⟩,⟨(R u1 Z414 1),Z1384,(R (R Z2140 u44 44) u170 170),(R u57 Z3010 57)⟩,⟨Z718,Z1549,Z2354,Z3304⟩,⟨Z982,Z1752,(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4113,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1223,(R u101 Z1987 101),Z2863⟩,⟨Z469,(R u21 Z1449 21),(R (R Z2193 u44 44) u171 171),(R u57 Z3117 57)⟩,⟨(R u15 Z780 15),(R u15 Z1570 15),Z2375,Z3489⟩,⟨(R Z1037 u116 116),(R Z1788 u33 33),Z2639,(R (R Z3932 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4137,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u121 Z1268 121),Z2034,(R u57 Z2922 57)⟩,⟨(R Z508 u76 76),Z1507,Z2260,Z3187⟩,⟨Z897,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u15 Z2401 15),Z3632⟩,⟨(R u21 Z1085 21),(R u52 Z1821 52),(R u52 Z2660 52),Z3959⟩⟩,⟨⟨Z287,Z1331,(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨Z651,Z1529,(R u101 Z2320 101),(R (R Z3236 u64 64) u191 191)⟩,⟨Z936,Z1653,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3756⟩,⟨(R u21 Z1144 21),(R u37 Z1875 37),Z2792,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4071,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1200,(R u101 Z1939 101),Z2841⟩,⟨(R u65 Z434 65),Z1391,Z2147,(R u57 Z3014 57)⟩,⟨Z722,Z1553,Z2361,(R Z3312 u124 124)⟩,⟨Z989,Z1756,Z2560,Z3909⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4117,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1227,(R u101 Z1999 101),Z2894⟩,⟨Z479,(R u85 Z1481 85),Z2205,(R u121 Z3138 121)⟩,⟨(R u15 Z787 15),Z1580,Z2382,Z3501⟩,⟨(R Z1041 u116 116),Z1799,(R Z2644 u116 116),(R (R Z3939 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4146,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 Z1280 121),Z2047,(R u57 Z2927 57)⟩,⟨(R u15 Z524 15),Z1513,Z2276,Z3200⟩,⟨(R Z906 u17 17),Z1634,Z2413,Z3649⟩,⟨(R u85 Z1107 85),Z1846,(R u60 (R u52 Z2664 52) 60),Z4019⟩⟩,⟨⟨(R Z296 u69 69),(R Z1339 u122 122),(R u57 Z2080 57),(R u60 (R u57 Z2949 57) 60)⟩,⟨(R (R Z668 u69 69) u79 79),Z1536,Z2332,Z3258⟩,⟨Z954,Z1657,Z2474,Z3794⟩,⟨(R u85 Z1159 85),(R u101 Z1891 101),Z2796,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4078,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1215,(R u37 Z1959 37),Z2851⟩,⟨(R u65 Z443 65),Z1422,(R Z2164 u122 122),(R u121 Z3038 121)⟩,⟨(R u15 Z730 15),Z1558,Z2367,Z3318⟩,⟨(R (R Z1010 u28 28) u148 148),(R Z1761 u97 97),(R (R Z2589 u116 116) u122 122),(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4124,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1235,Z2016,Z2909⟩,⟨Z492,(R u85 Z1488 85),Z2218,(R Z3155 u117 117)⟩,⟨Z817,Z1588,Z2387,Z3521⟩,⟨(R u85 Z1066 85),Z1809,(R u60 (R u52 Z2649 52) 60),Z3946⟩⟩,⟨⟨⟨Z177,Z4153,Z177,Z177⟩,(R (R Z1310 u28 28) u154 154),Z2051,(R u121 Z2936 121)⟩,⟨(R u15 Z530 15),Z1517,(R Z2299 u173 173),(R Z3207 u122 122)⟩,⟨Z923,Z1639,Z2425,Z3665⟩,⟨(R u85 Z1112 85),Z1855,(R u52 Z2670 52),Z4026⟩⟩,⟨⟨(R (R Z348 u69 69) u79 79),(R (R Z1363 u28 28) u155 155),(R u121 Z2100 121),(R u57 Z2953 57)⟩,⟨Z683,Z1540,Z2340,Z3262⟩,⟨Z968,Z1726,Z2483,Z3817⟩,⟨(R u85 Z1169 85),(R u37 Z1906 37),(R Z2803 u117 117),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4106,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1219,(R u37 Z1970 37),(R Z2856 u117 117)⟩,⟨(R u65 Z450 65),(R (R Z1444 u76 76) u124 124),(R Z2169 u122 122),Z3105⟩,⟨(R u15 Z743 15),Z1562,Z2371,Z3327⟩,⟨Z1023,Z1773,Z2594,(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4131,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u57 Z1248 57),Z2025,(R u57 Z2917 57)⟩,⟨Z504,Z1500,Z2222,(R (R Z3180 u64 64) u190 190)⟩,⟨(R (R Z824 u76 76) u79 79),(R Z1603 u79 79),(R u15 Z2391 15),Z3545⟩,⟨(R u21 Z1078 21),(R Z1814 u97 97),(R u60 (R u52 Z2655 52) 60),Z3952⟩⟩,⟨⟨Z186,Z1322,Z2056,(R u121 Z2940 121)⟩,⟨Z558,Z1521,(R u101 Z2311 101),(R (R Z3232 u64 64) u191 191)⟩,⟨Z929,Z1644,(R Z2434 u79 79),Z3694⟩,⟨(R u21 Z1131 21),(R Z1867 u116 116),Z2771,Z4033⟩⟩,⟨⟨Z403,Z1372,(R Z2112 u97 97),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z700,Z1544,Z2344,Z3294⟩,⟨Z972,(R Z1735 u33 33),Z2487,Z3825⟩,⟨Z1182,(R u37 Z1911 37),Z2815,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4068,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1196,(R u101 Z1936 101),Z2838⟩,⟨(R u1 Z415 1),Z1388,(R (R Z2141 u44 44) u170 170),(R u57 Z3011 57)⟩,⟨Z719,Z1550,Z2356,Z3305⟩,⟨(R Z983 u81 81),Z1753,Z2541,Z3896⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4114,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1224,(R u101 Z1995 101),Z2887⟩,⟨Z476,(R Z1470 u157 157),(R (R Z2194 u44 44) u171 171),(R u57 Z3118 57)⟩,⟨(R u15 Z781 15),Z1571,Z2377,Z3491⟩,⟨(R Z1038 u116 116),Z1796,(R Z2641 u116 116),(R (R Z3933 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4140,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1271 121),Z2042,(R u57 Z2923 57)⟩,⟨(R Z509 u76 76),Z1510,(R (R Z2273 u76 76) u124 124),Z3192⟩,⟨Z898,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u15 Z2402 15),Z3635⟩,⟨(R u85 Z1103 85),(R u52 Z1824 52),(R u60 (R u52 Z2661 52) 60),Z3960⟩⟩,⟨⟨Z288,(R Z1336 u122 122),(R u57 Z2070 57),(R (R u121 Z2945 121) u122 122)⟩,⟨Z663,Z1530,Z2325,Z3246⟩,⟨Z941,Z1654,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3767⟩,⟨(R u85 Z1156 85),(R u37 Z1879 37),Z2793,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4072,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1202,(R u101 Z1941 101),Z2842⟩,⟨(R u65 Z437 65),Z1392,Z2152,(R u57 Z3015 57)⟩,⟨Z723,Z1554,Z2362,(R Z3315 u124 124)⟩,⟨Z990,Z1757,(R Z2566 u178 178),Z3911⟩⟩,⟨⟨⟨Z87,Z4120,Z87,Z87⟩,Z1228,(R u101 Z2000 101),(R Z2906 u116 116)⟩,⟨(R Z480 u12 12),(R u85 Z1482 85),Z2214,(R u121 Z3143 121)⟩,⟨Z791,Z1583,Z2383,Z3505⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1800,(R Z2645 u116 116),Z3943⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4147,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1288,Z2048,(R u57 Z2928 57)⟩,⟨(R u15 Z525 15),Z1514,(R u37 Z2278 37),Z3204⟩,⟨Z920,Z1635,Z2414,Z3651⟩,⟨(R u85 Z1108 85),Z1848,(R u60 (R u52 Z2665 52) 60),Z4022⟩⟩,⟨⟨(R Z298 u69 69),(R Z1340 u122 122),(R Z2086 u33 33),(R u60 (R u57 Z2950 57) 60)⟩,⟨(R (R Z670 u69 69) u79 79),Z1537,Z2333,Z3259⟩,⟨Z956,Z1658,Z2475,Z3800⟩,⟨(R u85 Z1166 85),(R u101 Z1895 101),Z2797,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4103,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1216,(R u37 Z1960 37),(R Z2853 u117 117)⟩,⟨(R u65 Z446 65),Z1425,(R Z2166 u122 122),(R u121 Z3039 121)⟩,⟨(R u15 Z731 15),(R u15 Z1559 15),Z2368,Z3321⟩,⟨Z1016,(R Z1763 u97 97),(R (R Z2591 u116 116) u122 122),(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4125,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1239 57),Z2019,(R Z2910 u116 116)⟩,⟨Z495,(R u85 Z1490 85),Z2219,Z3158⟩,⟨Z818,Z1592,Z2388,Z3522⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1810,(R u52 Z2651 52),Z3949⟩⟩,⟨⟨⟨Z179,Z4163,Z179,Z179⟩,(R (R Z1311 u28 28) u154 154),Z2053,(R u121 Z2937 121)⟩,⟨(R u15 Z531 15),Z1518,(R u101 Z2304 101),(R Z3209 u122 122)⟩,⟨Z924,Z1640,(R Z2430 u79 79),Z3668⟩,⟨Z1128,Z1859,Z2753,Z4027⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R (R Z1364 u28 28) u155 155),(R u121 Z2102 121),(R u57 Z2955 57)⟩,⟨Z684,Z1541,Z2341,Z3263⟩,⟨Z969,Z1727,Z2484,Z3820⟩,⟨(R u85 Z1170 85),(R u37 Z1907 37),(R Z2804 u117 117),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4107,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1220,(R u37 Z1972 37),(R Z2858 u117 117)⟩,⟨Z455,(R (R Z1445 u76 76) u124 124),Z2170,(R u57 Z3106 57)⟩,⟨(R (R u15 Z746 15) u143 143),(R u15 Z1563 15),Z2372,Z3328⟩,⟨Z1026,Z1774,(R u52 Z2600 52),(R (R Z3929 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4132,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1251 57),Z2028,(R u57 Z2918 57)⟩,⟨Z505,Z1501,Z2250,(R (R Z3181 u64 64) u190 190)⟩,⟨(R (R Z825 u76 76) u79 79),(R Z1605 u79 79),(R u15 Z2392 15),Z3557⟩,⟨(R u21 Z1080 21),(R Z1815 u97 97),(R u60 (R u52 Z2656 52) 60),Z3953⟩⟩,⟨⟨(R Z188 u76 76),Z1325,Z2057,(R u121 Z2941 121)⟩,⟨(R (R Z559 u76 76) u79 79),Z1524,(R u101 Z2313 101),(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z930 u81 81),Z1646,Z2435,Z3701⟩,⟨(R u21 Z1133 21),(R Z1868 u116 116),(R Z2776 u53 53),Z4034⟩⟩,⟨⟨Z404,Z1373,Z2117,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z706,Z1545,Z2345,Z3298⟩,⟨Z979,Z1749,(R u57 Z2490 57),Z3854⟩,⟨Z1187,(R u37 Z1913 37),Z2823,Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4069,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1197,(R u101 Z1937 101),Z2839⟩,⟨(R u1 Z420 1),Z1389,(R (R Z2143 u44 44) u170 170),(R u57 Z3012 57)⟩,⟨Z720,Z1551,Z2358,Z3306⟩,⟨(R Z985 u81 81),Z1754,(R u52 Z2553 52),Z3906⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4115,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1225,(R u101 Z1996 101),Z2888⟩,⟨Z477,(R u85 Z1475 85),(R (R Z2195 u44 44) u171 171),(R u121 Z3132 121)⟩,⟨(R u15 Z785 15),(R u15 Z1572 15),Z2379,Z3495⟩,⟨(R Z1039 u116 116),Z1797,(R Z2642 u116 116),(R (R Z3936 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4141,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1274 121),Z2043,(R u57 Z2924 57)⟩,⟨(R Z511 u76 76),Z1511,(R (R Z2274 u76 76) u124 124),Z3193⟩,⟨Z901,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2409,Z3639⟩,⟨(R u85 Z1104 85),(R u52 Z1830 52),(R u60 (R u52 Z2662 52) 60),Z4017⟩⟩,⟨⟨Z291,(R Z1337 u122 122),(R u57 Z2074 57),(R u60 (R u57 Z2947 57) 60)⟩,⟨(R (R Z665 u69 69) u79 79),Z1532,Z2329,Z3252⟩,⟨Z944,Z1655,Z2465,Z3769⟩,⟨(R u85 Z1157 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2794,Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4075,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1205,Z1957,Z2849⟩,⟨(R u65 Z440 65),Z1393,Z2156,(R u121 Z3036 121)⟩,⟨(R u15 Z727 15),(R u15 Z1556 15),Z2365,(R Z3316 u124 124)⟩,⟨(R u52 Z993 52),Z1758,Z2586,Z3917⟩⟩,⟨⟨⟨Z88,Z4122,Z88,Z88⟩,Z1230,Z2009,(R Z2907 u116 116)⟩,⟨(R Z481 u12 12),(R u85 Z1484 85),Z2215,(R u121 Z3144 121)⟩,⟨Z793,Z1584,Z2385,Z3517⟩,⟨(R u85 Z1060 85),Z1801,Z2646,Z3944⟩⟩,⟨⟨⟨Z173,Z4150,Z173,Z173⟩,Z1305,Z2049,(R (R u57 Z2929 57) u185 185)⟩,⟨Z528,Z1515,(R u37 Z2281 37),(R Z3205 u122 122)⟩,⟨Z921,Z1636,Z2416,Z3661⟩,⟨(R u85 Z1109 85),Z1849,(R u52 Z2666 52),Z4024⟩⟩,⟨⟨Z333,Z1341,(R u121 Z2093 121),(R u57 Z2951 57)⟩,⟨Z671,Z1538,Z2335,Z3260⟩,⟨(R Z959 u17 17),Z1712,Z2476,Z3810⟩,⟨(R u85 Z1167 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2798,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4104,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1217,(R u37 Z1961 37),(R Z2854 u117 117)⟩,⟨(R u65 Z447 65),Z1431,(R Z2167 u122 122),(R u121 Z3040 121)⟩,⟨(R u15 Z734 15),Z1560,Z2369,Z3322⟩,⟨Z1017,Z1765,(R Z2592 u122 122),(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4126,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1242 57),Z2020,(R Z2911 u116 116)⟩,⟨Z502,(R u85 Z1493 85),Z2220,Z3168⟩,⟨Z819,Z1597,(R u15 Z2389 15),Z3524⟩,⟨Z1076,Z1811,(R u60 (R u52 Z2652 52) 60),Z3950⟩⟩,⟨⟨⟨Z180,Z4164,Z180,Z180⟩,(R (R Z1312 u28 28) u154 154),Z2054,(R u121 Z2938 121)⟩,⟨Z532,Z1519,(R u101 Z2307 101),(R Z3210 u122 122)⟩,⟨Z925,Z1641,(R Z2431 u79 79),Z3670⟩,⟨Z1129,(R Z1865 u116 116),Z2764,Z4030⟩⟩,⟨⟨Z401,(R (R Z1365 u28 28) u155 155),(R u121 Z2106 121),(R u57 Z2956 57)⟩,⟨Z690,Z1542,Z2342,Z3292⟩,⟨Z970,Z1729,Z2485,Z3821⟩,⟨(R u85 Z1171 85),(R u37 Z1908 37),Z2806,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4110,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1221,(R u101 Z1985 101),Z2859⟩,⟨Z459,(R (R Z1446 u76 76) u124 124),(R (R Z2191 u44 44) u171 171),(R u57 Z3111 57)⟩,⟨Z777,(R u15 Z1565 15),Z2373,Z3412⟩,⟨Z1029,Z1782,(R u52 Z2604 52),(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4133,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1256 u17 17),Z2029,(R u57 Z2919 57)⟩,⟨(R Z506 u76 76),Z1504,Z2251,(R (R Z3182 u64 64) u190 190)⟩,⟨Z883,Z1606,Z2394,Z3598⟩,⟨(R u21 Z1081 21),(R Z1817 u97 97),(R u52 Z2657 52),Z3954⟩⟩,⟨⟨(R Z189 u76 76),Z1326,Z2060,(R u121 Z2942 121)⟩,⟨(R (R Z560 u76 76) u79 79),Z1525,(R u101 Z2316 101),(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z932 u81 81),Z1649,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3703⟩,⟨(R u21 Z1140 21),(R Z1869 u116 116),Z2790,Z4038⟩⟩,⟨⟨Z405,Z1375,Z2135,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z710,Z1546,Z2346,Z3299⟩,⟨Z980,Z1750,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3866⟩,⟨Z1190,(R u101 Z1932 101),Z2824,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4070,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1199,(R u101 Z1938 101),Z2840⟩,⟨(R Z429 u137 137),Z1390,Z2144,(R u57 Z3013 57)⟩,⟨Z721,Z1552,Z2359,Z3310⟩,⟨(R Z988 u81 81),Z1755,(R u52 Z2557 52),Z3908⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4116,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1226,(R u101 Z1998 101),Z2889⟩,⟨Z478,(R u85 Z1478 85),(R Z2196 u171 171),(R u121 Z3137 121)⟩,⟨(R u15 Z786 15),(R u15 Z1573 15),Z2380,Z3500⟩,⟨(R Z1040 u116 116),Z1798,(R Z2643 u116 116),(R (R Z3938 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4144,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1277 121),Z2045,(R u57 Z2925 57)⟩,⟨Z512,Z1512,(R (R Z2275 u76 76) u124 124),Z3198⟩,⟨Z903,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2411,Z3645⟩,⟨(R u85 Z1106 85),Z1845,(R u52 Z2663 52),Z4018⟩⟩,⟨⟨Z293,(R Z1338 u122 122),(R u57 Z2076 57),(R u60 (R u57 Z2948 57) 60)⟩,⟨(R (R Z666 u69 69) u79 79),Z1533,Z2330,Z3257⟩,⟨Z945,Z1656,Z2471,Z3773⟩,⟨(R u85 Z1158 85),(R u101 Z1889 101),Z2795,Z4046⟩⟩⟩,⟨⟨⟨⟨Z35,Z4077,Z35,Z35⟩,Z1213,Z1958,Z2850⟩,⟨(R u65 Z441 65),Z1421,Z2161,(R u121 Z3037 121)⟩,⟨(R u15 Z728 15),Z1557,Z2366,Z3317⟩,⟨(R u52 Z996 52),(R Z1760 u97 97),(R (R Z2588 u116 116) u122 122),(R (R Z3918 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4123,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1231,Z2011,(R Z2908 u116 116)⟩,⟨Z491,(R u85 Z1487 85),Z2217,(R u121 Z3150 121)⟩,⟨Z797,Z1586,(R u15 Z2386 15),Z3519⟩,⟨(R u85 Z1062 85),Z1808,(R u52 Z2648 52),Z3945⟩⟩,⟨⟨⟨Z174,Z4152,Z174,Z174⟩,(R (R Z1309 u28 28) u154 154),Z2050,(R u121 Z2935 121)⟩,⟨(R u15 Z529 15),Z1516,(R u37 Z2287 37),(R Z3206 u122 122)⟩,⟨Z922,Z1638,Z2420,Z3663⟩,⟨(R u85 Z1111 85),Z1853,(R u60 (R u52 Z2667 52) 60),Z4025⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R (R Z1362 u28 28) u155 155),(R u121 Z2096 121),(R u57 Z2952 57)⟩,⟨Z674,Z1539,Z2339,Z3261⟩,⟨Z967,Z1723,Z2482,Z3816⟩,⟨(R u85 Z1168 85),Z1905,(R Z2802 u117 117),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4105,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1218,(R u37 Z1969 37),(R Z2855 u117 117)⟩,⟨(R u65 Z449 65),(R (R Z1443 u76 76) u124 124),(R Z2168 u122 122),(R u121 Z3041 121)⟩,⟨(R u15 Z740 15),(R u15 Z1561 15),Z2370,Z3325⟩,⟨Z1020,Z1770,(R (R Z2593 u116 116) u122 122),(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4129,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1245 57),Z2022,(R u57 Z2915 57)⟩,⟨Z503,Z1496,Z2221,(R (R Z3179 u64 64) u190 190)⟩,⟨Z823,(R Z1600 u79 79),Z2390,Z3525⟩,⟨(R u21 Z1077 21),(R Z1813 u97 97),(R u52 Z2654 52),Z3951⟩⟩,⟨⟨⟨Z183,Z4167,Z183,Z183⟩,(R (R Z1314 u28 28) u154 154),Z2055,(R u121 Z2939 121)⟩,⟨Z554,Z1520,(R u101 Z2310 101),Z3211⟩,⟨Z927,Z1642,(R Z2433 u79 79),Z3689⟩,⟨(R u21 Z1130 21),Z1866,Z2770,Z4032⟩⟩,⟨⟨Z402,(R (R Z1366 u28 28) u155 155),(R u121 Z2109 121),Z2999⟩,⟨Z698,Z1543,Z2343,Z3293⟩,⟨Z971,Z1732,Z2486,Z3823⟩,⟨Z1180,(R u37 Z1910 37),Z2811,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4112,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1222,(R u101 Z1986 101),Z2862⟩,⟨Z465,Z1447,(R (R Z2192 u44 44) u171 171),(R u57 Z3112 57)⟩,⟨(R u15 Z779 15),(R u15 Z1569 15),Z2374,Z3488⟩,⟨Z1036,Z1783,Z2613,(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4134,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1265 121),Z2031,(R u57 Z2921 57)⟩,⟨(R Z507 u76 76),Z1506,Z2254,(R (R Z3184 u64 64) u190 190)⟩,⟨Z894,Z1620,Z2399,Z3602⟩,⟨(R u21 Z1083 21),Z1818,(R u60 (R u52 Z2658 52) 60),Z3957⟩⟩,⟨⟨Z284,Z1328,Z2064,(R u121 Z2943 121)⟩,⟨(R u15 Z622 15),Z1527,(R u101 Z2317 101),(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z934 u81 81),Z1651,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3742⟩,⟨(R u21 Z1142 21),(R Z1870 u116 116),Z2791,Z4040⟩⟩,⟨⟨(R u1 Z408 1),Z1376,(R (R Z2138 u44 44) u170 170),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z715,Z1547,Z2348,Z3300⟩,⟨Z981,Z1751,(R u121 Z2516 121),Z3868⟩,⟨Z1191,(R u101 Z1933 101),(R Z2829 u53 53),Z4064⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
