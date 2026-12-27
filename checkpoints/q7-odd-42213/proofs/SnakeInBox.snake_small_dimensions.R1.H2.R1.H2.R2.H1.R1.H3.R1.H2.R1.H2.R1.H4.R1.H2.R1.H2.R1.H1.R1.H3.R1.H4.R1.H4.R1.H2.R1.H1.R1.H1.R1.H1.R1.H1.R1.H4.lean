import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1969847 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10603487262) (lf 57349) (lf 57349)) (lf 6789194545579406164104) (lf 6241755205) (lf 1666398938913718322)) (node (node (lf 17043571204103) (lf 125356540198966) (lf 17043571204103) (lf 17043571204103)) (lf 132503030800529) (lf 122060287959190) (lf 3490073)) (node (node (lf 118209782161559) (lf 138552827412566) (lf 118209782161559) (lf 118209782161559)) (lf 139100906021021) (lf 123710025195679) (lf 3342663)) (node (lf 15101075613) (lf 8412670172896167502018) (lf 128108608430249) (lf 3187075))) (node (node (node (lf 4630814725) (lf 12080021539) (lf 4630814725) (lf 4630814725)) (lf 3288703013) (lf 6375989319) (lf 8389615709)) (node (node (lf 10403111059) (lf 15772155968) (lf 10403111059) (lf 10403111059)) (lf 1387141674136010772) (lf 8255152219) (lf 3309863)) (node (node (lf 10268893333) (lf 131956831289446) (lf 10268893333) (lf 10268893333)) (lf 69823350956063) (lf 106993846205060452603936802) (lf 3490133)) (node (lf 55528088969221) (lf 118210990497927) (lf 110016824881924623630434348) (lf 100065222246416))) (node (node (node (lf 10134560903) (lf 116559507521576) (lf 10134560903) (lf 10134560903)) (lf 3288719399) (lf 132506252353743) (lf 1040481)) (node (node (lf 46732801187861) (lf 1597547) (lf 46732801187861) (lf 46732801187861)) (lf 101717107974313) (lf 51132995575837) (lf 3375413)) (node (lf 981871590655615122) (lf 4362575921) (lf 13208364209916567371814) (lf 3408225)) (node (lf 30239724216359) (lf 114912455614661) (lf 110621361578709332567834702) (lf 98966247473176))) (node (node (node (lf 40134926016521) (lf 117659824472116) (lf 40134926016521) (lf 40134926016521)) (lf 35737416622121) (lf 1531274456545771588) (lf 3326211)) (node (node (lf 30238650343447) (lf 13422805064) (lf 30238650343447) (lf 30238650343447)) (lf 12685107355) (lf 139103053652125) (lf 3309885)) (node (lf 10551960982613777367054) (lf 1630403) (lf 7047274569) (lf 3342701)) (node (lf 127005875298439) (lf 876635) (lf 132507192107217) (lf 86871887822876)))) (node (node (node (node (lf 1204357) (lf 105563719991326) (lf 1204357) (lf 1204357)) (lf 8560118009301034123400) (lf 14027432133) (lf 1876181)) (node (node (lf 783713206245908614) (lf 131953610063926) (lf 783713206245908614) (lf 783713206245908614)) (lf 3959857203) (lf 119311441764553) (lf 3522845)) (node (node (lf 118209782210711) (lf 15033262176) (lf 118209782210711) (lf 118209782210711)) (lf 106115557073053) (lf 122609976598687) (lf 3162443)) (node (lf 15101075601) (lf 56630151028807) (lf 132506789159081) (lf 3416479))) (node (node (node (lf 13221568645) (lf 15033172003) (lf 13221568645) (lf 13221568645)) (lf 3020201997) (lf 16040730831) (lf 8389369917)) (node (node (lf 46730922074131) (lf 13422362691) (lf 46730922074131) (lf 46730922074131)) (lf 1396149973036711974) (lf 14967087323) (lf 3522857)) (node (node (lf 7969822186296669536392) (lf 16108052592) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 69823216607263) (lf 55531981545509) (lf 3473751)) (node (lf 88255274378863047984037892) (lf 7896134315035445444742) (lf 132507057823917) (lf 116557896908816))) (node (node (node (lf 13355901063) (lf 126455112319016) (lf 13355901063) (lf 13355901063)) (lf 3154436111) (lf 132506252353737) (lf 1024065)) (node (node (lf 117108525670547) (lf 16913031292) (lf 117108525670547) (lf 117108525670547)) (lf 101717107875993) (lf 123709890978005) (lf 3506485)) (node (lf 51131384569883) (lf 12953575609) (lf 131407143297191) (lf 3342691)) (node (lf 56627600613383) (lf 128106595147913) (lf 132507192058063) (lf 13087473688))) (node (node (node (lf 92919001325701) (lf 12080472116) (lf 92919001325701) (lf 92919001325701)) (lf 62126769446953) (lf 14832804037) (lf 3383707)) (node (node (lf 47832447000599) (lf 126458065109076) (lf 47832447000599) (lf 47832447000599)) (lf 35738222026805) (lf 53332690034775) (lf 3350935)) (node (lf 10671595673) (lf 55531042054213) (lf 7047258185) (lf 3457393)) (node (lf 26940786663461) (lf 1794253) (lf 1085498367919587536) (lf 100066027552796)))) (node (node (node (node (lf 1597587) (lf 117658348077086) (lf 1597587) (lf 1597587)) (lf 876589) (lf 15906611405) (lf 3080296)) (node (node (lf 11879456905) (lf 13087801408) (lf 11879456905) (lf 11879456905)) (lf 3959840787) (lf 119311441666201) (lf 3195173)) (node (node (lf 1253401) (lf 15033417824) (lf 1253401) (lf 1253401)) (lf 139100905906333) (lf 6510338141) (lf 3293515)) (node (lf 319523) (lf 47834057990151) (lf 893035) (lf 3506559))) (node (node (node (lf 7231862348606289805445) (lf 16912449571) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12685025453) (lf 8781650092566125265038) (lf 8523833439)) (node (node (lf 15944596496389) (lf 14362001475) (lf 15944596496389) (lf 15944596496389)) (lf 101717107859607) (lf 1810525) (lf 3260715)) (node (node (lf 10404368998033204142098) (lf 1925246) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115691405471) (lf 13134568226422340206628) (lf 3178845)) (node (lf 125905692598437) (lf 44535120453701) (lf 139104127590605) (lf 9664552976))) (node (node (node (lf 22541129293831) (lf 138549740404776) (lf 22541129293831) (lf 22541129293831)) (lf 7449468943) (lf 8855378520966094717072) (lf 14167666970339222224960)) (node (node (lf 6641530511650192507012) (lf 117661166649416) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 864792845361676440) (lf 123709890928845) (lf 3473719)) (node (lf 10478164998020038557708) (lf 12953559217) (lf 127558852591782) (lf 3359079)) (node (lf 88859811084653856798556166) (lf 7969930299079227113608) (lf 1080995317913600174) (lf 123155503644696))) (node (node (node (lf 110512261243017) (lf 12080627764) (lf 110512261243017) (lf 110512261243017)) (lf 132503030849705) (lf 52232641372183) (lf 3522833)) (node (node (lf 47830836371463) (lf 138552693194836) (lf 47830836371463) (lf 47830836371463)) (lf 33538661785629) (lf 69825498701855) (lf 3178821)) (node (lf 15100797081) (lf 97926090784102505085681668) (lf 7584161833) (lf 3539315)) (node (lf 57727112224777) (lf 1925327) (lf 1085498367650955440) (lf 117658213859356)))) (node (node (node (node (lf 4630585349) (lf 10604077086) (lf 4630585349) (lf 4630585349)) (lf 1433773) (lf 1695823) (lf 8523833403)) (node (node (lf 1812127763) (lf 123158187999296) (lf 1812127763) (lf 1812127763)) (lf 1387141674136125476) (lf 123709622395033) (lf 3326245)) (node (node (lf 153933305790484) (lf 131956697071716) (lf 153933305790484) (lf 153933305790484)) (lf 35738356244535) (lf 15101305049) (lf 3375445)) (node (lf 29140078370853) (lf 98531217821735768159698950) (lf 1941739) (lf 85771570872336))) (node (node (node (lf 2617434119) (lf 105564391079976) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 101553901283135817486237712) (lf 69826438225983)) (node (node (lf 46730922074117) (lf 15301640259) (lf 46730922074117) (lf 46730922074117)) (lf 104465954168982) (lf 53332555767885) (lf 3522863)) (node (lf 102815008776339) (lf 105015642808479) (lf 1062977070777794724) (lf 3162463)) (node (lf 1026919682631073957) (lf 12101532530700077023300) (lf 9298226494919463764140) (lf 85772107743256))) (node (node (node (lf 22541666164741) (lf 12080144436) (lf 22541666164741) (lf 22541666164741)) (lf 12819226791) (lf 5839151123) (lf 3227907)) (node (node (lf 17044108140563) (lf 13422649416) (lf 17044108140563) (lf 17044108140563)) (lf 8254890043) (lf 123709890863261) (lf 3391803)) (node (lf 14832345229) (lf 581699) (lf 7047274597) (lf 3211625)) (node (lf 100616656707719) (lf 8560262142083443753096) (lf 62129856946225) (lf 15771828248))) (node (node (node (lf 7379454317793767399556) (lf 109963377180726) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 132503030833321) (lf 1540282755446259734) (lf 3277079)) (node (node (lf 100615582834835) (lf 126458199326806) (lf 100615582834835) (lf 100615582834835)) (lf 106115557187765) (lf 52232641437727) (lf 3162439)) (node (lf 12953297049) (lf 112713432342661) (lf 128108608659657) (lf 3449251)) (node (lf 10920940892388331913224) (lf 1679437) (lf 1007667) (lf 10469859356))))) (node (node (node (node (node (lf 155655) (lf 92369580261406) (lf 155655) (lf 155655)) (lf 8560118009301034123428) (lf 7315497029) (lf 2072805)) (node (node (lf 43432789811215) (lf 126456051843126) (lf 43432789811215) (lf 43432789811215)) (lf 132504104607889) (lf 118761685827734) (lf 3522841)) (node (node (lf 100615985488019) (lf 14362329174) (lf 100615985488019) (lf 100615985488019)) (lf 106115557138605) (lf 123710025162959) (lf 3408201)) (node (lf 12953264273) (lf 8412670172895966150788) (lf 132506789388489) (lf 3219847))) (node (node (node (lf 9463472261) (lf 12885426211) (lf 9463472261) (lf 9463472261)) (lf 4094042157) (lf 7449731143) (lf 8389615677)) (node (node (lf 84672462880915) (lf 131954281152576) (lf 84672462880915) (lf 84672462880915)) (lf 846777897163456660) (lf 6376087635) (lf 3375401)) (node (node (lf 84122774184073) (lf 138553901154406) (lf 84122774184073) (lf 84122774184073)) (lf 69823216705591) (lf 1876069) (lf 3539285)) (node (lf 55528894341157) (lf 127007083520135) (lf 110016824868412175078228012) (lf 105562780467216))) (node (node (node (lf 11208302727) (lf 117659019165736) (lf 11208302727) (lf 11208302727)) (lf 4228259887) (lf 123709085556937) (lf 1040449)) (node (node (lf 46732801122309) (lf 16107044931) (lf 46732801122309) (lf 46732801122309)) (lf 101717107974297) (lf 68725718556701) (lf 3391797)) (node (lf 981886983952629915) (lf 1441187619047702576) (lf 13208337187768711561254) (lf 3490145)) (node (lf 56628003282983) (lf 119310502125765) (lf 110620845065368920025317422) (lf 100065759117336))) (node (node (node (lf 40134926082057) (lf 123157382692916) (lf 40134926082057) (lf 40134926082057)) (lf 62125695688745) (lf 1531274456545771540) (lf 3350935)) (node (node (lf 47830836387863) (lf 117661971955796) (lf 47830836387863) (lf 47830836387863)) (lf 12819325083) (lf 8265136760400524181660) (lf 3326269)) (node (lf 10671579287) (lf 1613893) (lf 7047274537) (lf 3211631)) (node (lf 1035923583082487942) (lf 12175328519692063703106) (lf 132507192107185) (lf 10469269532)))) (node (node (node (node (lf 1597573) (lf 13087522846) (lf 1597573) (lf 1597573)) (lf 8560118009301034107016) (lf 15906513101) (lf 1876149)) (node (node (lf 927837190414786694) (lf 138550679928886) (lf 927837190414786694) (lf 927837190414786694)) (lf 3557187603) (lf 119311441764505) (lf 3490079)) (node (node (lf 118209782145159) (lf 15772418144) (lf 118209782145159) (lf 118209782145159)) (lf 139101174472877) (lf 1008928926708908190) (lf 3195211)) (node (lf 864778000343957648) (lf 56630687899719) (lf 1080992019110461640) (lf 3441021))) (node (node (node (lf 11074117765) (lf 15301640227) (lf 11074117765) (lf 11074117765)) (lf 7315234853) (lf 14966972615) (lf 68726792364093)) (node (node (lf 29139004465171) (lf 13423370312) (lf 29139004465171) (lf 29139004465171)) (lf 1396149973036711958) (lf 14832853147) (lf 3162411)) (node (node (lf 17044376608787) (lf 16912449643) (lf 17044376608787) (lf 17044376608787)) (lf 96114251527134608856825886) (lf 57731139018789) (lf 3490135)) (node (lf 88255274414894044026257412) (lf 8486430125394151096454) (lf 139104396091597) (lf 117657408552976))) (node (node (node (lf 13356032135) (lf 11275165736) (lf 13356032135) (lf 13356032135)) (lf 7449468967) (lf 123709085524113) (lf 925793)) (node (node (lf 117108257235077) (lf 1032259) (lf 117108257235077) (lf 117108257235077)) (lf 106115288703145) (lf 139103322218715) (lf 3522869)) (node (lf 10478020865789331144716) (lf 12953575601) (lf 130857454854342) (lf 3391845)) (node (lf 56628540203047) (lf 119311039013061) (lf 132507192058031) (lf 109961363914776))) (node (node (node (lf 110511187370117) (lf 15772057652) (lf 110511187370117) (lf 110511187370117)) (lf 62125695639569) (lf 14295802005) (lf 3457287)) (node (node (lf 30238650327059) (lf 14227955796) (lf 30238650327059) (lf 30238650327059)) (lf 33539064504349) (lf 53332690001999) (lf 3408193)) (node (lf 12953313437) (lf 46734143692805) (lf 7047258153) (lf 3482023)) (node (lf 22542605918217) (lf 1925325) (lf 1085498367919587504) (lf 105563585773596)))) (node (node (node (node (lf 106662426886276) (lf 123155906297886) (lf 106662426886276) (lf 106662426886276)) (lf 483375) (lf 14832738445) (lf 8389615707)) (node (node (lf 14026940553) (lf 109964048269376) (lf 14026940553) (lf 14026940553)) (lf 92484965266054652776169490) (lf 123709622493385) (lf 3227941)) (node (node (lf 13745439023113) (lf 126459138850916) (lf 13745439023113) (lf 13745439023113)) (lf 7084401006900703232156) (lf 1585320401457348688) (lf 3342667)) (node (lf 417827) (lf 56630687883271) (lf 909419) (lf 3309953))) (node (node (node (lf 1543577607) (lf 1032227) (lf 1543577607) (lf 1543577607)) (lf 15906250925) (lf 1712209) (lf 8523833407)) (node (node (lf 29139004497941) (lf 14362894422) (lf 29139004497941) (lf 29139004497941)) (lf 105015642742935) (lf 53332555817045) (lf 3309867)) (node (node (lf 10404369013426501148690) (lf 138554572243056) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115691372719) (lf 13134550210374361710628) (lf 3277149)) (node (lf 125906229469349) (lf 40136939708425) (lf 139104127590573) (lf 15771762704))) (node (node (node (lf 22541666164743) (lf 11275321384) (lf 22541666164743) (lf 22541666164743)) (lf 91277957943850287122137102) (lf 5839167571) (lf 3162371)) (node (node (lf 7822230220957885309074) (lf 123158724870216) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1531963) (lf 139103322218709) (lf 3506487)) (node (lf 10537361557) (lf 12953526449) (lf 1071984270166769830) (lf 3408231)) (node (lf 88859811120685952352403462) (lf 8560226109437932765320) (lf 1076488969238724782) (lf 125354526933016))) (node (node (node (lf 6198790635083801870468) (lf 105565330604086) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 132504104607919) (lf 1540282755446358086) (lf 3522835)) (node (node (lf 47832447049751) (lf 14228111444) (lf 47832447049751) (lf 47832447049751)) (lf 68723570810909) (lf 69825364451415) (lf 3227973)) (node (lf 12953313425) (lf 97926681079912863791333380) (lf 7047028777) (lf 3252619)) (node (lf 10920940892388331929636) (lf 1794243) (lf 1085497268139327664) (lf 123155772080156)))) (node (node (node (node (lf 2483134469) (lf 131951999451166) (lf 2483134469) (lf 2483134469)) (lf 1532077) (lf 5436465223) (lf 8255135803)) (node (node (lf 82814444134824463330082835) (lf 125357211287616) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1387141674136125460) (lf 1008925627905638552) (lf 3162407)) (node (node (lf 1261021641035644936) (lf 138553766936676) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35738356211759) (lf 15101305041) (lf 3391829)) (node (lf 55528357437477) (lf 118211393167559) (lf 1958123) (lf 86871082516496))) (node (node (node (lf 4764917767) (lf 11274838056) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 101553901350691461298487312) (lf 14093884496544365527102)) (node (node (lf 46732801155093) (lf 15302418532) (lf 46732801155093) (lf 46732801155093)) (lf 101167352037526) (lf 68725987057749) (lf 3178801)) (node (lf 120409073901723) (lf 860289795624386718) (lf 1892455) (lf 3211615)) (node (lf 1026919682362613892) (lf 12101532526851584983048) (lf 1957999) (lf 86871619387416))) (node (node (node (lf 40133852209157) (lf 13087703092) (lf 40133852209157) (lf 40133852209157)) (lf 16040452263) (lf 6107586579) (lf 3252619)) (node (node (lf 30238247673875) (lf 15772221512) (lf 30238247673875) (lf 30238247673875)) (lf 3959840795) (lf 139103322218653) (lf 3178813)) (node (lf 1302559) (lf 680003) (lf 57731273498697) (lf 3178861)) (node (lf 127005875314855) (lf 647245) (lf 7584194609) (lf 131951596797976))) (node (node (node (lf 24740957921293) (lf 116560447045686) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607917) (lf 122609976533143) (lf 3375385)) (node (node (lf 118207768879251) (lf 14362173526) (lf 118207768879251) (lf 118207768879251)) (lf 106115557187741) (lf 69825364418591) (lf 3211591)) (node (lf 15100780697) (lf 125908377215173) (lf 128108608659625) (lf 3473785)) (node (lf 128104447402149) (lf 5436448837) (lf 811091) (lf 131951865233436))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 98966650126366) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560081976655523119240) (lf 5167947789) (lf 2072789)) (node (node (lf 43433863536647) (lf 12214689846) (lf 43433863536647) (lf 43433863536647)) (lf 7084346957107568115856) (lf 122060220711062) (lf 3162395)) (node (node (lf 118209782145171) (lf 125359358771296) (lf 118209782145171) (lf 118209782145171)) (lf 106115557138589) (lf 123710025162911) (lf 3457353)) (node (lf 15100747921) (lf 1630279) (lf 132506789388457) (lf 3342715))) (node (node (node (lf 10000343173) (lf 13422362659) (lf 10000343173) (lf 10000343173)) (lf 7315267629) (lf 7449862223) (lf 68727732019293)) (node (node (lf 1220629) (lf 138551351017536) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 8255168603) (lf 3408169)) (node (node (lf 10268893321) (lf 15436071014) (lf 10268893321) (lf 10268893321)) (lf 69823216672815) (lf 57731139264549) (lf 3359063)) (node (lf 55528894275589) (lf 127008023109831) (lf 139104396091621) (lf 13087408144))) (node (node (node (lf 13355786375) (lf 123156577386536) (lf 13355786375) (lf 13355786375)) (lf 7449485359) (lf 132505178579145) (lf 1024113)) (node (node (lf 83417800140907063963435012) (lf 16107724912) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106115288719529) (lf 105181121531399715726917660) (lf 3424565)) (node (lf 1286173) (lf 106115691421873) (lf 131407277777063) (lf 3514795)) (node (lf 30239321546759) (lf 128106595147973) (lf 110621361578709332567638062) (lf 105563317338136))) (node (node (node (lf 92919001325703) (lf 125356405981236) (lf 92919001325703) (lf 92919001325703)) (lf 35737416605737) (lf 1531270608053633044) (lf 3416479)) (node (node (lf 30238247673863) (lf 123159530176596) (lf 30238247673863) (lf 30238247673863)) (lf 104466222637210) (lf 9298154428528259072156) (lf 3211583)) (node (lf 14966579355) (lf 46734412161093) (lf 7584161893) (lf 3285391)) (node (lf 1035927981531652230) (lf 1695949) (lf 132507057856721) (lf 92369446043676)))) (node (node (node (node (lf 1204359) (lf 109961766567966) (lf 1204359) (lf 1204359)) (lf 385069) (lf 14832738501) (lf 1745077)) (node (node (lf 26939175837705) (lf 12214845494) (lf 26939175837705) (lf 26939175837705)) (lf 3959873587) (lf 123709622509769) (lf 3522847)) (node (node (lf 6715326495144419672198) (lf 131956428636256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 139101174472861) (lf 1004422578034032798) (lf 3244363)) (node (lf 1008893188419813520) (lf 47833655336967) (lf 1080992019110461608) (lf 3359103))) (node (node (node (lf 11074183301) (lf 15435874339) (lf 11074183301) (lf 11074183301)) (lf 7315365933) (lf 16040714439) (lf 14020088513050138345532)) (node (node (lf 46731190509587) (lf 14227767363) (lf 46731190509587) (lf 46731190509587)) (lf 1396146124410372118) (lf 14967070875) (lf 3195179)) (node (node (lf 32437673631771) (lf 16913358972) (lf 32437673631771) (lf 32437673631771)) (lf 96114251522628260181950494) (lf 59930162274341) (lf 3539287)) (node (lf 99517413531813) (lf 8486466157489704943750) (lf 139104396091565) (lf 123154966773776))) (node (node (node (lf 1122313) (lf 15771959336) (lf 1122313) (lf 1122313)) (lf 4228243471) (lf 132505178546321) (lf 925761)) (node (node (lf 117108525670533) (lf 1597566) (lf 117108525670533) (lf 117108525670533)) (lf 106115288703129) (lf 139103053766869) (lf 3359031)) (node (lf 10478164998020038606868) (lf 106115557171377) (lf 130857454854310) (lf 3457381)) (node (lf 56628540137479) (lf 119310502109321) (lf 132507191861423) (lf 116558433779736))) (node (node (node (lf 110512261111941) (lf 131953475846196) (lf 110512261111941) (lf 110512261111941)) (lf 91882494649641645491191824) (lf 990910679573102740) (lf 3244301)) (node (node (lf 47830836371475) (lf 15772319828) (lf 47830836371475) (lf 47830836371475)) (lf 35738221977645) (lf 69825498701911) (lf 3522881)) (node (lf 15100797085) (lf 55531042086981) (lf 57731139051561) (lf 3359091)) (node (lf 57727112241161) (lf 1695939) (lf 8892402629997261095088) (lf 10469531676)))) (node (node (node (node (lf 1089541) (lf 125354929586206) (lf 1089541) (lf 1089541)) (lf 876603) (lf 15906480269) (lf 8389615675)) (node (node (lf 1204243) (lf 116561118134336) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 123709622493337) (lf 3260709)) (node (node (lf 1261021641035644936) (lf 15301697636) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 9298010295745849426076) (lf 15101321437) (lf 3211601)) (node (lf 811043) (lf 98530627489893313900199942) (lf 876643) (lf 3342721))) (node (node (node (lf 2617319431) (lf 98967321215016) (lf 2617319431) (lf 2617319431)) (lf 11611185293) (lf 53331750363153) (lf 8523735103)) (node (node (lf 46731190542357) (lf 15033172035) (lf 46731190542357) (lf 46731190542357)) (lf 855785096552431766) (lf 68725718605909) (lf 3326251)) (node (node (lf 120407060603027) (lf 16107159664) (lf 120407060603027) (lf 120407060603027)) (lf 106115691372703) (lf 13134568226422339960868) (lf 3293533)) (node (lf 125905424130181) (lf 57729259986953) (lf 139104127393965) (lf 138548129792016))) (node (node (node (lf 40133852209159) (lf 100067638165556) (lf 40133852209159) (lf 40133852209159)) (lf 11879702695) (lf 6107603027) (lf 3187075)) (node (node (lf 7822230220957885309060) (lf 125357748158536) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 4228358203) (lf 123709890928797) (lf 3522871)) (node (lf 12684861595) (lf 869299194305118384) (lf 130857387475110) (lf 3457383)) (node (lf 100617059377319) (lf 8560262138234951729288) (lf 1974385) (lf 126454038577176))) (node (node (node (lf 7379382255801213173892) (lf 12214362166) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132503030849681) (lf 1540282755446358038) (lf 3178773)) (node (node (lf 47832446984199) (lf 123159664394326) (lf 47832446984199) (lf 47832446984199)) (lf 95509714830349899919622172) (lf 52232909938719) (lf 3293509)) (node (lf 15100797073) (lf 117111747322053) (lf 108807456308923179341512744) (lf 3375481)) (node (lf 10920940888539839889416) (lf 1925339) (lf 1007715) (lf 125354795368476)))) (node (node (node (node (lf 2483200005) (lf 138549069316126) (lf 2483200005) (lf 2483200005)) (lf 1532079) (lf 6376005711) (lf 114248139091603012690067514)) (node (node (lf 10134659219) (lf 126456722931776) (lf 10134659219) (lf 10134659219)) (lf 1387137825643986964) (lf 1794139) (lf 3211559)) (node (node (lf 153933305790472) (lf 15301853284) (lf 153933305790472) (lf 153933305790472)) (lf 35738356211743) (lf 1013431976714764496) (lf 3424597)) (node (lf 29139809902597) (lf 127007486189767) (lf 1941613) (lf 92368640737296))) (node (node (node (lf 4765048839) (lf 13087604776) (lf 4765048839) (lf 4765048839)) (lf 8707709976289488437388) (lf 123709085573321) (lf 1040509)) (node (node (lf 29139004465157) (lf 15435874371) (lf 29139004465157) (lf 29139004465157)) (lf 104465886920854) (lf 53332555767837) (lf 3277107)) (node (lf 120409073868947) (lf 1581121) (lf 57731273252903) (lf 3318163)) (node (lf 1026919682631049348) (lf 12101532530700077023240) (lf 69826438291535) (lf 10200834072))) (node (node (node (lf 22541666230281) (lf 109963242962996) (lf 22541666230281) (lf 22541666230281)) (lf 16040583343) (lf 1744981) (lf 3260675)) (node (node (lf 47830433718291) (lf 131954818023496) (lf 47830433718291) (lf 47830433718291)) (lf 94905178124558541550665754) (lf 139103053717709) (lf 3244349)) (node (lf 10551960982613777399830) (lf 811075) (lf 57731273498665) (lf 3244397)) (node (lf 100617059360903) (lf 745549) (lf 111225344864161882050265136) (lf 138548666662936))) (node (node (node (lf 9887797121270329483268) (lf 117659958689846) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030833297) (lf 122060287959238) (lf 3408153)) (node (node (lf 100615985504407) (lf 15772336214) (lf 100615985504407) (lf 100615985504407)) (lf 139101174472891) (lf 105785658228184424664121374) (lf 3227975)) (node (lf 12953297041) (lf 117111478853765) (lf 132506789404873) (lf 3506553)) (node (lf 101716168319113) (lf 6241787981) (lf 811059) (lf 138548935098396))))) (node (node (node (node (node (lf 1106053) (lf 100066161770526) (lf 1106053) (lf 1106053)) (lf 8560118005452542083208) (lf 7315628109) (lf 2072757)) (node (node (lf 9961593105864873598982) (lf 15772074038) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3691421747) (lf 123709622509781) (lf 3244315)) (node (node (lf 100615985488007) (lf 126458870415456) (lf 100615985488007) (lf 100615985488007)) (lf 139101174472885) (lf 122610245099679) (lf 3490121)) (node (lf 15101075609) (lf 47834058006599) (lf 128108474212521) (lf 3391869))) (node (node (node (lf 11074084997) (lf 14362001443) (lf 11074084997) (lf 11074084997)) (lf 4094009381) (lf 14027448519) (lf 8389500989)) (node (node (lf 15944596496403) (lf 12885934144) (lf 15944596496403) (lf 15944596496403)) (lf 34638307581975) (lf 104576584825608357357961242) (lf 3457321)) (node (node (lf 14563877015) (lf 16107044971) (lf 14563877015) (lf 14563877015)) (lf 69823216672799) (lf 59930162520133) (lf 3408215)) (node (lf 88253503491431971867082756) (lf 127008023044231) (lf 132507057823949) (lf 109960827043856))) (node (node (node (lf 11208417415) (lf 125355600674856) (lf 11208417415) (lf 11208417415)) (lf 4228243495) (lf 132506252353741) (lf 1024097)) (node (node (lf 117108257235091) (lf 16912449603) (lf 117108257235091) (lf 117108257235091)) (lf 106115288719513) (lf 105181121517887267174711324) (lf 3473717)) (node (lf 33537051025429) (lf 12953575613) (lf 128108608413863) (lf 3309923)) (node (lf 56628540153895) (lf 114912455614601) (lf 110621361574202983892762670) (lf 10201096216))) (node (node (node (lf 110512261111943) (lf 126455917625396) (lf 110512261111943) (lf 110512261111943)) (lf 35737416572945) (lf 1531274456545656852) (lf 3547567)) (node (node (lf 47830433718279) (lf 125358553464916) (lf 47830433718279) (lf 47830433718279)) (lf 1548349) (lf 1826911) (lf 3277119)) (node (lf 8191210140077751713934) (lf 55530505183301) (lf 62129454227497) (lf 3342703)) (node (lf 1384489) (lf 1679555) (lf 132507057660081) (lf 98966515908636)))) (node (node (node (node (lf 1597575) (lf 116558836432926) (lf 1597575) (lf 1597575)) (lf 483373) (lf 15906480325) (lf 138553767657652)) (node (node (lf 10035389073414974177288) (lf 12885450816) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 3691405331) (lf 123709622509721) (lf 3178789)) (node (node (lf 7895918115861830975622) (lf 138553498501216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 139100905971869) (lf 1843297) (lf 3260747)) (node (lf 303139) (lf 56630687948871) (lf 1049465172316979368) (lf 3383707))) (node (node (node (lf 13221798021) (lf 16107044899) (lf 13221798021) (lf 13221798021)) (lf 11879686309) (lf 16040845519) (lf 139104060407996)) (node (node (lf 46732801122323) (lf 14228676692) (lf 46732801122323) (lf 46732801122323)) (lf 1396149973036613654) (lf 122060556427418) (lf 3244331)) (node (node (lf 50029859676187) (lf 1032299) (lf 50029859676187) (lf 50029859676187)) (lf 106115691405495) (lf 13134568226422340206660) (lf 3359067)) (node (lf 95119098552453) (lf 1646665) (lf 132507057627309) (lf 125353990062096))) (node (node (node (lf 13745036271623) (lf 131952670539816) (lf 13745036271623) (lf 13745036271623)) (lf 7449600047) (lf 132506252353681) (lf 794689)) (node (node (lf 117110136283269) (lf 116561655005256) (lf 117110136283269) (lf 117110136283269)) (lf 106115288604825) (lf 139103053766813) (lf 3408183)) (node (lf 10478164998020038606860) (lf 12953559225) (lf 1071984270166769830) (lf 3539301)) (node (lf 88858040197222780681601030) (lf 8560262142083443769540) (lf 1080995317913796814) (lf 117657945423896))) (node (node (node (lf 110512261177481) (lf 138550545711156) (lf 110512261177481) (lf 110512261177481)) (lf 106114751783081) (lf 1761367) (lf 3211535)) (node (node (lf 47832446984211) (lf 131955623329876) (lf 47832446984211) (lf 47832446984211)) (lf 35738221977629) (lf 53332690001951) (lf 3547567)) (node (lf 12953313433) (lf 55531042021381) (lf 7584161865) (lf 3391859)) (node (lf 26940786647049) (lf 1794255) (lf 1085498367919390896) (lf 116558702215196)))) (node (node (node (node (lf 1409359877) (lf 126454441230366) (lf 1409359877) (lf 1409359877)) (lf 10994736881380318609442) (lf 8707854109071898083468) (lf 8523833435)) (node (node (lf 1543675923) (lf 117660629778496) (lf 1543675923) (lf 1543675923)) (lf 29140480991253) (lf 119311307448473) (lf 3309861)) (node (node (lf 1261021641035644936) (lf 15772450916) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1564735) (lf 15101321433) (lf 3342673)) (node (lf 1351717) (lf 98531217785703672605851654) (lf 1007723) (lf 83572547584016))) (node (node (node (lf 4764803079) (lf 100066832859176) (lf 4764803079) (lf 4764803079)) (lf 15906218149) (lf 62127843385361) (lf 8523604031)) (node (node (lf 29138736029701) (lf 15033983072) (lf 29138736029701) (lf 29138736029701)) (lf 104465954168998) (lf 51133398294557) (lf 3457327)) (node (node (lf 120409073885339) (lf 16912466044) (lf 120409073885339) (lf 120409073885339)) (lf 105015911309471) (lf 130307497435301) (lf 3342685)) (node (lf 810742502202318980) (lf 57729259970569) (lf 8855504637150434525356) (lf 9664708624))) (node (node (node (lf 13745036271621) (lf 105565196386356) (lf 13745036271621) (lf 13745036271621)) (lf 16040468655) (lf 5704933395) (lf 3195139)) (node (node (lf 1237015) (lf 126457259802696) (lf 1237015) (lf 1237015)) (lf 4094124083) (lf 139103322218701) (lf 3359035)) (node (lf 14832345243) (lf 565315) (lf 1908841) (lf 3178857)) (node (lf 127005338443943) (lf 8560262142083443769480) (lf 7584211053) (lf 10201423896))) (node (node (node (lf 7379454317793767399558) (lf 13087719478) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 106114751766697) (lf 1540278906820018198) (lf 3211543)) (node (node (lf 84022336846697872777953286) (lf 125358687682646) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 95509714830349899516968988) (lf 69825364418639) (lf 3342661)) (node (lf 15101075615) (lf 125907840344261) (lf 132506789404901) (lf 3408249)) (node (lf 10920940892388331929608) (lf 1053962173398220994) (lf 1007699) (lf 126454307012636)))) (node (node (node (node (lf 4630683653) (lf 10604232734) (lf 4630683653) (lf 4630683653)) (lf 128655344124076) (lf 7449747535) (lf 2072701)) (node (node (lf 10403094675) (lf 12885778496) (lf 10403094675) (lf 10403094675)) (lf 11363464594523139899412) (lf 6376104027) (lf 3227943)) (node (node (lf 153933305774088) (lf 15772467302) (lf 153933305774088) (lf 153933305774088)) (lf 69823350956079) (lf 6913040483) (lf 3473749)) (node (lf 55528894308389) (lf 127008023060679) (lf 68726792429645) (lf 98965710602256))) (node (node (node (lf 79187223900077411688054791) (lf 109962437656616) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1433647) (lf 132505178595529) (lf 1040497)) (node (node (lf 46731190509573) (lf 15436636262) (lf 46731190509573) (lf 46731190509573)) (lf 106115288719541) (lf 68725718556749) (lf 3309875)) (node (lf 837756402579759250) (lf 4362592317) (lf 13208364209916567371846) (lf 3342687)) (node (lf 1368103) (lf 12101532530700077006856) (lf 69826438291503) (lf 92369177608216))) (node (node (node (lf 40133852274697) (lf 116560312827956) (lf 40133852274697) (lf 40133852274697)) (lf 1450033) (lf 51132995510293) (lf 3293443)) (node (node (lf 17044108140551) (lf 138551887888456) (lf 17044108140551) (lf 17044108140551)) (lf 12819341499) (lf 139103053717661) (lf 3277117)) (node (lf 10551960982613777399822) (lf 1614019) (lf 7584161895) (lf 3309933)) (node (lf 127005875364007) (lf 745551) (lf 132507192107241) (lf 10201579544))) (node (node (node (lf 918828892453732493) (lf 123157516910646) (lf 918828892453732493) (lf 918828892453732493)) (lf 132504104607913) (lf 999917878962077846) (lf 3473689)) (node (node (lf 100615582834823) (lf 131955757547606) (lf 100615582834823) (lf 100615582834823)) (lf 139100906021045) (lf 123710025195735) (lf 3293511)) (node (lf 15100780689) (lf 125907571875973) (lf 132506789404841) (lf 3539321)) (node (lf 101716705222793) (lf 7315529805) (lf 679987) (lf 10470015004))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ca30ec5970c39 0x11d249cc38f09d6 0x1e243a5493b88a6 0x19a43928478927b) (w 0x2ec14d493f8cf6 0x1e3c3924941850e 0x25163c786cc9287 0x46415589478cf6)) (q (w 0x1e1a4a4c0bb050e 0x70415447878f12 0x1abc0d48217064a 0x196432a865b0d1e) (w 0x4624a5c0050ca6 0x27c09f494d81d2 0x250c33d409f82a6 0x11d24a7c47502a7))) (q (q (w 0xa1c15549518bfe 0x1e324aac0f312a7 0xe6c23f478d8f1e 0x2cc14d49578a06) (w 0x256e0bb881c92b3 0x14fa4aec90f114a 0x1e3c38c495f8a3e 0x5bc40947258e4a)) (q (w 0x112428e4961830e 0x11cc392846492c7 0x18024b3c45312cb 0x1b123b6c6690eda) (w 0x124447a46c58ef2 0x1264468496991a6 0x22624b4c969091e 0x5c4404496b92c2)))) (q (q (q (w 0x1c6a4b5c96b030e 0x161c44d496d8f12 0x21ca2c3c8391126 0x20da4b7c8390592) (w 0x25be4b782c7059e 0x1f0c3df82c50f89 0x1b34154496f92de 0x25c633486c08d9b)) (q (w 0x1d0a4b9c39f0aa1 0x25c436647438e8a 0xe7c2414971853a 0x1c763bc871c92eb) (w 0x1de644984991131 0x25de47084991221 0x3da4bcc5591209 0x9dc10f46778cee))) (q (q (w 0x93412482a892f7 0x25f61ba846c849b 0x18ba4bfc2870539 0x181442f49818b4a) (w 0x1cf438849838c0e 0x261610b83e30d66 0xd524c3c1d90575 0x198c35a498984fe)) (q (w 0xa1c4b846b5842e 0x262e2fe853292e3 0x10261ea840907ad 0x18ba4c6c7890d85) (w 0x2646270898f8b56 0x1c844c9c7450d91 0x265e232829d132b 0x11943a6876b0e3d))))) (q (q (q (q (w 0x75415a49998a66 0x1c863a287209337 0x2676431818710ad 0x267e0bd81791131) (w 0x18ba0b4c1691025 0x25b43bb49a18b3a 0x1d424d2c4651347 0x135c28e47518f1e)) (q (w 0x26a62ff8464934f 0x174a359c6b3042d 0x76c15d49ab885a 0x4d609a84ae935b) (w 0x26be13b81ad0415 0x26c62d682790be5 0x1b0c15586650d9d 0x4a4d9c97f050e))) (q (q (w 0x8dc2f5480b9016 0x8224dac5890416 0x1e2a4dbc58904fe 0x1e2435246c58d8a) (w 0x17fc14d49b98d86 0x26f63b986589377 0x1c324dfc0050d5e 0x26f61f18005137a)) (q (w 0x1c324e0c2870531 0xa1c15449c38ee6 0xc04188821e938b 0xc4633186608603) (w 0x1184330c5fb0a5d 0x198e332871b0e96 0x1b4c395c7450e55 0x271e0cf81f28e97)))) (q (q (q (w 0x30423145678ace 0xda444949c9897a 0x114c23949cb9136 0x17c411985e8939b) (w 0xab2119c5e90b72 0x1d1438349cf8e96 0x1a0e33386828e0f 0xda423049d1823e)) (q (w 0x275605a87e693a7 0x1238ec71d0f15 0x1b3232cc65b0cb2 0x19f408f465b8cd2) (w 0x96412a83548cd3 0xa742ff84628d9b 0x275e02e811c8f17 0x276642e836910c9))) (q (q (w 0x276e440836910f1 0x1b52354c6670d51 0x75c10f46d58cce 0x277e05d897e93bb) (w 0x85a333c6670d95 0x1abc10b46cb937e 0x26fe2fe82a88d5f 0x278641f81db10f1)) (q (w 0x87a386c70d07c5 0x1dac3b442f985f2 0x1b0c3c4867c8ed3 0x278e49e87028d87) (w 0xa724f2c2690acd 0xc9c4a449e78176 0x1dac38249e981c2 0x275233fc67f0e0b)))))) (q (q (q (q (q (w 0x19fc08f49d58176 0x199438d84668cff 0x18c02f879c8ccb 0x27ae07082ae8e37) (w 0x11944f6c96d0cf9 0x1954329800493df 0x195619389ea8ca7 0x279a353c76b0d4d)) (q (w 0x27b408c49f18cce 0x39408e49f388c6 0x27de18e82ae93eb 0xa724fcc0e3100d) (w 0xa1c15649fb8d86 0x27fe05b811e93fb 0x28060cf856d03e9 0xa6a342c7810d09))) (q (q (w 0x214a4c9c6811326 0x20e2501c84309da 0xbe2502c87303b6 0x251c08c42f98606) (w 0x282635481f2940f 0x282e14e85fd0a61 0x102e2f8840b0bd5 0x1fa2506c06303ed)) (q (w 0x54c08b4a0f816a 0x284e26184629423 0xf441ea84490b19 0x1c087458d891a) (w 0x140c23e4a158012 0x286627f847c942f 0x17ca50dc1050905 0x120a2a2c5ef0a8a)))) (q (q (q (w 0x118a28bc4850a2e 0xbe2392c93b0e4a 0x87a50ec307125a 0x119217dc2fb0612) (w 0x12c15d43099396 0x278c1dd4a1f8092 0x16f42df898493c7 0x287c12c81e28b7b)) (q (w 0x40424182bb0572 0x175e2eb862c84b3 0x1d5238ec71d0c59 0x13ec40e47558ed6) (w 0xaea510c901126e 0x1d322a3c4830a8e 0x18f43ef474d8ed6 0x289631e87dc9447))) (q (q (w 0x1f6a513c4870901 0x9c1514a298c7e 0x1cc1eb4a2b804a 0x28be51287de945b) (w 0x246a518c63d11e1 0x18f44914a338c7a 0x28de31e888c946b 0xefa51cc0450aa1)) (q (w 0x11242f84437886e 0xc440024a3b8b06 0x15c42b589188623 0x28fe31e88f2947b) (w 0x24da520c1e10575 0x18f44964a438c7e 0xada523c931148b 0x11042f84a4984b6))))) (q (q (q (q (w 0x293631e88a49497 0x228a527c51f0a81 0x294e2d28a518c7e 0x150a376c6ef0dd9) (w 0x114c5094a558a3e 0x296631e887094af 0x296e18582fd043d 0x284a52ec63d10dd)) (q (w 0x87418a4a138182 0x114c39243158432 0x1a36377868c8e4b 0xdcc1f189c30de5) (w 0x190c32689349387 0x290e3228a4294bf 0x298646f83691235 0x173a2e9c59b0ba5))) (q (q (w 0xd841d645cf8b36 0xeae1b083aa875b 0xe021d4c3610751 0xd7c1c1438186be) (w 0x255e24689568707 0x16da2e8c59b0ba1 0x16642dc45b78b32 0x26ae2cd89aa8b73)) (q (w 0x16822d1c5910b45 0x6440e745a18b22 0x74e0c881d2839f 0xa4a0c8c19103a1) (w 0xd5c1b941d18326 0xdce1ac83948527 0xe5a1cac3590731 0x63c0d3439786b2)))) (q (q (q (w 0xe662c985c4834f 0x171a1b8c35706e1 0x164c2e045c58b26 0x170e2c985c28b83) (w 0x6a2290c5950a41 0x63c0d541a9831e 0x171e16589ae8357 0x26d24d7c0f313ed)) (q (w 0x164c2de49b584f2 0x252e0c7894a8b7b 0x1232fc65f0009 0x197400246578cae) (w 0xfe335803e800b 0x85a04dc6730135 0x1ab410b465d8d56 0x85e35882168cd7))) (q (q (w 0x94a339c6b704a5 0x1af40e842538d72 0x74635f81d08d57 0xb72356c6d705b9) (w 0x1c241f142dd8db2 0x1ade38583e28d63 0xf8a35cc70f07c5 0x1c4c1f146bd8e22)) (q (w 0x129e39784a687c7 0x148235fc7490a41 0x1dbc30045218e8e 0x18063b886008daf) (w 0x1ab230ec7850c39 0x1e3c25346ad8f1e 0xb763c482dc894f 0xfa36bc7890dad))))))) (q (q (q (q (q (q (w 0x1dac339403f8ed6 0x1a063a286808ce7 0x1a22345c7450d15 0x1bbc33846898dde) (w 0x26e377809a8ce3 0x1a6a129c6ef04a5 0x1e0437c469b8f02 0x1bbe3c087388db3)) (q (w 0x1ac232ec7810cb9 0x1e0c34846b18f02 0x195e3c186568d23 0x1ada335c7830cd5) (w 0x1dcc34946b78f06 0x1a7e3b9869e8d27 0x1bf2379c7730de5 0x1d9434a46f98ee6))) (q (q (w 0x163b280048d2b 0x1ae210bc765042d 0x1cf437a46b98eca 0x1bf639e86fe8deb) (w 0x197a37fc73d0e69 0x1cf435e465f8e7a 0x1a6637486988d7b 0x4a371c6e90dc5)) (q (w 0xd7c00943ed87da 0x1ba6460801286bf 0x4a1b0c3610025 0xfcc00943e787ce) (w 0x1c2641e801287e7 0x4a385c8bb0025 0x22bc009470f9156 0x1c4e44880128e23)))) (q (q (q (w 0x4a397c8c90025 0x23140094735919a 0x1cf645980128e73 0x4a3a2c8770025) (w 0x1f240094747917e 0x1d9645b80128e93 0x4a3b5c85b0025 0x441fb40138f4a)) (q (w 0x2e00583f68023 0x1afa007c00f07ed 0x65429043f7832a 0x14860cf8a0a832b) (w 0xa6235fc19f0a69 0x23523b7c19f1316 0x1b2a3b8c5730ad6 0xf623b9c28b0512))) (q (q (w 0x1e06224858306f6 0x1dbe4c6893d0edd 0x160c224837f07b1 0x3fc07c835e86ff) (w 0x1e160ed85508f07 0x25523c4c6d50555 0x2694308478f864e 0x11242c483d68f4b)) (q (w 0x89420189848f93 0x20f629885330b22 0x11e422c838d0cb1 0x13d435e445988ea) (w 0xda4470447989f2 0xc7444646bd923a 0xd841ea43218642 0x3fe07c80ff0f06))))) (q (q (q (q (w 0x1e0e436856510c9 0x216e48e85651269 0x21de44085651111 0x224647085691239) (w 0x22ae40a85691019 0x22be2b2856f11a9 0x22ce440856910f1 0x22de4738569119d)) (q (w 0x22ee3248643126d 0x22fe2ac85651241 0x2192460c4410a39 0x237a462c85d0ad2) (w 0x14ba464c91b0ad2 0x1bc41b848cd86c6 0x115c22a89bc92ab 0x269605a84669317))) (q (q (w 0x119a33fc67f077d 0xa6a4fbc11f13da 0x282e4c6896d1352 0x298e0e181c90d95) (w 0x4c2532c0db0cb1 0x2c408f40998132 0x4c60e38a4e8163 0x299e40a81730f5d)) (q (w 0xae2534c28f0555 0x2682535c109066a 0xcd440f4a6d8962 0x36408c4a6f911a) (w 0x17fc1554a718152 0x19ec4b6894508c6 0x29ce07081190cfa 0x2c00780110e25)))) (q (q (q (w 0x18c1b483be94eb 0x29e60e282ac94ef 0x24c4005800f0e69 0x29f615f82b894f7) (w 0x1e6a532c0e514c9 0x1cd253fc17d02d6 0x3841554a818216 0xcac10b86e69507)) (q (w 0x197c34b46e785aa 0x13408a4a858356 0xd6c1ab8460822b 0x1ac43ad85a0950f) (w 0x2a2e1128a898b22 0x9b6136865d0d75 0x11f235dc01f0a69 0x8942d04a8d873e))) (q (q (w 0xdc418886f6951f 0x14c2548c357003e 0x4143974a938b2a 0xafc4464a958216) (w 0x2a6612182a8952f 0x293a54dc03b0a85 0x47a54ec2450482 0x1dea54fc0590172)) (q (w 0x147c30885310e9a 0x119c1b6898a9543 0xa8a543ca8708c6 0x109429f4a1d943a) (w 0xc1c18287fc9547 0x2a9e3038936954b 0x2a6a554c6470c82 0x181c4634a9b8072)))))) (q (q (q (q (q (w 0x2ab63bb86109557 0x1df43084aaf8cc6 0x1a0c3bf4ab18d02 0x24da559c611023a) (w 0x2ade3208ab58c8e 0x2a9a55cc51f0a5d 0x68435d4abb8c8e 0x2af630388a48d77)) (q (w 0x2afe353877b0c21 0x14d2560c4071511 0x131a561c401080e 0x196439980a9014e) (w 0x1d82053c70d0d72 0x131e2c88a8f0d6a 0x1ad615f8aa50545 0x23c2552c4070a5d))) (q (q (w 0x152a562c6070c1a 0x147c54d4ac7873e 0x2b2e03183bc9593 0xaf2549c5911525) (w 0x190448e4acd83be 0x27d602989f4959f 0x1c2a568c02f0705 0x1c2e0058011001e)) (q (w 0x229a569c48912e9 0x1c1c3be4ad58c82 0x2b6632088e095af 0x2b6e3da81731039) (w 0x87a56ec64111e5 0x12c2424adf84e6 0x228453a4ae1857a 0x2b563278ad494eb)))) (q (q (q (w 0x198a571cab1023d 0x22921ffc3fb07fe 0x7da331c64f0c8e 0x16542974ae5957e) (w 0x3841564ae78b22 0x2bae32788a695d3 0x1c32576c01106c1 0x99435946f98df2)) (q (w 0x77c2a6426584c2 0x3c39e4aef8b96 0x1cf647e80110016 0x120a47ec6411205) (w 0x1182578c3a10216 0x108c2a14af388aa 0x71c28f855d0262 0x4744a3865495eb))) (q (q (w 0xe7c1eb494781c2 0x119257cc57d15ef 0x196c3514afb92da 0x24c40088a7a8cb7) (w 0x29ce05a8a7294f7 0x2bb256fc27b15bd 0x1ce2576c39b0742 0x2bf64948011001e)) (q (w 0xf3a57fc37907b1 0xf3a580c3d70052 0x1041e84b038706 0xe84085847e960b) (w 0x2c2620c873c960f 0x14ba585c0e11021 0xaa21b3c3670b3e 0x14fa2cfc31b0396))))) (q (q (q (q (w 0x69a20fc41f0836 0x18fc42741a78456 0x2c3e3218852961b 0xeea588c63d10a1) (w 0x10c51c4b1386d2 0x28e62d385f28087 0x120258ac64110a5 0x15944274b178202)) (q (w 0x77415a4b19908e 0x96c2a481e283bb 0x10ac1d545498096 0x24ea58ec4811637) (w 0x1bc41494b1f81e6 0x9745244b218ca6 0x26961b489a49493 0x2a22591c04703c5))) (q (q (w 0x39c1884b258456 0x1c341f1845901ba 0x2c9e349870c88b3 0x78a21bc05f086d) (w 0xad615a8b2984aa 0x17ca595c4d30c5d 0xda42334b2d8892 0x140c21e851c965f)) (q (w 0x127c25184629663 0x2cce07484768947 0x46259ac9450ee9 0x2cc08c4b378d06) (w 0x2d425e84669673 0xd6c1ac8b329677 0x2cfe4ca829a967b 0x22d25a0c6411195)))) (q (q (q (w 0x232a5a1cb41030e 0x2d1e4638b458c7a 0x1842555cb451555 0x2d264a18b458eea) (w 0x2d2e224848d0a39 0x336066837d08d9 0x232a5a0cb411169 0x152a5a6c88f0c86)) (q (w 0x15ac2994b4f873a 0x2d4e060829a96a3 0x18425a1cb431699 0x67c5a84ad795ae) (w 0x2ab25a8c35d06ae 0xc343174b55927a 0x2d1e3028b4696af 0x16ac581cb011605))) (q (q (w 0x2d665968449091a 0x22f413f839f1682 0x156446388c31152 0x20ec2ab85650ad2) (w 0x2d4430886231162 0x1d343bb8941167a 0x25b433389430eda 0x119439187190e3e)) (q (w 0x22e45a388ad0176 0x1f1c1ae835706b6 0x216443a82871686 0x180c46346239556) (w 0x188e31188cb0c7a 0x2d323c4c7890e59 0x199c3a746238c46 0xc9c1438a8290b3)))))))) (q (q (q (q (q (q (q (w 0x11f4024848090eb 0x1a2e34586d29153 0x119245ec0470905 0x230e1ab835b0176) (w 0x1842541c05f0239 0x1a2c1554aab8ae6 0xa1c36b468b82ba 0x2d1e143829a9683)) (q (w 0x4625a6c27f0be5 0x27be1ab835b13de 0x22e25a8c56b0c21 0x1ac1bf48b98c16) (w 0x2d6e27f84ae86ff 0x47a4d1c9a30c21 0x2d7e57c8b5d809a 0x26022a9c39f0aa5))) (q (q (w 0xeac23e4b61861e 0x2d9622483d896c7 0x11da103c1db040d 0x2d9e1ad83591692) (w 0xb9211ac235036d 0xc143f641398272 0x2c0420783828fdb 0x25441564b69879e)) (q (w 0x2c008871096d7 0x1b2a5b6c8ed001e 0x167c1568319012e 0x95c2e842a98552) (w 0x9be137897a84af 0xc042e582710bd5 0x1141d6459f8c5e 0xf661e783d9085a)))) (q (q (q (w 0x73a4bdc30f0fd5 0x73e29f85430496 0x2dbe05780c30621 0x2c00780110e91) (w 0x132c5ad4b718fb2 0x2dce4a882aa96b7 0x2dd64a1894501d2 0x2bf6494800b15f9)) (q (w 0x2dde01580230401 0x1e123b9c7730535 0x29e40d44b798af6 0x1abc32f869301ea) (w 0xf423b46938d66 0x1dd436a8943055a 0xe5a53cc0f50efe 0x2ac408c4b7b8836))) (q (q (w 0x261e085898696fb 0x20ca5bfc0b516f9 0x19044194b818c7a 0x2e0430388309707) (w 0x208c32188329703 0x2e1e3208828970b 0x118a5c4c04d0415 0x17408f4b8b9346)) (q (w 0x2e160c38b84971b 0x80a5a2c9451689 0x158c3084b8f835a 0x2e4e0d7820a9723) (w 0x2ab25cac2e71341 0x2e144144b97931a 0x2e163de8b839706 0x2ce25ccc6170dad))))) (q (q (q (q (w 0x6043f180b313f6 0x64c0bb880101c6 0x2e145c08821031e 0x20cc3218823170e) (w 0x27ee1738a6c9003 0x17ac2f984290ba5 0x20a40c088228853 0x208e41986410c86)) (q (w 0x29b62d584470be5 0x20b4246844916bd 0x20ac2b48559104a 0x1a0440088270c06) (w 0x184432088290d92 0x64c14e898d0eee 0x2cc31f882f031e 0x2e0c3de88230fc6))) (q (q (w 0x63e4198b811042 0x26420c9c49112e9 0x63c41847bd861a 0x1f1a0c7c8330c7a) (w 0xd740ca47c79686 0xfde1ae83f6832b 0x1f1a3f1cb3d0f8d 0x124c3c048019186)) (q (w 0x20862ac8a548f03 0x2b22411c559149d 0x12641bf48258ab2 0x209e2ac8aa086ff) (w 0x29da414c48d1661 0x27bc3e3482b8ada 0x167e2bf859e905b 0x1de03b800700f1)))) (q (q (q (w 0x1e6069800901a9 0xffa069c55d0261 0x15ac48940d587fa 0x12e41f141318ac6) (w 0x67c29943ff8966 0x136c5b0482f8a3e 0x15645aa882e9063 0x274c4fd86be9067)) (q (w 0x1ddc4b6893d0ede 0x1dda35fc5690c22 0x1b2a461c6111416 0x90c16a80971536) (w 0xab40f9829d0532 0x1b543548667138a 0x1b2e0c781c7050e 0x1b2c0f982230531))) (q (q (w 0x71c14386a90cce 0x93c32d81f28d97 0x34c0e3855d153a 0x2a6c04b865e8cb7) (w 0xa7429982ad003e 0x1a8c4c6893d128a 0xa9431182870d4a 0x71c2ae819f0a3e)) (q (w 0x5c14e46a5831e 0x188c14386670d96 0x115c30046cb854a 0x2a3c32f83710c26) (w 0x641d984030bb2 0x1d3c2998531107a 0x7d40f980370d96 0x197437a875b0d4a)))))) (q (q (q (q (q (w 0x2bd415286230d66 0x147c0e3855d0a86 0x164c0cf82870cb6 0x180232dc18f01a6) (w 0x180222dc61b08b6 0x1bcc30a83711316 0x63c201870d1512 0x194c22a89548c2b)) (q (w 0x185430d845b0c02 0x100c2ec82250cb6 0x1d3c29985310766 0x2bd415286230d96) (w 0xdc0f980d30b26 0x71c2ae854303ea 0xa7222dc18f0a3e 0x14c0fa45d9834a))) (q (q (w 0x63c59046018392 0x196e4ca82a08c2b 0x18ba352c4db0fd5 0x250c5b546cb881e) (w 0x216429946f3928a 0x54c49d4859853a 0x26fc2a041538232 0x46a4aac2450486)) (q (w 0x18f449a499181d2 0x24124caca431266 0x245c38549bf959e 0x1124249851c8e17) (w 0x27ee2b5885293df 0x26f252ac64b1269 0x24ec23980dd071e 0x1cec27e49bd831e)))) (q (q (q (w 0x12d42304a778d6e 0x63c188861507c6 0x3bc14782ac9543 0x194c33a80c4851f) (w 0x8840d540c5831e 0x2ec0548a848ceb 0x7d408d82210172 0x8860c7806303ee)) (q (w 0x3a45a886f30ee9 0x2b265a4893a950b 0x240a567c63d14f5 0x207a278c4f109de) (w 0x13c6278881109da 0x22bc48c856911b9 0x2bd63208936915f 0x2c86487863d1221))) (q (q (w 0x26b2598c63d121d 0x440094b3d8592 0x4e3d9800f0016 0x199c5a1c93d0a41) (w 0x2ec308877f0eee 0x104022847e9693 0x2d7e1cf8a1896ab 0x2d8619380f3055d)) (q (w 0x2dae07184f508e9 0xc445c0c701072d 0x47408c80370172 0x250c599818f14e2) (w 0x18443bf87750d06 0x2612538c0e308a6 0x2e0e0c784f309ee 0x16f25c2c0e30239))))) (q (q (q (q (w 0x63c53145bd831e 0x20f60c7883c94c7 0x12329c18f0ca5 0x63c32b4005831e) (w 0x262e0c7898a8caf 0x1962188c18f0621 0x63c32f4659831e 0x1ace0c786b28cbf)) (q (w 0x1972357c18f0d5d 0x63c335465d831e 0x85e0c782168cd7 0x2612543c18f150d) (w 0x63c1324985831e 0x9b60c7826c84cb 0x2a42053c18f014d 0x63c2634a91831e))) (q (q (w 0x1b9e0c786e6898f 0x1162532c18f14c9 0x63c1544459831e 0x1dce0c787728553) (w 0x1a4a5b7c18f16dd 0x1564441418f831e 0x15e456346939102 0x76c2bd854c970f)) (q (w 0x23dc0cf88428af7 0x14c420185a09737 0x20be0cf851f105e 0x1d925cec0e902a5) (w 0x242c008800b001e 0x2e8618883e2973f 0x2e8e27084cf16e1 0x17ca5d2c1050901)))) (q (q (q (w 0x2ea62248ba78b4a 0x19043ee87db0fa2 0x1b2a5d5c63d0c7e 0x67c14e46cb881a) (w 0x8240138202975b 0x23844f488ce975f 0x2ec643c885d101a 0x2ec5d9c0b30fdd)) (q (w 0x278e4f1852e976b 0x2ede27b838708e5 0xe2c1c68b6f07ed 0x19de32b86769773) (w 0xc4a5ddc0e302a5 0x31210ec219043a 0x13a438640c5812e 0x8ec03f4bbd89d6))) (q (q (w 0x2d4e1778b52977f 0x11b25e0c3651741 0x32e1be80cb092e 0xdf4236802507a1) (w 0xa1c07482aa892f 0x2f164d184669787 0x1ddc333896d0f15 0x2f1e308878b8efe)) (q (w 0x9fc4264bc9833e 0x11242f44bcb9252 0x2f2a5e6c5990b36 0x24c25e5c5730ade) (w 0x9fc4948bcf8c7e 0x2f4e0cf81f897a3 0x28265a88a090efd 0x24a25a8c1010575))))))) (q (q (q (q (q (q (w 0x71c4e24bd58c7e 0x2f66320893097af 0xfd41f883eb173e 0x1c2c0cf878a97b7) (w 0xfac31786030962 0x2f762cc83f507e2 0x46a4f5c1c713d5 0xadc4434bdf8176)) (q (w 0x291a5f0c1bf038e 0x2a12523c9170c06 0x2f840fb4a85838e 0xa0c5ea4be18aba) (w 0x2134498805d0f66 0x2f540c387d897ab 0x2f5455f8be097ab 0xd2c12f8bd91216))) (q (q (w 0x2afe523884d0aba 0x21ac05d8bdd0c21 0x1664595860711da 0x24c4426855d148a) (w 0x2e7a1a6c34d148e 0xfd4498834d0c82 0xd3655f83eb07e2 0x1d445eb863501a5)) (q (w 0x67c0f986a3128a 0xb34443886b038e 0x2afc1a687d9058e 0x2134523855d04be) (w 0x2c8c15c434d9262 0x1a0459c455d856e 0x24b2351c6c90c6b 0x2f441a648878c0e)))) (q (q (q (w 0x6fc1c2854e869b 0x1bce07486f2925b 0x2cca523c3111701 0x242a55fc2ad0bfe) (w 0x18fc3208929179a 0x155c5e5893111b6 0x1845e94b238c22 0x15f42bb88db0e16)) (q (w 0xfd41f883eb0aae 0x7dc49683bc9657 0x10cc46d8bcb00c2 0x21ac59585e9179a) (w 0x9fc009884d110e 0x1904494890b0506 0x97c498863d0c7e 0xfd41f883eb0b36))) (q (q (w 0x1aa41a6891f0b32 0x2c8c3be87070efe 0xfae0638360869b 0xaba1f8c6431261) (w 0x14c21fac82108e2 0x2d8a48fc227045a 0x190c450492d9152 0x71c1fa8a849647)) (q (w 0x1dd43a8877f0daa 0xd341f888a087eb 0xfc602588bc869b 0x80a450c04b0755) (w 0x282a45ec531032e 0x67c14c4a858176 0x2d8e1b484649657 0x221a1decad70779))))) (q (q (q (q (w 0x280443588878c7a 0x2b2c1c28555037e 0x1dfc3be86a90e0e 0x236c42680630c22) (w 0x15dc2be857f122e 0x17ac2ab87d91262 0x24a42cd85ef0866 0x29122aac34d0b32)) (q (w 0x21361b488ed0c0a 0x245a443c8871261 0x236c2f58585109a 0x16642cd85ef0892) (w 0x2ec08f4585869a 0x16142c7860911da 0x1df43418707077e 0x221c43586110efe))) (q (q (w 0x113c46d87b300be 0x10cc2aa8bdb0892 0x166c2f585ef0aae 0x24a4498834d0b32) (w 0x69c297434d8fb2 0xda450541a78a66 0x12d457945558176 0x2a408d458586d2)) (q (w 0xdbc299459981ba 0xe4c410459b8342 0x2ec46141c98392 0x1abc0e286588f67) (w 0x37407383108fb3 0x21ae173862e909b 0xd32443c2c10571 0x1241d4434d979e)))) (q (q (q (w 0x23b64d683aa91b7 0x3a401b8035157d 0x24a601e8310922f 0xd32522c4db16ad) (w 0x24c44858b23030e 0x93c2a0434d97b2 0x23b4242490b848e 0x14c073811a91db)) (q (w 0x2afe01e81f69263 0x2b24239803b0189 0x18443ba894308a6 0x6840fc40c58f8e) (w 0x38c5be41a1802e 0x2c8e30a846095af 0x2134188839308ed 0xa4c24f8af296af))) (q (q (w 0x129a5c0c6f707c6 0x2a9423042db85b6 0x1aac3b644a786da 0xe62355c597042a) (w 0x7a452788210846 0x1d843b38a8f104e 0x2d5c32181e9953a 0x2a96250876c953b)) (q (w 0x2a8e4de838f1545 0x293c0f9819b0b79 0x108454588269797 0x24ec23b81ef0946) (w 0x1a0c54e80dd0b32 0x1dd43a889430efe 0xdbc231840106ae 0x1ddc4b6845308ca)))))) (q (q (q (q (q (w 0x2a8c3864a8b8c22 0x114c00286590d56 0x1db254ec7511286 0x209c41e86250522) (w 0x24ec23b81ef0842 0x12d454e80dd0b32 0x1a0c28f81c91516 0x1d444a1893d0efe)) (q (w 0x118c20083570eea 0x25b4229846506de 0x98613086110eee 0x166635c87330989) (w 0x213425187370989 0x1dd44a1847708e6 0x118c232840106ae 0x18963bb896d08a6))) (q (q (w 0xf541e984490935 0x1cce1ef84c48d73 0xe1441ecb5d0d71 0x2f2a545c11108de) (w 0x13f410a8a9303d6 0x1b6437786b1072e 0x192426242158842 0x1dfc35482150e62)) (q (w 0x2b5c3ba8751127a 0xda4231840106ae 0x128c327845308ca 0x14c308877712da) (w 0xe5c54986f8842b 0x175410a826103de 0x118c2008357127a 0x128c229846506d2)))) (q (q (q (w 0x1084308877712da 0x2a7210aca5f00a6 0x12dc5be80dd01ce 0x119420083570eea) (w 0x1ddc4b6845308c6 0x13dc42942618c22 0x181c45d46d987c6 0x11dc0298abe8ddf)) (q (w 0x1aaa37cc84d0622 0x127c05346ab8b2a 0x274c1c680d515ce 0x25b4229882b06d2) (w 0x1df43838777127a 0xe5a053c4210172 0xc4438083e30b0a 0x2a8e1b684608b0b))) (q (q (w 0x2afe18883ff07c6 0x34c14785931741 0x2a4c35b4b5d838e 0xe5c14786fb03d6) (w 0xdbc48b8b5d148e 0x2644251840106d2 0x1a0c36a846308ca 0x1ddc49e896d0efe)) (q (w 0x2ccc21087e30ea2 0x250c074893b08a6 0x1612147c6110eea 0xda405380d515ce) (w 0x24f44b68a471056 0x10843be87070eee 0x27d4053c0a90172 0x1f8e0bb88068b0b))))) (q (q (q (q (w 0x181c4ae491790e6 0x25ee183897a96bb 0xb6e2fc82db03a1 0x229440e816b0ff9) (w 0x2f3653e888c9797 0xcd453e4bcf94de 0x229431e88a697a3 0x22945e8881c97ab)) (q (w 0x2f3c5ea4bd99116 0x1bbc3038bd90c7a 0x2f3e56480e301ae 0x7d40fc824103a5) (w 0x2f6e5bd851297b3 0x128c54e80dd16f9 0x1d440e48bcf052a 0x147c253859b0eea))) (q (q (w 0x18443bb896d127a 0xafc15b4bdd88a6 0xe642eb895c97c3 0x1e1c5f081bf149e) (w 0x175e3ba87510eee 0x21fa5f0c05d03f1 0x29bc2eb87e90302 0xb5c1098607114e)) (q (w 0x13cc3b1876d03a2 0x13a45b5849f094a 0x2a7432b865f07be 0x129c5ee80b50152) (w 0x114c28f81c90b36 0x24f44b686ef052a 0x1dd43a889430eee 0x1ac22ebcbcf0c22)))) (q (q (q (w 0x131431287310842 0x118c23284010946 0x18963bb896d08a6 0x13ac5be884d07fd) (w 0x1ddc4b6845308c6 0x14c08d46b18c22 0x229a3b1c84d0622 0xc1cb4a9d89ee)) (q (w 0x21343b186fb08ee 0x2a74001c3e30d6e 0x250c3bf8683113e 0x119420084a30eea) (w 0x1ddc4b6845308c6 0x35c5e64bdd8c22 0x13dc27c847714de 0x114c3ba89430842))) (q (q (w 0x2f8e31e892e979b 0x2f340014be59256 0xdbc3038bdd17ca 0x1194251840106d2) (w 0x1dfc341845308c6 0x1dd44a1877712da 0xf40fa4bcd8c22 0x39c029847717bb)) (q (w 0x1a740898bd897cb 0x2f94053865708ee 0x250c3bf86a908a6 0x2f9e05480b90eea) (w 0x1bbc5f4c60717a9 0x1ad635a888a97d7 0xafc15183050ffd 0x1ad431e8197111a))))))))) (q (q (q (q (q (q (q (q (w 0x2f9c05281970c0e 0x2fac3088bcd016a 0x175e3778bcf0bae 0x2d40cb87ed0545) (w 0xafc2328533014a 0x188c1ab835d111e 0xcaa1aec93d12da 0xf8c14686e516d6)) (q (w 0xab432b824f0c72 0xfd40698b57094e 0x1b5428f81c70392 0x1ddc49e896d0efe) (w 0x114c59984210ea2 0x1dd44a180e91276 0xa3c05480b90c22 0x2e0c372832a8393))) (q (q (w 0x29c412184a70cd6 0x17f414681f70336 0x14c5f2838d055e 0x72405381c514f2) (w 0x25b43bf86a90daa 0x10841478777127a 0x3a449d84531666 0x14e30887751286)) (q (w 0x14c2c980d30b09 0x3a4599828f1276 0x250c3a8835d0bae 0x1dfc3bb87750d06) (w 0x14e37784530c22 0x38c053cbd11005 0x1bbc41c8ac901ae 0x1f920cdc053106e)))) (q (q (q (w 0x181c4288a570302 0x11941b786b1108a 0x25b4425883b08a6 0x14c41c86110eee) (w 0x21120e2c19b0dde 0x1f940e4c1811406 0x11bc0cd81c5016a 0x66e02986ef1072)) (q (w 0x2d43f2846f0391 0x24ec3bf8683129a 0x18443ba894301d2 0x1bbc02988390336) (w 0x6ac10781d080a7 0x1a5c2508bd90eda 0x18c1c384590d3a 0x185432b865f07ee))) (q (q (w 0x39c06e80e9109a 0x10044a1847306b2 0x7162c18ba68337 0x247448888311269) (w 0xe2c54f86148393 0x1aac0cd41d186b2 0x39c06e80e9000a 0x66e4a1847306b2)) (q (w 0x66a0e8c40103a1 0x118c23281d1153e 0x1dfc3548683052a 0x114c239877712da) (w 0x37430887751286 0x18ba0e8cac901ce 0xcae25882af94a6 0x6ac0fb820d03a5))))) (q (q (q (q (w 0xd0a1aecbd90cea 0x83c1068227065a 0x1ffa106c6750356 0x192449b41c98392) (w 0x193432181c98392 0x74405a8be90c9e 0x18fc444420f80a6 0x66c1c58614865b)) (q (w 0x11cc1ac80e701ba 0xa8a0cdc4011286 0x29fa151c197152e 0x7e41208087011e) (w 0x1ffc18282a303ea 0x11841fd84050c7a 0x181c5e58aa1097e 0x1aac1ae838b071e))) (q (q (w 0x14337869d0d2e 0x2e408986570cbe 0xcf40e880a5016a 0x39c0718359041e) (w 0x2b2423980e901ba 0x1aa4029829508a6 0x1ddc4b6877f0ce2 0x21e30887751286)) (q (w 0x1aac565841d07c5 0xd5c42680050c2a 0x23e23880dd01d2 0x1dd40298295153e) (w 0x21c251877d0e0e 0x10043bf86831262 0x25b4229846308ca 0x7465be86110eee)))) (q (q (q (w 0x13dc107c649114d 0x25b45de8b81098a 0x196418880b50eee 0x1435586530e62) (w 0x2e405484530eea 0x127c14a80e901ce 0x1df4383845f0776 0xa8e23881130c22)) (q (w 0x202444c816d0fd5 0xfd627e8643060b 0x127c15183db0972 0x1cec07180b5010e) (w 0x74405c80a90cae 0x10ea151c05301ce 0x8340fc826704d2 0xf7c2798acb114e))) (q (q (w 0x38c0478bbd0c2a 0x1c54372865908e2 0x197c34b80050d56 0xa5407480e70cae) (w 0x1cec07183f4841b 0x2baa134c0e70cae 0xf6c1ee826909da 0x114c1518461041a)) (q (w 0x1aa4376877500a6 0x1c1c3bb896d0efe 0x2d404386110efa 0x74408980a90172) (w 0x5ac0c088128227 0x13dc134c7ff041b 0x9a2151c49f07c6 0xa8c230808f09e6)))))) (q (q (q (q (q (w 0x39c14a8453177a 0x181c5e5426981c6 0x13f431e833d0547 0xa8a1fdc3dd07b6) (w 0xcf413483fb0c8e 0x196439d86ab0226 0x114c32b80050622 0x25b43ba8053052a)) (q (w 0x18443be87070eee 0x2a405c80b5010e 0x74407180e701d2 0x2f92089c0531172) (w 0x1a6437c83110cea 0x140d58be484d3 0x250c10886ab0d2a 0x1cfc05a83f48357))) (q (q (w 0x2e40548b6704d2 0xa54029877f0d52 0x250c08984770842 0x21c24f84530eea) (w 0x227a108c61103a2 0x144410842a38c92 0xc3c3ff4211810e 0x5fc3da43f59302)) (q (w 0x24741fa87fd121e 0x229c5c2805d14be 0x1a0c0d583e3097e 0x2a45b38269016a) (w 0x1aa43ba89430172 0x114c14a86110efe 0x27ac52343f58962 0x2e1418e89f500c6)))) (q (q (q (w 0x13bc27d83f5114e 0x1a0c36a849f0422 0x2d9c04384770842 0x74405c80a90226) (w 0x18443bf87751286 0xd72108c45300a6 0x195c32f869d0d2e 0x2e04031838b071a)) (q (w 0xc121aec4fd07ba 0xd72182c1d1016a 0x1ddc4b681ab0c86 0x9a439f84770842) (w 0x250c05c80a916ce 0x18443bf86a90eea 0x182c53041ab88a6 0x8ac113862d0c0e))) (q (q (w 0xa34359826503f2 0x197c110876d0382 0x18c1c5838d07ee 0xf742528b81075e) (w 0x6ac32184fd07c2 0x10843c38683060a 0x9a439f808708ee 0x2e4054811316ce)) (q (w 0x1aa43ba894303a2 0x118414a80530efe 0x18443bb896d0422 0x192c45141ab88a6) (w 0x47402683d50b06 0x227c1f183651126 0x10841c286831136 0x44c5b3826908ee))))) (q (q (q (q (w 0x250c0e880b90152 0x14c3bf86a90eea 0x8442308363052a 0x114c308877712da) (w 0x143c24d808709d2 0x44422e846f0356 0x722089c1ab0c9e 0x13ec453864d016a)) (q (w 0x744029811309de 0x6044824087810e 0x44e05a860b0fea 0x191c30586071235) (w 0x14c0e880870226 0x1852089cb0f010f 0x270a0d5c0190766 0x46c21080190766))) (q (q (w 0x6408f41c988ee 0x1dfc34186b103a3 0x1ddc4b6845308ca 0x128c0e442118c22) (w 0x118c23284011276 0x5ac401422188a6 0x29c41b422b81c6 0x88406b80e901c6)) (q (w 0x212c41d81131072 0x25b43bf868300a6 0x18443ba89430eee 0x2c3c41c4053810e) (w 0x2d43f2822b014f 0x29a089c08700a6 0x604422422b810e 0x14c05a87e50456)))) (q (q (q (w 0x44c49d8a03010e 0x21c30887751286 0x247c17a405388de 0x215c0cf82a10512) (w 0xa84176882e810f 0x298c4f24113833e 0xa84144811305da 0x21c3218871033e)) (q (w 0x1284523851f0eda 0x1b8426283df07c2 0xa82043c3590cbe 0x44e5a4819f0c56) (w 0x21c089864910ad 0x24f433386a906d2 0x118c232840101ce 0x1d8439b877712da))) (q (q (w 0x114c23983590ec6 0x2b2406e87751286 0x514308877f0d06 0x9a612581f68457) (w 0x229445383010655 0xc161a6823f1136 0xaec44086031115 0xc141328a0d037e)) (q (w 0x12843b682890d66 0x1cdc06b84c507c2 0x65434181450ec6 0xe2c5ec81990cbe) (w 0x6ac32b869d0c2a 0x11cc1ac80e701ba 0x66c07484011286 0x1ddc4b6846508c6))))))) (q (q (q (q (q (q (w 0x18443ba877f0d52 0x11620cdc4531592 0xe1c0cd84b50546 0x39c06e822b0c2a) (w 0x250c23983591592 0x118c23284010eea 0x18443bb896d08a6 0xae418b863a8337)) (q (w 0x229c21189e70bf2 0x215c43983e3033e 0x114c2398359113e 0x67c17782a08457) (w 0x12dc115864310e2 0x24f433386a9010e 0x100407480d70f1a 0x1d8439b80e708c6))) (q (q (w 0x250c23983590ec6 0x1a0c56480dd0eea 0x114c23283690efe 0x21e308877712da) (w 0x21c52b81130fcd 0x114c231877f0cce 0x66c308877712da 0x66e0d5811e810f)) (q (w 0x3743bf8683010e 0x11cc1ac8ac901ce 0x119420087751286 0x1ddc4b6845308c6) (w 0x85c36f40878c22 0x2a7c043421785ea 0x21e308877f0d06 0x215c115c64310e1)))) (q (q (q (w 0x21c182c0bb0547 0x21e088805305a2 0xb46402817710c5 0x24da195cac901c6) (w 0x168431f835d8c5e 0xa842ce822d05ce 0x199c1958b49033e 0xd6442687610efe)) (q (w 0x2b243ba894308e6 0x118c23284010962 0x18443bb896d08a6 0x3743bf86830336) (w 0x1dd44a1847306b2 0x11942008ac901ce 0x1ddc4b6845308c6 0x44c52c432b8c22))) (q (q (w 0xe1c5f1845887bb 0xcac25a83dd0c2a 0x199c23184650802 0x3743bb896d0efe) (w 0x11cc1ac8ac901ce 0x18443ba894308a6 0xcac10689d48657 0x21c54f8ac901c6)) (q (w 0x14c308877f0d06 0xc28f8260810f 0x21a4438862509ee 0x1dd44a1877f0d06) (w 0x118c20083570946 0x25b4229846506d2 0xe14786110eee 0x1d8c1778a9d07c5))))) (q (q (q (q (w 0xa842c8828b0c4a 0x1a0c5a4819f13ce 0xd5c251877f0cce 0x114c23184650802) (w 0xc308877712da 0x21a404781c88007 0x23e1ab89311286 0x37430a8063023d)) (q (w 0x1dfc34181c99262 0x118c232840106ae 0x9863bb896d08a6 0x165c2ca828b0ed9) (w 0x11dc08d82210356 0xc04782610657 0x1df438387751286 0x128c3bf86831262))) (q (q (w 0x118c232840106ae 0x18443bb896d08a6 0xf8c27b88708007 0x46a130c869109a) (w 0x215c1308477042a 0x199c3418113051e 0x128c3ba89430efe 0x118c232840106ae)) (q (w 0x21c0018a5708a6 0x14c308877712da 0xcac1ab81c88007 0x128c4988943011e) (w 0x118c232840106ae 0x9845be408f88a6 0x119420083570946 0x1ddc4b6845308c6)))) (q (q (q (w 0x13dc1ae41c98c22 0xa2c173876307c6 0x16442ce89e70542 0x199c0e48b49033e) (w 0x10041ab84b10946 0x23c229846308ca 0x1ddc4b6877d0e0e 0x18443ba877f0d06)) (q (w 0x1f9c0c088628393 0xc0e48a570226 0x1a0c2298463011e 0x1ddc4b6877f0cce) (w 0x18443be87070eea 0x21ba001c08700a6 0x14c182408794b2 0x6044ea408f8006))) (q (q (w 0x2ec431808f0227 0x1a0c54f80530006 0x21c2001c6110efe 0x193c17a408f8c82) (w 0xa843708289123e 0x67c32f852713ce 0x1dfc333836f1692 0x2b2407380dd127a)) (q (w 0x1dd44a1847306b2 0x118c25d84651392 0x1ddc4b684530176 0xe1c1f141c98c22) (w 0x39c06e884d0c2a 0x7240cd421586b2 0x2ec23184650972 0x3740738359011e)))))) (q (q (q (q (q (w 0x1a0c2298ac908e6 0x250c3bb896d0efe 0x21c20cdc6110eea 0x14c0cd81c989da) (w 0x24bc10842618006 0x13b413088010176 0x1ddc4b680030336 0x29c001c0530c22)) (q (w 0x2b24071880302ee 0x2df2053c003108a 0xdbc36c819b909a 0x1194200884b1076) (w 0x29c251845308c6 0x2ec308877712da 0x9860018053106a 0xa3e426801913fd))) (q (q (w 0x88442984f707c6 0x250c3bf868304c2 0x1004425883b0eea 0x128c229846308ca) (w 0xc41a80bb014e 0x14c308877712da 0x13dc0cd83e280a7 0xdbc25184630802)) (q (w 0x25b422980bb08ca 0x200a053c6110eee 0x986071819b82ee 0x14e0018b1500a5) (w 0x1faa182c6430f89 0xd7644c832b82f6 0x215a1eec6431579 0x18f41ee83e18c86)))) (q (q (q (w 0xf7402987de87bb 0x15f422483ce87eb 0x10160b8881e87f7 0xf7443883dd154d) (w 0x2444324832a883b 0xf741fa841d14ae 0xf76308877712da 0xfd63e086070fb9)) (q (w 0x61c20ec607121d 0xcf402983f5133a 0x11c64cf87f28877 0x1f7c24dc33d030e) (w 0xf7421d8a570c7a 0x18443bb896d00a6 0x10ee4c08a2887bb 0x1296452860710ad))) (q (q (w 0x71c30a802103e9 0x2e82253c1ab0716 0x244227ec36b070e 0x190c4974527830e) (w 0x16460c3889e8b0b 0x70e1c781c31309 0x1ffa2c9c2d90ed9 0x1f7c25e85d782f2)) (q (w 0xf740298ad50c82 0x18443bb896d08c6 0x260448643dd88a6 0x175c3ef462b8c7e) (w 0x19ae0f085508c73 0xae41978333043d 0x13045d0466f869a 0x293205fc0bf096e))))) (q (q (q (q (w 0x1db2338c6430c0e 0x1e6a2cbc5970b2a 0x2f6233ac171030a 0x18fc2e146958d3a) (w 0x170e1ef86170c76 0x21fa30bc6431499 0x5dc3dd4699830e 0x2cc235ac7d10d63)) (q (w 0x181c36cca25030e 0xa82338c0530ce2 0xc1236fc19905da 0x19c41f0430580a6) (w 0x66411182a08dc3 0x1bbe30183088dcb 0x8940fc46f988a6 0x67c290882f009a))) (q (q (w 0xfec14983d1113a 0x1be41d784990892 0x1aa4321863f1146 0xe1449e877f0cce) (w 0x119420083630c3e 0x1bdc3bb896d08c6 0x11cc01d83110ec2 0x114c30887751286)) (q (w 0x226a37cc7c71592 0x67c1738643055e 0x1be4145829d0536 0x118c258877f0cce) (w 0x18443bb896d08a6 0x84c19185c28df3 0x1854253894b09fa 0xc440cf81990ece)))) (q (q (q (w 0x1b5414380ef12fe 0x1e343bf86670d52 0x1dd44a184730076 0x118c23284011592) (w 0x18443bb896d08a6 0x1be43218898894f 0x226c17382ae8b87 0x6741b786430542)) (q (w 0x118c23284b10b86 0x1ddc4b6877f0cce 0xd72157c61108a6 0x1b8415786430182) (w 0x1f02157c053060a 0x160c1e74305933a 0xc121aec4990892 0xabc19e867100a6))) (q (q (w 0xa8411685a08b87 0x1ee2338c19f0a42 0x260427e830d096e 0x1f6c33887d30526) (w 0xc4437b87610c7e 0x24f43bf86670f8e 0x1dd44a184730076 0x12c43eb861f1592)) (q (w 0x114c23184650802 0x1b86308877712da 0x10ea358c0ed0d61 0xdbc15087d305ce) (w 0x199c35886e1033a 0x12c42328ac90efe 0x1ddc4b6845308c6 0x674253443b8c22)))))))) (q (q (q (q (q (q (q (w 0x6043dc44a792fe 0x14c21d80c10d63 0x18ec12282688877 0x1db414486af0652) (w 0x2f641fb84a10332 0x18540d5838b09fa 0x199c354863f0ce2 0x10043c6893d0efe)) (q (w 0x1ddc4b6846308ca 0x1a7418887610cb2 0x250c239803b0cae 0x2b2422986110eea) (w 0x11cc01d87c70cee 0x114c30887751286 0xe2c5ec41ab9592 0x61c21d42458766))) (q (q (w 0x6aa134c5c3055e 0x67c1b7829d0516 0x114c232877f0cce 0x10ee308877712da) (w 0xa6c370c2e70c55 0x199c0ce81ab0516 0x114c23184b10efe 0x2414308877712da)) (q (w 0x6ae30f89090876 0x24140d586e10541 0x187c3bf86670876 0x114c23184b11212) (w 0x129c308877712da 0x18443bf86670f8e 0x30423841ab9212 0x170c13487d10356)))) (q (q (q (w 0x6ae02982af067a 0x185a134c4b705e9 0x6ae02981ab0db2 0x1abc0e1869f17b1) (w 0x19040d541c383ea 0xabe301891c8357 0x98c0fb824b0bb9 0x92e157893683ef)) (q (w 0x67c30a84fd096a 0x5240af42638802 0x1acc17a8249048e 0x247c32685db0ace) (w 0x18a430a85210ce2 0xa8412285fd0512 0x1b7434e8263053a 0x196432b865f0ec2))) (q (q (w 0x1aa43e386770622 0x24f43bf86670d1a 0x25b423184650802 0x250c239803b0eee) (w 0x2b2422986110eea 0x229c29387de8293 0x24744c08a5f048b 0x67c1738629126e)) (q (w 0x12c4145829d0536 0x70c36d826884c7 0x1b9412083410cba 0x7d40fc82890c52) (w 0x67400c829d0542 0xec20087c70292 0x1dd44a1847304c6 0x1ddc4b6846308ca))))) (q (q (q (q (w 0x1dfc354866708a6 0xf744978ac90c22 0x1ffa0a4c1ab00a6 0x3043ef891102f6) (w 0x17140f785dc8387 0x101c1fe8213077e 0x128432884c50c3a 0xe2c5dc876d0c42)) (q (w 0x1cdc0608453070e 0xa5c22f87950ece 0x12fc25a870c83df 0x168c0fb86ae8427) (w 0x1db4309861b0ca2 0xec45dc83650e1a 0x66422983870766 0x1a9444c41f7852e))) (q (q (w 0x52402981c284c7 0x2fac43841498356 0xcf40a481c38356 0x22743bc83fa8293) (w 0x22643e288a31126 0x6ac029824484d3 0xf6c39941498292 0x91c124815e852f)) (q (w 0x93c128815e8493 0x4bc5238a63149e 0x1f1c32c86af07be 0x13f40ca8aa482bf) (w 0x118c232819f0802 0x114c143859712fe 0x7ac1df424f8716 0x131418c83fd138a)))) (q (q (q (w 0x2ee43b684a10c3a 0x1cdc1438453033e 0x70435741eb88be 0xd0417682e903e6) (w 0x94a128c2870532 0x99418d81c1049a 0xd9427e861b031e 0x7ac5dc84610eda)) (q (w 0xe1c1c585c1049e 0x1c1c3bb896d0daa 0x114c3ba85970efa 0x2d4c18887670cbe) (w 0xa1c308877f0cce 0x18520c7c199033e 0x7ae23184650802 0x2c8a129c1c70551))) (q (q (w 0x94c52383db052e 0x67c0cc818f03d6 0x19243268b5304a2 0x1dfc33386a90daa) (w 0xa1c2cb877712da 0x196422986110eea 0x7ba0c7c3110e6e 0xb6430e41ef833e)) (q (w 0x1afc49b42518942 0xa64128876d1772 0x1f1c22f821303de 0x1c1c3bf866700a6) (w 0x165c3bd87690efa 0x114c3088775050e 0xb6435741ef870e 0xa643b681c10446)))))) (q (q (q (q (q (w 0x7dc0ca81f503f2 0x7bc23089d30766 0x199c354838b049e 0x1da43bb896d0efe) (w 0x1dd414385970ef6 0x197c32c84530c22 0x63c18887950ec2 0x7aa0cac0530f8e)) (q (w 0x1eea0f7c97f033e 0x229c4b087b902d6 0x7bc060818f01e6 0x199c3bb896d032a) (w 0x3bc07a86110efe 0x63e22980530f8e 0x63c061819d12fd 0x63e308877f0cce))) (q (q (w 0x70a0cac603126d 0x11cc0d5818f067a 0x2b2430887751286 0x24220a4c4530292) (w 0x6ac125418f8b22 0x6ac0a482448387 0x181c438414980a6 0x291c1cc80d283df)) (q (w 0x70a069c3110ece 0x229a0e1c1490c8e 0x27240d581f78c72 0x25b402981490c9e) (w 0x84e22986110eee 0x264356864f05ed 0x1b8c0e980f3054e 0x1d6c3b086850d36)))) (q (q (q (w 0x90401d8a8f098e 0x17d428f864b044a 0x166c35d81f50bfa 0x31400b801d0342) (w 0x14c25984b9097a 0x84c1ee81c30292 0x24f43bf86a91592 0x1dd44a184730eee)) (q (w 0x53a00bc4530c22 0x186c0af807b123e 0x147c16d812f0eda 0x106c5bd83e30872) (w 0x1d4433b86ab0a26 0x1c5c38080050cbe 0x763e3803b0622 0xec188870117b5))) (q (q (w 0x274c230836f0f8e 0x250c239801712da 0x25c3bb877d0e86 0x84c308877507ba) (w 0x114c02981490386 0xb3450e407b9592 0x65c25287df10e2 0x71c0698a09047e)) (q (w 0x7403d893903d2 0x1a2434680a50356 0x1d0c3a8893d0efe 0x52432789d30efa) (w 0xdbc18880c506da 0x1ddc4b6801708c2 0x250c239803b0386 0x1f1c22986110eea))))) (q (q (q (q (w 0xf74564809700a6 0x191c0a4864b0426 0x7bc49b40178292 0x242426d87f8803b) (w 0xd941c684fc80f7 0x266327890e812f 0x5ec062c64f1221 0x1bfc14b40d38ffe)) (q (w 0x2a24177875f09d6 0x1b7c1508ac30b42 0x114c23185210946 0x5c43f04149833e) (w 0x57e01b8bdc829f 0x11dc01c803303e9 0x13a455f815f82be 0x1ffc0bd891109d6))) (q (q (w 0x30406180af0fbe 0x92c0cf8a930292 0x5c02987c708a6 0x25b43bf86670d52) (w 0x1dd44a18777127a 0x5ec0a741498c22 0x53c0b487f2829f 0x5263218148829f)) (q (w 0x5a61f18ac31545 0x1f4c48281871135 0x3040fb41a18c06 0x13ec0d0895c8357) (w 0x1d720d0c24b09da 0xdbc14586710cb2 0x118c232829d1586 0x57c0d581c3833e)))) (q (q (q (w 0x5240d08943033e 0x24f400b87750d52 0x1dfc333877712da 0x114c02987c70c22) (w 0x13cc27b81688357 0x57c0e18b6f0356 0x5240d0819f1526 0x5c02987c708a6)) (q (w 0x25b43bf86670d52 0x1dd44a18777127a 0xac11a41498c22 0x57e32681488057) (w 0x9120b4c1870fbd 0x57c0a480530c96 0x66417882a082bf 0x52431f815e8333))) (q (q (w 0x57e14583108293 0x284c31e864903ed 0x114c308877712da 0x11da0a4c0530292) (w 0x19e421084f901ee 0x114c5b7800507c6 0x1605780c30f8e 0x226a057c6071255)) (q (w 0x25dc4b140f78c06 0x2b405f41a191c2 0x2fe321801c815b 0x2fe05f86070609) (w 0x1f7448781711039 0x14c00e84fb017e 0x72205fc149002e 0x2fc27689370c0e))))))) (q (q (q (q (q (q (w 0x29a205fc149002e 0x61c453414981de 0x70e2658a7a8357 0xc020e4c34d043d) (w 0xd3417c41d3869a 0x7de1a682fa83d3 0x296a109c34d0465 0xd34005421f869a)) (q (w 0x3e1a6800e8017 0x2b7a008c34d0021 0xd345764223869a 0x8ce1a6826e844b) (w 0x277211ac34d0b3d 0x187c05f424b869a 0xa342c9424f83ce 0x13b41278ab484a3))) (q (q (w 0x1ad200bc1e7002e 0xc122424f92c2 0x2fc31e801703ce 0x2c3b5400383ce) (w 0x2fc3248002802f 0x18f4122400383ce 0x9160568464817f 0x1d1a129c0110e5d)) (q (w 0x9960058011001e 0x14e00180530f7d 0x16e204dc12b0135 0x17cc1e985c7081e) (w 0x9be13f84490b12 0x1f14146c0bb1715 0xa343ef429790ae 0xa1c53c429990e2)))) (q (q (q (w 0x1c42c48b64854f 0x1fcc0bb87e08553 0x3c00b420d841a 0x30424d40178022) (w 0x218a16cc99d059b 0x5ac3ff42db8226 0x11bc2788211016a 0x6043ff42e99196)) (q (w 0xbd63ef80b505db 0x2e2a17bc177103d 0x1f7c174891105ea 0x4438442e988a6) (w 0x5bc27842f58016 0xba417cc52708de 0x2ec3e142e9914e 0x2ec40242fb90aa))) (q (q (w 0x2a6c0e743018f76 0xc4401b84768633 0x2a4426811d0637 0xb04029434188a6) (w 0x193c17442c38586 0x38c18d8b84869b 0x11da18dc4530152 0x3cc4d781491252)) (q (w 0x52653b83e3063a 0x94e005800f04a5 0x218a174c8bb05d1 0x1f2218ec7d10176) (w 0xec624c839980e2 0xaa21d9c38d08ed 0x147c29942a98932 0xba630382e8877f))))) (q (q (q (q (w 0x27543dc80c10f81 0x114c174829887b7 0x3d607a83b287bb 0x1ffc1a6817b1221) (w 0x118c1ee88710182 0x114c308877712da 0x162459642e985d2 0xd0605c8340869b)) (q (w 0x8221eec51105d1 0x1192140c2810b12 0x127c0a480ad06d6 0x2b6260845301ea) (w 0xc6a07ac3410421 0xf8c53b8ad70172 0x4620a4c2e9093e 0x9e40e4431b81c6))) (q (q (w 0x38c59c434184e2 0x5b40c0880887bf 0xcae0c3832a87fb 0x57a1d9c0f10765) (w 0x14232829b06d6 0x13e41f184530766 0x60448840058f8e 0xba426187ff0976)) (q (w 0xce419b81c882bf 0x73e28f81ce866f 0x24920afc15f041d 0x2b5c17b43b396f2) (w 0x7405d82111222 0x1f7c0af88cb114e 0x13ac07a83fe803b 0x1dd44a1877f0d06)))) (q (q (q (w 0x57c55340f58c22 0x57c0e886248423 0x232c07a877f0d06 0x114c05d846505d2) (w 0x746308877712da 0xd0c114808d00f9 0xaf409983170296 0x19640ed866d0d0e)) (q (w 0xa8429f8019124a 0xbbc2fe8289023e 0x39c06e81d116a6 0x1084212847701ae) (w 0x2b5c23284010292 0x3d410888710176 0x1a244b689430ea2 0x1dd437686830cce))) (q (q (w 0x74308877f0eee 0xba424f84530fbe 0x2234465800310a6 0x1f617c88a6803b) (w 0xbbc00281a114bd 0x5ec40f87ff0982 0x127c25884e702e2 0x199c1ee89110222)) (q (w 0x250c3bb896d0efe 0x84443886110eea 0x16174801d00fa 0x1a0c4a680bb03dd) (w 0x24dc3ef86110efe 0xe6200ec00502be 0x11dc4bb88e1070a 0x1b544b68943015a)))))) (q (q (q (w 0x1dfc3bb8775126a 0x13e407986110c9a 0x5ec453881f0ffe 0xba4229818702e2) (w 0x14465800310a6 0x161ee8911003a 0x7616182cb10e5 0x7442a82c510ad)) (q (w 0xdbc4de889c803b 0x224c22985870b02 0x2360748ac880fb 0x2b6431860b1209) (w 0x17c207aca0f0f85 0x912099c4490b12 0x12dc2298387012e 0x52601081ea812f))) (w 0x52e4838b791209 0xbd204dc28b0135 0x15f801e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,57180443811881),(2,4649056945316288979029),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,981897982155816976),(11,981897982156111924),(14,458088895488784047028014858292),(21,98967322140813),(31,128450951049373550557331463),(33,127558852092039),(41,756688307261988949),(59,900812294652559497),(60,954862087519273109),(61,1139532208941039644),(62,140702341345680923259367871464727115130943220869477904633714384902),(67,16912908340),(70,3837346153531020075033),(71,12080390196),(75,462801633169899980844313658383171229728774),(76,138553498501185),(77,1072080858955935917306779172883),(79,102265185853589),(83,21103644626025583612990475962335797273),(86,123152013983796),(87,12147720299),(88,1261023840260128773),(95,68725919711256),(98,15033417793),(101,990909029500002437),(102,8117540287063193264261),(105,84121095774236),(106,15385052987366054699085),(122,6715317487940734992405),(123,139101106634816),(127,574469467639090998014450401412),(137,8301904126859131691029),(138,1261083213888143380),(152,126459138875433),(153,8892402623947866505385),(154,999920078253432979),(156,855787295844065427),(164,462800636086631481998646253099472864296966),(165,67707151633324070153257056),(167,84119082221596),(169,3468379745755899019284),(175,981897982156013608),(180,123708011167768),(199,84119820959808),(200,10847144907794660253702),(201,1040449724912705686),(202,15368962172),(204,11363433064927097757716),(205,1013416030305058846),(211,7221260807318735326679160785797124),(212,10773348923201055662084),(213,123705326813248),(225,9335065932723052445822),(226,9335137994715271078064),(228,12483674284),(231,7261830578286269609536348251029510),(233,139100905914525),(238,7010591510958125006983),(244,106115557138606),(247,16979574836),(251,106115557081245),(259,70126220762173494038659208),(262,106109314777116),(263,12885934205),(265,76171219038349435975893196),(266,17614299407966004495187798652459606020),(267,307041168638452088749129302044),(270,864795044384989340),(271,139101174472878),(272,465562775817001839479646700767038520082452),(273,132504104681649),(274,8043748802220925706372),(277,12080128052),(281,106115355779241),(282,76473450484245343721824413),(292,10551960974367977103386),(293,1040433780048076967),(294,1396146124410445839),(295,106109314777112),(296,15237452002731642806327),(297,1135026966690889852),(299,131957436039345),(300,69521204589656107308613785),(304,68009198553187911802757143),(305,9335047902374241239068),(306,1035947774888738918),(308,4016402432051002484603970919071768),(310,277330607695589446404865884176),(311,41875570492507997457011758403947929736),(320,72845197051654290325774472),(326,3837337145232052363289),(327,1012719580152858342396904284183),(329,11953940561512800755716),(331,475423382355747307226315505728),(332,54407270260367454393507922),(337,12886376500),(339,13909236889828251312135),(340,8892344063958235553945),(343,16979574884),(346,569509848836932696514374058118),(358,7121132315977137430549),(360,869293690571882526),(364,58337312313375918368751637),(365,58337312056664690079768597),(366,126035017979635242799349786),(374,123708011167772),(379,123708011167774),(381,6715425574331791884309),(384,6641539518845151330325),(386,810700713780215832),(388,841868142865338988141386137620),(392,1842008532686258180),(394,1135011022027219100),(396,7261830578286269596025549368918039),(397,1261055726500126740),(398,8264952076524132671509),(400,100059920719903),(405,123705326305308),(406,131953610186806),(411,105015642783903),(416,132503634845865),(422,8892393616748611764393),(430,72846230253987597116801177),(431,108311694327940),(432,109411205955716),(435,107599010100150317097787465),(440,11953868503918762827780),(441,12027664488512367419398),(447,8892362091551219982469),(448,1026937276964864197),(449,1026937276964839556),(458,12027736550504854511622),(459,12027736546106405347334),(468,963883583378350214),(469,1035941177416278150),(470,1035945575865442438),(472,8892344063958369771673),(473,8449500599101850370150),(478,468418346611163144),(479,13134550211474074664996),(492,591805464962424588981524570308),(493,810733705034899477),(495,10330568523584068886553),(496,105565196902452),(497,15053020595190753755202),(499,112709740839044),(501,7859209275848755560580),(502,113809252466820),(504,118761685573767),(505,120406322233476),(506,83571205636120),(507,224307217989731),(509,72846304040972138493558980),(510,123705594740766),(514,123705326813214),(516,8560262140434176327816),(517,1085498367650930864),(526,123157450031200),(527,13208337187768711651407),(532,8892393620598848618670),(539,99136086640974748669124625),(556,465523892125557326400555437718122614956036),(557,59488956659663841706005026728650768388),(572,122407650373614628820762655),(587,66498890031625530464845957),(589,106113140523036),(594,105561438289972),(632,117658348167263),(651,123709488152726),(656,881506399244266231986032812052),(659,106113140768864),(674,8892393620047616409767),(675,70428452361209932601024662),(676,131404995559591),(681,8781695141207319584934),(682,126034243319974085320417305),(686,8486358059002946240680),(701,1071983720276615337),(706,876609),(710,4665518777507808689520197888180360),(716,2515281263158786803703400460992540),(717,107598235323386772274356229),(720,13429788193594314162220),(731,1080994217999302828),(732,1135037413527748780),(734,314470321470415540720478142508),(743,131957436235982),(744,131957436039342),(745,131407076245678),(747,106113140768796),(748,11363649242107861958661),(768,89464348038143194538647559),(778,247610980104290664207699984388),(779,16913006719),(785,1491011),(789,76473007708338329702359136),(794,1932073379146440726),(809,1751936540138848260),(810,11437553313091718209561),(811,1769950938648330244),(812,1787965337157812228),(813,1535760461839237140),(814,1751958533056086060),(815,1823994134176776196),(816,13134568226422340083780),(817,16913006689),(818,1878051627853185044),(819,3547445),(820,228700096462856),(821,1044962120432017543),(823,869295895434592406),(824,495510283129988032467235239601061212004372),(825,128452426897000134244352014),(826,123705326026768),(831,31435023117832309941895176),(832,3514649),(833,3547417),(836,3547421),(837,28412044404934394966654998),(838,3547423),(840,3219749),(841,1035953270835454006),(842,7951437456570546440298380358909958),(844,869294793909076022),(845,3186983),(849,1391641423861981206),(851,3481897),(852,3547433),(855,1783483730447679532),(856,1013416029231218712),(857,1819512527466643500),(859,14499618272979467206722),(860,4888635183343634662821144357437576),(862,1026930674659663941),(865,2531609),(866,3121461),(869,139101979844796),(870,869298094524981415),(874,3547447),(875,1878068121400131634),(883,311992928795602618697247981598),(884,80273342496875),(887,841875698651711579573728051220),(889,15237433991081509568537),(890,3318085),(894,3318087),(898,3481929),(899,3514697),(901,1026940575633997924),(903,900800198816596040),(904,954843394345042004),(905,864771401797632064),(909,756683907134595081),(910,12581242475300793319484),(912,3514709),(914,3468402264857574031380),(917,3514711),(919,1134987379439861884),(922,80273342496894),(924,1080944183911415920),(926,981902380337037398),(930,819735405523927094),(931,1035908187637710950),(932,684627416702812184),(933,2810167),(934,3481957),(936,3383655),(938,3481959),(946,1008886589873487968),(949,810728206269186100),(951,126034354072493372836585513),(952,125357748199465),(953,51177427936563469212387987540404125700),(960,8892362091552025682056),(961,1080989266974941236),(962,1044962120432017577),(964,1544768760739938326),(965,13909259409475521249300),(967,11437553330685045284895),(978,468421095994195988),(985,3837305610687335538713),(990,1139543210634780829),(995,548888),(1004,17613609726801645310645872814238875652),(1009,1013416031244697630),(1029,711649014467035166),(1040,1612345298226036774),(1041,1612349146651205670),(1042,1612345298225651719),(1043,59380540940324),(1044,1013430876867518665),(1045,99135643833552435346219033),(1046,46733740654612),(1049,463926291520200745),(1054,381156298650873030134137391138156524544020),(1068,257522057164172478927826354196),(1069,131956697186409),(1077,139104060407869),(1082,11437553313092724842521),(1083,1080989267109158966),(1091,855784546662424726),(1096,125357748371561),(1104,1035941177416278183),(1108,122060287959175),(1109,1026930676807311390),(1111,131956697792617),(1113,1026930678417924150),(1115,1026937276695650388),(1117,2064449),(1118,59155351787071936960587908623918473314),(1119,131956831232101),(1120,8892344075504718643407),(1121,3837305610687335538708),(1122,1026930678283706420),(1124,1135032463845720169),(1126,13134969048988400787554),(1133,963883583378350231),(1142,4503227308494622784180330819666054),(1150,14362091606),(1157,13208337187768711503919),(1163,1013409976011898910),(1167,13134550210374361653293),(1174,8486502191785355886792),(1181,1540282755446382614),(1182,3416421),(1183,1265563178176659478),(1184,11363577188362450542617),(1185,3383639),(1186,3383607),(1187,4685720713594532995080),(1188,3136225745947647483926),(1190,1261055728110739476),(1191,1265563178176757782),(1192,1540282755446104086),(1193,1396149973036736534),(1194,886458763716739078921877053478),(1195,1013428127551529110),(1196,11363464594523139842073),(1197,1135030814108516382),(1198,1134975282261262366),(1199,13208364209916567396422),(1200,106113140523038),(1202,28412966877263664068984852),(1203,3468379745758919294996),(1204,977365238222078024),(1205,84119082500126),(1206,3416405),(1207,833201119059836952),(1208,2287643992259098345492),(1209,1044962121573015718),(1210,1040450275608436886),(1212,1026943867390058592),(1213,1139514621720789020),(1214,8117540287063462060180),(1215,1387138925356941332),(1216,1139543212245614780),(1217,16979230772),(1219,968375087236718727),(1220,8892199942722308997289),(1221,262468981064678267941168398340),(1222,3416373),(1223,1139543211641512124),(1224,10330568524683177787400),(1225,1265544484197122068),(1226,2064624),(1227,25692699239112873404039188),(1228,257522057164249056065618214932),(1229,7010591510958125162646),(1230,810732052009189428),(1231,86321931223104),(1232,139102986403949),(1233,2793576),(1234,102762421323924269040902169),(1235,9335065933273479381197),(1236,1531270607113969684),(1237,131407076188334),(1238,1040432681274646678),(1240,9335137996364538290345),(1241,2287643992258964013076),(1242,72846562187285185305059464),(1243,72845197092194933510815880),(1244,2531625),(1245,1387154318989631508),(1246,31240779577655527425639675988981227375052806209540),(1247,15302656100),(1248,1387141674270367780),(1249,2150183033198643116711202311913476),(1250,1396149973036736550),(1251,89464348029142593159110694),(1252,12544222866021097578525),(1253,8412616123095850721344),(1254,1540282755446382662),(1255,1544764912113598486),(1256,238045945298952),(1258,810733700538114069),(1259,1261030437330010129),(1260,8412616116498780954676),(1261,8412616117598292582454),(1263,11363577185613537116185),(1264,8523296573793340145704),(1265,267426484283635815526437519368),(1267,11363577184513824161817),(1268,4685855830930679390233),(1269,93695551328666361425813529),(1270,2793753),(1271,8892344075504718618825),(1272,15975263202941212065817),(1273,3394583760612538630164),(1275,3394583752915957219336),(1276,6715326459403781218327),(1277,92367433310309),(1278,1396146124611698710),(1279,1261037034399662085),(1280,89464237222577360865640456),(1282,8523260544995784310824),(1283,170975736021012),(1285,15384967400829514850324),(1288,1544748417559986184),(1289,12544348966810663952413),(1290,963857191877664901),(1291,1013428677844263110),(1292,1013430327178879174),(1293,972895730301067411),(1295,109413756493959),(1296,1135024764445753439),(1297,10201571352),(1298,138548666687512),(1299,1013431976379195542),(1300,131951596920856),(1301,846777897163235461),(1302,38551993393280761245843148327401603204),(1303,16912678936),(1304,138552693219412),(1305,138553766961252),(1306,138553901178982),(1307,12214837302),(1308,8892375604549595537584),(1309,8892402626148500578480),(1310,131956697014313),(1311,14228103252),(1312,1040432681274491015),(1313,2064497),(1314,1139540463197888669),(1315,252563344724350999821138575364),(1316,131403989049519),(1317,8892402627797768069296),(1320,131954281275456),(1322,16107159649),(1326,138550545735732),(1327,1966145),(1328,9298185943824139460677),(1330,14647012062339038109700),(1331,1026926824623685648),(1333,968380035106267295),(1334,9335137996365679403184),(1335,869299739899117598),(1337,27808430076882417189363737),(1338,981897982156210240),(1341,119860593524862),(1342,869299193969549462),(1344,7932924193449842868350),(1345,1261048029516054545),(1346,15384967400829514850329),(1347,6896281739058667973788143892611076),(1348,307042983687519092713074475052),(1349,46527868487654794317535312288550166548),(1350,1040453574210543817),(1352,25390246441303524251942918),(1354,9298127387684947132540),(1356,11437229051170506792998),(1357,13208337187768711176199),(1363,12147736700),(1364,1482849),(1365,25233530921),(1366,3407976),(1367,3984965149814021595204),(1368,2302056),(1369,57176282546184),(1370,16912466017),(1371,2064481),(1372,13134568226422474448964),(1373,12147736673),(1374,105565263986752),(1376,307042983687532610109160570924),(1378,12147720276),(1379,1071984270166909129),(1380,468426044132204566),(1382,1040435979809579158),(1383,119860593524861),(1384,1026937276964839589),(1385,1040449725718405270),(1387,468422192082919444),(1388,13422567496),(1389,1135013217291190288),(1390,14227873876),(1392,8191322747112812363911),(1393,57176282529800),(1394,468400752277372936),(1395,1603340298196131908),(1396,11437229051169768464409),(1399,1085495069048758447),(1400,972895730502393991),(1401,1531274456948449348),(1402,16912449633),(1403,70126220906306276918108296),(1404,72846304000439192561197192),(1405,1878047779361161236),(1406,1080983771162443888),(1407,70125667467949770584162437),(1408,8560262142083443769477),(1409,574473094970082798742581878982),(1410,65289669010057028514799751),(1411,8191327264457543311495),(1412,981902380201853007),(1413,7895918079571503816727),(1414,131952670662696),(1415,11274821672),(1416,138549740429352),(1417,99135754586077220420763656),(1418,11275083816),(1419,999917878961954969),(1420,1080989266169634856),(1421,1035950523265114246),(1422,69521204589664904475230342),(1423,12617996332616766644255),(1424,16913268832),(1426,307042983687519092713074475045),(1427,10810269458237556883522),(1428,1035925232349929606),(1429,11363649245956354228265),(1430,8892393620598513279152),(1431,12544240884268099248148),(1432,138553498525792),(1433,12617964804669589348377),(1434,3088695),(1435,238045945315348),(1436,1261037034668236822),(1437,12544222866020157857817),(1438,1040432130579177622),(1439,1535760461839351828),(1440,15385134050509878386741),(1441,1032535084037082625523725967380),(1442,2547816),(1443,1387141674270367764),(1444,32644834507272614469509145),(1445,8892344075504718635209),(1446,8892393620597372362921),(1447,1071984270166843593),(1448,968375087236694169),(1449,11363577191111095369757),(1450,999917878961578119),(1452,42041724001885539835292774635983650992),(1453,1139534415481462938),(1454,815219708717957150),(1455,8523409192380991725769),(1456,11437553330685045162015),(1457,12544240880419607224340),(1458,72846340934460285912645768),(1460,586853704731496090487578239174),(1462,981901280825409620),(1464,981897982155882520),(1465,103374594981762692249214998),(1466,15237433991081979469849),(1467,6789194545579405975685),(1468,1040457421293019305),(1470,57176282546196),(1471,468421092437073942),(1474,1261055726500126728),(1475,1071983720276877513),(1476,8560118009301034106889),(1478,1261030437329993745),(1479,70124486754715918436475046),(1480,25233776681),(1481,70124486732196270763475077),(1482,139102985756733),(1483,2531432),(1484,15385156568508619440178),(1485,8412679160296561352741),(1486,3468379745757912309780),(1487,1008926177124515936),(1488,262470492037476332790507159556),(1489,9335047910074916995096),(1490,999917878961954963),(1491,9335137996365947863216),(1492,76473450466229846036521136),(1493,70126147051754543433900056),(1494,11363649242107862130708),(1495,8560118009301034123397),(1496,64080447956958928911794201),(1497,7822122094977765023765),(1498,954848886466486293),(1499,12618144951404268740681),(1501,3468379745756301697044),(1503,1067465272343003277),(1504,17614096571487847391846150224063021060),(1505,11437373172956055117849),(1506,468424944486219796),(1507,3837337145230106066964),(1508,31435797966661146391158804),(1513,89464348029142593159110664),(1514,16913006656),(1515,11437445230550093045801),(1519,10330559516384411435016),(1520,89464347790445215033270289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1969847,get4 s1969847 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1969847 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207a0d0c32f0391 0x1ffc56480e302d6 0x244455d8299097a 0x74600287df08a6) (w 0x74456480e305ed 0x74645380050fbe 0x61c4888abb10e1 0x2b420f5c8a703a2)) (q (w 0x82c1e985a50b56 0x238403885890be6 0x9fc1c28433086a 0x1d0449a84730a26) (w 0x1c644b6864b1286 0x1ffc3db84bd1392 0x114c22e81790306 0x229c1678647126e))) (q (q (w 0x2e820c1c00310a6 0x60c488421186de 0x61c0f581d1000a 0x19240c1c8a703a2) (w 0x12dc00c89bc83a3 0x1194231811f0802 0x114c0b687ff016a 0x74455341eb9196)) (q (w 0x1af2114c87103a3 0xe141d7838b0766 0x207c0f580c4848b 0x25b43ba894301c6) (w 0x18443bf86830eee 0x1f7c0c18ac901ce 0x10642e841eb800a 0xce41b78a471516)))) (q (q (q (w 0x160415e891d0a9e 0x7ac4928b7903b6 0x11941b1824511c2 0x11cc1c282290176) (w 0x1a0c4b68943103e 0x35c07180e701ba 0x2b243bf87770eea 0x1f7c046888d0c22)) (q (w 0x214c002845308ba 0x297a06ec8cb0006 0x193c0c140e78762 0x37406080d283d7) (w 0x34e0c181d110e2 0x214c0f580e71221 0x11cc1c280dd0006 0x60c30887751286))) (q (q (w 0x16470800508a6 0xebc35e86490329 0x25b40698465000a 0x114c0c186110eee) (w 0x19040c38844800b 0x376123819081a7 0x14c069c0d31071 0x12073c0050006)) (q (w 0x76c15b41838c82 0x65631e80048323 0x2d720e8c7e310fd 0x140c184fb032a) (w 0x8a616d87c083d7 0x215c122c1771009 0x13ec0c181eb10c6 0x181c3fe41eb800a))))) (q (q (q (q (w 0xfd420e80b50302 0x2d7214cc183032a 0x26aa161c1950306 0x9bc16dc1d503b6) (w 0x9fc09982cb136e 0x222c3058a61022a 0x25b42328607132a 0x24ec39687270d06)) (q (w 0x114c1fa841d01c6 0x6540c180e70586 0x1f4a08ac1eb0532 0x20c04082118422) (w 0x58423289810256 0x130425b87db02ba 0x18fc346896d0962 0x3cc39687270e4a))) (q (q (w 0x1e5c3dc8b1f064e 0x6240c08307049e 0x23431187d10fba 0xa640ca8115054a) (w 0x7ac0c1800508a6 0x20e0ca8abc8103 0x6041ed40818102 0xb6c35c411590ae)) (q (w 0x21742c48133136e 0x1194026805f06c6 0x1a0c4b6827f022e 0x18fc396872710da) (w 0x5dc40280e31276 0x215408a81890f3e 0x215c3e0808d003a 0x60c0f5808110c6)))) (q (q (q (w 0x14229846f08ba 0x18f420e401d81ce 0x682040c1870c82 0x20400240e78666) (w 0x190444c4081803a 0x2060408082822b 0x2672041c59d13c5 0x1904431412b8c82)) (q (w 0x74040812a82bb 0xdac5e0401d800a 0x40c08387648103 0x2a405c8310820f) (w 0x68641281ce82c3 0x1f4a0e7c7d30faa 0x2e620f5c7d516f2 0x190c00e426f87ee))) (q (q (w 0x2584404401d800a 0x2a24178829e8533 0x199c4cc85350bfa 0x119438f874d0e46) (w 0xb0e0bb889c853f 0x13ec276864312d5 0x5b418042db800a 0xba614a83db063a)) (q (w 0x13b400e84530f4a 0xbd616d800509f6 0xb0e1c589ad0585 0x1e9217cc1770f89) (w 0x12180c295063a 0x190c14c43398c86 0x29c14782208533 0x10041f1845f003a)))))) (q (q (q (q (q (w 0xd5c00284f709e6 0x1ddc4b6877f0d06 0x1f42053c7751286 0x29c308428f85f2) (w 0x1f4417c87ba814f 0x13ec2768339014e 0x29e16d82f5000a 0x13b43e8864305f1)) (q (w 0xa3400284fb0f76 0xb6c229801d014e 0x74060832a814f 0x227216dc0050c86) (w 0xcaa17ac643167a 0x61c17a43398c86 0x228a17ac0d70716 0xe1e0c388930762))) (q (q (w 0x250c49d82f585ea 0x11944b38719070a 0x114c321863f05b6 0x26fa16dc0a7000a) (w 0x65c10f829f0c56 0x16244db820b03aa 0xe2c1c788d300e2 0x24ec06b89ad120e)) (q (w 0x130425b87191286 0xb6424d846512ce 0x2264486890f04fe 0xb6c321863f0c82) (w 0xa5400284530592 0x12c40ca80a7003a 0x21ca14fc1110f8e 0xa7c0028643030e)))) (q (q (q (w 0xe66320887e85b7 0xa7e002829f05b6 0xb6e1ed81810f89 0x1e941d9c2950176) (w 0x7400284530c86 0xa7c0c18301053e 0xb0a0c1c01d08a6 0x25c04d829901fa)) (q (w 0xd5c229838d0656 0x190c164850f08be 0x1cb4393896d070e 0xe1431f86431276) (w 0x18fc321838505ea 0x190c37786168137 0xa661d7818701fb 0xa7e44982a91145))) (q (q (w 0x1c9c4b68299030e 0x190c31f809b08e6 0x29c00e800508a6 0x26e0c1845f06c6) (w 0x1f143f580e307f9 0x224c03e883c8533 0x11bc22e87c51146 0x11cc1c2835706c6)) (q (w 0xe3c108407d88a6 0x2cb43ea80ed0b4a 0x9fc4d685890f76 0x1f743ed87cb051e) (w 0xec06b850f06ae 0x162441e4211858a 0x5dc406881b0587 0x117403e821101c6))))) (q (q (q (q (w 0xec1c2836308de 0x3f201dc45308e6 0x38c106407d9346 0x3f628786b11592) (w 0x1f7417ac6030fa5 0x250c10a84728603 0xc0430887751592 0xda403e80fd096e)) (q (w 0x117c22983af06d6 0x1f5203ec0050802 0x3f60df81db1046 0x8565d781bd0405) (w 0x1dd434189430075 0xa6430884b70efe 0xa66200845f0006 0x1ca43aa89ad039d))) (q (q (w 0x84432f84730d42 0x148c1b780ed01e2 0x1ac418087bb096e 0xd5c0018453051e) (w 0xb1406b850f0802 0x18fc03e8ac90532 0x60c04d80050c86 0xea076c0a7032a)) (q (w 0x6040bb87e1096e 0x1dfc3ba86831286 0xa64076861101c6 0x190c31f807d1592) (w 0x29c00280030136 0x60c200845f032a 0xcbc11b81c88077 0x75410f83550c5e)))) (q (q (q (w 0x1c42c489b70416 0x180c4df836911a6 0x243c44c890d04fe 0xb24321863f0c82) (w 0x60c2588195000a 0x11640f5407d8076 0xe141c5814b0966 0xda42298473176e)) (q (w 0x26e200835706d6 0x24343e882c311a5 0xe1404d863f0c82 0x1dd4341894308e6) (w 0xec03e86110efe 0x14229846f08ba 0x60c22f8363014e 0xebc30189da8077))) (q (q (w 0x65401d888b0306 0x14154832c80fb 0x1f443c818306c6 0xec00283990076) (w 0x190c0bb887280fb 0x2b240718807000a 0x29c01d807d0f86 0xee002803b0732)) (q (w 0x268c23180c10671 0x114c00e803b000a 0x26e21f85d280fb 0xcbc0e489b1136a) (w 0x8240ea821f06aa 0xe2c46980710b12 0x250c23989ad120e 0x118c392871901ae))))))) (q (q (q (q (q (q (w 0x2434487827f05b2 0x190c31f86411132 0x1422982c900fa 0x654053801d052a) (w 0x147c45e407d8076 0x16ec3e9859d01fa 0x16240998bab165a 0x26b43ea838b0f96)) (q (w 0x250c3a8874d08e6 0x1c9438c871f01ae 0x1f4413f83b308c6 0x190414b896f0fb6) (w 0xc03e86430c7e 0xa340538295000a 0x1f6229801d0076 0x190c320869910e5))) (q (q (w 0xec146807d0f86 0xee00e800508a6 0xec029864301a5 0x9ba001c0050006) (w 0xdac1b480810622 0x53c16d87d08077 0x84294861480a7 0x1f6232829d0802)) (q (w 0xba2029c0c100a5 0x25c01d8465029e 0xa9c1438bb70716 0x25b4152862308a6) (w 0x1dfc36a878f0eee 0x250c4e680050c82 0x2b2407786110eea 0xee001801d014e)))) (q (q (q (w 0x9a2029c29500a5 0x1abc4e281cb049e 0x1b5c12886590c66 0x1f41b18021044e) (w 0x14c232829d0536 0xa94311828708a6 0xa9c01d838512da 0x1e3c333877708a6)) (q (w 0x18fc321877f0daa 0x273404680050c82 0x3bc30887751286 0xc00e80a71592) (w 0xec02984628077 0x190c32080a7011a 0x1ddc36a896d0f1e 0x7400186110efe))) (q (q (w 0x2ba001c453000a 0x24bc00188690c7a 0x5e444f40058006 0xee2c28002803b) (w 0x3043eb87f9003a 0x1600180050176 0x61c40c8ad70fad 0x76320890902ee)) (q (w 0x284c26182f30e39 0x227c00e892e80a7 0xe00180050076 0x1f7a002c4f11221) (w 0xf4200ec7ff016a 0x166201dc44306f2 0x1bc140407d8802 0x2362e5854c80df))))) (q (q (q (q (w 0x114c23289ed1299 0x1a043958220812f 0x29e36786d312da 0xe0c21583e90a19) (w 0xaa41d884490a3a 0x2bc26b8382815f 0x1d7c2d040af8552 0x1f9c186885681a7)) (q (w 0x169c1bb853881db 0x3f625484e281df 0x2360e4824b0119 0x95a0a5c0550235) (w 0xa6a0a7c209073a 0x1c84110418392a2 0x1b0436489430d02 0x73e0748941032b))) (q (q (w 0x7ae15086c30231 0x17ca108c52908c9 0x2ec0e74221888a 0x92e2d485f2839f) (w 0x9461c2836312c9 0xaf212bc7891275 0x5241504269866e 0x5264c6896d1416)) (q (w 0xd5210bc227042d 0xb1413f85ad01ce 0x19f403e8afa84df 0x1ffa03ec11913e6) (w 0x273c23a42818182 0x263449e8670851b 0xa5e508893a851f 0x20214cc177102d)))) (q (q (q (w 0x13ec0a9408186ae 0xc9c12b42a781c6 0x1b342ae42c389f6 0x199c15042d9856e) (w 0xa845ca852085b7 0xc062e4854e85d3 0x25b44ef852b08c9 0x24ec39687270cce)) (q (w 0xc4605d845301d2 0x6f219bc6c30235 0xd541018baf0616 0x95c1468317037e) (w 0x14f4599425788a6 0x2d043678727055a 0xa360748453050e 0xb0a19cc5c90be1))) (q (q (w 0xe1e14382c381e6 0xe2e3df856b05e9 0x87c13783870f85 0x93c59681330b96) (w 0x28a413f86410fa2 0x1f543e5838b0aae 0x24121c5c7df0006 0x16941c6c8450ad6)) (q (w 0x155c2f885eb0892 0x61c301838c871f 0xe66001838b0c82 0x88c2e58641071d) (w 0xece51e8b18871f 0xf76127838710fd 0x26b21f1c1871219 0xfd60ed8209024a)))))) (q (q (q (q (q (w 0x61c1fa864107b9 0x3fa1eec2cf04fe 0x26b41038127036a 0xe1c2b2887f120a) (w 0x1c40c3824f121a 0x234a07fc2cf0aae 0xf7432080ff030e 0xc2ab838b0732)) (q (w 0x49e119820881ff 0x61c1ccc641120d 0x247207fc38b01fe 0xfde30183dd93f6) (w 0x3cc277828704ad 0x207c488888d0c06 0x9fc0b7818707ea 0x149a12bc2cf052a))) (q (q (w 0xfdc2ab825714aa 0xc1c580ff124a 0x21942b5883481ff 0x181c09587c084af) (w 0x180c42d412b81fe 0x3fc09581ee8717 0x4ae301884681ff 0x180c3e98187137d)) (q (w 0xfd630188ae83df 0x1f4c0c386411209 0x180c44843fd8c06 0xebc2b483fd07ff) (w 0x39c07c82b887fb 0xc1fe80fe81f3 0x1d542cd845a81ff 0x1b3c368893d0d4e)))) (q (q (q (w 0xff6143819f0a3e 0x7ba212c6031029 0x3fe07f80030ab2 0x20fc4238ba91089) (w 0x10ae22481c483df 0x266c21ac0d702a5 0x10ee30188808873 0x109222cc6031209)) (q (w 0x117e2b5842582ee 0xd661ac835712cd 0x117e2b5845f08b1 0x180c2b581810fe9) (w 0xc2b5864108b2 0xc0f380b507ee 0x38c320845e88c3 0x11841fb800302a6))) (q (q (w 0x109222fc00303ce 0x1186276845909f6 0xfdc001856b08be 0x243222fc00303ce) (w 0x54a238c81b02ee 0x2114130849b8176 0xcd4409426188be 0xb141378355165a)) (q (w 0x155c24d80e303a2 0x126e001831104fe 0x8245d7804100e9 0x234c1628189135a) (w 0x126c46b89e11166 0x155c08885230622 0x10ea24dc27f0006 0x155c596826f173a))))) (q (q (q (q (w 0x116413f80bb0006 0x127c30188d4893f 0x3c387449b8936 0x1104250c0110016) (w 0x16944c085f30996 0x116424f8a6d11aa 0x98413f849b0ab2 0x98622f80030aae)) (q (w 0x24340bb82a71035 0x2e72130c0bb04c2 0x2cb413788550226 0x2174436886304fe) (w 0x155c3208261106a 0x742089c45f0006 0x44a130c0e901c6 0x2492089c63f0c0e))) (q (q (w 0x2eec537449b8ab2 0xc4444682c506aa 0x9fc00188710176 0xc1fb8607055e) (w 0x17541c5449f926a 0x44e089849f0006 0x8a224fc19b1089 0x1b5a114c1110176)) (q (w 0x2f0c4d986cf0a4a 0xa1c07486370c62 0xb44251c00308a6 0x44c276822909f6) (w 0x13b427d849e85a3 0xcd428d8812893f 0x9bc1aa862f0be6 0x127c13f81d1058a)))) (q (q (q (w 0x117c001855705a2 0xb4608984ed09f6 0xb42212c42508b1 0x13b427d84250c0e) (w 0x13b427d84710226 0x5dc40a42d18226 0xb4631f82d0884b 0x3fc168845f10a5)) (q (w 0x2ec28889f288e3 0x127e074845310e2 0x25a17bc2f71221 0x188c497847906da) (w 0x1e4c11482f7054a 0x44c30f849f0ca2 0xc2b280ff05a2 0x22341628354812f))) (q (q (w 0x2cb4002422984fe 0x8a4137833511c2 0x25c49a827f111a 0xc2ab846f0aca) (w 0x11c407f82d10226 0x1416882ae800b 0x2122002c60701fe 0x148c41f83b3071e)) (q (w 0x172c09940978ab2 0x217443388630227 0x156418886410453 0xb6c3bf42d18006) (w 0x21fc089888285b7 0x75410a41139166 0x19040894215858a 0x148c10a855905a2)))))))) (q (q (q (q (q (q (q (w 0x21da168c0030aae 0x1594168886d0622 0xc2ab8523042a 0x44c251822885a3) (w 0x13b400185590a46 0x21b425188768227 0x8cc10a82d10226 0x155c2918565012e)) (q (w 0x7ba04bc9d50006 0x155c3208b0d0446 0x10ac43141138006 0x250442e886503df) (w 0x24ec320872d0cce 0x854440422981d2 0x21e4215887e85a3 0x35c026829685ef))) (q (q (w 0xbdc162899b0412 0x17ac12e825b0c82 0x155c11482d10b4a 0x2192114c9d50006) (w 0xa943118915039e 0x241c21588d684bb 0x73c2ca828c866b 0xa3615286230006)) (q (w 0xcd414681ef10b9 0x9742d285eb0b96 0x13b400185570c62 0x10ac083881283df) (w 0x2ebc020809300ea 0x39c0ea899b0412 0x169417b85f3058a 0x13ec27681ef05a2)))) (q (q (q (w 0xc2ab81110452 0x21b449381ce8127 0x39c21c41078c7e 0xd64083832d058a) (w 0xa943118106839f 0x7be36182a0820f 0x80c06b819703d5 0xb1407381d51336)) (q (w 0x8a60018557065a 0x41c11482450159 0x24c0e784fb09da 0x87c04b81130466) (w 0x275417e830b05ce 0x24e22f8307061a 0x250436486811299 0x854438888d012f))) (q (q (w 0x155c29183f70466 0x25c43840ad8006 0xb9c183830d13aa 0x20b44978194820f) (w 0xb144cd80d70542 0x80c0cb887101ce 0x8cc44682c503aa 0x87c056810710a6)) (q (w 0xb9c22f80030aae 0xc344ea82fd0616 0x3fc0028093060e 0x24642af8912800b) (w 0xedc1da89668127 0x2b60748003052e 0x1b3c05385950dad 0x2b431b86311786))))) (q (q (q (q (w 0x15a422980bb050e 0xa9431180e90006 0x41e30188c4815b 0x38c4d682990731) (w 0x10ec162815301ae 0x15a42b9812b0ac2 0x2ec05684610006 0x3fc0018569020e)) (q (w 0xffc3038005075e 0x160018005075e 0x3da04bc0bb012d 0x5c444c40ad8ad6) (w 0xe1c40487c50c82 0x45207fc00510ae 0x9e40de802f053e 0x22740ed82070412))) (q (q (w 0xc2ab85230ab2 0x3dc451889300e2 0x25bc43987c51072 0x1400180ad01fe) (w 0x2de40a7857a820f 0x157c44d889d03b6 0x25bc08385d50aca 0x1f1403880ff10e6)) (q (w 0xc05688390aae 0xc42083c0051126 0x44e05d80030946 0x202208ac43504d1) (w 0x2ec0028115054e 0x456002811310e6 0x29d20a7c39d0601 0x29d20a9c4cb09ae)))) (q (q (q (w 0x18bc2d58163095e 0x2024134814f02a6 0x26c408a84e709f6 0x281432088990892) (w 0x156444e811310e6 0x2b441c88570aae 0x41c00288930006 0x14528800501ee)) (q (w 0x44e2b480f6820f 0x41e0028003020e 0x8241a082df056d 0x3fc439896f140a) (w 0x20e42ab87c500e2 0x228c4498107015a 0xc2ac889d0aca 0x14ac15040ff800a))) (q (q (w 0x1c9c3338a0b022b 0x9a4404414f8e5a 0x1e120cac0d701c6 0x53c0ca8477070a) (w 0x190444c84491362 0x2ec04b8873140a 0x1564451889d01fe 0x215c2ab84530aca)) (q (w 0xb9c00180ad1072 0x3dc0028893020e 0xc08988a7000a 0x10fc19c4005800a) (w 0x163038004815b 0x3de451863f114d 0x2d3a07fc5c914f5 0x9542f541078b92)))))) (q (q (q (q (q (w 0x6561fe8bd6829f 0x11d20a7c25b029d 0xb7c18941cf8e96 0x8a620a8bbe840f) (w 0x2c5a122c48d16bd 0x160c07742558916 0x41e2be810681df 0x270a12ec35b1315)) (q (w 0x10ac5ac428d86ae 0xa660e58954852f 0x116a14fc0b315ad 0x126405742d1833e) (w 0x3e616380f8815f 0x17c2153c0b5054d 0x47a16fc43f0b9a 0x94415442f780be))) (q (q (w 0x236a128c4530762 0x15ec5bc89ad085a 0x1efc05a87e48603 0x3cc0e78b608623) (w 0xa0443841cf89f6 0x215c06087ea8627 0xce62da800a866b 0x1211ac5ab0469)) (q (w 0x1dc441f40c5818a 0x211c2ac88488683 0x15a442341318262 0xf721a0c7710682) (w 0xd6600180050c86 0xd6e42985631249 0xd621b6ca5f0009 0x5ec3ef43598c06)))) (q (q (q (w 0xe3e43883130176 0x12ba1cccb370e59 0xe142a843b58276 0x35c3ef839908ee) (w 0x114c0ed826902e2 0x155c1ac84491362 0xcfc4a443998006 0x10143ef80e9012e)) (q (w 0x140ad8399111a 0x9445dd87de82b7 0xbbc08a846484a3 0x19f403e898d12da) (w 0x1f622980e30636 0x14741ce83790385 0x12641d882a9015e 0x13e427a807d0fbe))) (q (q (w 0x56c40f825109ce 0x22444388449071e 0x11bc48e892f1196 0x193c001845d0c3e) (w 0x1f6062800506b2 0x219a057c49b1239 0x241a062c8650ab2 0x1f4057411592f2)) (q (w 0x180c00286430006 0x1f4c2ac87d4800b 0x16303800480fb 0x56e2b4855911ad) (w 0x56c46a85611225 0x70e008880a82b7 0xdb2049c8bf0125 0x24f41744005800a))))) (q (q (q (q (w 0x462128c19f131a 0x24fc08c42a9929e 0xc6e4c68b4285d3 0x11b219fc2510cd1) (w 0x15ac18d4359805a 0x132c26b8b6c86db 0x200c02e879a871f 0x8dc0de439981c6)) (q (w 0x17ca1dbc203175e 0x1fba1fbc27f04de 0x1aca1fec4d309b6 0x1dca202c2eb05e2) (w 0x14ca215c2a10346 0x143c12740198032 0x10e632b8694886b 0x27e221dc1810fdd))) (q (q (w 0x67c298445b81d2 0x2ac05e865e88bf 0x11c64dc82a088c3 0x2caa230c4610809) (w 0xd1c0ee4475850e 0x16b407341dd843e 0x176223cc3550be6 0xa2c54840bd817a)) (q (w 0x190452a44998542 0x4643618b468937 0x128e0cf8826893f 0x129e1678071136d) (w 0x19ec4c689430305 0x1b4a0c1c1190cfa 0x3cc5e184b38c6a 0x1b544a18b72896b)))) (q (q (q (w 0x12e6308877f0eea 0xcee10c821b0675 0x8c62d682310bdd 0x47a25ac3270969) (w 0x128c48341ef83de 0x12fe42289050977 0x2712260c2511559 0x190c48844c5968a)) (q (w 0x12e2274c899098f 0x3ce27d80f3064e 0xaa225cc1771015 0x10fc23c42a989f6) (w 0x2e7a275c27f0b12 0x2d1a266c4cd09ba 0x224430844dd8166 0x60e071818289db))) (q (q (w 0x62a277c0b305ed 0x18fc48841d383a6 0x28a43ef44f3921a 0x3de52f80f689eb) (w 0x34227bc1770a19 0x110c28e40d1813a 0x174c2f744f98926 0x143028adc89fb)) (q (w 0x1436002860511ca 0x10ea288c177101d 0x1430287cd053e 0x61c00286050a22) (w 0x233c2b489830a27 0x1434302800511ce 0x149632188f28a43 0x142908527912a))))))) (q (q (q (q (q (q (w 0x18fc47945218c0a 0x180c290452991de 0x14f60c487a88a43 0x239c286856b0a25) (w 0x260c30280051082 0x18142938603000a 0xc8c3594513800a 0x2545e181cb0cbe)) (q (w 0x1b4162871110f6 0xe4c35c83b700ce 0x257c1b181bf070a 0x24f43a8852f1046) (w 0x1dd40d181a50daa 0x1844413877f0eee 0x23ac456846f052a 0x1f342ce858904fe))) (q (q (w 0xc8e47385590a3e 0x11e440780f310f5 0x217c165830702ee 0x112447385590646) (w 0x4cc2dd8589165a 0x18fc477818704fe 0x144c4798643112a 0x1430285210a1a)) (q (w 0x203c25a843a81e7 0x87c137887b02ee 0x23a430385cb10be 0x4cc0c387cd01e6) (w 0x23bc13f8589165a 0x23cc321863f112a 0x143429080050c0a 0x23345b240f38a26)))) (q (q (q (w 0x4cc2f481ff0b3a 0x112428f895f0b76 0x3ce30180f283ff 0x722056c57d0159) (w 0x25ec076427584ea 0xc8e0f082b681db 0x67c59584990edd 0x16602c80b08727)) (q (w 0x1a82058c1b101cd 0x69400c44798dfa 0x1584470401993fe 0xcbc15b4499924a) (w 0x159444d450d824e 0x66c41c45139146 0x14860598b7c8337 0xb92135c26b17c1))) (q (q (w 0xb0415b4567865e 0x4040c942c183b6 0x21642ff89988327 0x15ee0cf856d06d2) (w 0x3c00580110dd1 0x161e06b82bc8b0b 0x63a2c8c48708f9 0x1d3a0c7c6430c82)) (q (w 0x2d41b48ae713a2 0x1ec402f81810ff2 0x29242f745938312 0x164c30288ea8b2b) (w 0x2d4571459391b2 0x24542b485928b2f 0x16522c9c8d90c06 0x18bc1a7821f06a2))))) (q (q (q (q (w 0x13fc2c285958b56 0x1ea2ccc5030a2a 0x35c580855716fe 0x23ac2c289570736) (w 0x134c26584d70dd2 0x1664583851d174a 0x249c2c98449091a 0x18fc495889f1212)) (q (w 0x1f5c31e86430c82 0x16162e4854a80f7 0x23ec497818f00f5 0x26ec231407b910a) (w 0x164e05d8118831f 0xb722ccc1c10fb1 0xb6c30842dd825a 0x1b1431642db85de))) (q (q (w 0xbcc06084c30536 0x30459f8a1285df 0xb840aa813e8b37 0xc2170c1630142) (w 0x86c11d8237013e 0x16dc1e083c706c2 0x18bc301847d1152 0x27e050816305c2)) (q (w 0x58c23f83850779 0x238c02f88b716b6 0x233c30187cd0f52 0x5d407984330c0a) (w 0xef6265851d02e2 0x5dc44a864d11dd 0x132c28e83bd0892 0xf0632688fe877b)))) (q (q (q (w 0x15a4571459f912e 0x234447b80b500be 0xf022d1c7f10f9e 0x225c3d585a30892) (w 0x180c25781630902 0x5d40798605077a 0x14740b6817702e2 0x27c24043bd8996)) (q (w 0xf0631f8902813f 0x23fa2d1c0e116f9 0x16d600283c18782 0x2d6c28e8449013d) (w 0x147422483e90b6a 0x224416d409f8996 0x229c3ff831310e2 0x215c193897085b7))) (q (q (w 0x190c404833510e6 0xc40df819705b6 0x17942f083f30a9a 0x49431786070452) (w 0x28417081010242 0x2d6c49684811152 0xe040bd8187077a 0x14740c284510c06)) (q (w 0x11741f484cb07de 0x190c4814121813e 0x61c0908229912e 0x2ec5714121800a) (w 0x23dc430805f0ad2 0xb6e3d587cf11a2 0x4341d58aef0391 0x1794240847d1152)))))) (q (q (q (q (q (w 0x4dc0aa862f0b5a 0xef428e83ef16b6 0xb6a09ac4cb026a 0x62c3038135000a) (w 0x180c090809f077a 0x556265851d089e 0x16743df836d0e05 0xe14317826f0772)) (q (w 0x22a405082e1021a 0x15a41b4848108fa 0x1f3c3e987c116b6 0xef428e84330f96) (w 0xf6c301809f000a 0x132c0aa81810c0e 0xac42a642db8242 0x179c2f285e106aa))) (q (q (w 0x43409f862f065e 0x120445480a105c2 0x14741f78b5b125a 0xcd62658181077a) (w 0x17c2b483690cfd 0xcd43d588f711a2 0x181c0c083db05b6 0x10cc301844f02aa)) (q (w 0x48400284cb0a3a 0x142cf4121813e 0xb6e30185b682ab 0xb8409f862f0436) (w 0x5545ad84810142 0x484228818902fe 0x14741f483ef013e 0x62a04fc3bd0996)))) (q (q (q (w 0x180c2db844f066a 0xb8409f862f0436 0x14741f484810142 0x4865ad83bd0996) (w 0x4840bf813508a1 0x132c28e83e907de 0x61c30285268243 0x238a090c09f0242)) (q (w 0x556302813581e6 0x225a090c121013e 0x1814294417f81e6 0x14740908449013e) (w 0x604293409f8996 0xcd630188b68243 0x23da090c6050241 0x10ce2b483bd8c06))) (q (q (w 0x14f2227c63f11dd 0x217c0598ae300be 0x233c29288950c0e 0x121c3e687ef066a) (w 0x27c0908155091a 0x125424781348243 0x522090c09f0242 0x23fa09ac5ff0516)) (q (w 0xb844cd41498c7e 0x1e7a170c347043e 0x2174571805f0312 0x4fc05088ec88a3) (w 0x180c4c385b70436 0xb14170862f04de 0x12e02582bc85c3 0xc41f9810b15c1))))) (q (q (q (q (w 0x1fc30183810372 0xfa409f821b05c6 0x39c56681c880ff 0x86e38d8ae2827f) (w 0x20fc171c05d15c5 0x13d4457821b0f4e 0x180c2d6812107b6 0xeac09f830b0c5e)) (q (w 0x34050813d090a 0x1e4170807700fe 0xfbc0bb81890302 0x2d6c265860707d2) (w 0x27c2468487091e 0xc2c317400d89fe 0x1443040778b5a 0x108c2a0407f90be))) (q (q (w 0x1bec0df831906e6 0x197c32b82bb0d42 0x15c06b80d90ea2 0x2b8c5be87750066) (w 0xa942ac851f0c22 0xd2c1db862e827f 0x16040ed82b7068e 0xf6c09f421b8c06)) (q (w 0x1eac3e788f711f2 0x4fe47188b11022 0x180c09f800502a9 0x15ac571413f8c0a) (w 0xf6c09f82e180ba 0x1f3c30188f70f56 0xcfa09fc155000a 0x86c421805d0ad6)))) (q (q (q (w 0x1eac3e788f7027e 0x1fc0aa800507b6 0x132c30386030c0a 0x61c0c48177001a) (w 0x10cc571407f875e 0x1f3c46880b300be 0x181c43087f10f56 0x4fe0c38189001a)) (q (w 0x86e3d4805f119d 0x4fa154c0e30551 0x23da03fc07f01e6 0x1eac3e7884305c2) (w 0x180c0aa80f307b6 0x6240c3807f058a 0x360c0800d0c0e 0x10ea03fc61f1589))) (q (q (w 0xe6c23e413f8166 0x1ddc09f825082ab 0x4fe473856b0c22 0x18c500824103f1) (w 0x1641b841f9833e 0x1d7c32e86f503f2 0x2cc2ea828f0eb6 0x23bc135853c83f3)) (q (w 0xa24299840303f2 0xdb45d681990bfa 0x1a0c3548667127a 0x67c308877f0eee) (w 0x4fc1fe80b30ad6 0x1f3442088e710be 0xa9403d861f0c0a 0x2b8a03fc0f300fe))))))))) (q (q (q (q (q (q (q (q (w 0x2ecc571413f8166 0x180c03f41f98302 0x9060318ae280ff 0x2db41c084eb089d) (w 0xb14479800d0d96 0x2c1c03683ec84d7 0x2e9421e839b07a2 0x22dc0fc42898a06)) (q (w 0x9bc22741f98436 0x1234144838f0c5e 0x23cc0c4826b03f2 0xada0fcc60310be) (w 0x86e1a3821f03aa 0x1f3430382c503f2 0x3cc03f860511c6 0x28c197814280ff))) (q (q (w 0x18ba0a1c1050572 0x120c28a83610672 0x7e624689570902 0x2e22135c09315c5) (w 0x9bc2c5826b046e 0x120428c862f0b66 0x7e428b88a10a06 0x6044ea82c5001a)) (q (w 0x19bc15d83470696 0x50c4c389ad0572 0x34162818102ee 0xd1c4cd821e83f3) (w 0xb94119426b858a 0x2ddc11e428986aa 0xa3e23e8361035e 0x155c0268ab1022d)))) (q (q (q (w 0xb1411b83b70402 0x45e301818113aa 0x18bc28a8519051d 0x39c1a582b3022e) (w 0xb140a181410512 0x35c00681770302 0x2ae208bc1f90216 0x86c08b41f986d2)) (q (w 0x11740c0860700f2 0x2b8a08bc2c500fe 0xb92144c56f00be 0xa3e1a5823306a2) (w 0x13d2170c2c5130d 0xb145bb823d04de 0x10b42f741af835e 0x146c5b8847f0633))) (q (q (w 0x18bc26b85150a32 0x50c0a0828f04de 0x1fc22e860700f2 0x51419e82c505f2) (w 0x13d408b800d0d62 0xd5407381af0566 0xb843a48141051e 0x117430380790286)) (q (w 0x51419e82f900fe 0x3416281170d62 0x52208bc2c50436 0x2b8a0a0c90304de) (w 0x18fc47f83f70aae 0x17c0a0862f0a36 0x1fc405a81890f56 0x1448187cf0302))))) (q (q (q (q (w 0xfda0a1c11700fe 0x155c2b288ff0892 0x135c5848a868293 0x25b40a0862f0962) (w 0x2b8c3bb8057009e 0x1ec00681490c22 0x2d40c487ab054a 0x1446881810fe2)) (q (w 0x143e78143077a 0x80a0a0c11700fe 0xa840cb85210aae 0x35c08c867d131a) (w 0xd4410f826b03aa 0x181c430814105ce 0x1f3c0c087f1016a 0x1fc00282c5022e))) (q (q (w 0x2ec3038860822f 0x15ac1de4141800a 0x210c340877d0c22 0xa0c5d34143800a) (w 0x15c42b588ff11ee 0xa0c0e241498aae 0x18c468844b0782 0x50c08f805d0f56)) (q (w 0x45c42187cf0282 0x2f1a0d7c07f000a 0x234422581490962 0x47c02e87ab00c6) (w 0x210c3e781410286 0x218408b81af1736 0x130403f80050c0e 0x112c0a481af11ee)))) (q (q (q (w 0x17403187ab11a2 0x45c4218143023e 0x181c43087cf0282 0x5520a0c07f000a) (w 0x18ba0a1c503091a 0x165c3fa414986a2 0x6be4ea8bc482ab 0x27540d78bc913b1)) (q (w 0x23540318154835f 0x268c4d24155835e 0x1f9441f8847035f 0x1f4a0aac34102aa) (w 0x1f041ed87bf1792 0x1fc303834102aa 0x55626d84b1022e 0x1efc3e984c10f81))) (q (q (w 0x1ddc1288450838b 0x55430383db038a 0x184408b807f0682 0x235210dc1170682) (w 0xf6c0e2821b0482 0x1fc1a081550c0e 0x1674330421b822e 0x25b449e862f08ca)) (q (w 0x1ecc3bb82e704df 0x20fc42383690c22 0x71410d8341106a 0x181c1a0807f07b6) (w 0x180c0c0811702aa 0x57c171801282ab 0x181c4ea40138286 0x1ebc260879e838b)))))) (q (q (q (q (q (w 0x684424421b85c6 0x1a8428b8385073e 0x35c06c87510cbe 0x2df43ba804f00ae) (w 0x66c3ce861115c6 0x181c10d883b108e 0x180c0e2801309ae 0xa9419e81890302)) (q (w 0x5040aa8117001a 0x8941fd401380fe 0x2c57e826506be 0x13e246800f0022) (w 0x15e2d5814914d9 0x13c26b86031232 0x155c2b885630ad6 0x180c02b83b280ff))) (q (q (w 0x50c03f815f09ae 0x55408b800d0aae 0x165427a40578282 0x4c0aa84d70886) (w 0x50c5b8407f80ae 0x55402b801300fe 0x23da006c00d0282 0x2db2009c8430ad6)) (q (w 0x3202bc73d000a 0xcb4446407f830e 0x50631f8a7a822f 0x13fc04f414995fa) (w 0x1d2443a84b8813f 0x55603f8745030e 0x25d423e85050219 0x181c3b541a1891a)))) (q (q (q (w 0x112457e415582aa 0x18442ab855f079e 0x27c0aa89450eea 0x61c0d08747091a) (w 0xd7c39a83ed00fe 0x556246809f044a 0x23ca0d0c3db16f9 0x7163ef88710f66)) (q (w 0x8940aa8a17001d 0x26ca0aac48d013e 0x1f043e98327033e 0x2df43e184350f7e) (w 0x86e0c0807f07b6 0x2cc43a82510d9d 0x21ec40787ef11ce 0x86c3e6885f1082))) (q (q (w 0xd440de8201038a 0xb9c185834f060e 0x155c1b186cb06ee 0x104023840907a2) (w 0x135c0c3807f01ae 0x6040bb84430c0a 0xe8424183a1091a 0x2c0aa83e7091a)) (q (w 0x11e246809f0022 0x11a0aac0070219 0x4141af41c58286 0xbcc26e421b8216) (w 0x4e617e813884cb 0x47401a80370a85 0x190c39a4037904a 0x4862808120823b))))) (q (q (q (q (w 0xa3e2bd85fb16c5 0x120a170c0f310c1 0x122c08082551636 0x107c1c483b884ab) (w 0xbe622b846285c7 0x14ba147c0bb051d 0x17ec258832d9342 0xce65b182e708ce)) (q (w 0x2a605480b90cbd 0x1cd205cc06317bd 0x140c454433f8c7e 0xdb627f88a8868f) (w 0x26345a980c11351 0xbcc2cd437392da 0x1422989370703 0xe3e1d285848713))) (q (q (w 0x86411782370851 0xd6601783588767 0x24dc0c6844d07ed 0x16240a282e705e6) (w 0x2b4c1d9866e828b 0x1b243408b3901ae 0x65c16281450542 0xef62c480b30222)) (q (w 0x2cc4bf80e10d45 0x240c27881828783 0x2cc0888145077a 0x22420a2c50f103e) (w 0xb9c29083550162 0x2ce433e898d0542 0xf0444682c50166 0x181449b40b1832e)))) (q (q (q (w 0x13b21dec2f30307 0x26343bb866f0362 0x2c406b83bd0542 0xf0444682c5028a) (w 0x2cc0cb849b04fe 0x35c33740b1903e 0x23820a2c2c51672 0x6243db834d05ee)) (q (w 0x1a0413f8145046e 0x24dc17982a10d92 0x2c44888111001a 0x344ca81970166) (w 0x3605889110222 0x207c00683c11119 0x1824479400d832e 0x51632381828163))) (q (q (w 0x2e5c4bf42f79222 0x24421f6c88d077b 0x18c09f43fd8c8e 0x41454044098ffe) (w 0x108e1d28a16883f 0xd6426884c90015 0x10a630681ba86b3 0x2444243842306b2)) (q (w 0x6243db4145828a 0x8dc2f689948867 0x109c216858f045e 0x183423e81430372) (w 0x10a430283590a06 0x51617b8145090e 0x23ca117c24111c1 0x1202058c0b1028a))))))) (q (q (q (q (q (q (w 0x2ad4488414589fe 0xd66302899485ef 0x1ffc006860d10e1 0x61c0bb81810fbe) (w 0x192432388a71222 0x207a058c8f30162 0x60a214cb7d01c2 0x229a058c8f30162)) (q (w 0x39c15b41839176 0x2cc17982a0886b 0x60400687fe8877 0x10c039400d82ee) (w 0x5cc1ee8781004e 0x207c470855706b6 0x1ddc1ef8aab0c22 0x10ec364898d0d02))) (q (q (w 0x4440798937032e 0x3443882ed10a6 0x24dc32389951222 0x1834481887101e6) (w 0x194a006c0b111e6 0xdc4378865d0522 0x3cc00681828523 0x22ea006c0b11206)) (q (w 0x6ac058890301e6 0x24dc1fe800d0fbe 0x36058890301e6 0xcb2058c1870305) (w 0x2a1423282e70bf6 0x80a196c96d127a 0xfea1fec2cb04fe 0x141c40f443b873e)))) (q (q (q (w 0x17e42ff80528897 0xe042fb82ee80a7 0x16bc11042ef80a6 0x8941cd800a889f) (w 0x11463018782844b 0x120a24ac1bf0579 0xe144af44b9844a 0x13ae0848a2689bb)) (q (w 0x17cc2f482730ba5 0x14660028a5c89e3 0xaf228dc4451471 0xdd400b4525865e) (w 0x5e211843b048a 0x121c00b86090189 0x5c30488c4802f 0x5c3048782802f))) (q (q (w 0x218a00bc08f10c6 0x124458b408f811e 0x9fc14b815c8a4f 0x11442ab822b10ae) (w 0xb841cf8257002e 0x5e30180c510e2 0x1542062c3850a7d 0x17441cf857904b6)) (q (w 0x168c402415d8b9e 0x217c0bb83db0457 0x1fc42a80170c0a 0xf840c081870f82) (w 0x5e438864110c6 0xe3a12bca6d0449 0x41415d42e18aee 0x5e00b8a5c871f))))) (q (q (q (q (w 0x14d2228c60514b9 0x16f44af4533844e 0x14f61d1866a8a6b 0x240a29fc617126d) (w 0x15cc47045418c7a 0x1504480454390a6 0x160631e87348a83 0x190c45245858e5e)) (q (w 0xcfe19f87388b17 0x29021d3c3a70cd5 0x143e7458f8216 0xac20b45958f9a) (w 0x1324268815e8057 0xe5c23c80dc8b37 0x11e6059811e872f 0x37615580dd0559))) (q (q (w 0x194c054845716c5 0x15402d868f0d2e 0x58422a846480ab 0x2a637d87010d6e) (w 0x13aa0b0c4d30999 0x134427c44cd8a0a 0x4e6198813889d7 0x10ea198c5830a35)) (q (w 0x1fc4ad443b891a 0x146e2b48b1289f3 0xb4201ec03d072d 0x86410a42d1850e) (w 0xa461ab8290842b 0xda1abc98d0725 0x2ec19640378ab2 0x7fe2c481fe865b)))) (q (q (q (w 0xe4e46f85611245 0xe5e49185591235 0xcbc0738233171d 0x220a119c1db0582) (w 0x2652160c8790ac2 0x15c4499459f800a 0x157c49145b590a2 0x7b4210803c8abf)) (q (w 0x1c9c4c88b331276 0x3a422980030cfa 0x25043148462807b 0xaac01e898d12da) (w 0x2ec14380a7055a 0x24ca0f6c0e908a6 0x185c0c144218abe 0x140c386168abf))) (q (q (w 0x16f60028a250b6f 0x142de80b10fbd 0x24dc0f6888c8163 0x188c0028871125e) (w 0x18dc01e86f283db 0x277c4d986c1131a 0x222a01ec0bb01d2 0x146401e85bd8c7a)) (q (w 0x64201ec53b000a 0x185c0c8c0e7058a 0x17061d78005007a 0x7b43248191114d) (w 0x65c0d885c1126e 0x14ec29183af000a 0x80a0c8c0b10c16 0x229c2e0c27f058a)))))) (q (q (q (q (q (w 0x140ed89370c92 0xebc001855703da 0x2c4305853b0a46 0x3720f6c59f0322) (w 0x6a44958001014e 0x25c14382270c7a 0x16f405d800501d2 0x143118519007a)) (q (w 0x1d5c34d87590d22 0x167c2ea81e70aea 0x14ec1d780030a46 0x60f680b10c16) (w 0x40ed85c10c2d 0x155c002819103da 0x2572000c59f0006 0x14287803d89f6))) (q (q (w 0x3040c087fc812f 0xac07740a790de 0x4ec50a402b8b4e 0xb9c1bf82bd05ca) (w 0x88c15081b701ce 0x14e4596819704f6 0xb1c17487dc81bb 0x39c15e82b701ae)) (q (w 0xac12980dd0b52 0x119423183630962 0x11bc4c6896d012e 0x21bc224855708a6) (w 0x92a06ec005014e 0x35c510826904f6 0x374393847708e6 0xe1430b86430c7a)))) (q (q (q (w 0x114c002846f0aa2 0x155c30580010892 0x3762cf81070006 0x24ea0c8c3530571) (w 0x1c9c0c880d7007a 0xf607380050a1e 0xf4c29c802700e5 0x25b4232836306ba)) (q (w 0x152413d8283007a 0x190c2f48545014e 0x14f422484530c2e 0x3742cf80030aae) (w 0xf6002860b0002 0x159a0c8c0050c2d 0xfa09bc1f7026e 0x1404042881d01e2))) (q (q (w 0x11cc257865d0e52 0xa3414983910de2 0xa6c0ce81f1026a 0x148c17282e70542) (w 0x127400288c71256 0x1004258898d05a6 0x25b4229846508c6 0xa9c1bf87dc807f)) (q (w 0x4ec09e881d0e5e 0x4dc3fe8199007e 0xcf405380e7012e 0x14f41d7898d0322) (w 0x21bc0008851037e 0x142d382530c16 0xf42d481c9020e 0xc2ab859f15de))))) (q (q (q (q (w 0x3e41f9403f81ba 0xf7c4ae408586fe 0x4dc3fe80850fba 0xfc33e86170c86) (w 0x169c2d482530392 0x14287886f007a 0x155c29e8aef0c16 0x18f42cf81070006)) (q (w 0x16ec1418a3a807b 0x1e444eb863b0f6a 0x17e45ba872b0cf6 0xb0c19388a51276) (w 0x167c002864309f6 0x5dc29f403f81d2 0x16dc3ee803f103a 0x4428803d1116))) (q (q (w 0x196a01ec63d000a 0xc4c3ff846305e6 0x136404bc93710e2 0x3bc01581970962) (w 0x182c0838a7b06ee 0x167c2248453000a 0xe02015c03d0002 0x88c125405380a6)) (q (w 0x192445381370392 0x2bbc00289370892 0x167c01580030aae 0x11e43ef40dd807a) (w 0x7c4596827b010a 0x1c8c04b859d0d06 0x284c2618053114e 0x21c406e87ff0c92)))) (q (q (q (w 0x155c229860b0a7a 0x24dc00088530006 0x1401e859f0056 0x7407489f28003) (w 0x130c44684530fbe 0xae00289370ffe 0x24dc01586490355 0x601e8001000a)) (q (w 0xae45d8181114d 0xac0004085800a 0x248a000c005007a 0x6cc1fe402b8ac6) (w 0x6fc437861710a2 0x18f40e78387007e 0xc2ab8453000a 0x18f41ad403d8b3e))) (q (q (w 0x25e31e8924807f 0x60427c82a70ff9 0x37645d8005114a 0x1f72078c1870b15) (w 0x1449b80f101ba 0x1f7401e895c81bb 0x143c30b8643030e 0x24dc00280dd1116)) (q (w 0x4492403d800a 0x37600288ba8003 0x21c43ff859d00a5 0x9fc30581810be6) (w 0x155c22980dd114e 0xf42cf84490006 0xc000856310a6 0x2ba000c03d0c7a)))))))) (q (q (q (q (q (q (w 0x400283970c7a 0x15ac428403d8006 0x9844f940539236 0xbbc43882cb0466) (w 0x155c22984c3016a 0xbb400289370006 0x143c13f85f30b3a 0x167c22480030aae)) (q (w 0xf740c1803d0162 0x60008003000a 0x1ff405a82a912b9 0x185c229850f0302) (w 0x431e80b10c86 0x15bc4994001800a 0xb14107403d91be 0x11bc49b888d0602))) (q (q (w 0xb1430b40b1800a 0x16f4002846f0602 0x2572058c0050162 0x143c1c3863d1176) (w 0x37600080b1000a 0xa1c1c480850ffd 0x21c00080b101ba 0x224a042c0050c16)) (q (w 0x2142043c8390ae6 0x18f4058c8df0ae6 0xc0028001010a 0x400180850a86) (w 0x232431e8890810b 0x40018005010a 0x126431e8392810b 0x14000808501bb)))) (q (q (q (w 0x9fc1a040038006 0xddc0274085915e 0x14ec21d82e1048a 0xafc21a40f18baa) (w 0x4d654c81f281f3 0xaaa09bc2f312b1 0x25ca09ec2d705aa 0x18fc49041838af2)) (q (w 0x676301815a8323 0x78a0d5c0f310a1 0x11ec50f82bb0a8e 0x73e2b68bd2836f) (w 0x7b61e7840d1605 0xb42054c0a90729 0x1b3c4c68bad016e 0xab436887550d4e))) (q (q (w 0x1c8c2fe89f0816f 0x2ec0cf828f0af6 0x265c2fe899883e3 0x19bc10c81b683e7) (w 0x135406641b78906 0x83e193881c83ef 0x14fa119caf5121d 0x1b45c9424b830e)) (q (w 0x9a6001823284c3 0x82a146c663121d 0x11844bf428f836a 0x3c411942939382) (w 0x182447842339202 0x248c119805304d2 0x16d402980b10ac6 0x92c487405390a2))))) (q (q (q (q (w 0x115c04040b195ea 0x206233846308aa 0x119c5b1840704b9 0x76c286423386d2) (w 0x8ec20a85b88497 0x976524855c8477 0x2bfa13ac27d04e9 0x1fc1f0427d80da)) (q (w 0x21c44318a5d10e2 0x69a14dc8710c82 0x2d8c02d80550bf6 0x1b41474055823e) (w 0x27540bb822a80b7 0x215404782a30302 0x21c4228885f0536 0x5e00b88708457))) (q (q (w 0x21c4462860314b9 0x52a00bc0170456 0x5c182414b81ca 0x23c28782a3067a) (w 0x23e02f8ab2802f 0x8ae3fd80b50fb5 0x4d2147c8fd11e9 0x4d60e086d50d52)) (q (w 0x5a0e0c0c1168d 0x2cd45c841e983d2 0x181c00b429b93d6 0x21d2153c9e90547) (w 0x240c00b82a98966 0x3840c087f10c0e 0x61c3e781771022 0xa3e147807f10fa)))) (q (q (q (w 0x150215bc4c314e5 0x5a114c229051e 0xd1c00742c3860e 0x6243da42d186da) (w 0x240413488f085a7 0x2de0e380b685ab 0x71e09b86c308f1 0x26e2f9809b0bd5)) (q (w 0x2da16bc9e91035 0xa6433940b7850e 0xc9412685bf0396 0x23bc0bb82d68397) (w 0x2654320890d0c0a 0x91c10b424d926a 0x4f615682ab027a 0x9343ed849b07c5))) (q (q (w 0x936268897c842f 0x1542049c60b0125 0x19ec4a28655037e 0xe7c49a80e10232) (w 0x23fc5be85570126 0xd6447780010456 0x6040bb881b01c2 0x85c0c387db002e)) (q (w 0x126c486400191ba 0xd52000c0010127 0x1fc4ca421784ee 0x9de15f80168457) (w 0x4049822b1111 0x9f413085b88003 0x9fc2c48b2d00b6 0x16e224807f058a)))))) (q (q (q (q (q (w 0x28ba049c3150ab9 0x986026822b9566 0x2c580803b0aae 0x112428184ff08f6) (w 0x19bc08080d7091a 0x10442dc427d80fe 0x17bc2be825c8533 0x9762248351165a)) (q (w 0xaae2be839f1601 0x11240a185d30be1 0x20a42c884e4855b 0xf941f782d78a06) (w 0x10c2172c5d31356 0x28ba176c39b0a06 0xf2401880a516fa 0x51450c80d7078a))) (q (q (w 0x8ec11b82ed0016 0xab417285ef0b5e 0xd2c07383330112 0x1c16c81870312) (w 0x4c403f818102ee 0x123402d84490556 0x8e417285ee85df 0x1fc0738333068a)) (q (w 0x9f45a543018892 0x8e603f82390532 0x9760c0830104b9 0x97411c860b0125) (w 0xaac0c0807f05b2 0x24e246805b0892 0x88c156858305dd 0x24c19783330602)))) (q (q (q (w 0x112424682ab0302 0x2c264860e8127 0x10440c4808905da 0xafc0bb800700fe) (w 0x11ec130803a8113 0x16bc0e4852501ae 0x2d2c41484ff0016 0xb1c03f85df0112)) (q (w 0x16c00381e30126 0x123415585830aae 0x604172403b8892 0x1fc156803b0bde) (w 0xee224848d0556 0xf2423f80d70455 0x1e45968031009a 0x104420981310372))) (q (q (w 0xaac198837909d6 0x288a03cc449091a 0x6843f740898a42 0xfc00b80890f72) (w 0x23c40538b7c807f 0x1fc01f87dd00a6 0x2c0a284c901ae 0x16c03f851500f2)) (q (w 0x112424682ab0302 0xc6c3a98820807f 0x2494429891d00f3 0x1e448d40898262) (w 0x11ec24a808880f3 0x137448e4089870a 0x8c31e858d124a 0xde42f784170b76))))) (q (q (q (w 0x123415583310262 0x2cc18d40238892 0x1f7c3ff8853123a 0x8c2ce863d014f) (w 0x18443ba87510eee 0x123415583310262 0x17423c40238892 0x1f7442887fd0f6a)) (q (w 0x18443bf86830046 0x13fc00583310262 0xb1c02d803f1696 0x62410c82ab002e) (w 0xec224848d0302 0x8e04982bf00fe 0xf941f7839b05ad 0x24c1a980228077))) (q (w 0x8e03f81810076 0xee00b89d51765 0x113a01fc05d0f51 0xc51f409384f6) (w 0x1fc001c2d50452 0x13aa0dcc0230343 0xfa40dc81e389ee 0xdcc02307ca)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,131954348261448),(1,138553566347476),(2,16979255381),(5,119860593524869),(6,11073994836),(7,119860593524871),(8,119860593524883),(9,1026938374059794518),(11,1474612),(12,881497936615941464543983771653),(14,702645113209921557),(17,72846082634999010831032453),(21,1135033558256918569),(27,108209191496116882018344967),(29,954862087518232597),(30,1135039060915486825),(31,7822068051781431271433),(33,127558852092039),(35,76472860093845647872565441),(37,896320791733518471),(39,557138912068617926376648736870),(41,138549740404841),(42,32522202938429873100096173426273447116742118809620),(43,9335034403677772824780),(44,1261030437598470149),(45,596755108982805384875237253253),(55,8892235968219517862033),(59,1139543211641413805),(60,343042511369472058610623792041934153105428),(61,7181353014),(62,1035953268822188056),(63,139103321989303),(64,841831266642862133021270769670),(65,586815014419263926450411569160),(66,1026930679156711529),(67,900825489865515072),(68,2564896072406245150482167629609359097362554900),(70,8892375605647630500009),(71,468414495098847249),(73,8892375591354986143917),(75,15436062822),(76,138553498501185),(77,72846488539945769561882798),(79,1139534415481471191),(83,8458329356161301192773200346153013),(84,3791270980423181855926555536585796174901092358),(86,1085494517682479280),(87,126459139047529),(88,16912687228),(91,31133566345106709893292054),(92,84627943648308485461057558),(94,11363649242107862032389),(95,68725919711256),(98,13208765033582005379170),(101,990909029500002437),(102,8117540287063193264261),(104,6641530511650326749316),(105,14905527719491078291500),(106,15385052987366054699085),(110,138553901777001),(115,106115691372716),(118,1139514613868953628),(119,1085493418036633764),(120,8892371100951109099721),(121,2072663),(122,6715317487940734992405),(123,1966272),(124,869295345544560806),(126,8265145769249046364316),(127,8892407130847169839230),(131,132506654990537),(137,1139516265888030784),(138,1035953273654026336),(139,16107618358),(142,80273342496833),(144,1139534415481004116),(147,70124818818631641123307656),(149,139099496022056),(152,126459139391593),(153,8892402623947866505385),(154,130870057143776410199203876),(155,11363757328498918924313),(156,1139516821147476115),(158,51510100117918976274520047852777078806),(159,468403500251029512),(160,119860593524849),(161,123709488226505),(162,1013430327178879126),(164,131956026753228),(165,10330505474288394600455),(167,1085497268139057319),(169,9335065932723052347456),(170,6715326495144419672197),(173,126459139653737),(174,8855513641600037798089),(175,981897982156013608),(176,1139532216055480416),(180,123708011167768),(191,139102583783488),(193,1040457422434017446),(199,102770058275970783923052564),(200,131956831412326),(201,1040449724912951449),(202,257522661737839316826474324009),(204,11363433064927097757716),(205,1013402279430389790),(206,139103657590889),(208,1013427578131194039),(211,7221260807318735326679160785797124),(212,10773348923201055662084),(213,92367298945064),(215,31435797966661147733237785),(219,4726353624198287716819880534933654),(220,72846082589963014557327493),(224,11363577188362450542621),(225,65894058146376852752597022),(226,9335065929424383320257),(227,4611924736697375596552),(228,12483674284),(229,8620910540316525224013882622099503),(231,89464237222577361335427080),(232,869294790083526686),(233,76471642491625597457072272),(238,76471679385119244112019591),(241,557138912031755964526402019521),(244,106115557081140),(245,2213847999418284032020),(246,574473095154568256077478568134),(247,2213847999418284015624),(248,3726625148993387438105),(249,257522056684620191652699734036),(251,8302007727800288780421),(252,107598382910852910686052425),(255,3992317992675034408739130033094002033516388422),(259,7084410015749225414812),(262,106109314777116),(263,9297870651718048931895),(264,102762421355449467036540948),(265,76171219038349435975893196),(266,574473094121401951567706710185),(267,7121298999747529777321),(269,968382234062151812),(270,864795044384989340),(271,139101174472878),(272,8892393620597171101872),(273,132504104681649),(274,981902929958609095),(276,1753174),(279,7379265140214225641492),(280,9335137999663073304749),(281,56494400865979539472231711412655800324),(282,76473450461721297264386205),(285,138554371768461),(288,468414496172613652),(290,1040455223679312073),(292,10551960974367977103386),(293,70126220802706441380372616),(294,8302007727800557576340),(295,106109314777112),(296,1032518465439133596883513319444),(297,1135026966690889852),(298,69521167687169556727668870),(299,5132046386948807724935747141689520),(300,69521204589656107308613785),(305,9335047902374241239068),(306,11363757329598631878681),(308,138546787311701),(309,9334921799941246754966),(310,277330607695589446404865884176),(311,8458391268880481492211314431918100),(314,132503634845841),(315,106115288719412),(320,702630816807034901),(324,508946891745165329),(326,138553499058300),(327,139102583791702),(328,17613974854745491238302311272268480516),(329,6247244621162348395399592877989894),(331,5132046386948807711423298992128176),(333,3800308532600386084889),(335,3837314609638306717721),(337,2072628),(339,9334624505182644592665),(340,38385424153320408974827542),(341,72846304000439192561197189),(343,16979574884),(346,569509848836932696514374058118),(347,37782068088703107880689689),(352,1035937877672665142),(353,139101174472756),(358,7121132315977137430549),(360,1013428677844238471),(361,1135030814108516368),(362,138552828133500),(364,69520355926840925075464360),(365,1139542663026540716),(366,1032478867289171909012273487901),(367,8892375592454497632431),(368,1085494519158989007),(369,886464203882927368394676707396),(372,3468379737509561810964),(378,139098422280216),(379,16913268862),(380,1531274456545263635),(381,6715425574331791884309),(388,841868142865338988141386137620),(392,6198808653876867432469),(396,8892393607403165769904),(398,8264952076524132671509),(400,100059920719903),(401,1040435979876753543),(405,123705326305308),(406,8458391268877382425687335111139353),(408,1085493418036633776),(410,1139527267379912788),(411,1391626030229389320),(412,59157542458123093588501104699806031892),(413,105015575683230),(415,131951194325124),(422,8892393616748611764393),(427,69288118900976797830923147639467089926),(428,1966293),(431,108311694327940),(432,109411205955716),(435,107599010100150317097787465),(438,1013430327178879111),(440,11953868503918762827780),(441,15384967400829850394653),(449,1026937276964839556),(453,139104328073321),(454,1026943871617933408),(455,968375087236694163),(457,1135033563357347945),(459,1135033565236396137),(460,50780714243507894331039753),(467,1044962121572868231),(468,963883583378350214),(469,1035941177416278150),(470,1035945575865442438),(472,8892344063958369771673),(473,1085495068981567653),(474,999920078253678751),(475,586853704731351957705168593062),(478,468404601373360148),(479,13134550211474074664996),(480,2029380558681591226393),(492,591805464962424588981524570308),(493,810733705034899477),(494,125355600887913),(499,112709740839044),(501,7859209275848755560580),(502,6715182353561487179796),(504,118761685573767),(505,120406322233476),(506,139104328679529),(507,626470506219260305545947963561),(509,72846304040972138493558980),(511,139101643718761),(514,14905446626656480772125),(516,47152756012891609598599193),(517,1085498367650930864),(526,123157450031200),(527,968374535333118078),(528,1135039062928752745),(529,1040455223477985487),(530,1026944423051427870),(532,5829738638023562829844),(533,51177428023221085609379972055941824516),(537,123708011167760),(539,99136086640974748669124625),(540,402911604467305548626650698080924291088388),(541,8892371098751414640836),(549,1004423127856300062),(551,8892375591354986004653),(556,139103254118496),(557,819741999438700567),(559,107598382910851810972835881),(568,1337602078234935316),(570,11363649245956488470569),(587,66498890031625530464845957),(588,126457259999337),(591,2213857015963387609108),(592,981897982156275784),(593,486445391383273513),(594,105561438289972),(595,8892235973167320187033),(602,38386604753960420403027993),(604,8043753311868068372630),(605,69521499255630490960830505),(607,69521647352037471857410101),(608,76472675126447617643716628),(610,468408449798414374),(611,15033172033),(614,1013428127954034847),(628,15033958496),(629,1013431976244912329),(630,206723488481406),(631,10330505473189151449105),(632,72846488539945770031890625),(633,16107962464),(634,16107372568),(636,1013416031312379934),(638,72846488530926476014780590),(648,1013426477343604766),(649,1080989267780247616),(651,123709488152726),(653,12101519022649973981192),(659,999917328266616985),(660,16107864148),(665,107598382910851808959635501),(666,487305453034842610175598999721230780022828),(670,1044962120633344135),(671,16913006716),(672,16913186902),(676,131404995559591),(681,8781695141207319584934),(682,126034243319974085320417305),(687,2064576),(691,869298094726373530),(701,30528992889953937791459348),(704,80273342496893),(706,138548264091780),(707,104465886920727),(709,138551351042172),(710,4665518777507808689520197888180360),(711,1040449723772100743),(713,1261054628464893974),(714,1139528367697231896),(715,468421092437073928),(716,2150098843603716459575852614696964),(717,8302030245798761267240),(720,13429788193594314162220),(721,468404599896875028),(732,1135037413527748780),(736,72846340790326953747202212),(745,131407076245678),(747,106113140768796),(748,11363649242107861958661),(768,89464348038143194538647559),(779,16913006719),(785,1491011),(809,1751936540138848260),(812,1787965337157812228),(815,1823994134176776196),(816,13134568226422340083780),(818,1878051627853185044),(819,3547445),(823,869295895434592406),(826,123705326026768),(833,3547417),(836,3547421),(837,28412044404934394966654998),(838,3547423),(841,1035953270835454006),(852,3547433),(855,1783483730447679532),(862,1026930674659663941),(869,139101979844796),(874,3547447),(883,311992928795602618697247981598),(890,3318085),(898,3481929),(899,3514697),(901,1026940575633997924),(905,864771401797632064),(919,1134987379439861884),(922,80273342496894),(930,819735405523927094),(934,3481957),(936,3383655),(938,3481959),(946,1008886589873487968),(951,126034354072493372836585513),(965,13909259409475521249300),(985,3837305610687335538713),(990,1139543210634780829),(995,548888),(1043,59380540940324),(1044,1013430876867518665),(1045,99135643833552435346219033),(1049,463926291520200745),(1077,139104060407869),(1082,11437553313092724842521),(1091,855784546662424726),(1096,125357748371561),(1104,1035941177416278183),(1109,1026930676807311390),(1111,131956697792617),(1113,1026930678417924150),(1117,2064449),(1120,8892344075504718643407),(1121,3837305610687335538708),(1124,1135032463845720169),(1157,13208337187768711503919),(1163,1013409976011898910),(1167,13134550210374361653293),(1182,3416421),(1184,11363577188362450542617),(1186,3383607),(1187,4685720713594532995080),(1193,1396149973036736534),(1195,1013428127551529110),(1198,1134975282261262366),(1204,977365238222078024),(1206,3416405),(1208,2287643992259098345492),(1210,1040450275608436886),(1215,1387138925356941332),(1216,1139543212245614780),(1220,8892199942722308997289),(1222,3416373),(1223,1139543211641512124),(1225,1265544484197122068),(1226,2064624),(1231,86321931223104),(1233,2793576),(1234,102762421323924269040902169),(1235,9335065933273479381197),(1236,1531270607113969684),(1240,9335137996364538290345),(1241,2287643992258964013076),(1247,15302656100),(1248,1387141674270367780),(1250,1396149973036736550),(1251,89464348029142593159110694),(1253,8412616123095850721344),(1259,1261030437330010129),(1261,8412616117598292582454),(1263,11363577185613537116185),(1267,11363577184513824161817),(1268,4685855830930679390233),(1271,8892344075504718618825),(1275,3394583752915957219336),(1278,1396146124611698710),(1282,8523260544995784310824),(1283,170975736021012),(1285,15384967400829514850324),(1290,963857191877664901),(1292,1013430327178879174),(1293,972895730301067411),(1299,1013431976379195542),(1300,131951596920856),(1301,846777897163235461),(1302,38551993393280761245843148327401603204),(1303,16912678936),(1304,138552693219412),(1305,138553766961252),(1306,138553901178982),(1307,12214837302),(1309,8892402626148500578480),(1313,2064497),(1314,1139540463197888669),(1317,8892402627797768069296),(1327,1966145),(1328,9298185943824139460677),(1330,14647012062339038109700),(1331,1026926824623685648),(1333,968380035106267295),(1334,9335137996365679403184),(1338,981897982156210240),(1341,119860593524862),(1342,869299193969549462),(1345,1261048029516054545),(1350,1040453574210543817),(1352,25390246441303524251942918),(1354,9298127387684947132540),(1357,13208337187768711176199),(1364,1482849),(1366,3407976),(1367,3984965149814021595204),(1368,2302056),(1371,2064481),(1372,13134568226422474448964),(1376,307042983687532610109160570924),(1379,1071984270166909129),(1383,119860593524861),(1385,1040449725718405270),(1388,13422567496),(1389,1135013217291190288),(1393,57176282529800),(1394,468400752277372936),(1396,11437229051169768464409),(1399,1085495069048758447),(1400,972895730502393991),(1401,1531274456948449348),(1403,70126220906306276918108296),(1404,72846304000439192561197192),(1408,8560262142083443769477),(1409,574473094970082798742581878982),(1410,65289669010057028514799751),(1413,7895918079571503816727),(1415,11274821672),(1416,138549740429352),(1418,11275083816),(1419,999917878961954969),(1422,69521204589664904475230342),(1424,16913268832),(1426,307042983687519092713074475045),(1427,10810269458237556883522),(1428,1035925232349929606),(1429,11363649245956354228265),(1430,8892393620598513279152),(1431,12544240884268099248148),(1432,138553498525792),(1436,1261037034668236822),(1437,12544222866020157857817),(1443,1387141674270367764),(1444,32644834507272614469509145),(1445,8892344075504718635209),(1446,8892393620597372362921),(1448,968375087236694169),(1450,999917878961578119),(1453,1139534415481462938),(1457,12544240880419607224340),(1458,72846340934460285912645768),(1460,586853704731496090487578239174),(1462,981901280825409620),(1464,981897982155882520),(1470,57176282546196),(1474,1261055726500126728),(1475,1071983720276877513),(1478,1261030437329993745),(1480,25233776681),(1487,1008926177124515936),(1489,9335047910074916995096),(1494,11363649242107862130708),(1495,8560118009301034123397),(1496,64080447956958928911794201),(1498,954848886466486293),(1507,3837337145230106066964),(1514,16913006656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1969847 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeb4012857d16c9 0x2c264849708da 0xdf424980070892 0x8ae1ce83fa804b) (w 0x8e61a583530569 0x29c12ec63d1039 0x18445be877701c6 0x33c00b8541145e)) (q (w 0x16e411b8031014a 0x155c1e4859d0476 0x8e42f885ef1476 0x10b40c38177142a) (w 0x1fc0fb80070892 0xdf4012822b00b6 0x2fc3ee40078926 0x2e1412e881e804b))) (q (q (w 0x134308877f0d06 0x8a4287833d004a 0x155c035817700fe 0xdf40038b0107a2) (w 0x1e2a003c4490926 0x1c0d040258176 0x1e00080230372 0x1fc011cacf04a5)) (q (w 0x16e31e87fe8063 0x1a0c08c839915c5 0x1f92035c6110efe 0x8343cc80e313ae) (w 0x1ac30680170166 0x1624308877f0d06 0x172409840bf8aae 0x2cc03586090426)))) (q (q (q (w 0x112403f860d002e 0x5dc0c480bf00b6 0x27ba035c50f0302 0x2b421783d908d2) (w 0x2fc035827f0266 0x124c0c084490a1e 0x1ae0c481770062 0xf6414f837b072d)) (q (w 0x183409980ad002e 0x124c224827f0b12 0x5a067c1810ffa 0x33c3068053053e) (w 0xcf4035895d0ffa 0xc40c0807f0a1e 0x61c51740318342 0x1702018c07f0062))) (q (q (w 0x86411b85d303b6 0x1624099834d0b72 0x28b2029c07f04fe 0x1ff2035c1e10a92) (w 0x28bc17480b300b6 0x2d9423580a301ae 0x18341f98073002e 0x6042a883850746)) (q (w 0x1ac4f784ad09ce 0x1824029807f0426 0x61c264818907de 0x16e2029c4490926) (w 0x14c2e984f10432 0xfbc224807f0426 0x2fc51740538c12 0x61c0bb818900a6))))) (q (q (q (q (w 0x60403f850f0062 0x1c00082290342 0x86c1b083ce8063 0x2df2029c10b020a) (w 0x514112405b8ac6 0x1ae24681051436 0x42c1b68957001d 0x1ac2c240a3891a)) (q (w 0x1c01880a300fe 0x167431e80888063 0xd2415e85490bde 0x286c5b281b70472) (w 0x1cc052809d002e 0x11b4306860907ce 0x13441ba8af10312 0x14ec246844909d6))) (q (q (w 0x28e2468af08113 0xccc11185af09f9 0x2fe1f2832f01ce 0x14ec098807910a1) (w 0x183c23680a50112 0x17bc1e2859d0822 0x2ca42a483310816 0x6fc50d838500fe)) (q (w 0xb1c53e8017057a 0x112424680bf0572 0x14ec05183e7020a 0x41405f82b9058a) (w 0x112429d80a307ce 0x1fc04b892280f3 0xf9a044c48d12ea 0x1e4044810b020a)))) (q (q (q (w 0x226249824c80f3 0xfa403c81e30341 0x4003803107ca 0x237c31e88e0800f) (w 0x1e6003807f0063 0x25e03c8ad911a5 0xb52051c2c51311 0x2c43ee40cf8c1a)) (q (w 0x1e43208b3081c7 0x41403c82f6820b 0x113c2be80be820b 0x181c08240bf888a) (w 0xc745e3410b802e 0x64c12c4133852a 0x67c09982c70922 0xe3448288e511ea))) (q (q (w 0xa3a0c9c0f3108a 0x3f429381a181e6 0x9430841b782f2 0x1f7c47981b9833e) (w 0x19044df885307ba 0x180c03c8193036e 0xcbc11180e7017e 0x42c2588001012e)) (q (w 0x39c2d6862f0c0a 0xf1c2a840bf8002 0xfdc04d824b03b6 0x16b405f82c50b12) (w 0x404b80e70446 0xccc10f8333065e 0x1ddc2588250817f 0x239418e86110266)))))) (q (q (q (q (q (w 0x2114482819f0c0a 0x180c0988641052a 0x1e408580bf0146 0x1bd406941938002) (w 0x941ab8371123e 0xdc00c862f0962 0x24f43a8859d0806 0x1ddc3ba88270d06)) (q (w 0x20cc0cf851f0efe 0x24743ef89250c22 0x42c30f819310a6 0x180c05f80a30262) (w 0x3cc47a40d38002 0x94425880248327 0x1ddc5c687af033e 0x6de05d877f0d06))) (q (q (w 0x28c06982c705b1 0x682069c001017e 0x78e16382b90202 0xe7c31785e30a95) (w 0x58c0c6810f02ae 0xae42b380a10646 0x15f41aa82830446 0x23dc5a488e2821f)) (q (w 0x4e2ca88430026 0x12b40abc1650a15 0xe7c2a882b1090a 0x18142ce81070026) (w 0x15f430180a30c5e 0x4e0f1810f01e6 0x12120b2cb151089 0x41c2a882b102ae)))) (q (q (q (w 0x78c087857d073e 0x159c00981a10956 0x59c08482288027 0x138c07e818d0956) (w 0x8f400581ba820f 0x22c0838159099e 0x17cc302844d0a7a 0x2b42d680930c5e)) (q (w 0x3cc00982230392 0x28c301829503c6 0x42c03c80d30afa 0x4e0008097017e) (w 0x1842045c57d15dd 0x133c0af8b6d036e 0x117a049c4df1746 0x211448289070a3e))) (q (q (w 0x1ddc49e80a70c82 0x1f7a069c1310c22 0x34a083c7d10c82 0x34e08582c700f2) (w 0xa7401284030521 0x2cc01b80590332 0x1d4428f819f1066 0x24943ff86830cce)) (q (w 0x1dfc3ba8853123a 0x1ec09886110c82 0x67c09988e480b3 0x164422890502c2) (w 0x16742f785cd020e 0x11340be80f301a6 0x8fc0858079054a 0x22c0988355058e))))) (q (q (q (q (w 0x2fc051809704e6 0x239202cc4b10002 0x34e42289050372 0x190442981b711e5) (w 0x43e09880d30c22 0x1efc3e984a30fa9 0x17342f7859d021e 0x1ef426f8093087e)) (q (w 0x4c40008273031a 0xf6c5e340938962 0x1efc3e987cd033e 0x6dc01f410f852a) (w 0x34c3088ae3162a 0x5ac302810f0076 0x1e425880590126 0xd54163810b052a))) (q (q (w 0x4c139808b0262 0x25c30180bf0146 0x1904053403f8002 0xb1c08586110eee) (w 0x9cc045813106aa 0x180c05f80a30026 0xfc317859d012e 0x28c03c84bf0002)) (q (w 0x2fc009808b0216 0x18bc2ce80970c06 0x2c5202cc001007e 0x23a2049c827033e) (w 0x24c42481b70c0a 0x2112049c1310c22 0x5f44df80930976 0x18bc2ce810700b2)))) (q (q (q (w 0xd54163808b007e 0x28c301801304e6 0x4085809700f2 0x18045484013817e) (w 0x2cc29887f70806 0xa842fe828b0176 0x1aa40cf8b2b0ede 0x1ddc49e877f0cce)) (q (w 0xdc00c842a807f 0x21243f2851f0166 0x1d4401f884b1076 0x1dd43418667127a) (w 0x26fc308877f0eee 0x8fc18682e70262 0xe7c0d04019843e 0x15f42e581df0a9e))) (q (q (w 0x41a00cc21f0032 0x25c03c801903c6 0x42c0008013017e 0xa5401d81ea8033) (w 0x663018018806f 0x29ac08183f300ad 0x19c198818d0c0a 0x854253806f175e)) (q (w 0x9ac0ea812705be 0x9cc00c82c50b12 0x4c186821f05fa 0x42c14a809700f2) (w 0x276c23240138002 0x22044ed866105f6 0x19f4258826e8033 0x57a01dc11f13ee))))))) (q (q (q (q (q (q (w 0x7c4449403f86ea 0x1ff202bc89b112a 0x17ec0f940598166 0x15c3e2406f8af6) (w 0x15b40cf806e80af 0x14c4ba406f86d2 0x22e306801680a7 0x225a049c0e91615)) (q (w 0x20204bc895000a 0x138411a40a392da 0x2fe2218148814f 0x34e0598337026d) (w 0x18ba074c5070769 0x384047410385b6 0x210c31e81aa820f 0xfc21d410b90a6))) (q (q (w 0x18244f7813109fe 0xa8c428403f8b36 0xfc42082b713d2 0x42c0bb8803064e) (w 0xebc003883710a6 0x1f940c387bf0baa 0xc445be403f8302 0x1814588410f8f7e)) (q (w 0xfc087884110a6 0x1c41b87bf01c2 0x5dc40185d5075e 0x2c42003c1870302) (w 0x214c087884109a6 0x255c06b8829030e 0xfe08580070302 0x2c041eb8b5500e5)))) (q (q (q (w 0xe6c0c3803f0aae 0x123400381890a06 0x154a003c4490216 0x8444f3403f8afa) (w 0x1dfc33385fd0bf6 0x42e05d877712da 0x4aa087c447134d 0x3845418ab10ad2)) (q (w 0x20fc0c4819b0f3a 0x213c03f8007106e 0x18f431f87bf10a2 0x2c3c41c8853030e) (w 0x2c9c0d3400782ca 0x49e0d68016823f 0x5a098c303002d 0xb2c00b41338c16))) (q (q (w 0x55e17f8016826f 0x6ea0acc1b3002d 0xa540de415f852a 0x596187801682c3) (w 0x5a0b3ca2b002d 0xa545d8416b9552 0x63614a821c82fb 0x5a0ccc887002d)) (q (w 0xa5418e419b883a 0x6ae14a83da834f 0xeda0d6c295040d 0xa5406841b3852a) (w 0x3e607c801681a3 0x6200bc0cf002d 0x26a42ec4019852a 0x2c0e140cf86de))))) (q (q (q (q (w 0x10f405f41b7801e 0x6e62468af6817f 0x182448e86051465 0x6f63028bd48377) (w 0x70e1d7863f00f1 0x24dc1d7864500f1 0x286405f41df80fe 0x77a05fc48d092e)) (q (w 0x22ec0de41c38386 0x13a0e1c1c30c0a 0x27bc0c8404f8282 0x50612284ff124a) (w 0x64649286051469 0x13e4148141009d 0x2741e88041067d 0x10ec569839f017e))) (q (q (w 0x110c1ba80890322 0x120a027c48d009e 0x14d205fc3a1160a 0x68c097812d0eaa) (w 0x3844d9868b0da2 0x1f743fe832710ea 0xa1c2ac863d103a 0x13c40df81b2825b)) (q (w 0x162413f8ae903fe 0x214c4a287510e9a 0x2dc45386c10d8e 0x1ffc070864904ca) (w 0x4b449b87df103e 0x2de2ac853b050e 0x2dc096ca371115 0x32c1f540b78c46)))) (q (q (q (w 0x33406485848283 0xdd405f80890c0a 0xf9a066c48d0886 0x3420c8c0cb018e) (w 0x13aa0d9c483092e 0x6cc1c280b70a0a 0xfe41f281c30c12 0x6ec052808b0c0a)) (q (w 0xdd405f819106b2 0x13c044848d0886 0x139c2754089819a 0x12bc00540898112) (w 0x50c51380d102c6 0x51425c40a58112 0x2de24682d1021a 0x4205fc0890386))) (q (q (w 0x123404e8957028a 0x294045409d8112 0x27604e80bf0a0a 0x120c1d881230b19) (w 0xb440a0833f06be 0x22429d8609091a 0x13e02780c70196 0x274064816d016d)) (q (w 0x13e04481c3009e 0xb44236837d06bd 0x13e2468089009e 0x13fc24080a1095d) (w 0x2240a1804f0022 0x9fc1a6404f891a 0x27600088a28113 0x132426881430045)))))) (q (q (q (q (q (w 0x892011c04f09a6 0x108a027c4cb09ae 0x133444540a1891a 0x23c4487881d1202) (w 0x2024266817e814b 0x2de48b807f112a 0x2dc05fc60511c9 0x13e448740a5814a)) (q (w 0x294079888b114a 0x160028268814b 0x1eb205bc07f03a1 0x15cc572806102e6) (w 0x31c31f8012818f 0x2dc409887f108a 0xb1410b866e818f 0x204c43f821f0212))) (q (q (w 0x1406380b711ea 0x2b8a002c0a512ba 0x1f143d1805f0226 0x5b40b881750356) (w 0x25c08488990332 0x2024439845d12ba 0x19d43e240b79126 0x21c572806300c2)) (q (w 0x226444980b71072 0x2dc2468480816f 0x25c44c85050212 0x2574002880910e6) (w 0x90c12380a508ba 0x8fc18f8329064a 0x14ac5054005862e 0x2ce45be80370cfa)))) (q (q (q (w 0x18f430188a4806f 0x161c01b4097914e 0x18bc3f582e7035a 0x185c4d880a70b56) (w 0x111c2bf80971136 0x27a450288730176 0x202428184ff14ea 0x6f444a88a70a0a)) (q (w 0x135c30b403783ce 0x13fc53a88a7006e 0x18f425240378a06 0x2e1a01bc8a7006e) (w 0x15bc289889302ba 0xdc07b40979146 0x1b5443a82a2806f 0x18f430888a50efe))) (q (q (w 0x3c444d40a5914e 0x20e42b58087012e 0x12341558052810f 0x29b445240538afa) (w 0x6fc572863d04be 0x37c21c40978aa2 0x169c29c80b9032e 0x226c1b1836b0266)) (q (w 0x25c1c2851b0776 0x223c1d38713012a 0x1dfc35486830a76 0x229c308877d0e0e) (w 0x111c029889300c6 0x29d404380a510e6 0x140c282880909fe 0xdc41c81bd112a))))) (q (q (q (q (w 0x37c06c8438812b 0x169c29c80b9032e 0xeec44d83630266 0x2541c280150a36) (w 0x1a0c29d888f012e 0x1df4383877f0d52 0x14c44980630c22 0x29d40528873088e)) (q (w 0x21c282880909fe 0x140c45380371072 0x46a00ac1bd112a 0x18bc06f80ed016a) (w 0x106c05481530b56 0x20ac31e851b114a 0x15dc44d80571396 0x14c4498063002a))) (q (q (w 0x11bc44f888f088e 0x21cc1fc81110a76 0x13fc53a8839014a 0x1dfc34185051012) (w 0x1df4383877712da 0xdc28180870c22 0x3dc0de8895114e 0xde4c98118802b)) (q (w 0x14e4c6896d031d 0x21f202bcab71641 0x12a043c45b0126 0x16945a640498092) (w 0x24e2d280568097 0x2c9a04ac48f162d 0x840d4845506ca 0x2ec012846308ce)))) (q (q (q (w 0x254a012c77712da 0x33a01cc9c50072 0x8b429940978186 0x29e0b2862e814b) (w 0x263a02ac0b500a9 0xe7c14b40a989ae 0x155c1ee80af04fe 0x46205bc6030046)) (q (w 0x1dfc3418181003a 0x23cc07080b70c22 0x5dc0118111103e 0x741c585a2816f) (w 0x5dc40f88f30302 0x6840888023016e 0x27431f80b782d2 0x61c51480b6813b))) (q (q (w 0x9fc12b8b688173 0x27c01185890112 0x2263018449091a 0x22400381950545) (w 0x2e430187d300fa 0xc9c01187cd0a76 0x143c0d08187049e 0xd44365407d816e)) (q (w 0x15f421d85ab165a 0x2845b884f50113 0x123404f807d0faa 0x27203ec1a1030e) (w 0x2761d7833d0b56 0x712004c00902a9 0x2cb4000409d813a 0x1ddc30885570c7e)))))))) (q (q (q (q (q (q (q (w 0xd445da8b47131a 0x135c31782e70586 0x2745228143008e 0x1f405b83af0046) (w 0x73405140018342 0x276167800680fb 0x1ee40d583390381 0xbd4050c18106d2)) (q (w 0x199c4b6893d0147 0x1f2c308877f0eee 0x18140c387cd0002 0x1f5417087da816f) (w 0x15a42b0856f0fa6 0x61c3e58595016e 0x144205bc6050002 0x21d447940b98c0a))) (q (q (w 0x1dfc36a80b90187 0x181405b85690c22 0x2e430188e68173 0x110402540b98c0a) (w 0x155c2b9812b0097 0x17c1448ae31036 0x148c0c481770f36 0x31e05b80b90176)) (q (w 0x24f4297814b0465 0x42c0d2868312da 0x18441de877f0eee 0x206440a88ab06d2) (w 0x2dc06381770176 0x31e05c80010832 0x22bc04285c91495 0x24d2064c55702b6)))) (q (q (q (w 0x4ac064804b13d2 0x155c2b985690ade 0x31c05c80b70002 0x2e405d80c70b46) (w 0x5dc0be404b816e 0xa9430280b70096 0x27a4406404b8002 0x2de0bb800111c2)) (q (w 0x1284457808514d9 0x2344243809f0c12 0x1f2a042c55701e6 0x2144678187016e) (w 0xfd2042c04b0002 0x27a445540b78002 0x224403b808d0276 0x180c38584cb16b6))) (q (q (w 0x29b42b4804b0002 0x155c2b9800704fe 0x40ce8085016e 0x40c382f5066a) (w 0x18140d080850ad2 0x2ed40d587cc810b 0x1ef431782e7168e 0x1dfc33384d70b56)) (q (w 0x203a046c0850c22 0x2db43e681210186 0xda4085852e816f 0x24f440688150173) (w 0x1674061c5a30eee 0x2ec000862f1302 0x1dfc333894105ce 0x6da063c0850c22))))) (q (q (q (q (w 0x12c06384cb0b46 0x31e0bb80bb010a 0x1f2a050c0a10fa5 0x199c00080c70146) (w 0x1ddc49e896d0efe 0x23405b80850c22 0x12c308877f0daa 0x2363028187010a)) (q (w 0xb9c18681c10f71 0x18bc2d880a08147 0x1ddc49e896d09ae 0x199c3e680a30f96) (w 0x430286110efe 0x16cc05040b7810a 0x524265862f0206 0x1f2c3e680a3016e))) (q (q (w 0x1dfc333808d0096 0x18443bb893d12da 0x28604280010c0a 0x16c448c863f1239) (w 0x18bc2ce852f011a 0x250417384670962 0x11942fd877f0cce 0x1ddc49e896d0176)) (q (w 0x299a051c0850c22 0x16cc48c85a3086e 0x167429780a30206 0x119425885fb0c5e) (w 0x24f44b6808d08ce 0xb9c3be87070eee 0x28405d86671282 0x28e04286110efe)))) (q (q (q (w 0x40c2d985a30849 0x12c0a484cb0c5e 0x250417380bb011a 0x18443bf86670142) (w 0x21d4212404b810a 0x135c31785b1123a 0x250417386d50096 0x18443bf86670142)) (q (w 0x2ec061404b810a 0x203205bc6110a46 0x2dc29685a30146 0x2ec4ef804b02ee) (w 0x4308877f0cce 0x23429480a1010a 0x615181870c0a 0x7e2025c57d158d))) (q (q (w 0x39432940858ab6 0xfbc271408d81b6 0x2ec01b40a187ca 0x28e15180b0806f) (w 0x1a058c9110c7a 0x61c05840b78416 0x30e0ac80068163 0x11f2058c6470161)) (q (w 0x2c405140c78922 0x2c632087348147 0x73a032c065000d 0x1312065c19f08e2) (w 0xc9c48840cd837e 0x33e0888187049e 0x2e7a068c6030229 0x8f206cc5090a0e)))))) (q (q (q (q (q (w 0x16ec06240db84f6 0x147c2d585ef0906 0x2be44ab892514f6 0x123404f818b04ea) (w 0x5ac48e89110892 0x3160ab81650222 0x1d1206fc11d0e25 0x37e06f807f0002)) (q (w 0x1d92072c589000d 0x2c639780b101be 0x28a06cc50501b1 0x136c05340df859a) (w 0x3b61a781dc814f 0x1a081c279000d 0x9fc0034109824e 0x44e2bf8006821b))) (q (q (w 0x1a08ec2c5000d 0x9c40034121826e 0x1c603880068247 0x1a034c069000d) (w 0xb24003406780ce 0x4ae0ea8006824f 0x1a09bc1d7000d 0x6c4003413b83b6)) (q (w 0x50e0da80068283 0x1a036c06d000d 0x7ec003414583fa 0x52e0ec80068293) (w 0x1a0a9c203000d 0x82400341558402 0x1e102800682b3 0xa120adc1e702bd)))) (q (q (q (w 0x79c039415d83ce 0x2c62c080b080e7 0xf520afc10d02b1 0x254a0b1c49100e2) (w 0x15441c94165864e 0x4ec1d1855082db 0x24cc01e84210ae2 0x2294224809882e7)) (q (w 0xf4c29b85f28133 0x1c0ac811d0132 0x264086853e8133 0x1544491856300ce) (w 0x4742af409982e6 0x5f6086858a82eb 0x24dc0ba813b02b2 0x246c1cb856b00ce))) (q (q (w 0x784015417f82e6 0xe8416a402b8296 0xac0bf86090132 0x40c0a080068133) (w 0x124073858a82ff 0x15cc022893702fe 0x26446f88c902da 0xaea015c1730056)) (q (w 0x5f4003404582ea 0x24dc0228a950286 0x178c0ba8152808b 0x2a5401380290a72) (w 0x19bc0a081528053 0x2c2024c11d021a 0x9c0a28099871e 0x49c03480988283))))) (q (q (q (q (w 0xa4024855e8133 0x153421683a9008a 0x23241c9816d0ae6 0xa32014c8df007a) (w 0x3bc1c7806b023a 0xb5403681410162 0x4740af403d8c12 0x158c01e855f008b)) (q (w 0x182416a81831246 0x182416a403d8052 0xa401e84210306 0xebc082855e807b) (w 0xf448d85650052 0xf622481b88053 0x462024c12716a1 0xac014406b811a))) (q (q (w 0x12141e184808053 0x23609083548057 0x3be08181230391 0x35c080816510fd) (w 0x178410f862e8207 0x190c44c804b0b96 0x27f408e887e820b 0x13401a8033016e)) (q (w 0xd609d80488067 0x792024c071016d 0x2c74241411987e2 0x26609d8098824f) (w 0x50e09d811302b1 0x7e010801f12fd 0x204a010c0f300ad 0x199206cc0d913d2)))) (q (q (q (w 0x27f407486cf0962 0x36401580d70012 0x1c09081bf034e 0x25a41e687d1016e) (w 0xebc4728b030706 0x724302887f06c6 0x15c5cf80130b5a 0xe7c05685cb1222)) (q (w 0x841148093022a 0x17c41d785d51132 0x262ab85f3081e 0x8dc1c186050b71) (w 0x103c004802f0a6e 0x43426385570be6 0x15a004c4c71132 0x15ac010c9050c06))) (q (q (w 0x4e415388128057 0x1b403388e50162 0xf3c1e987d10912 0x172c1cf81c902c6) (w 0x16942d6887f022a 0x244402b81930026 0x17c400483af0baa 0x2264015810d0be6)) (q (w 0x27f2004c557098e 0x12a424280d7140e 0xa8c31788e5034e 0x4dc2f0821f0c0a) (w 0x1f442a88ac7037e 0x21fc068839f02c6 0x155c02b81930026 0xebc2ea84c71132))))))) (q (q (q (q (q (q (w 0x2421f8445173e 0x12a4082402b8056 0x2e7c0c98911151a 0x34402b843f088a) (w 0x2401583cb00ae 0x234c2b480208013 0x165a004c4f30012 0x109c18c402180ba)) (q (w 0x1c00280cc8057 0x394532804d0d5e 0x234c5be8ae305d6 0x4342978369041a) (w 0x24145d6810b012e 0x242445a859d0b4a 0x24f44b682870c3e 0x2ec36a88750eee))) (q (q (w 0x277c0cb8941044e 0xa8c308877f0cce 0x101400284c4805f 0xcc003865f037e) (w 0x133c3f98597009a 0x17cc222843f173e 0xda408688d301ca 0x7c3018905175a)) (q (w 0x18bc258846705f2 0x277c1738197005e 0x242445a80bb1282 0x25b433382870c3e) (w 0x18443bf86d50eee 0x2448880bf0546 0xda422c400589e6 0x25b405d8467003f)))) (q (q (q (w 0x167405c402f8eee 0x12c44c0862f120a 0x4c3bb893d005e 0x239443f85d50c22) (w 0x2427980050c0a 0x4c00f87b2805f 0x1814472802f05ce 0x21fc27985d50012)) (q (w 0x1630f819b000a 0x9c472848b0251 0x148c0ad806f005a 0xb60a483b2803f) (w 0xd5407382bb0276 0xb1c051801f021a 0x175400981930202 0x3f41d58484803f))) (q (q (w 0x52c09d82550142 0x16b406d84130576 0x4341aa80e700ee 0x1bc017c101058e) (w 0xcf44cf80a3003e 0x37c2ea8013075e 0x11640c9860511ca 0x140bc87d0803f)) (q (w 0x7d4028826c8067 0xa4c0558599138e 0x2eb409a82f105d6 0x2f43548475033e) (w 0x1202028c2870cce 0x2394124848b09ce 0x270414980c1028e 0x1a3448488b5077a))))) (q (q (q (q (w 0x1dfc36a81030cce 0x186416e405d8c22 0x241c0e584050d5e 0x65c0d181530226) (w 0x3ac32c865f00ba 0x131401c8953037e 0x43404e824f019e 0xcc3f980bd00a2)) (q (w 0x199c3a88603120a 0x1ddc3ba877b0daa 0x21fc14386110efe 0x2448488b5003e) (w 0x64c19e84f30baa 0x244400287d10146 0x199c0e080be803f 0xb9c05186110efe))) (q (q (w 0x19ba019c30d0fe6 0xcc43f82c70202 0x1f4400f81930616 0x3e2002c009000a) (w 0x2609881e90256 0x16274800500ad 0x2f1a00fc0b50b45 0x67c2b580c1097a)) (q (w 0xefc1718b248067 0x54a01cc51f010a 0x5bc19d40518212 0x12202ec30b06aa) (w 0x13144b88891032e 0x54c03481608093 0x12602481bf02b2 0x4dc3bb803f09d9)))) (q (q (q (w 0xb9c10f80530b96 0x180c024831706aa 0x5e43ff8281097a 0x174051888d0226) (w 0x23ca01fc10d013a 0x19404c40498c0a 0x434024803f0286 0xb4017403f813a)) (q (w 0x5e4095821f0cde 0xebc15d8101013a 0xb604e80130202 0x1ddc4b68b2f055d) (w 0xbe24c88e10c22 0x2bc2d2814f0135 0x56405b8197077a 0x12f401780e500e2))) (q (q (w 0x27408680a30502 0x223402481790ffe 0x175a016c03f005a 0x28c30189bf0066) (w 0x229c0d0802d0092 0x1904327864b00ae 0xcc157402d800a 0x23cc3028056805f)) (q (w 0x882019c0050c82 0x2cbc4df403f81ca 0x18443bb896d0c06 0x1ffc25e802d003a) (w 0xfc1ff88e10f7a 0x15c01985ab021a 0x14320864f114e 0x124017816a8093)))))) (q (q (q (q (q (w 0x193c45387bd0ffe 0xcc002864100ae 0x2ec00983ec805f 0x5ac2b581f1033e) (w 0x193c453864b137e 0x190401687df00ae 0x15c3018033000a 0x131448586e68093)) (q (w 0x2b8c0268007037e 0x1d44453810d125e 0x199c5a380e50eea 0xef40cb86110efe) (w 0x22341de81a30b46 0x147c45388e10026 0x101c01c405d8176 0xda4597808508aa))) (q (q (w 0x1d44383805d16c6 0x1dd43be896d127a 0x232c05d86110eee 0x180c4df80af0546) (w 0x15c323864b124a 0x124019802d0fbe 0x17600286410c9e 0x50401d841f01d9)) (q (w 0x50c0a9804d004e 0x44c086811d0276 0x1d6c20385a0804f 0x24f40358b2f0a5e) (w 0x68c0d2868312da 0xef43bf87770216 0x15a4013888d0c22 0x2ec46588a706d2)))) (q (q (q (w 0x35c2838484804f 0x2ec2d18b7d103e 0x38422584848077 0x2cec09e406581ae) (w 0x25b44a2897f0a56 0xdc33e867b131a 0x19414380bb0b26 0xe7c4468a7b0076)) (q (w 0x9c4708013015a 0x17430189bf0546 0xcc0178049021a 0x24bc0d0802d0fbe) (w 0x193c32088a700ae 0x24d400286470c96 0x1600286410c96 0x2c2009c32d1559))) (q (q (w 0x132c005800f0022 0x2ec053400b89ae 0x2bca007c7df003a 0x1d443838039096e) (w 0x1dd43be896d127a 0x9e30880118eee 0x29ec1fc817b0ffe 0x187c002848f013e)) (q (w 0x232c32680f30452 0x29a016c643124a 0x15404287ff0b3a 0x1a0c4b6893d065a) (w 0x14308877f0eee 0xbe32189251196 0xb4019c5031181 0x1401787df091e))))) (q (q (q (q (w 0xb632180f30452 0x3541dc838508f9 0x1ddc3be80110e0e 0x193430f848f0c22) (w 0x136c3ff89251196 0x8a400585030c86 0x1f7a008c00501e6 0x136c3ff8011035e)) (q (w 0x4632180050962 0x4401688330545 0x224435e891d124a 0xc82008c64311c2) (w 0xdcc3758343006a 0x5ec40f81570ffe 0xb9c282825f01de 0x29ec054810f14da))) (q (q (w 0x8a4002848f013e 0xcc089864301e6 0xa8c00987df091e 0x3cc1148643000a) (w 0xa8c14080ca805b 0x99c05482e702f6 0x27c3db8a7b00c2 0x3cc114848f030a)) (q (w 0x8ba017c0050c86 0x7c41514035803a 0x238401780378fbe 0x123c01b402f8c86) (w 0xbc28184410a3a 0x3cc1148005005a 0x2aba016c64311c2 0x12c408985e90b3a)))) (q (q (q (w 0xe94247847c805f 0x18c4fb40378a06 0xbc01b87df003a 0x132c00580ff0882) (w 0xb425884d709b6 0x238435e88910022 0x24740798229000a 0x48c2e940118c86)) (q (w 0xb6072803f0bd2 0x174c118815d0bdd 0xbc0c682a2805f 0x2a419e817b030a) (w 0x27c53d85ab005a 0xe62248829091a 0x13412887510189 0x2b8c3bb877501ae))) (q (q (w 0x1f7c007861100b6 0x2a42d5802d0072 0x2d2c414850514f6 0x123404f8449067a) (w 0x8a452f88f30022 0x2494057800501e6 0x3e3218603123a 0x31c3ef801d16f9)) (q (w 0x13c28a895701ae 0x2bc00784db0016 0x297c47986030022 0x1407982290c86) (w 0x141409281d2801f 0x17a408784830b96 0x2c0c0f680910c5e 0xe7c01e8b690be6))))))))) (q (q (q (q (q (q (q (w 0x1234224800f0afa 0x297c47986030022 0x8a4002833d0c86 0x17ec54d400f81e6) (w 0x403f887a8023 0x1fc08b4039912a 0xee00280f70002 0xcc53a83f9004d)) (q (w 0x180c44d89cb0656 0x27c449889d0ac2 0x44424781870f8e 0xe407982290c3e) (w 0xec2ea8005001e 0xb8c0528ac0804f 0x1554042846708aa 0x226c4e583090a3e))) (q (q (w 0x24f43a887070c06 0x1ddc3ba877d12da 0x175430f80bb0c22 0xa8c4498561111e) (w 0x3c01c889d0f8a 0xfe013803b000a 0x22042ce886b0aa9 0x25b449e86030032)) (q (w 0x21e43e186110eee 0x1fc16080198546 0xe4013803f0002 0x1312013c005001e) (w 0x1844193877700fa 0x254439403f8ac2 0x106425880c1007e 0x98c44f88a70a06)))) (q (q (q (w 0x5c440480390a1e 0x1407982290016 0x227401382a3001e 0x20201fc00f1126) (w 0x1d4408d84630022 0x1ddc3ba868312da 0x15840318b910efe 0x180c0d7889a8023)) (q (w 0x98c2b0803f0f8a 0xe42878893113a 0x1401384b1001e 0x26941788024807f) (w 0x18443bb896d00a6 0x1fa407a80110546 0x1f0c43c82c11106 0x61c03f807b0c46))) (q (q (w 0x2c20c803f0002 0x3cc01384b109b6 0x46002800f0072 0x226c4e585691185) (w 0xe444980c10c06 0x29d405482e70656 0x123c04f800f0066 0xec00280f30452)) (q (w 0x15a400940258546 0x224c301889b1396 0x943e280050072 0x62009c2a3001e) (w 0x61c03f86031166 0x3c01c80130002 0x15a44d14013800a 0x98c44d87c5134a))))) (q (q (q (q (w 0x66258850f1126 0x21e43f481af1101 0x403f80c90f86 0x2c30180370032) (w 0x4400984b109b6 0x3c01c80f30452 0x6340174011800a 0x4e224817b030a)) (q (w 0x4c3e280bb0981 0xe444e802d0ac6 0x226c2d580a90892 0x27c4148a750c06) (w 0x140798229091a 0x4e007803b0022 0x10438980fb0f89 0xf415580150906))) (q (q (w 0x2d2c224857d073e 0x4c1514015891a 0x8a4008800f002a 0x4e01d800501e6) (w 0x1e8401686930041 0x1f0c3f480890b56 0x180c02381890302 0x4c000818700fe)) (q (w 0x8a400780391052 0x14008844901e6 0x140c06340138076 0x180c5814015800a) (w 0x1f1405a805b01ca 0xec2248039002a 0x35c02784d7091a 0x8a4008800b12ae)))) (q (q (q (w 0x143c007826301e6 0x12a00ac013000a 0x5444e40198b92 0x4c0058019001e) (w 0x3cc114803b0022 0x1a4c5be4015800a 0x1fc30187c301ea 0x6400a8001030e)) (q (w 0x136c005895701ae 0xe401d80110026 0x3cc1148005001e 0x4bc08f40018c0a) (w 0x189c0a8814d0036 0x1d3417183bf1572 0x1c7c34487510e0a 0x147c23387230e32))) (q (q (w 0x2c3a683668017 0x147c05a89a50e3e 0x3e000855e8017 0x1f74445829b1039) (w 0x44ca40119246 0x560b380748027 0x1200cc00101b9 0x23ca001c0010006)) (q (w 0xc200dc0011462 0x13bc56d40218002 0x222c3ee87fd10ea 0x840078001126e) (w 0x18443bf86830daa 0x9943ff40258032 0x9431e888d0fbe 0x64308877f0cce)))))) (q (q (q (q (q (w 0x9600780050302 0x92013c001145d 0x960078005030e 0x1ed2016c0010259) (w 0x10a2017c81d020e 0xba00ec63d003a 0x400281770312 0x28c01380190042)) (q (w 0xbe012800f005a 0x5dc40f81070865 0x84002802f0c7a 0x9405180270032) (w 0x42012c02d001e 0x38a008c937041e 0x13bc169402f8002 0x902018c1810ffa))) (q (q (w 0x4002818100b2 0x1a0c0184033801e 0x1401786110efe 0x64010800f0002) (w 0x3c0b48004805f 0x10ca018c02f0c7a 0x140c087ff09de 0x1a0c017863d001e)) (q (w 0xc400c86110efe 0x604204402f8042 0x2284041802a8063 0xae15d8517070a) (w 0xacc54a816702a9 0x39c28f81090056 0x4cc046891b14c2 0x2d4120810d0012)))) (q (q (q (w 0x5c49180190036 0x17c13b81810ffa 0x4c01281890f6a 0x9c0108001000a) (w 0xae007802f0146 0x49a01bc0d7011d 0x121c01b82bb07e2 0x5c0c487b50056)) (q (w 0x640108001000a 0x28c013802504ee 0x2a012c00f005e 0x904099891d0d7a) (w 0x6400d84c3016a 0x232c01080a3004e 0x6043ff8925125e 0xbc0028177103e))) (q (q (w 0x22c012863d001e 0x61c013400b805e 0xca00cc00f000a 0x38415440258ae6) (w 0x143c0c0895d0ffa 0x64007833d000a 0x1ff2015c001126e 0x604014804d027e)) (q (w 0x222c08e813b0286 0x14089810d0056 0x640058013001e 0x6401080250002) (w 0x1c0df89fc804b 0x34c360804d128a 0x71a003c28704ca 0x6243ff87b700be))))) (q (q (q (q (w 0x1401682870302 0x18f400c8021001e 0x2cc0f74029804a 0x1343ff819705e6) (w 0x4ec022818102a6 0x44c0868029023a 0x2c009800f000a 0xa6012863d0032)) (q (w 0x18f401485730061 0x3c0028019004a 0x30c46440198042 0x2a0c0df8ab102a6) (w 0x9602f80e1128e 0x240a1858f0029 0x6243da80251116 0x24dc00b8177103a))) (q (q (w 0x9c0108001000a 0x43400581130146 0x6400781210026 0x4ec02880f88013) (w 0x4cc4488107111a 0x5dc40f81890f6e 0x43409080090c7a 0x8400980050226)) (q (w 0x6405180270016 0x22c4784009801e 0x18c0c087fd0b2e 0x1400480210ae6) (w 0x3c00c80a3004e 0x22c479400b8002 0x2c31e8181006a 0x28c01380090ae6)))) (q (q (q (w 0x3c00280210032 0x24dc4f4881c8013 0x384179849e8017 0x2c31e881f0ffe) (w 0x5dc0c0801b176a 0x1e40168187004e 0xebc00280011486 0x1ff2005c00f0012)) (q (w 0x4e49b881d096a 0x2654072810d000d 0x18f400687ff010e 0xb401182290026) (w 0x241d78a4300f2 0x6040bb8187004e 0x1174000800f000a 0x24741e0819f0016))) (q (q (w 0x4c31e881f0ffe 0x2c01186090452 0x290c0138079005a 0x140c08177030e) (w 0x241d7800f0002 0x257400f87fc800f 0x9c00d833d0a1e 0x1e401680070146)) (q (w 0x241d780011486 0x7400780050302 0x28c013801b02ee 0x290c03c802d000e) (w 0x60400483af0002 0xe5a005c00f000a 0x2c00080070266 0x54c12d8118801b))))))) (q (q (q (w 0x3431e80af0186 0x290c03c8003091a 0x17c40038121075e 0x14224800f021a) (w 0x44ca800901ca 0xe7c5b4400d8016 0x434596800d01e2 0x2654224800f01ca)) (q (w 0x14001848d0002 0x158c005400d8012 0x5dc008863d124a 0x45218079005a) (w 0x28c00483af000a 0x2e006800f000e 0xf40c4804300e5 0x34005857d0556))) (q (w 0x26540018449091a 0x28c0048001000a 0x22a000c00f000e 0x1000e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h60 h64 h80 h81 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1969847 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3961,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1036,(R u37 Z1910 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z305,Z4057,Z305,Z305⟩,Z1227,(R (R Z2219 u105 105) u123 123),Z3437⟩,⟨⟨Z548,Z4131,Z548,Z548⟩,Z1536,Z2412,Z3651⟩,⟨(R u80 Z819 80),Z1759,Z2683,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3983,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1077 21),(R u37 Z1969 37),(R u64 Z3161 64)⟩,⟨⟨(R u65 Z443 65),Z4074,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2284 37),Z3505⟩,⟨⟨(R u80 Z592 80),Z4150,(R u80 Z592 80),(R u80 Z592 80)⟩,Z1563,Z2511,Z3713⟩,⟨Z899,Z1800,Z2777,Z3902⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4023,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1130 21),Z2045,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z478,Z4093,Z478,Z478⟩,Z1422,Z2347,Z3563⟩,⟨(R Z666 u69 69),(R u64 Z1621 64),(R Z2616 u59 59),Z3759⟩,⟨Z941,Z1845,Z2827,Z3923⟩⟩,⟨⟨⟨Z160,Z4040,Z160,Z160⟩,Z1187,(R (R Z2138 u44 44) u58 58),Z3327⟩,⟨⟨Z518,(R Z4113 u127 127),Z518,Z518⟩,(R u85 Z1481 85),Z2375,Z3603⟩,⟨(R Z749 u16 16),(R u101 (R u65 Z1698 65) 101),(R u60 Z2655 60),Z3817⟩,⟨Z982,(R u37 Z1885 37),Z2888,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3966,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1040,(R u101 Z1932 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R Z347 u69 69),Z4061,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u57 Z1242 57),Z2251,Z3458⟩,⟨⟨Z557,Z4135,Z557,Z557⟩,Z1540,Z2426,Z3661⟩,⟨(R u80 Z823 80),Z1771,Z2692,Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3999,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1082 21),(R u101 Z1987 101),(R u64 Z3174 64)⟩,⟨⟨Z463,Z4079,Z463,Z463⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2304 101),Z3515⟩,⟨⟨Z615,Z4155,Z615,Z615⟩,Z1573,Z2551,Z3721⟩,⟨Z906,Z1813,Z2792,Z3907⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4027,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1141 21),Z2054,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨Z492,Z4100,Z492,Z492⟩,Z1428,Z2356,Z3569⟩,⟨Z681,(R u80 Z1638 80),Z2639,Z3774⟩,⟨Z946,Z1854,Z2838,Z3927⟩⟩,⟨⟨⟨Z181,Z4044,Z181,Z181⟩,Z1200,(R u122 Z2160 122),Z3341⟩,⟨⟨Z522,Z4117,Z522,Z522⟩,Z1501,Z2383,Z3613⟩,⟨(R u80 Z804 80),Z1726,(R u60 Z2661 60),Z3829⟩,⟨Z990,(R u101 Z1891 101),(R Z2906 u128 128),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3971,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1048 21),(R u101 Z1939 101),(R u60 (R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59) 60)⟩,⟨⟨(R u80 Z396 80),Z4066,(R u80 Z396 80),(R u80 Z396 80)⟩,(R u57 Z1254 57),Z2258,Z3489⟩,⟨⟨Z565,(R Z4140 u127 127),Z565,Z565⟩,Z1546,(R u64 Z2438 64),Z3668⟩,⟨(R u21 (R u1 Z842 1) 21),Z1783,(R u37 (R u21 Z2710 21) 37),Z3885⟩⟩,⟨⟨⟨Z87,Z4013,Z87,Z87⟩,(R u85 Z1104 85),Z2009,(R u64 Z3214 64)⟩,⟨⟨Z470,Z4083,Z470,Z470⟩,Z1375,Z2329,Z3522⟩,⟨⟨(R Z640 u5 5),(R Z4161 u127 127),(R Z640 u5 5),(R Z640 u5 5)⟩,Z1582,(R Z2563 u58 58),Z3742⟩,⟨Z922,Z1819,Z2796,Z3912⟩⟩,⟨⟨⟨Z147,Z4032,Z147,Z147⟩,(R u21 Z1145 21),Z2060,(R u64 Z3288 64)⟩,⟨⟨Z506,Z4104,Z506,Z506⟩,(R Z1446 u124 124),Z2366,Z3577⟩,⟨(R Z697 u16 16),(R u80 Z1646 80),(R (R Z2644 u113 113) u123 123),Z3784⟩,⟨Z959,Z1866,(R Z2856 u127 127),Z3931⟩⟩,⟨⟨⟨Z187,(R Z4049 u127 127),Z187,Z187⟩,Z1215,Z2188,Z3399⟩,⟨⟨Z530,Z4122,Z530,Z530⟩,Z1517,Z2392,Z3632⟩,⟨(R u80 Z810 80),Z1734,(R u60 Z2665 60),Z3841⟩,⟨Z1005,(R u101 Z1896 101),(R Z2910 u128 128),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3975,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1060 85),Z1958,(R u57 Z3118 57)⟩,⟨⟨(R u1 Z417 1),Z4070,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1310 u28 28) u58 58),Z2267,Z3496⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4144,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1554,(R u80 Z2474 80),Z3707⟩,⟨Z894,Z1791,(R u101 (R u85 Z2736 85) 101),Z3896⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4019,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1111 85),Z2034,Z3231⟩,⟨⟨Z474,Z4087,Z474,Z474⟩,(R (R Z1390 u89 89) u123 123),Z2340,Z3543⟩,⟨Z656,Z1596,(R Z2590 u113 113),Z3750⟩,⟨(R Z931 u81 81),(R Z1839 u44 44),Z2804,Z3918⟩⟩,⟨⟨⟨Z155,Z4036,Z155,Z155⟩,(R u85 Z1166 85),(R u57 Z2080 57),Z3321⟩,⟨⟨Z513,Z4108,Z513,Z513⟩,(R u21 Z1456 21),Z2370,Z3591⟩,⟨(R u80 Z712 80),(R u37 (R u1 Z1672 1) 37),(R u60 Z2649 60),Z3794⟩,⟨Z970,Z1870,Z2863,Z3935⟩⟩,⟨⟨⟨Z193,Z4053,Z193,Z193⟩,Z1221,(R (R Z2195 u44 44) u59 59),Z3427⟩,⟨⟨Z541,Z4126,Z541,Z541⟩,Z1527,Z2400,Z3642⟩,⟨(R u80 Z815 80),Z1751,Z2676,Z3861⟩,⟨(R Z1015 u28 28),Z1905,(R u57 Z2925 57),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3963,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1037,(R u37 Z1911 37),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z309,Z4058,Z309,Z309⟩,Z1228,(R (R Z2220 u105 105) u123 123),Z3439⟩,⟨⟨Z550,(R Z4132 u127 127),Z550,Z550⟩,Z1537,Z2413,Z3653⟩,⟨(R u80 Z820 80),Z1763,Z2685,Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3987,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1078 21),(R u37 Z1970 37),(R u64 Z3162 64)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4075,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R Z1335 u89 89),(R u37 Z2287 37),Z3508⟩,⟨⟨Z593,Z4152,Z593,Z593⟩,Z1566,Z2541,Z3715⟩,⟨Z901,Z1801,Z2778,Z3903⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4024,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1131 21),Z2048,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z479,Z4095,Z479,Z479⟩,Z1423,Z2348,Z3564⟩,⟨(R Z668 u69 69),(R (R Z1627 u16 16) u28 28),(R Z2618 u59 59),Z3762⟩,⟨Z943,Z1846,Z2829,Z3924⟩⟩,⟨⟨⟨Z161,Z4041,Z161,Z161⟩,Z1189,(R (R Z2140 u44 44) u58 58),Z3328⟩,⟨⟨Z519,Z4114,Z519,Z519⟩,(R u85 Z1487 85),Z2377,Z3604⟩,⟨(R u80 Z751 80),Z1712,(R u60 Z2656 60),Z3820⟩,⟨(R Z985 u81 81),(R u37 (R Z1888 u5 5) 37),Z2889,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3968,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1041,(R u101 Z1934 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R Z349 u69 69),Z4063,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1245 57),Z2253,Z3465⟩,⟨⟨Z558,Z4136,Z558,Z558⟩,Z1541,(R Z2432 u127 127),Z3663⟩,⟨(R u80 Z824 80),Z1773,(R Z2694 u124 124),Z3876⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4001,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1083 21),(R u101 Z1995 101),Z3178⟩,⟨⟨Z465,Z4080,Z465,Z465⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2311 101),Z3517⟩,⟨⟨Z619,Z4158,Z619,Z619⟩,Z1577,Z2557,Z3722⟩,⟨Z908,Z1814,Z2793,Z3908⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4028,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1142 21),Z2055,(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨Z500,(R Z4101 u127 127),Z500,Z500⟩,Z1431,Z2358,Z3570⟩,⟨(R Z692 u16 16),(R u80 Z1640 80),(R (R Z2641 u113 113) u123 123),Z3776⟩,⟨Z954,Z1855,Z2839,Z3928⟩⟩,⟨⟨⟨Z182,Z4045,Z182,Z182⟩,Z1201,(R u122 Z2163 122),Z3345⟩,⟨⟨Z524,Z4118,Z524,Z524⟩,Z1506,Z2387,Z3615⟩,⟨(R u80 Z806 80),Z1727,(R u60 Z2662 60),Z3830⟩,⟨Z992,(R u101 Z1892 101),(R Z2907 u128 128),Z3946⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3972,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1050 21),(R u101 Z1940 101),(R u57 Z3111 57)⟩,⟨⟨(R u80 Z397 80),Z4067,(R u80 Z397 80),(R u80 Z397 80)⟩,Z1256,Z2260,Z3491⟩,⟨⟨Z567,Z4141,Z567,Z567⟩,Z1547,(R (R Z2457 u16 16) u44 44),Z3670⟩,⟨(R u21 (R u1 Z847 1) 21),Z1785,(R u37 (R u21 Z2716 21) 37),Z3891⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4015 u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1106 85),Z2011,(R u64 Z3215 64)⟩,⟨⟨Z471,Z4084,Z471,Z471⟩,Z1384,Z2330,Z3524⟩,⟨⟨(R Z644 u5 5),Z4163,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1584,(R Z2565 u58 58),Z3746⟩,⟨Z924,Z1822,Z2797,Z3913⟩⟩,⟨⟨⟨Z149,(R Z4033 u127 127),Z149,Z149⟩,Z1154,(R u57 Z2067 57),Z3317⟩,⟨⟨Z508,Z4105,Z508,Z508⟩,Z1447,Z2367,Z3578⟩,⟨(R u80 Z698 80),(R u80 Z1649 80),(R Z2645 u123 123),Z3786⟩,⟨Z962,Z1867,(R Z2858 u127 127),Z3932⟩⟩,⟨⟨⟨Z188,Z4050,Z188,Z188⟩,Z1217,(R (R Z2191 u44 44) u59 59),Z3410⟩,⟨⟨Z531,(R Z4123 u127 127),Z531,Z531⟩,Z1519,Z2394,Z3635⟩,⟨(R u80 Z811 80),Z1735,(R u60 Z2667 60),Z3854⟩,⟨(R Z1011 u28 28),(R u101 Z1898 101),(R Z2911 u128 128),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3977,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1062 85),(R u37 Z1959 37),(R u57 Z3124 57)⟩,⟨⟨Z429,Z4071,Z429,Z429⟩,(R (R Z1311 u28 28) u58 58),(R Z2272 u124 124),Z3498⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4146,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1558,(R u80 Z2476 80),Z3708⟩,⟨Z896,Z1796,(R u101 (R u85 Z2742 85) 101),Z3897⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4020,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1112 85),Z2035,(R Z3237 u59 59)⟩,⟨⟨Z475,Z4088,Z475,Z475⟩,(R (R Z1391 u89 89) u123 123),Z2341,Z3545⟩,⟨Z660,(R Z1605 u127 127),Z2594,Z3752⟩,⟨(R Z933 u81 81),(R Z1842 u44 44),Z2806,Z3919⟩⟩,⟨⟨⟨Z156,Z4037,Z156,Z156⟩,(R u85 Z1168 85),(R u57 Z2083 57),Z3322⟩,⟨⟨Z515,Z4109,Z515,Z515⟩,(R u21 Z1464 21),Z2371,Z3598⟩,⟨Z724,(R u37 (R u1 Z1677 1) 37),Z2650,Z3810⟩,⟨Z971,(R u37 Z1873 37),(R u64 Z2874 64),Z3936⟩⟩,⟨⟨⟨Z261,Z4054,Z261,Z261⟩,Z1223,Z2214,Z3432⟩,⟨⟨Z542,Z4127,Z542,Z542⟩,Z1529,Z2401,Z3644⟩,⟨(R u80 Z816 80),Z1752,Z2677,Z3862⟩,⟨Z1019,(R u37 Z1906 37),(R u57 Z2926 57),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3964,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1038,(R u37 Z1912 37),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z319,Z4059,Z319,Z319⟩,Z1229,(R (R Z2222 u105 105) u123 123),Z3441⟩,⟨⟨Z554,Z4133,Z554,Z554⟩,Z1538,Z2415,Z3656⟩,⟨(R u80 Z821 80),Z1765,Z2686,Z3872⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3993,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1080 21),(R u37 Z1972 37),Z3166⟩,⟨⟨Z459,Z4077,Z459,Z459⟩,Z1341,(R u37 Z2290 37),Z3509⟩,⟨⟨(R u80 Z596 80),(R Z4153 u127 127),(R u80 Z596 80),(R u80 Z596 80)⟩,Z1571,Z2545,Z3716⟩,⟨Z903,Z1808,Z2790,Z3905⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4025,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1133 21),Z2049,(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨Z480,Z4096,Z480,Z480⟩,Z1425,Z2353,Z3566⟩,⟨Z671,Z1634,Z2627,Z3763⟩,⟨Z944,Z1847,Z2830,Z3925⟩⟩,⟨⟨⟨Z175,Z4042,Z175,Z175⟩,Z1193,(R (R Z2141 u44 44) u58 58),Z3331⟩,⟨⟨Z520,Z4115,Z520,Z520⟩,(R (R Z1496 u89 89) u125 125),Z2380,Z3608⟩,⟨(R u80 Z754 80),Z1723,(R u60 Z2658 60),Z3823⟩,⟨(R Z988 u81 81),(R u101 Z1889 101),Z2897,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3969,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1044 21),(R u101 Z1936 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z365,(R Z4064 u127 127),Z365,Z365⟩,(R u57 Z1248 57),Z2254,Z3467⟩,⟨⟨Z559,Z4137,Z559,Z559⟩,Z1542,(R Z2434 u127 127),Z3665⟩,⟨(R u80 Z825 80),Z1774,(R Z2695 u124 124),Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4003,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1085 21),(R u101 Z1996 101),(R Z3183 u58 58)⟩,⟨⟨Z466,Z4081,Z466,Z466⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2317 101),Z3519⟩,⟨⟨Z621,Z4159,Z621,Z621⟩,Z1579,Z2560,Z3724⟩,⟨Z920,Z1817,Z2794,Z3909⟩⟩,⟨⟨⟨Z141,Z4029,Z141,Z141⟩,(R u21 Z1143 21),Z2056,(R u64 (R u60 Z3282 60) 64)⟩,⟨⟨Z503,(R Z4102 u127 127),Z503,Z503⟩,Z1432,Z2361,Z3572⟩,⟨(R Z694 u16 16),Z1643,(R (R Z2642 u113 113) u123 123),Z3780⟩,⟨Z956,Z1859,Z2842,Z3929⟩⟩,⟨⟨⟨Z183,Z4046,Z183,Z183⟩,Z1206,(R Z2165 u105 105),Z3375⟩,⟨⟨Z525,Z4119,Z525,Z525⟩,Z1511,Z2388,Z3619⟩,⟨(R u80 Z807 80),Z1729,Z2663,Z3833⟩,⟨Z999,(R u101 Z1894 101),Z2908,Z3947⟩⟩⟩,⟨⟨⟨⟨Z35,Z3973,Z35,Z35⟩,(R u21 Z1057 21),(R u101 Z1941 101),(R u57 Z3112 57)⟩,⟨⟨Z406,Z4068,Z406,Z406⟩,Z1288,Z2262,Z3493⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4142,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1551,(R u80 Z2465 80),Z3690⟩,⟨(R u21 (R u1 Z849 1) 21),Z1787,(R u37 (R u21 Z2719 21) 37),Z3892⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4017,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1108 85),Z2029,(R u64 Z3220 64)⟩,⟨⟨Z472,Z4085,Z472,Z472⟩,(R Z1388 u89 89),Z2335,Z3525⟩,⟨⟨Z651,(R Z4164 u127 127),Z651,Z651⟩,Z1585,(R Z2567 u58 58),Z3747⟩,⟨Z925,Z1828,Z2799,Z3916⟩⟩,⟨⟨⟨Z150,Z4034,Z150,Z150⟩,(R u85 Z1156 85),(R u57 Z2070 57),Z3318⟩,⟨⟨Z511,Z4106,Z511,Z511⟩,(R u21 Z1449 21),Z2368,Z3579⟩,⟨(R u80 Z700 80),(R Z1654 u128 128),(R (R Z2646 u113 113) u123 123),Z3789⟩,⟨Z967,Z1868,Z2859,Z3933⟩⟩,⟨⟨⟨Z189,Z4051,Z189,Z189⟩,Z1218,(R (R Z2193 u44 44) u59 59),Z3412⟩,⟨⟨Z532,Z4124,Z532,Z532⟩,Z1524,Z2395,Z3639⟩,⟨(R u80 Z812 80),Z1749,Z2670,Z3858⟩,⟨(R Z1013 u28 28),(R u101 Z1901 101),(R u57 Z2923 57),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3979,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1066 85),(R u37 Z1960 37),Z3129⟩,⟨⟨(R u65 Z434 65),Z4072,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1312 u28 28) u58 58),Z2276,Z3500⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z4147 u127 127),(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1559,(R Z2482 u128 128),Z3710⟩,⟨Z897,Z1797,Z2753,Z3900⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4021,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1128,Z2042,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨Z476,Z4089,Z476,Z476⟩,(R (R Z1393 u89 89) u123 123),Z2342,Z3559⟩,⟨Z663,Z1606,Z2604,Z3756⟩,⟨(R Z934 u81 81),(R Z1843 u44 44),Z2823,Z3920⟩⟩,⟨⟨⟨Z158,Z4038,Z158,Z158⟩,(R u85 Z1170 85),Z2117,Z3323⟩,⟨⟨Z516,Z4110,Z516,Z516⟩,Z1470,Z2372,Z3601⟩,⟨(R Z747 u16 16),(R u37 (R u1 Z1678 1) 37),Z2651,Z3813⟩,⟨Z979,(R u37 Z1875 37),Z2882,Z3938⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4055,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1224,(R (R Z2217 u105 105) u123 123),Z3433⟩,⟨⟨Z544,Z4128,Z544,Z544⟩,Z1530,Z2406,Z3645⟩,⟨(R u80 Z817 80),Z1753,Z2679,Z3863⟩,⟨Z1029,(R u37 Z1907 37),(R u57 Z2927 57),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3965,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1039,(R u37 Z1913 37),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R Z326 u5 5),Z4060,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u57 Z1239 57),Z2250,Z3445⟩,⟨⟨Z555,Z4134,Z555,Z555⟩,Z1539,Z2421,Z3658⟩,⟨(R u80 Z822 80),Z1770,Z2689,Z3874⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3997,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1081 21),(R u101 Z1985 101),(R u64 Z3173 64)⟩,⟨⟨Z460,(R Z4078 u127 127),Z460,Z460⟩,Z1358,Z2299,Z3512⟩,⟨⟨(R u80 Z598 80),Z4154,(R u80 Z598 80),(R u80 Z598 80)⟩,Z1572,Z2547,Z3718⟩,⟨Z904,Z1811,Z2791,Z3906⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4026,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1140 21),Z2051,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z489,Z4099,Z489,Z489⟩,Z1426,Z2354,Z3568⟩,⟨Z677,(R u80 Z1635 80),Z2630,Z3773⟩,⟨Z945,Z1851,Z2832,Z3926⟩⟩,⟨⟨⟨Z177,Z4043,Z177,Z177⟩,Z1199,(R (R Z2143 u44 44) u58 58),Z3339⟩,⟨⟨Z521,Z4116,Z521,Z521⟩,Z1500,Z2382,Z3610⟩,⟨Z776,Z1724,Z2660,Z3825⟩,⟨Z989,(R u101 Z1890 101),Z2901,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3970,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1046 21),(R u101 Z1937 101),(R (R u122 Z2998 122) u124 124)⟩,⟨⟨(R Z375 u16 16),Z4065,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u57 Z1251 57),Z2256,Z3488⟩,⟨⟨Z560,Z4139,Z560,Z560⟩,Z1545,Z2435,Z3666⟩,⟨(R u21 (R u1 Z836 1) 21),Z1782,(R Z2697 u124 124),Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4009,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1103 85),(R u101 Z1998 101),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z469,Z4082,Z469,Z469⟩,(R (R Z1366 u28 28) u59 59),(R (R Z2325 u105 105) u125 125),Z3521⟩,⟨⟨Z622,(R Z4160 u127 127),Z622,Z622⟩,Z1580,(R Z2562 u58 58),Z3733⟩,⟨Z921,Z1818,Z2795,Z3910⟩⟩,⟨⟨⟨Z146,Z4030,Z146,Z146⟩,(R u21 Z1144 21),Z2057,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z505,Z4103,Z505,Z505⟩,Z1437,Z2365,Z3574⟩,⟨(R Z695 u16 16),(R u80 Z1644 80),(R Z2643 u113 113),Z3783⟩,⟨Z957,Z1865,(R Z2853 u127 127),Z3930⟩⟩,⟨⟨⟨Z186,Z4048,Z186,Z186⟩,Z1213,Z2170,Z3384⟩,⟨⟨Z528,Z4120,Z528,Z528⟩,Z1512,Z2389,Z3620⟩,⟨(R u80 Z809 80),Z1732,(R u60 Z2664 60),Z3835⟩,⟨Z1001,(R u101 Z1895 101),(R Z2909 u128 128),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3974,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1957,(R u57 Z3117 57)⟩,⟨⟨(R u1 Z408 1),Z4069,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1296,Z2264,Z3495⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4143,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1553,(R u80 Z2468 80),Z3696⟩,⟨Z883,Z1788,(R u37 (R u21 Z2720 21) 37),Z3895⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4018,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1109 85),Z2030,(R u64 Z3221 64)⟩,⟨⟨Z473,Z4086,Z473,Z473⟩,(R (R Z1389 u89 89) u123 123),Z2336,Z3540⟩,⟨⟨Z654,(R Z4167 u127 127),Z654,Z654⟩,Z1591,Z2586,Z3749⟩,⟨(R Z930 u81 81),Z1834,Z2802,(R Z3917 u127 127)⟩⟩,⟨⟨⟨Z152,Z4035,Z152,Z152⟩,(R u85 Z1159 85),(R u57 Z2074 57),Z3319⟩,⟨⟨Z512,Z4107,Z512,Z512⟩,(R u21 Z1452 21),Z2369,Z3589⟩,⟨(R u80 Z701 80),(R u37 (R u1 Z1666 1) 37),Z2647,Z3793⟩,⟨Z969,Z1869,(R u64 Z2861 64),Z3934⟩⟩,⟨⟨⟨Z192,Z4052,Z192,Z192⟩,Z1219,(R (R Z2194 u44 44) u59 59),Z3424⟩,⟨⟨Z533,Z4125,Z533,Z533⟩,Z1526,Z2399,Z3641⟩,⟨(R u80 Z813 80),Z1750,Z2674,Z3859⟩,⟨(R Z1014 u28 28),(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3980 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1961 37),Z3158⟩,⟨⟨(R u65 Z437 65),Z4073,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1313 u58 58),(R u37 Z2278 37),Z3501⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4149,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1562,(R u57 Z2490 57),Z3712⟩,⟨Z898,Z1799,Z2770,Z3901⟩⟩,⟨⟨⟨Z113,Z4022,Z113,Z113⟩,Z1129,Z2043,(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨Z477,Z4090,Z477,Z477⟩,Z1421,Z2346,Z3560⟩,⟨(R Z665 u69 69),(R u64 Z1610 64),(R Z2615 u59 59),Z3757⟩,⟨Z936,(R Z1844 u44 44),Z2824,Z3922⟩⟩,⟨⟨⟨Z159,Z4039,Z159,Z159⟩,Z1182,Z2135,Z3325⟩,⟨⟨Z517,Z4112,Z517,Z517⟩,(R u85 Z1475 85),Z2374,Z3602⟩,⟨(R Z748 u16 16),(R u101 (R u65 Z1692 65) 101),(R u60 Z2652 60),Z3816⟩,⟨Z980,(R u37 Z1879 37),Z2886,(R Z3939 u127 127)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4056,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1226,(R Z2218 u105 105),Z3436⟩,⟨⟨Z546,Z4129,Z546,Z546⟩,Z1533,Z2409,Z3649⟩,⟨(R u80 Z818 80),Z1754,Z2680,Z3864⟩,⟨Z1032,(R u37 Z1908 37),(R u57 Z2928 57),(R Z3960 u127 127)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
