import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s2539998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659824472116) (lf 57349) (lf 57349)) (lf 11342766217) (lf 44535388905489) (lf 9445881518900173848766)) (node (lf 13490266249) (lf 132504104607917) (lf 17114587351) (lf 3424553)) (node (lf 14429642899) (lf 68723839311925) (lf 16175145129) (lf 3408231)) (node (lf 10805829789) (lf 1441187619047604256) (lf 2023651) (lf 100066027552796))) (node (node (node (lf 2483101701) (lf 139650191573046) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 14430134419) (lf 17249018049)) (node (lf 96217938927759) (lf 12282388627) (lf 15235326117) (lf 3359031)) (node (lf 1319063) (lf 139100905971885) (lf 13429788191944845393964) (lf 3482023)) (node (lf 303139) (lf 1630279) (lf 17114783975) (lf 10603749406))) (node (node (node (lf 4764917767) (lf 17046683715) (lf 4764917767) (lf 4764917767)) (lf 4228243495) (lf 12617996332616565440534) (lf 3514795)) (node (lf 10134659219) (lf 11437260579116744491030) (lf 13208364209366475784230) (lf 3506497)) (node (lf 102265185853586) (lf 34638576148511) (lf 17114734831) (lf 3375485)) (node (lf 12148121765) (lf 1646665) (lf 8523833403) (lf 1335363))) (node (node (node (lf 40134926016521) (lf 136354877866086) (lf 40134926016521) (lf 40134926016521)) (lf 26941189333009) (lf 1810589) (lf 3227927)) (node (lf 1286293) (lf 4228341811) (lf 57731273269289) (lf 3277139)) (node (lf 52229017165851) (lf 140200551866527) (lf 9445818464107210014928) (lf 98965710602256)) (node (lf 127004935774343) (lf 5436448781) (lf 1153060609606779068) (lf 98967321215016)))) (node (node (node (node (lf 286727) (lf 136351522422836) (lf 286727) (lf 286727)) (lf 368675) (lf 16174948553) (lf 17249067261)) (node (lf 95118293082253) (lf 132504104607889) (lf 14967087313) (lf 3162411)) (node (lf 12282159239) (lf 33538661785629) (lf 136905372803273) (lf 3178861)) (node (lf 10805829777) (lf 17248559281) (lf 2056403) (lf 117658213859356))) (node (node (node (lf 10000343173) (lf 126456722931776) (lf 10000343173) (lf 10000343173)) (lf 7315234853) (lf 14765670596) (lf 3187075)) (node (lf 82209907429028706310520840) (lf 11363716799950764785684) (lf 129757943185604) (lf 3506487)) (node (lf 1220745) (lf 9298023808194401697964) (lf 138554573168812) (lf 3473779)) (node (lf 1351843) (lf 12027736542807803314182) (lf 16577781943) (lf 131951999451166))) (node (node (node (lf 11208302727) (lf 131954818023496) (lf 11208302727) (lf 11208302727)) (lf 7449600047) (lf 1108007568553951382) (lf 3178761)) (node (lf 7748434236364146507923) (lf 1499305) (lf 9076870068535266394310) (lf 3375433)) (node (lf 51129237069845) (lf 69823216672815) (lf 16040911023) (lf 3539325)) (node (lf 1368103) (lf 99135754491495030974873608) (lf 139654890217658) (lf 14362632278))) (node (node (node (lf 11342520455) (lf 16643981419) (lf 11342520455) (lf 11342520455)) (lf 26941055115281) (lf 69825364451415) (lf 3359007)) (node (lf 12147925125) (lf 12685107355) (lf 66527500509225) (lf 3490135)) (node (lf 8191075032088930599054) (lf 140200551768223) (lf 9445818463007429755056) (lf 109960827043856)) (node (lf 8486285992611741450374) (lf 1827025) (lf 69827243663455) (lf 109962437656616)))) (node (node (node (node (lf 1204357) (lf 12214362166) (lf 1204357) (lf 1204357)) (lf 10994736881380318609442) (lf 16174948553) (lf 17249067249)) (node (lf 94568470126724) (lf 3959857203) (lf 122060556337312) (lf 3309867)) (node (lf 118208171532423) (lf 139101174472891) (lf 893035) (lf 3211631)) (node (lf 1319069) (lf 581699) (lf 1126035161941164210) (lf 138548935098396))) (node (node (node (lf 13221601413) (lf 138551351017536) (lf 13221601413) (lf 13221601413)) (lf 11611185293) (lf 14765555860) (lf 3260675)) (node (lf 7674566190327676371080) (lf 12685058213) (lf 129757942939812) (lf 3522875)) (node (lf 32437673631771) (lf 1564735) (lf 69826572574767) (lf 3408249)) (node (lf 1351717) (lf 127008023060679) (lf 17249018103) (lf 11274616867))) (node (node (node (lf 13355835527) (lf 126458199326806) (lf 13355835527) (lf 13355835527)) (lf 12819226791) (lf 23086153800) (lf 3293455)) (node (lf 1243008891726479364) (lf 1482921) (lf 9076870068535266164902) (lf 3162443)) (node (lf 85837127663781805736230924) (lf 96114251527134608856825886) (lf 62129856913457) (lf 3441023)) (node (lf 30239321546759) (lf 936859236700815496) (lf 14020088513050675347516) (lf 16107044899))) (node (node (node (lf 92918464454789) (lf 138554572243056) (lf 92918464454789) (lf 92918464454789)) (lf 62126769446953) (lf 1576312102422495262) (lf 3178789)) (node (lf 47832446984211) (lf 9224227824150620029082) (lf 15638257833) (lf 3277149)) (node (lf 1318945) (lf 1581121) (lf 1007715) (lf 136349106503696)) (node (lf 26940786663461) (lf 1958087) (lf 1720444884026638398) (lf 131952670539816)))) (node (node (node (node (lf 1335443) (lf 12214689846) (lf 1335443) (lf 1335443)) (lf 1433763) (lf 5839151123) (lf 17249050873)) (node (lf 25840603750407) (lf 12282405043) (lf 140752254009504) (lf 3375413)) (node (lf 10805764245) (lf 139101174472885) (lf 1941613) (lf 3375473)) (node (lf 1319057) (lf 1646789) (lf 17114800375) (lf 92369580261406))) (node (node (node (lf 7231862348606289805445) (lf 15435874371) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218125) (lf 5839052823) (lf 3350935)) (node (lf 1204243) (lf 1396149973036711974) (lf 13208364209916567371846) (lf 3375425)) (node (lf 102815008776339) (lf 35738356211743) (lf 13503584176538450182190) (lf 3506553)) (node (lf 10773132750418740527108) (lf 14430036103) (lf 8523849851) (lf 12214255651))) (node (node (node (lf 7305658333200028598407) (lf 138552827412566) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040583343) (lf 68725718605853) (lf 3490067)) (node (lf 10537312403) (lf 16711688361) (lf 62129454243913) (lf 3293515)) (node (lf 8117288054694580748428) (lf 140200686117039) (lf 13577312604388730732592) (lf 85771570872336)) (node (lf 56628540137479) (lf 1486246157188956226) (lf 14020088509751603462204) (lf 16912449571))) (node (node (node (lf 110512261111941) (lf 139654889193596) (lf 110512261111941) (lf 110512261111941)) (lf 132503030849705) (lf 14967038111) (lf 3227943)) (node (lf 47832446984199) (lf 33539064504349) (lf 136904835915977) (lf 3228003)) (node (lf 35736342732817) (lf 11806208975238779502624) (lf 811059) (lf 10469269532)) (node (lf 10920940892388331929636) (lf 1958031) (lf 9445881521099734106334) (lf 100067638165556))))) (node (node (node (node (node (lf 155653) (lf 126455917625396) (lf 155653) (lf 155653)) (lf 15637749925) (lf 62127843385361) (lf 9408965512754617893054)) (node (lf 7379454313395251101828) (lf 132503030833297) (lf 14967038111) (lf 3457321)) (node (lf 10671546503) (lf 35738221912093) (lf 16712016073) (lf 3424615)) (node (lf 10805829777) (lf 1441187618913386528) (lf 2023635) (lf 105563585773596))) (node (node (node (lf 2483200005) (lf 12885450816) (lf 2483200005) (lf 2483200005)) (lf 3288703013) (lf 14832787653) (lf 17248952513)) (node (lf 10671497359) (lf 1482805) (lf 15906709701) (lf 3408183)) (node (lf 1237129) (lf 139100905971869) (lf 16980517101) (lf 3539313)) (node (lf 319523) (lf 56630687899719) (lf 17114783959) (lf 109961766567966))) (node (node (node (lf 79187223900077411688054791) (lf 117661166649416) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3154436111) (lf 135804653068487) (lf 3547567)) (node (lf 10403094675) (lf 9076653868811560468630) (lf 135805726957799) (lf 3522881)) (node (lf 1286173) (lf 69823216705591) (lf 140203907735727) (lf 3391869)) (node (lf 11611185285) (lf 5436416071) (lf 17114833147) (lf 13422362659))) (node (node (node (lf 9740205138888510980100) (lf 138553901154406) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 62125695688745) (lf 16980353181) (lf 3277079)) (node (lf 1220741) (lf 8254906427) (lf 66528037642313) (lf 3359063)) (node (lf 86441664369572614550798358) (lf 105015642808479) (lf 9445818464107210014896) (lf 100065222246416)) (node (lf 127005338427527) (lf 7315628109) (lf 1139548160517701820) (lf 100066832859176)))) (node (node (node (node (lf 286739) (lf 138550545711156) (lf 286739) (lf 286739)) (lf 483373) (lf 1974481) (lf 141304358969585)) (node (lf 774704907479523460) (lf 7084346957107568115856) (lf 14966988961) (lf 3195179)) (node (lf 14429642887) (lf 68723570810925) (lf 132506789159081) (lf 3260781)) (node (lf 12953329823) (lf 17248559265) (lf 2056371) (lf 126454307012636))) (node (node (node (lf 11074084997) (lf 12885778496) (lf 11074084997) (lf 11074084997)) (lf 11879686309) (lf 14765670548) (lf 3195139)) (node (lf 82209907429036952849072136) (lf 11363716796102272647188) (lf 129757943185572) (lf 3522871)) (node (lf 87970997764232) (lf 9298023808194401697948) (lf 1957999) (lf 3506547)) (node (lf 1368227) (lf 14430052551) (lf 16577650871) (lf 136350046027806))) (node (node (node (lf 13355786375) (lf 136352864600136) (lf 13355786375) (lf 13355786375)) (lf 91277957943850287122137102) (lf 1108003719927611542) (lf 3326217)) (node (lf 1220629) (lf 2039991) (lf 9076870068535266394278) (lf 3424585)) (node (lf 51129505521685) (lf 69823216672799) (lf 17114718383) (lf 3359103)) (node (lf 30239724216359) (lf 110514274869385) (lf 2072701) (lf 15435874339))) (node (node (node (lf 13490004103) (lf 16912449643) (lf 13490004103) (lf 13490004103)) (lf 62125695672361) (lf 52232909938719) (lf 3490079)) (node (lf 1237015) (lf 12819325083) (lf 16175145191) (lf 3539287)) (node (lf 8191210140627843104918) (lf 7084410014100092207262) (lf 1007733) (lf 117657408552976)) (node (lf 8486322021408760414342) (lf 1958097) (lf 1720444884832075870) (lf 117659019165736)))) (node (node (node (node (lf 1335429) (lf 109963377180726) (lf 1335429) (lf 1335429)) (lf 1433773) (lf 14027399313) (lf 141304358904001)) (node (lf 1171471) (lf 3557187603) (lf 140752388325536) (lf 3326251)) (node (lf 118209782210711) (lf 103916399665309) (lf 909419) (lf 3285391)) (node (lf 10805813393) (lf 680003) (lf 8389599349) (lf 139648446742556))) (node (node (node (lf 11074183301) (lf 139650862661696) (lf 11074183301) (lf 11074183301)) (lf 15906218149) (lf 1761367) (lf 3293443)) (node (lf 7674638256168252850316) (lf 12685058197) (lf 1892455) (lf 3162431)) (node (lf 50029859676187) (lf 35738356244535) (lf 69826438291503) (lf 3424633)) (node (lf 29140078370853) (lf 118210990497927) (lf 17249018089) (lf 11275624488))) (node (node (node (lf 11208417415) (lf 14362173526) (lf 11208417415) (lf 11208417415)) (lf 11745419407) (lf 6376104027) (lf 3440913)) (node (lf 10537312403) (lf 16711590057) (lf 9076870067985174806694) (lf 3195211)) (node (lf 121506840682651) (lf 106115691405471) (lf 13577312605488510992464) (lf 3473791)) (node (lf 56628540153895) (lf 1044945627757707400) (lf 14020088513050675216444) (lf 16107462768))) (node (node (node (lf 110510650499205) (lf 139654083887216) (lf 110510650499205) (lf 110510650499205)) (lf 62125695639569) (lf 1576329145188302878) (lf 3227941)) (node (lf 30238650327047) (lf 1548349) (lf 136905372803303) (lf 3211615)) (node (lf 18144022470673) (lf 35738356260913) (lf 1007699) (lf 138548129792016)) (node (lf 22542605918217) (lf 1630351) (lf 14093884496544365527102) (lf 136350717116456)))) (node (node (node (node (lf 89070240841860) (lf 131953610063926) (lf 89070240841860) (lf 89070240841860)) (lf 1532079) (lf 12470404365078690807826) (lf 17249050865)) (node (lf 1215997190170861574) (lf 12550840499) (lf 1859683) (lf 3391797)) (node (lf 10134659209) (lf 139101174472877) (lf 68727060930637) (lf 3408241)) (node (lf 1581217) (lf 13490495621) (lf 16712130791) (lf 98966650126366))) (node (node (node (lf 1105927) (lf 16107044931) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 52232641470535) (lf 3391749)) (node (lf 1543675923) (lf 1396149973036711958) (lf 13208364209916567371814) (lf 3408193)) (node (lf 86871888846994) (lf 69823350956087) (lf 140203907735783) (lf 3539321)) (node (lf 11611218085) (lf 15503777927) (lf 8389615707) (lf 12215148598))) (node (node (node (lf 1122313) (lf 139652339056726) (lf 1122313) (lf 1122313)) (lf 8781505959783715618958) (lf 68725718491165) (lf 3178773)) (node (lf 12147925139) (lf 2040001) (lf 62129454243881) (lf 3342667)) (node (lf 8117414157133615939732) (lf 140200686117023) (lf 132507192107217) (lf 86871082516496)) (node (lf 88859811084653856798556166) (lf 5436448837) (lf 139104127525053) (lf 16912769148))) (node (node (lf 11342585993) (lf 132504104607919) (lf 2089183) (lf 3309863)) (node (lf 10256777031044682629126) (lf 68723570860085) (lf 128108608430249) (lf 3309923)) (node (lf 1297054836638056464) (lf 1441187619047702576) (lf 679987) (lf 10940022812)) (node (lf 10920940888539839889416) (lf 1071978771065127054) (lf 9445881521099734106302) (lf 105565196386356))))) (node (node (node (node (node (lf 286725) (lf 12080472116) (lf 286725) (lf 286725)) (lf 8560081976655523119240) (lf 1513254010118275088) (lf 141304359002361)) (node (lf 9887797121271134789636) (lf 132504104607913) (lf 140202699579551) (lf 3506473)) (node (lf 12282224791) (lf 68723839311917) (lf 16712016041) (lf 3457383)) (node (lf 12953329823) (lf 17248559295) (lf 2023603) (lf 10469531676))) (node (node (node (lf 78582687194285503361908741) (lf 109964048269376) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7315267629) (lf 14161584277) (lf 9482770506747171700928)) (node (lf 10671480967) (lf 11363464594523139899412) (lf 15637979301) (lf 3424567)) (node (lf 10805747849) (lf 139100905906333) (lf 16175177901) (lf 3359091)) (node (lf 417827) (lf 47833655336967) (lf 17114783927) (lf 117658348077086))) (node (node (node (lf 9597689991) (lf 126457259802696) (lf 9597689991) (lf 9597689991)) (lf 7449468967) (lf 1108007568553951430) (lf 3383707)) (node (lf 10403111059) (lf 1499317) (lf 128108608413863) (lf 3547567)) (node (lf 18143888236565) (lf 69823216705567) (lf 16175194287) (lf 3416479)) (node (lf 12148056197) (lf 44535120453641) (lf 16980598971) (lf 13423108168))) (node (node (node (lf 9731907719) (lf 139653412798566) (lf 9731907719) (lf 9731907719)) (lf 62126769446959) (lf 16980353181) (lf 3293463)) (node (lf 1482901) (lf 94905178124558541550665754) (lf 66528037642281) (lf 3424599)) (node (lf 86441664369572614550798350) (lf 140200551833775) (lf 9445818464107209818288) (lf 105562780467216)) (node (lf 127005875298439) (lf 7315496973) (lf 1153060608667254972) (lf 105564391079976)))) (node (node (node (node (lf 9518817198302440767492) (lf 139650057355316) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 385059) (lf 1712273) (lf 17249067257)) (node (lf 94567664820356) (lf 1466419) (lf 17248788689) (lf 3244331)) (node (lf 14429905047) (lf 68723570810909) (lf 136904835670185) (lf 3309933)) (node (lf 10805813393) (lf 9445602264933595480224) (lf 1859795) (lf 131951865233436))) (node (node (node (lf 13221568645) (lf 131954281152576) (lf 13221568645) (lf 13221568645)) (lf 15906250925) (lf 14094467220) (lf 3227907)) (node (lf 82209907429036952849055752) (lf 93091568025196665124454420) (lf 127558517031076) (lf 3359035)) (node (lf 1269787) (lf 9298023808194401632412) (lf 69826572574823) (lf 3252619)) (node (lf 1466531) (lf 15503794375) (lf 2039929) (lf 138549069316126))) (node (node (node (lf 10134610055) (lf 138551887888456) (lf 10134610055) (lf 10134610055)) (lf 11879702695) (lf 1108007568553853078) (lf 3178765)) (node (lf 29139004465171) (lf 1581237) (lf 8781695141208057757862) (lf 3457353)) (node (lf 51131384602653) (lf 69823216607263) (lf 1974385) (lf 3383707)) (node (lf 25841275035655) (lf 128106595147913) (lf 68726792364093) (lf 15436374118))) (node (node (node (lf 110512261111943) (lf 17046683755) (lf 110512261111943) (lf 110512261111943)) (lf 62126769446957) (lf 69825364451359) (lf 3522847)) (node (lf 30238650327059) (lf 12550824091) (lf 16712016103) (lf 3211609)) (node (lf 8191210140627843104910) (lf 9371810785588751548590) (lf 958563) (lf 126453501706256)) (node (lf 8486322024707295297670) (lf 1712271) (lf 1720444884832075838) (lf 126455112319016)))) (node (node (node (node (lf 1204359) (lf 117659958689846) (lf 1204359) (lf 1204359)) (lf 1417379) (lf 16174948497) (lf 17249067201)) (node (lf 17043571204103) (lf 3959873587) (lf 1153043565163184288) (lf 3457327)) (node (lf 118209782145159) (lf 139100906021045) (lf 876643) (lf 3309935)) (node (lf 12953329821) (lf 811075) (lf 8121131061) (lf 10603487262))) (node (node (node (lf 13221666949) (lf 13422362691) (lf 13221666949) (lf 13221666949)) (lf 12684992653) (lf 6376054855) (lf 3318163)) (node (lf 7674638256168252850312) (lf 846776247694688404) (lf 61029942616103) (lf 3277119)) (node (lf 87421711769747) (lf 69823350956091) (lf 13503521126143666995246) (lf 3449251)) (node (lf 29139809902597) (lf 127007083520135) (lf 140754200477928) (lf 12080021539))) (node (node (node (lf 13355901063) (lf 131955757547606) (lf 13355901063) (lf 13355901063)) (lf 16040452263) (lf 6241869907) (lf 3457297)) (node (lf 12147925139) (lf 2039989) (lf 1908841) (lf 3244363)) (node (lf 103914654638229) (lf 140200686117051) (lf 13577312605488510992432) (lf 3506559)) (node (lf 56627600613383) (lf 1044949476249747592) (lf 14020088513050138345532) (lf 16643981347))) (node (node (node (lf 11342520453) (lf 138555109113976) (lf 11342520453) (lf 11342520453)) (lf 62126769446929) (lf 1827031) (lf 3309861)) (node (lf 47830836371463) (lf 35738222026805) (lf 132506789404873) (lf 3318163)) (node (lf 35736342749213) (lf 35738356260897) (lf 1007667) (lf 139647641436176)) (node (lf 26940786663433) (lf 1958111) (lf 141304358985919) (lf 138549740404776)))) (node (node (node (node (lf 1089541) (lf 136351656640566) (lf 1089541) (lf 1089541)) (lf 1532067) (lf 1761491) (lf 17249050817)) (node (lf 87420906365063) (lf 12148170899) (lf 13060772241828601151522) (lf 3473717)) (node (lf 1237141) (lf 139101174472861) (lf 68727060930605) (lf 3441009)) (node (lf 12953329809) (lf 13490495621) (lf 16712130775) (lf 100066161770526))) (node (node (node (lf 1543626759) (lf 16643981379) (lf 1543626759) (lf 1543626759)) (lf 4228259887) (lf 52232641470487) (lf 3416479)) (node (lf 1812111379) (lf 1396146124410372118) (lf 13208337187768711561254) (lf 3440961)) (node (lf 102265185861787) (lf 69823350956079) (lf 16175194343) (lf 3187075)) (node (lf 12148088997) (lf 127008023044231) (lf 8389615675) (lf 12885426211))) (node (node (node (lf 40134925950983) (lf 15435915366) (lf 40134925950983) (lf 40134925950983)) (lf 1450033) (lf 1567303803656044572) (lf 3293461)) (node (lf 10537312389) (lf 2039977) (lf 66527500755017) (lf 3178833)) (node (lf 8117414157133615890572) (lf 105015911309471) (lf 141303419347121) (lf 9663963152)) (node (lf 88859811120685952352403462) (lf 6241787981) (lf 1153060609606910172) (lf 17046683683))) (node (node (lf 13490069641) (lf 132503030849681) (lf 1826975) (lf 3375401)) (node (lf 10671546515) (lf 35738221977645) (lf 16712081641) (lf 3342691)) (node (lf 10805829789) (lf 1441187619047702560) (lf 13651140117477859147826) (lf 92369446043676)) (node (lf 10920940892388331929608) (lf 1712209) (lf 9445881521099733975230) (lf 12080144436))))) (node (node (node (node (node (lf 155655) (lf 131953475846196) (lf 155655) (lf 155655)) (lf 385069) (lf 1712329) (lf 141304359002353)) (node (lf 86321394720901) (lf 132503030800529) (lf 17114587295) (lf 3522857)) (node (lf 14429708439) (lf 68723839311901) (lf 15638012073) (lf 3539303)) (node (lf 1319071) (lf 17248559293) (lf 2056419) (lf 109961632350236))) (node (node (node (lf 9463472261) (lf 117660629778496) (lf 9463472261) (lf 9463472261)) (lf 4094009381) (lf 14832672917) (lf 3162371)) (node (lf 1187857) (lf 11363716799950764785700) (lf 15906414757) (lf 3473719)) (node (lf 1319061) (lf 7084401006900703232156) (lf 16980484269) (lf 3391859)) (node (lf 811043) (lf 56629748359175) (lf 16577781975) (lf 126454441230366))) (node (node (node (lf 10134560903) (lf 13422649416) (lf 10134560903) (lf 10134560903)) (lf 4228243471) (lf 999917328870719638) (lf 3490055)) (node (lf 14161240211) (lf 1581239) (lf 127008828350631) (lf 3342663)) (node (lf 51129505521691) (lf 34638307647519) (lf 17114718439) (lf 3441021)) (node (lf 6641602578041397330052) (lf 5436416009) (lf 17114816699) (lf 14362001443))) (node (node (node (lf 92918464454791) (lf 16107044971) (lf 92918464454791) (lf 92918464454791)) (lf 35737416605737) (lf 1826911) (lf 3391773)) (node (lf 10537312389) (lf 12819341499) (lf 62129453998121) (lf 3473751)) (node (lf 86441664369572614550765582) (lf 140200551833759) (lf 9445818464106941382832) (lf 9664225296)) (node (lf 6715398561535624495238) (lf 1712327) (lf 2089087) (lf 11274838056)))) (node (node (node (node (lf 1106053) (lf 105565330604086) (lf 1106053) (lf 1106053)) (lf 483363) (lf 16174948497) (lf 141304358969537)) (node (lf 94568470151309) (lf 3691421747) (lf 140752388325584) (lf 3260715)) (node (lf 118209782145171) (lf 68723570745373) (lf 9150666052579047833768) (lf 3342701)) (node (lf 12953329821) (lf 565315) (lf 1728691) (lf 136349911810076))) (node (node (node (lf 11074117765) (lf 136352327729216) (lf 11074117765) (lf 11074117765)) (lf 12684992677) (lf 120960373522580) (lf 3252619)) (node (lf 6493974569610265067656) (lf 11363716799950764670996) (lf 129757540286628) (lf 3391803)) (node (lf 17044376608787) (lf 9298023808193998979228) (lf 62129856897071) (lf 3375481)) (node (lf 1859747) (lf 13490512007) (lf 206716307144808) (lf 139648580960286))) (node (node (node (lf 11208351879) (lf 139651399532616) (lf 11208351879) (lf 11208351879)) (lf 12819243183) (lf 8120885321) (lf 3211535)) (node (lf 29139004465157) (lf 16711688373) (lf 9076843046387410583718) (lf 3539273)) (node (lf 51131384569877) (lf 96111964126363120197550110) (lf 62129856946225) (lf 3408255)) (node (lf 56628003282983) (lf 1044949476249747652) (lf 14020088513050675347548) (lf 1335403))) (node (node (node (lf 9731907717) (lf 136355548954736) (lf 9731907717) (lf 9731907717)) (lf 35737416572945) (lf 69825364418591) (lf 3293473)) (node (lf 47830836371475) (lf 16845856923) (lf 15638257865) (lf 3178845)) (node (lf 8191210140627843072142) (lf 9371810785588751483038) (lf 958515) (lf 131951059927056)) (node (lf 1384489) (lf 1827015) (lf 1720444884831944766) (lf 11275165736)))) (node (node (node (node (lf 1335431) (lf 126456051843126) (lf 1335431) (lf 1335431)) (lf 1532077) (lf 1728595) (lf 141304224751857)) (node (lf 25840603766799) (lf 3691405331) (lf 140752388227232) (lf 3178801)) (node (lf 7896026205551422750854) (lf 139100906021021) (lf 1007723) (lf 3342703)) (node (lf 12953329809) (lf 1613893) (lf 8389566517) (lf 10940039198))) (node (node (node (lf 13221798021) (lf 14362001475) (lf 13221798021) (lf 13221798021)) (lf 15906349229) (lf 6376054807) (lf 3326211)) (node (lf 7674638256168252833928) (lf 1499191) (lf 61029808136231) (lf 3350935)) (node (lf 102815008792731) (lf 35738356211759) (lf 13503584177088541573166) (lf 3473785)) (node (lf 10773096719422698307588) (lf 15503909063) (lf 2056315) (lf 12080930868))) (node (node (node (lf 13356032135) (lf 136353804124246) (lf 13356032135) (lf 13356032135)) (lf 12819226767) (lf 1810525) (lf 3490065)) (node (lf 1220755) (lf 1581225) (lf 66528037642343) (lf 3260747)) (node (lf 6936696433977169445004) (lf 106115691307167) (lf 13577312605488242360368) (lf 3539327)) (node (lf 56628540203047) (lf 1044949476249731208) (lf 114852565098911132447113276) (lf 16644333688))) (node (node (node (lf 13490004101) (lf 139654620758136) (lf 13490004101) (lf 13490004101)) (lf 91880723694654925561987088) (lf 17114587351) (lf 3211559)) (node (lf 47832447049751) (lf 68723839311931) (lf 132506789404841) (lf 3514795)) (node (lf 35736342749201) (lf 35738356162593) (lf 811091) (lf 86871887822876)) (node (lf 10920688686960707141640) (lf 1826959) (lf 141304358887615) (lf 139649252048936)))) (node (node (node (node (lf 1409359877) (lf 138550679928886) (lf 1409359877) (lf 1409359877)) (lf 102266259734690) (lf 1728659) (lf 17249018097)) (node (lf 9731956871) (lf 12550856883) (lf 1892579) (lf 3522869)) (node (lf 10805764233) (lf 103915996946589) (lf 13429734148749316948012) (lf 3457393)) (node (lf 1335331) (lf 1613957) (lf 16712130743) (lf 105563719991326))) (node (node (node (lf 2617434119) (lf 16912449603) (lf 2617434119) (lf 2617434119)) (lf 7449485359) (lf 52232641372183) (lf 3449251)) (node (lf 82814444134824463330082835) (lf 1396149973036613654) (lf 13208364209916567142438) (lf 3473729)) (node (lf 102265051635858) (lf 69823350956063) (lf 132507192058031) (lf 3219847)) (node (lf 11342749829) (lf 1035945575462789254) (lf 8523833435) (lf 12886237248))) (node (node (node (lf 22541129293829) (lf 131956831289446) (lf 22541129293829) (lf 22541129293829)) (lf 35737416622121) (lf 2072797) (lf 3211543)) (node (lf 12147990677) (lf 1116998272919437480) (lf 66527500754985) (lf 3211601)) (node (lf 1302559) (lf 140200551866551) (lf 141303419314353) (lf 92368640737296)) (node (lf 127005338443943) (lf 7315529805) (lf 1153060609606910140) (lf 17046986878))) (node (node (lf 110512261177481) (lf 132503030833321) (lf 17114587295) (lf 3408169)) (node (lf 12282159251) (lf 35738221977629) (lf 16175145161) (lf 3359079)) (node (lf 88521357631633) (lf 11806208975238779502624) (lf 2056439) (lf 98966515908636)) (node (lf 10920940892388331913224) (lf 62127843418185) (lf 9445881521099197104318) (lf 109963242962996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21ee0ba833906f9 0xbfc2f184650f1d 0x16e42f7487d85e6 0x55a440c34b10ff) (w 0x87a441c22f0462 0x17ba1aac35506b2 0x120422245738ae6 0x1d3437148858b46)) (q (w 0x12f42bc82bc8dc7 0x22263a686a0910f 0xae2445c7450e85 0x6dc10883490396) (w 0x18a431786710d1a 0x223600686270c5a 0x17e2447c52d0bd9 0x1772448c5830b12))) (q (q (w 0xba40a048938a46 0xaea44ac15902ba 0x1d4435485ef0aea 0x1b94374863f0c82) (w 0x1dc413787f28c7f 0x10aa320c06500d2 0x225e2ee86e58b12 0x3dc44cc28f0575)) (q (w 0x22762e185dc9137 0x41c44fc5a30891 0x228e3a6874a9143 0x11bc2e985ef0e82) (w 0x40c00d48a58b72 0x160c22648a781fa 0x11361d58447888e 0xe6c21648a988ea)))) (q (q (q (w 0xb743f248ab81d2 0x188441848ad905e 0xb343f248af8c32 0xd5c10f48b185a2) (w 0x1d14333435386a6 0x1d2c3a6872e86af 0x22ce072842a8ccf 0x22b245ac7450d75)) (q (w 0x1cfc36948b785b6 0x22dc16b87f29173 0x1c4c38548ad915a 0x22de2e185e08e17) (w 0x1c9632287250af9 0x22ee16882d50fe5 0x16d245ec1870255 0x135c2ab48bf8c0a))) (q (q (w 0x230e44486989183 0x1f8a462c39907a5 0x1a6a463c2c705ae 0xec422548c9916a) (w 0x233623c84489197 0x22ec3f082dd1011 0x233e1d984469177 0x1ae2468c33b0bdd)) (q (w 0x182445b48d38e9a 0x235644486b8916f 0x235e3c782dd0ef9 0x1df246cc0e50efd) (w 0xae246dc78305ae 0x5a2121c2470486 0xa3c15548dd82fa 0xabc2b782a491bf))))) (q (q (q (q (w 0x16642ce885a854b 0x238607287e0855f 0x238e37f874d0e31 0x1792472c0e51011) (w 0x18d433248e78a46 0x1fec16b87e08c6b 0x39440646659162 0x23a607288069163)) (q (w 0xf6434886f50db1 0x18e434948eb8422 0x1d1439846938422 0x107421548ed8d36) (w 0x23c6198838091df 0x4aa450c4851141 0x1cb433048f382fa 0x236607088d88cc3))) (q (q (w 0x1e6247ac4650855 0xb243fc48f782fa 0xb143f148f98fc2 0x87a47cc8f905a2) (w 0x1d1434d48fb8456 0x23fe3eb801a91fb 0x24063f782c91031 0x240e16482dd1039)) (q (w 0x1d2a1afc35f043d 0x234e1c0874b91a6 0x209a482c19b0ff5 0x1cd439949078336) (w 0x16bc485c6bd1213 0x124a487c381121b 0x4aa488c18708be 0x11e422349138322)))) (q (q (q (w 0x245e3a686fe922b 0x1262348c6910421 0x117c45b491988ae 0x61c23f84969237) (w 0x247e1f78496923b 0x6a490c74b111d 0x42c08089238f2e 0x229c3d24925820e)) (q (w 0xdf2493c9250f92 0x1cd43a3492991aa 0x24b61cc842c9257 0xe0a497c07d0255) (w 0xe7c216493182e2 0xae444487409267 0x24d62dc833b0ba6 0x24de16582d50ff1))) (q (q (w 0xdf249cc33b0571 0x24a415c493b8d72 0x22d43a1493d8676 0x19fa49fc37d116b) (w 0x1af24a0c69b0e8a 0x1baa4a1c6810e6a 0x251635584410c86 0x12ac254839f038d)) (q (w 0xe6425649478a52 0xf6445c87109293 0x56a4a6c5351297 0x6c4255494f8282) (w 0x1b2e39a86ca92a3 0x1a924a9c5c30bf1 0xae4352c7510e6a 0x1cb431649558bde)))))) (q (q (q (q (q (w 0x14a24abc00d0d1a 0x256625484ad0466 0x1a024adc321043d 0xc544ad46818e6a) (w 0x18f43a185d2862b 0x191435082bc92b7 0x25761cf89588c8b 0xae24afc28f054d)) (q (w 0xc9410f4961851e 0xbac1b64317862e 0x18da192c16f02d2 0xa7406446378c72) (w 0x1ba637b86e88c73 0x25824b1c5b90b9d 0xcec4aa49658676 0x25a62dc85d292cf))) (q (q (w 0x174a4b5c7410ba5 0x23241be496d927e 0x15824b8c2a912df 0x87a4b9c567045a) (w 0x22d42e849758b8e 0x25de18085970706 0x17424bcc51d0ba1 0x18b4006497b8a9e)) (q (w 0x4dc0b5462d8c5e 0x18a4384851e8c5f 0x1a1a4bec3d90da2 0x190c35546878c86) (w 0x1a7a4bfc2b90d57 0x255c108469f8c86 0x260628c85ce92af 0xae2346c68d0421)))) (q (q (q (w 0x1b541ec49838af2 0xc7c189821e8dab 0x261645a85d88627 0x1c8a38fc7210e3d) (w 0x190e36185590c86 0x12aa366c7210d99 0x15d42f749878a4e 0x18a4313800c9313)) (q (w 0x18a639086828c4f 0x17ea341c339057d 0xa3c15e498b8b86 0x32c22b842a931b) (w 0x26461cf84ac931f 0x25b24c9c34b0f51 0x16e449e833b0ade 0x26561b3860292db))) (q (q (w 0x174a494c92912c1 0x1a6c3a182a90aea 0xa0c059463d8c7a 0x1a6e1cf84308507) (w 0x10a23a1c39907ad 0x4d406449978732 0x266620f82a101b2 0x2c24cdc3610c05)) (q (w 0x1d3433e499d80de 0x2d2350c6a1133f 0x9bc3b949a180f6 0x269616e87f49347) (w 0xa9a4d3c33912c1 0x107422449a992de 0xbbc17685909357 0x147418585d085df))))) (q (q (q (q (w 0xf6445c86f2935b 0xca617483289173 0x1e0a4cdc5c71335 0x3f409f49af861a) (w 0xa1c4d049b182da 0xcac10b832e9343 0xcbe46182a88657 0x26ce2cd84c50b69)) (q (w 0x12424dac59b0b69 0x84c4a349b788f2 0x6ac16582dd03ce 0xa8c30f861900ae) (w 0x13164d984c7098a 0xfbc263c3e70921 0xb54406494788c2 0x10b2262c4c51373))) (q (q (w 0x183426249bb883a 0xcfc2f744c59366 0x14b42f549b388de 0x4c409988ea937b) (w 0x26fe39a87508267 0x166c276849f099d 0x270e23a84449383 0x43c4e2c4210895)) (q (w 0x8c40ae410f8b56 0x27262bb84bc938f 0x1c0c2aa87350e39 0x272e23488ea8e3b) (w 0xf7c28e83430692 0x155c2aa85ed0bd6 0x1d3439a87190ea2 0x74c25f86ff0e06)))) (q (q (q (w 0x11024e6c52d0b72 0x1c7425d49cf8aee 0x274623788808e3b 0x1b9c160857b0881) (w 0x15c425c42c18d4e 0x3dc23782c093a7 0xf142ab42c18696 0x26fe4df8702878b)) (q (w 0x1e6a4eac467092d 0x1c8438249d788fa 0x125a4ecc4bd0e0b 0x11e424b49db8816) (w 0x102c23a849693bb 0x1bfe4cf86fe93bf 0x4bc04a809712ad 0x5cc0b181670262))) (q (q (w 0x59e252842c8263 0x216443c846f0f59 0x1296495873282e7 0x117c2f047338ba6) (w 0xbc609b82f09257 0x21124cfc13702b5 0x20a4f0c4e909be 0x12ba4f1c0910166)) (q (w 0x148c2ef49e58a32 0x23ee12788fa93cf 0x10b24f4c04b099d 0x169c26949eb81ca) (w 0x27be20e89ea93db 0x111a31bc6370019 0x8b425749f188ee 0x21cc1398774845b))))))) (q (q (q (q (q (q (w 0x27d6050816e93e7 0xd7a452c33f1149 0x1d2c2f8435f86ca 0x27e6296837f13ef) (w 0x45a44fc477113d 0x1102007c011001e 0x27e23aac7550dd2 0x15524fcc46f067e)) (q (w 0x9bc3b749fb8a5a 0x1b1436149fd84e2 0x27fe4ba85fa8d87 0x28063b9827310e1) (w 0x280e20884f507a9 0x10aa381c7350e05 0x119c249473588be 0xc6c188821e940b))) (q (q (w 0x281e24f84c88637 0x20b2504c02d0859 0x19b2505c76504e6 0x115c502466d8d8a) (w 0x283e2dc85ec941b 0x26ca501c3b51405 0xc1c3c049b38b72 0x150c4ba4a11903e)) (q (w 0x1e2a2a1c6010bfa 0x1e1a509c863060e 0x17f250ac84d060e 0xcfc4694a178662) (w 0x127c4ac4a199366 0x212442f8a1b8732 0x135427484e509be 0x13a42728848943b)))) (q (q (q (w 0x1eb407b881e943f 0x17fc2bf86009443 0xa6414e81168bff 0x236018808c822f) (w 0x79a0f5c1ab03d5 0x6ac0f641e78356 0x7a60d581e883db 0x16d20e3c1a9038d)) (q (w 0x6a447d42998b3a 0x148628885208c03 0x77228fc5110a3d 0x68c0ed41dd8346) (w 0x106e1c9841a83b7 0x14da1d4c3910751 0x144c29c45378a26 0x14d628985348a73))) (q (q (w 0x6da24ec5150939 0x6840dc41b78342 0x237e2ca88de8373 0x2732341c0f70d05) (w 0x68444648fb89b6 0x18ce319800c911b 0x32315c62b0019 0x18ec012400d8c62)) (q (w 0x10e3238042804b 0x84205fc659017d 0x1a2c10846318d12 0x84634782108c77) (w 0xb92125c6950495 0x1abc17246478d5a 0xb9635882e48cb3 0xf62344c6d107b1))))) (q (q (q (q (w 0x1b5c1ec468b8da6 0x1a5636c83d88d1f 0x106a1ecc6db07b1 0x1be424e441b8dc2) (w 0x1abe37e849c8d5b 0x15f224ec6fb0939 0x1cac2be46b18e4e 0x15f6394857c8da3)) (q (w 0x191a334c74d0cd1 0x1d1401246478e9a 0x19663a28658804b 0x1952358c7450d61) (w 0x1c8412546558e42 0x195e37b86568497 0x10a335c6f70cd5 0x1bdc05f40438dee))) (q (q (w 0xb9636282e4817f 0x18c2359c73d0d65 0x1cf434446318e7a 0x18ae39f862a8d13) (w 0x1a2a31dc73f0c75 0x1cb4339468b8e7e 0x19e639686788ce7 0x32356c72d0d59)) (q (w 0x1c4c108400d8e26 0x1a3e389868e8423 0x1972328c6f50ca1 0x1bd4337465d8dea) (w 0x18ce37a86328cdf 0x192a34ac6f50d29 0x67c00d464b8d6e 0x1b163e0801a8d6f)))) (q (q (q (w 0x1aba369c1af0035 0x69c24e46af834e 0x1ab60d386ac893b 0x6a36bc7b30035) (w 0x1efc00d46d98f8a 0x1b863ed801a8db7 0x6a37ac7df0035 0x1f2400d46f78fa6)) (q (w 0x1bee3dd801a8df3 0x6a37ec7cd0035 0x1dec00d47138f6e 0x16344f285d88e43) (w 0x1c9e218842d08ae 0xde2394c90d0705 0x1cae19c889b11aa 0x280a396c33f121d))) (q (q (w 0xe6c00d473d80d6 0x117c2158431083e 0xbfc18087908e7f 0xa4c14889568e8b) (w 0xa9415481b50e9b 0x104427f87428f77 0x10441ce83d68e87 0x3fc00d47bf89fe)) (q (w 0x3fc47f49cd8212 0x3dc15d49e58212 0x2043a14a038672 0x1d5c35582ba9447) (w 0x3dc147834b13a2 0x289e11b85e0944b 0xaa2514c34b1135 0x28ae14785af11da)))))) (q (q (q (q (q (w 0x1ca2516c90b06f9 0x28b42d74a2f85fe 0x1b5a518c33f145b 0xf52519c0d701c6) (w 0x158a285c4110a16 0x1a5227bc4f70a76 0x14b4401446b88d6 0xce44104a35900e)) (q (w 0x9d44874a37867e 0x2436486887a921f 0x28e618083070efd 0x11ec51dc40b091d) (w 0x22cc20f801a947b 0x1cae17f872a947f 0xcbe147832f1135 0x77c4ba4a418672))) (q (q (w 0x13dc2fd84cb0a4a 0x140424f85a10a76 0x290e23285e483bf 0x255e0e781d512ad) (w 0xbc2522c5c30bf9 0x9c41c1429b8536 0x14442898554948f 0x68c0d081f89493)) (q (w 0x1a5438685209497 0x293614b82ba8e1b 0x12f2527c5a31489 0x3a43624a5183a6) (w 0xebc1e840e981b6 0x29561d5888494a7 0x112252bc5750571 0x74415e4a5981d6)))) (q (q (q (w 0x297629684b894b7 0x154a52fc3450bdd 0x233a530c5110a26 0x19b40b141118222) (w 0x145c2e8886a8cdb 0x145c2e748cf8a22 0x29962de85d294c7 0x17b2533c5a70889)) (q (w 0x295c534c23d047e 0x111252bc23d0476 0x254a535c5a70762 0x181c5274a6d8c0e) (w 0x29be2bc84bc949f 0x298a538c23d0571 0x6840fd4a638a22 0xbdc5324a738346))) (q (q (w 0xfc02084bc94cb 0x29de29d856694eb 0x29e628b85130bd5 0x29ee19a85c10bdd) (w 0x177253ec53b0bfd 0xcd41be4a7f8a32 0x2a0e01b801a9503 0x232a542c02303f5)) (q (w 0x6a45414a87883a 0xe8423384469507 0x17b2545c0eb1513 0x1c1439b4a8d8b82) (w 0x27e04f80b4951f 0x17ea548c7170a69 0xbdc5404a9386aa 0x2a564a181fc9503))))) (q (q (q (q (w 0x4542254a978702 0x295208ac5ab0766 0x1b0c1be4a55883a 0x27de4fb83809533) (w 0x234254dc9bf0be1 0x222445182bb0aea 0x9ec1aa89fe953b 0x17ba4ffc6130502)) (q (w 0x10745354a9f9146 0x2a861d0844694d7 0x24fc4b44aa381d6 0x177a552c33b127f) (w 0x1aac3834aa78b8a 0x250e4a183789553 0x9ee140827b043d 0xa0635c88890575))) (q (q (w 0xc1428e89850705 0x2a7619d8a9c930b 0x133c264825503cd 0x2aae06d842c84ab) (w 0xafa556c1d3152d 0xe02557c44701d6 0x6a490c5b91242 0x16e42f54ab18842)) (q (w 0x166430585b49567 0xcdc0eb82b88c17 0x2ade0ec82bc956b 0x2ae605a80270165) (w 0x179c26484c50995 0xc042e844c58b32 0x2d401380909577 0x101c24b40278166)))) (q (q (q (w 0x1d3a55fc47d157b 0x16944c54ac18d62 0x148c30d85dc9587 0x2b1e22f8430958b) (w 0x27fa564c52506a9 0x17e24ffc5a10a76 0xba409f4acb87e2 0x2b3e08388cc959b)) (q (w 0x26424f4c04913d1 0x256c3a74ad18056 0x12c36b495b8b72 0x2b56035801a95a7) (w 0x2b5e22583ef0891 0x2b6e2ce8ad98842 0x1fb256ec52d0be1 0x12aa56fc7e909ba))) (q (q (w 0x1fc2570c5250382 0x127c2554ae389c6 0x2b9e20e844a95cb 0x1792574c3990861) (w 0x104424b45e588be 0x68c0d282b895d7 0x2bbe24f859095db 0x2bc621480350855)) (q (w 0x18fc2204af38d8a 0x30c3624af588de 0x2be6578842b15ef 0x17b257dc5030b69) (w 0x1d041bd897b92f6 0x1ac439286bb0e9e 0xe541c9828f0602 0x1d5257ec33b0b72)))))))) (q (q (q (q (q (q (q (w 0xe4407b89b308de 0x38c57b47558726 0x39c1cd843095ef 0x2c061cc883495ff) (w 0x280c15d8a59106d 0x1c9449d4a598672 0x184442085b90676 0xe4c248848f02e2)) (q (w 0x24ee180828f072a 0x1322581c1c50569 0x2c162d08547075a 0x1b1409f82ed1605) (w 0x168429d85f885db 0x19b633686ea9607 0x25aa583c41d1141 0xe4c14783010e4a))) (q (q (w 0x1074496496b872a 0x2be620e8af89613 0x131a585c3fd0921 0x61c09d4b0d88ea) (w 0xe4457a4b0f8322 0x110257ac0f70726 0x19b61c983910cda 0x2c3c06180c70855)) (q (w 0x2c4e22788349623 0x314095808105bd 0x1f041cd86c5147e 0x16b45898af70862) (w 0x2be65888af9106e 0x1504588c47b0bfd 0x118409e82eb162b 0x24258bc611123a)))) (q (q (q (w 0x28c19280b30426 0xbb258cc011018a 0x9742338b19159a 0x1b0c451837b10fe) (w 0x1d243a087a10ece 0x5c40ba81790ffa 0xc1c49f896b0ba6 0x20fc3c285930b72)) (q (w 0xcec22b845f08c2 0x2be42058b171082 0xb7a176c8111046 0x163425781bf038a) (w 0xe7c10b842d0a52 0x20da58bc6c5027e 0x210444f8b19889e 0x16bc398888b12d2))) (q (q (w 0x10b41cc883509c6 0xc1c58b80c7018a 0x117c230883f0f0a 0x208c57c84570b5a) (w 0x20fa176c2ed1076 0xbb258bc59308be 0xbb657c8b1715ee 0x125c57cc3ed02dd)) (q (w 0x2c6e2d3844a962f 0x169c1d8849f04a9 0x137c41a8839163b 0x2c7e3f384d509d2) (w 0x1ac4590c7310b5d 0x20fc4208b238b72 0x1b14062845f113e 0xe541c9842d073e))))) (q (q (q (q (w 0x1ff42ca828f15ee 0x204458f841d059a 0x71a58fc2ed05ae 0x12a403b8b258466) (w 0x127c1cc87431292 0x139426f883b1072 0x1c9a593c7e709aa 0xa9c0d88b298732)) (q (w 0x1cec398869f1116 0x1e141868b270b5e 0x20d422f8461107e 0x16541478af7089e) (w 0xb3458f88370ffa 0xbb617682d71022 0x2bdc22788ef106d 0x2bde57b84311602))) (q (q (w 0x232a580c54709a5 0xe4452848cb8b4e 0xbb457b4b1f872a 0x2bde23f85fe85db) (w 0x11942f14b2b8a82 0x30c07386c4965b 0x2cbc1cf8ac6965f 0x16242f082e9027e)) (q (w 0x1b1430c845f15e2 0x125a174c2ed107a 0x60c4974b2f881a 0x2cc6284860a925f) (w 0x2cce06180c70e69 0x1f9a59ac2db1045 0x13e44da4b378a0a 0x2cee2ce8ad69673)))) (q (q (q (w 0x20e2174cb3305d1 0xb543fe4b339382 0x2cfe2708b1e967b 0xe025a0c28106f9) (w 0xbac2a14b4384de 0x24740c8813d042e 0x2d163e0840b092e 0x24ea5a3c5b911a1)) (q (w 0x25ac41d84570816 0xb543fe859715fa 0x18342da4b498b72 0x226a5a6c5991697) (w 0x20dc19c80f7128a 0xe4423f84770f42 0x2d1a5a7c4670726 0x2d3c42085b91582))) (q (q (w 0xa3c1ca839308ce 0x16dc50b4ac18b2e 0x1b0c358837b142f 0x20e459f87070e02) (w 0x16d428184ed106a 0x18345a2883b04e2 0x2b045a488410b32 0x1ff414785970602)) (q (w 0xe4c16e82d50fce 0x26fc25c4b45872a 0xe541c8852d111e 0x20fc5a288109693) (w 0x2cd4176883d05d2 0x16d2174c2ed107a 0x26d2176c59b09e6 0x13b42da4b4589da)))))) (q (q (q (q (q (w 0xa3c2cb86d0969f 0x1b462dc83950726 0x11225a8c4ed1071 0x112a5a9c44500aa) (w 0x42c20e8b558772 0x2d662ce82e916af 0x111a5aac10b16a9 0x10745a94b5b8772)) (q (w 0x136c5a44b5d8b3a 0x2d862ce8b5496bf 0x2d225b1c2dd0fcd 0xfd42644b498676) (w 0xf541f4844696cb 0x2da6024805316cf 0x16745b5c61f0b69 0x14c5b2844696db))) (q (q (w 0x2d962ce83bd099e 0x2d3e2cd860d169d 0x65433683391045 0x2bf2336c0f702e2) (w 0x208c59e8afd8b2e 0x187c310883f1076 0x124a5b7c8410c32 0x2dbc5a24b718302)) (q (w 0x2d225b7c811169e 0x20ec41185b909b2 0x187c3108841107e 0x1cd25a4c60d0c32) (w 0x15fc2c185e10566 0x12aa159c45f0b6a 0x119c2474b738562 0x128c2da4b7587fa)))) (q (q (q (w 0x1cd444b8ac70b06 0x2de61f4849896ef 0x40c0b74b7b8926 0x2941758015161e) (w 0x4ec09f847d16fb 0x4ea5bfc01508c2 0x1e8409684670cda 0x2dfc5878b7a8cdb)) (q (w 0x2d2641c80151692 0x2dec3368407091d 0x20dc5a48835002a 0x208c16787fc8cdb) (w 0x210437487550da2 0x125c233847b0882 0x118c0a9883f080e 0xe4c1c8866d0276))) (q (q (w 0x3dc5a48835002a 0x208a0a9c8370f42 0x1884420883f0eaa 0x1e840a9860d0c32) (w 0xb4c3f34153906e 0x2bf419d87fd16be 0x20fc41d88230b72 0x186430f86211082)) (q (w 0x104449d466d8c1a 0x2bf44b5883b08ae 0xb543fe85971582 0x24e2368cb350b72) (w 0x13042ba87070d56 0xe541c8852d16be 0x265a260c33b03a6 0x20fc2da858308be))))) (q (q (q (q (w 0x2d2441a866d0da2 0x20441748b6f1072 0x24ee0c58abe8da3 0x143441d84c10fcd) (w 0x24ec41186d10a12 0x2d2441a866d02a6 0xba45ac8b6f1072 0x166457d41539022)) (q (w 0x20d433681531082 0x20e440882e91692 0x165c154415396de 0xbfc154466d851e) (w 0x24ee2e2813e8da3 0x10745a4c0e111e9 0xe2e1c5812a96b3 0x24ec566cacd0bc1))) (q (q (w 0x11f41924b5f88be 0x4ac09f80450436 0x542ca87fd01ca 0x40c0c38153107a) (w 0xed41e9404585d2 0x135426b88390732 0x3943fe82ff1456 0x20d4035812b0196)) (q (w 0x61c0818045089e 0x20ec19d8af50f42 0x2d7c304861b1082 0x20f4174801506e2) (w 0x1163c2881102a6 0x114411861d1599 0xba400a893b08be 0x4ac0358b12808b)))) (q (q (q (w 0xcec57a87a10206 0x187430488231082 0xba40c880e116f6 0x118c4088153107a) (w 0x16242f04045808a 0x2b3623c813a9277 0x2d6a57ac01516b2 0x15ac2d74b5b8216)) (q (w 0x124a5afc33b111e 0x2d6a5b7c61d0336 0xba4022883715ea 0x21ec46a8a02808b) (w 0x61c0c887a10f0a 0x44623c811095eb 0x2b0456680df0ff9 0x42c1d9812b088e))) (q (q (w 0x210206fc06b002a 0x40c3d0875508f6 0x2dfc072812a96ff 0x2b060358ac10ffa) (w 0x38409d8b7d027d 0x2c3c06f88371582 0x118457440df802a 0x37c09581030276)) (q (w 0x5441f8b0f00d6 0x37e40882e9008a 0xaa2560c10b1631 0x11842154b0f851e) (w 0x111c5668b1981c2 0x20dc1dc8acd883a 0x20d45608015089e 0x54c41e82e901be))))))) (q (q (q (q (q (q (w 0x15f43828b3e81bf 0xa3c41c87e70b72 0x1ff41de82d71082 0x10741668acd113e) (w 0xe4c22788370216 0x15f62c98015072a 0x1cc416b8b270b5d 0xa3c18682a911fa)) (q (w 0x39407087fd0f0a 0x15f441a85930196 0x2b3623d84929583 0x185409d8b7d88c2) (w 0x1e843fe8a251082 0x42c08182cd106e 0x66c00a8ac10256 0x208c2be883500d6))) (q (q (w 0xba4022883f01be 0x1164088153107a 0x22ca06fc41d132d 0x394574413b883a) (w 0xa7421080c882a7 0x10aa174c10101aa 0x148c553457d883e 0x2b0639785ae954f)) (q (w 0xe7c362847516b5 0x113c41b89ef05d2 0x2dfe03b801a85d3 0x12c074892d083e) (w 0x1f043a18399079e 0x1efa074c4ff0822 0x3a441a47bf80ee 0x294a074c04505d2)))) (q (q (q (w 0x1ac1cc8a53880e 0x2e0e11c85289703 0x2e160e28039095e 0x27ac2c6841f0036) (w 0x54c1cc80e508be 0x2a3e54785ae93d7 0x3a45c087c113d5 0x27ae20f892c81d3)) (q (w 0x3a403b86c501aa 0x11f424840d59702 0x3ac02d812a81d3 0x20d402282e8970f) (w 0xcec1bd404581aa 0xfa41f585fe81ab 0x2e261f6816885d3 0x227c0808b530035))) (q (q (w 0x20d422788370b46 0x11ec211839f0732 0x16e40d888410e4e 0x1a7c44586b1054e) (w 0x16bc065873b0e62 0xe541c987c11456 0x1e141868595051e 0x108e22f883f08c2)) (q (w 0x20e41cc83ad079d 0x135427184d7106a 0x288c3f34b8b8846 0x288e1d6883909be) (w 0x288c5c6c399079d 0x11d45334a2389aa 0x20dc533c3b7083a 0x20d426e844f1072))))) (q (q (q (q (w 0xe4c5914a239446 0x24344114b23872a 0x125c48e819b0f42 0x2c8c420861108f6) (w 0xc345c5883b1446 0x117c230883f0f0a 0x25aa511c595051e 0x138c211496b8b72)) (q (w 0x102c203883b106a 0x40457944239446 0x20dc20e84470216 0x101c1f38835089e) (w 0x169c52c4a2387d2 0x1ae426e88891072 0x1e8417f887b121a 0x66c0c387851046))) (q (q (w 0x107423a84910322 0x1654147844f106e 0xf5252cc4231446 0x135459383ab0102) (w 0xbfc57a890d106e 0x61c3c288230f42 0x165414781910336 0x108c51184910ffa)) (q (w 0xf563fe8a59106a 0x108e07b89451451 0x11d43d08841106e 0xf54233847d08f6) (w 0x1143fe83930722 0x66c24b40459022 0x20ec57e882287ab 0x187c3108841107e)))) (q (q (q (w 0x25e24a2c60d0c32 0x6042484979860a 0x296619d82ba9447 0x26d441e4af3851e) (w 0x130459a49b5808a 0x204416e84c18fce 0x26d441c8045107a 0x26d42cc8840936b)) (q (w 0x26d6022883d0b6a 0x208c4d3891d0f41 0x1aac16d87fd1022 0xb540e98b1f0e0e) (w 0x11441e89b509aa 0x26d44208b371022 0x20f257ac045107a 0x13044da80450a0a))) (q (q (w 0x204457a8045107a 0x9d420185568983 0x26d42608b5095eb 0x1e82260c045107a) (w 0x11f423d88410846 0x20dc23383930722 0x1e12211cb3d08ea 0x25b43d083070302)) (q (w 0x20dc159883f0eaa 0x13f43058b6d1082 0xb3c3f3882303a6 0x25aa159c17105a6) (w 0x182c41f88410b2e 0xb6c411845708be 0x20443fe8045107a 0x125c22b82b309fa)))))) (q (q (q (q (q (w 0xbb441c8423091e 0x11441e84c11076 0x8dc29442b39022 0x20444a28b3c859f) (w 0xace022883d0566 0x2cca169c0d70d89 0x245c0fe8b3f0392 0xf2436786c90d0e)) (q (w 0x1d9c273827300c2 0x10341f3883b106a 0xe3c1c8840b080e 0x11441e881107fa) (w 0x11441e8b630566 0xace1388556808b 0x952176c301054d 0x232a1c7c9c116d2))) (q (q (w 0x16741c744238842 0x127c1c7c4f90762 0xb4e07182d28983 0x159a27cc0e111dd) (w 0x13fc5c646c98812 0x158a367c3ab0812 0xfa41e847558a8a 0x42c223806b1023)) (q (w 0x25ae07582bc928b 0x26d616181c903f9 0xf4a58fc1291259 0x2c9e1eb8b2387ce) (w 0x2cce2d5810d1355 0x12a259ac475008a 0x2c962c684ad164a 0x1dc03589eb0d89)))) (q (q (q (w 0x20f4094844f106a 0x2cd441b80450596 0x2cf620883d6966f 0x2cdc2278b271069) (w 0x20dc02282cb107a 0x35c4f54b37966a 0x2d4620e8ad6967f 0x2da60868b638b56)) (q (w 0x16240b888f10c05 0x38c1f7842d0256 0xebc02285a50d8a 0x1b0c1638823079a) (w 0x245c25c852b0e76 0x1ff42ca85af0e5e 0x114165883d058a 0xe5441c839109aa))) (q (q (w 0x1641f683d09717 0x23c41614b8d80d6 0x10b4095858f02e2 0x2e34362807701c6) (w 0x14b442085a51716 0x245c25e84b90392 0x16bc39d872f0d86 0x2cfc41d883904e2)) (q (w 0xe541c884ff09de 0xb1c4118b3709aa 0x1ff42ca82c90fce 0x114165883d058a) (w 0x20f459a88371626 0x1ca241cc0450596 0xc043c2827102ea 0x13fc41f84611076))))) (q (q (q (q (w 0x113c41a8ac70862 0x43408288370f42 0x1f9c2ca8839023a 0xb2441187fd107a) (w 0x135416382c50596 0x239a3d0c045166e 0x181c2ee48398c36 0x10a241fc5c30a46)) (q (w 0x182444e484188be 0xe643d048f188be 0x2b6259ac8351627 0x20d422788370b56) (w 0xb409186c5167e 0x28ba362c0450f42 0x6443b3878504de 0xb4c09581710332))) (q (q (w 0x113c2748837021a 0xb243f382c71046 0x11416287fd0b2a 0x20da169cb350d8a) (w 0x2c4c41a844f16c6 0xb4e02282d30212 0x11416982cb1079 0x1b162d589aa85a7)) (q (w 0x1d9e1ca839114b9 0x71a0eec67903b9 0x16944ca46798462 0x16941b382c28f43) (w 0x1ce03983d0906b 0x2ac214dc3610535 0x169c2238449077a 0x2ac62d084c8932b)))) (q (q (q (w 0x2b661f1845307b1 0x23aa543c5a7150d 0x71a589c3430692 0x12a41178b35806e) (w 0x1e0a5b1c4ab166f 0x15bc15d4b8b8646 0xbae175813e971b 0x2e3e26e84e310bd)) (q (w 0x87a561c35f1585 0x177411b8b9185ce 0x18dc56c4b938bc2 0x174c15485d10046) (w 0x1d341544ad9854e 0x2e5608188f28e9b 0x174a5cbc2eb02d1 0x296c0db4b998616))) (q (q (w 0x1a34319867301f2 0x8a42ec4b9b8d22 0x222c47e830b054e 0x12f437f8a4a973b) (w 0x1f2c3e883a304e2 0x68c26a84ed09fa 0x69417646ff834e 0xc044b782ed8342)) (q (w 0x26aa4b7c7b50b2e 0x5c40954b9f8b3a 0x1ae40fb838100b6 0xcec35388890c52) (w 0x1ec43dc82711272 0x6940d182dd0596 0x18343e887dd0342 0x32c16d87bd0c3e))))))))) (q (q (q (q (q (q (q (q (w 0xbb62cb82ec9743 0xbb45d1c2d50f69 0x1a8c47e86190fb2 0x68c08287b9057a) (w 0x3ac16d87bd034a 0xbb430c87d8974b 0xce415f86a311fa 0x1e540d182cb0f72)) (q (w 0xb6c3de80eb174a 0x12f25d0cba11746 0x69c0d18ba38746 0x2e9e29684ba974b) (w 0x2ea618381751459 0x2eae31487370b5d 0x2eb621683990f85 0x1f0a5d7c17506f9))) (q (q (w 0x115c4c04bb19612 0x2ece59f86b69303 0x10545dac1990169 0x2ee63508938976f) (w 0x13945ddc2711495 0x1f0c58e87ca977b 0x13543d884e909be 0x2efe22f813a963b)) (q (w 0x2ef25e0c8891581 0x18243e887dd1772 0x2ee60d281a30c36 0x1e545e1c47f1221) (w 0x222449c86830fba 0x2f160d281a30cfa 0x10545db83f7092d 0x974137875d0332)))) (q (q (q (w 0x29cc52587d100b6 0x2f165dc8bc5177a 0x70429f8aa7043d 0x148c25585610562) (w 0x1f0c3e58411093e 0x139427484df0fa2 0x1ef45dc8bc509aa 0xb4416687d50f62)) (q (w 0x67c5df87c705aa 0x1f0a158c2c50f72 0x13cc28487cb174a 0xcc44c587dc8a7f) (w 0x12ec576852b0a5a 0x14ec2d0898a954f 0x1c5c32580629773 0x7ec525853704de))) (q (q (w 0x68c26f8ba50976 0x69c0d08009000a 0x245c39d8687041a 0x68c49c40098e5e) (w 0x108435b4537834a 0x2e965dd87b08c97 0x1ec254dca9b0975 0xe844f84bc585a2)) (q (w 0x24e425e80eb0fba 0x68c4448917057a 0x17b24f8c1a7034a 0x68c5d34bc78d4a) (w 0x1efc5d94ba7834e 0x2ece3e187cb0e7a 0x16bc22784df143a 0x1f5415887d90b26))))) (q (q (q (q (w 0x287616887b105aa 0x11fc3088a7d0f95 0xcc43ca87d10012 0x2bb43418bbd0fba) (w 0x1cec35586870a6e 0x68c16887b1143a 0xb143dc82d50faa 0x1f742dc89668013)) (q (w 0x6940d1846708ee 0xb143dc82b10fb2 0x1cba29bc0090f8e 0x1f642c985af13e2) (w 0x1ee416a87d50562 0x259e00487c7058a 0x1f544b384df1789 0x2b3a4b3c7cb05aa))) (q (q (w 0x259c4f8c5a7083a 0x95250ec0090f8e 0x1114085858d05a2 0x1f1c4b385a7088e) (w 0x16bc26a85370012 0xce457688890e5e 0x1f642c98a1d0f2a 0x1ee416a87d50562)) (q (w 0x11844594537858a 0xb4458e4a7d883a 0x1cbc2d78537077a 0x1e5419c8aed1112) (w 0x243e38967143a 0x1f542c982c50f72 0x2615887d905aa 0x1332158c44f0fa9)))) (q (q (q (w 0x2eac0fd453787ce 0x259e0d081a300b6 0x2600482cd0f79 0x384156830d0ef1) (w 0x165c0d081a50196 0x2eb4156c0090f6a 0xb6c1584a1d91fa 0x23f450e82ed0f7a)) (q (w 0x1ed42cb86b1082e 0xac60d281a70012 0x287600482ed0f69 0x77e0ef8ac909ed) (w 0xa1430985410d91 0xed4267428589aa 0x25240df86b703c2 0xa143e884d70f96))) (q (q (w 0x13542c1858d083e 0x24b406582aa850b 0x69450e87bd050a 0x243da85970342) (w 0x1ef2142c5b90fba 0xa143ea82d9143a 0xb6630785b4850b 0x184c54944f78b32)) (q (w 0xe6424f84a90a4a 0x1f2c3e885a10a76 0x13dc3ea84df09ca 0xa143d88a1d0f7a) (w 0x16e43ee85b7033e 0x184c0ef428589aa 0x1ec43e887bd13fe 0x13a42718a1d0f96)))))) (q (q (q (q (q (w 0xb620efc19f09ba 0x1ef216cc59909aa 0x77c3ea82d905da 0x243da82850f86) (w 0x28720efc5b90fba 0xb6c3de428591fa 0xd42176c28505b3 0x1acc57682bd01ee)) (q (w 0x344163865b0f72 0xc342d7873b0d56 0x6940d182ab054e 0x8340d0800b000a) (w 0x243da8597041e 0x28743de81df0b72 0x23f415882ed0faa 0x182c26a853e800b))) (q (q (w 0x2eec26a8b4a83bf 0x16643d881df0fa2 0x14446241df85ba 0x4ac06180e30d6e) (w 0x11fc040816b02de 0x113c26a87c3030e 0x77c3ea82df0b5e 0x165c3de89650fba)) (q (w 0x1c0433f80090f6a 0x3ac57683310e62 0x1ee415e80f70f2a 0x6940d180050d46) (w 0x83627285ae83bf 0x243da85970b5d 0x38c015812a841f 0x25242548525038e)))) (q (q (q (w 0x1f0c3e5849f0732 0x83c26a84e909be 0x1ec43ea820d0fa2 0x77c16b82db030a) (w 0xaf407b80eb0f2a 0x165c0d281a30f72 0x1cc435180090f6a 0x137c5d941df800a)) (q (w 0x2ef43e885af089e 0xb1c3d887d50f7a 0x165c0ef82c90596 0x1cc433f80090f6a) (w 0x286c3e54005800a 0x135427184d70f86 0x1ed42cb85cb0b5e 0x14ec26241df8012))) (q (q (w 0xac630389e6841f 0xb62176c6ff0f85 0xa9434c888912ca 0x1ee43ee82f30196) (w 0x167c2cc85e10856 0x117c2da857f0b06 0x1ed40d081a30c32 0xd4600287d90012)) (q (w 0x140c17644c58a0a 0x13143d882d906a2 0x1f0c1cc8ac685db 0x23f45904351889e) (w 0x25945e187dc898b 0x243da80050fb2 0x68c15e80f70f2a 0x11f424944f7834a))))) (q (q (q (q (w 0x1ef40c2853f88be 0xaf407b879509ee 0x143ec81a50346 0x1430e87d889ef) (w 0x183e040812a8b3f 0x1ef44b286090fb9 0x1f640d184f70b3e 0x13de00487b5000a)) (q (w 0x1f5400283510fb1 0x24ec39a435185da 0x32c1a8459f88be 0x13dc35188fd11be) (w 0x1ed417687d50342 0x2de45b743518012 0x1de417f87bd0336 0x1ed4179859f01c2))) (q (q (w 0xdf227bc45f0012 0xfd452246b3867e 0x1bfe1af8ac30d93 0x169445b889d046e) (w 0x14fa0cfc45f033e 0x104c3ae453f830e 0x1acc0b881770932 0x113c3e1853f0f2a)) (q (w 0xb1c3de819f0fba 0x13dc15388fd0d76 0x1f640d081a508be 0xbb43ea8595000a) (w 0xd443dc80090f6a 0x13945d58bbc833f 0x14fe00487b50b2a 0x1f4429f82c90f61)))) (q (q (q (w 0x1f6430e861b0f7a 0x1ee417687d5000a 0xbc2002c19f06a2 0x13cc107419f853e) (w 0xa7e004896e841f 0xbb62dc87490ba5 0xa62178c45709f1 0x1f1c1a8c61f09fa)) (q (w 0x2a9c3dc44f9800a 0xa9416587cb1742 0x222448b869d09da 0xbfc525867d0c52) (w 0x1ec416d87bd04e2 0x68c5a487790a0a 0x243da81a70342 0x107427c87d10b3a))) (q (q (w 0x14fe26a80050f8e 0xa1433f85051749 0x1f6426a84f90fa2 0x1de2142c2d90a7e) (w 0xa943ec82ff1692 0x243da81a1143a 0xb6600287c7083a 0x136c3e184c10f95)) (q (w 0x1a743148a4b09ce 0x2e843d8827105b2 0xb6c16e82cb0f7a 0x143e382850532) (w 0xf4a142c4f90fa2 0x108a14cc39d00ee 0xfd422342d98202 0xb6435b810b073b))))))) (q (q (q (q (q (q (w 0x127c1d884c90532 0xb6600287c70b4e 0x42c1d9806b16cd 0x2e9a211c0050f8e) (w 0x243da8595151e 0x130614287d509ae 0xa143ea8595151d 0x112a27cc0090f6a)) (q (w 0x12f41d082990c96 0x135c0d381a309f2 0x168c21182850faa 0xb643e584c10fba) (w 0x276227cc0050f8e 0xaf414c86a70742 0x43408087b90d6e 0x135c21184f901d6))) (q (q (w 0x6940d182d90f96 0x1f5400287c7034e 0xaf43dc4299850a 0x6940d180eb021a) (w 0x16ba211c0050f8e 0x1ed414287d50b2a 0x1f54271873b0012 0x13dc15344f9850a)) (q (w 0x1f542ca81a109ef 0x69400487b5050a 0x1f0c27cc4f90d3e 0x15a214cc7d10532) (w 0x1f0a29fc56307d6 0xa143ea84e905b2 0x1f542ca8bc085b3 0x158e00487b5050a)))) (q (q (q (w 0x1e540c289670255 0x2ee43ee85698696 0x16542b18aed0662 0xa143ea80090f6a) (w 0x131626282aa8ac7 0x69416c85630196 0x243da85950342 0x1f5416387b90532)) (q (w 0xb5c3d84563850a 0x69426245638ac6 0x243da85950342 0x262a262c2850faa) (w 0x16542b4464b8a82 0x1f5426f80090f6a 0x168c3254569850a 0x1f1c19885690fba))) (q (q (w 0x137c26280cb000a 0x2582262c2850faa 0x1ec426f84c51782 0x1ee42b187cb05ae) (w 0x1f542ca81a3058e 0xa6400487b5050a 0x158e5ac8778898b 0x6840d282a705fe)) (q (w 0x1f542ca80050f8e 0x15a600487b5050a 0x1d743ca841513b9 0xdf40b8817902ea) (w 0x1f1c00487b505fe 0x23f435d8563000a 0x1ef400287c70ad2 0x1f1a2b4c299098a))))) (q (q (q (q (w 0x1e52325c0050902 0x192c3ee833f0906 0x1ef42b480050f8e 0x1b143dc464b898a) (w 0x192c52787dd0676 0x13143de85690662 0xa6614c80050f8e 0x16540d088fd09ed)) (q (w 0x243da82850faa 0xa6421186a3034a 0x1ef40c7838c8533 0xcc4179825d06e6) (w 0x13e427787c286e7 0x17e2262c7d10532 0x245c25d852b0902 0x13540d381a30e5e))) (q (q (w 0x143e385a30532 0x1ed42ca85af0b86 0x1f5414c84d50012 0x1f2c26087dd050a) (w 0x279a260c7d1098a 0xa9c22482f30b12 0x1cec355869f0846 0x143e381a1034a)) (q (w 0x1ed414287d50b2a 0x16542d784c10012 0x243da82850faa 0x12f2260c29909aa) (w 0x1aac48b84231542 0x1f2c2d7873b0e5e 0x69c0d184c10b4e 0x1f542ca80050f8e)))) (q (q (q (w 0x135400487b5050a 0x105424b42998532 0x107439a44c18332 0x1f6423a8298898b) (w 0x174a14cc0050f8e 0x5c422b829f142e 0x168c23b8aeb091e 0xc042ca80050f8e)) (q (w 0x1a7c3a480090f6a 0xa6414287d5143a 0x115c06f429f8822 0x1f0c14f87dd12d2) (w 0x143e385af09ba 0x243da83010b2a 0x1a7c3a488fd0e62 0xa6414287d5143a))) (q (q (w 0x106c385851e853f 0x174439283e308aa 0x2c0d285b912d2 0x16540028209034e) (w 0x243da83010a9a 0x287434f87490d32 0x2e14c82850faa 0x14ec4488423113d)) (q (w 0x1f2c00587dd08ee 0x222400287c7053e 0x2e14c8a1d0d32 0x1ee40fb837315d9) (w 0x16c16b82c70f62 0x6840d184230256 0xa641868779032a 0x1f1a0d3c0090f6a)))))) (q (q (q (q (q (w 0x1ef40cd800513be 0x77c3e8400b8016 0xa143ea82990016 0xab40d387bc8017) (w 0x1a1c34f8a1d054e 0x694005873b0d56 0xa143ea85950342 0x2e14c80090f6a)) (q (w 0x69e3de8a1d0fb1 0x1f620efc9bf1379 0xa9c50e82ff0ac6 0x1f1c0d081a50d32) (w 0x243da8595000a 0xb5c3de82850faa 0x24e416487b883ef 0x6940d181f71112))) (q (q (w 0x69a0fbc2d70f7a 0x69e00586090c2a 0x69c07586450d31 0xb243dc841d113e) (w 0x6940d181f70fba 0x1f2a0d1c0050f8e 0x1f5426a84df05b2 0x69e0d187b1050a)) (q (w 0x1ef40c682ff0ef1 0x1d74211838b0256 0x16c15386ab00c2 0xaac065868714e6) (w 0x2c2d7873b0d3e 0x1f542ca81a30f62 0x243da81a5050a 0xaac0658bb10342)))) (q (q (q (w 0x6942d7873b0d3e 0x165400287c70342 0x243da82850faa 0xe5424e4005834e) (w 0x2e1ca86ac8013 0x2ee20d0c3950d5d 0x184451e41a38c0e 0x69e0ba872a834b)) (q (w 0x2d7a0fbc5110e19 0x1654517420989ae 0xa661368984850b 0xa7e266858109a1) (w 0x2712156c5951455 0x278456f42d98182 0x106e304895286e7 0x8f4211c9830975))) (q (q (w 0xe8c25c423d847e 0x42c08086f488ab 0x1a2c3798472893b 0x3c414b82bc88e7) (w 0x13461228538899b 0xdea27bc60512a5 0xcec14782818502 0x95c11a8b9089f3)) (q (w 0x5ac46e815902b6 0xae401f80fa82b7 0x12c22342578576 0x199c2d74047808e) (w 0xafa2b4c8810ac7 0x1ca303c34b01ee 0x11a42f540738736 0x28dc31f45bf8b7e))))) (q (q (q (q (w 0x191600289ca8bd7 0x192e2ce86170b69 0x4ca098c0050261 0x1447d4133800a) (w 0x1ab600287ba8ccf 0x189a357c00512ad 0x140064627800a 0x18ae002862a801b)) (q (w 0x18b231bc0050c6d 0x14319462d800a 0x1a4600286908c67 0x1a32349c0050d25) (w 0x14318468d800a 0x18ee002863a8c63 0x23aa108c0050421 0x1458946b7800a))) (q (q (w 0x1bce002874c8d8b 0x2e6a380c00515b1 0x19ec0ed4005800a 0xf40b2467b8c66) (w 0x18cc348416382c6 0x1fac164881482cb 0x1c3616587e28e17 0x1d5a395c3a70979)) (q (w 0x189c324474d9532 0x6dc31986748c93 0x13de2cc84f68ebb 0x1de62cc859b10c9) (w 0x25823cac5790975 0x14cc1a487b1978e 0x8dc0ae47b583ae 0x31c09f47b98472)))) (q (q (q (w 0x42c023812a818f 0x1a24377845c8f77 0xaa4011875c8ddf 0x86c193475d854e) (w 0xef4267421b8426 0x14d23dec5a703c2 0xd7c30147c3847e 0xaec46a887a8f8f)) (q (w 0x38c21847cb8672 0x13ac26547d18736 0x132c02b84c88fab 0x1f765e082ba8fb3) (w 0x2582350c6a103f9 0x16e444748c583a6 0x16e439985ae91bb 0x23ae1fe84968e67))) (q (q (w 0x7f247dc51d0d6d 0x2504153493b83a6 0x16842fd494183fe 0x12ac59a84a892af) (w 0x25be06582ac92cf 0x12524c1c1750e59 0x262415c449588c2 0x1cec39786ab1146)) (q (w 0x117c20e8af0930b 0x10fe21f82be9317 0xdea45fc599117d 0xa4c35748c99192) (w 0x29bc49c49c58522 0x245c39d86ab03a6 0x192403149cb8e5e 0x1926339868c80c7)))))))) (q (q (q (q (q (q (q (w 0xae24ecc39f095d 0x1aac21f4a1794de 0x1cec4e58985087f 0x1c5a50ec1d30676) (w 0x16e42e847178d26 0xaec05d875c9457 0x76414788c50552 0x165c180896512f2)) (q (w 0x1d5c34f86ab0b72 0xcec46e874f1116 0x28f60f884ba945f 0x2ab2471c8e308a9) (w 0x1d2c1bd4a458676 0x6c42574a4b91ba 0x29be01981c6949f 0xa9a539c38702b9))) (q (q (w 0x11844db4a8f8522 0x1c263188708936f 0x1242549c3351519 0x7443164a998826) (w 0x9c41bd4aa18d1a 0x2ab62dc89bc954f 0x2b0e2c9856310fd 0x2b26182826d06f5)) (q (w 0x154a56cc63b0ced 0x222c28d85cf07ba 0xf7639b871f0e62 0x14c456ccad903b5) (w 0xcf419a869095bf 0x2c4e4e9888e95db 0x2b7c2f84b1d8a5a 0x25be179896e95bf)))) (q (q (q (w 0x1a6a590c02d0861 0x9bc1424b3581ce 0x2d7e2b884ba9697 0x18b25b3c52d137a) (w 0xccc3464b6f81f2 0x90412484ba96f3 0x25840f882a69723 0x1b0c355869f06f6)) (q (w 0x95c00686629737 0xc6618c8b8a84af 0x15625c5c27103f9 0xbfc1524ba184ea) (w 0x13d420883ce974b 0x2e9e03586e089eb 0x29225d5c2730809 0x73c35b4bad84e2))) (q (q (w 0x7760ee868c9763 0x207a00fc01f1509 0x6643ad4a85858a 0x984346475b830e) (w 0x14444b1886a84c3 0x6cc17e82a490d7 0x297e2e08a5e9767 0xf3a5dcc22503fd)) (q (w 0x17c25ddc41109fe 0x6cc4464bbd8a62 0x127c558488d851e 0x1c92558c4eb0a76) (w 0x9a413040098012 0x8ec03181fa84c3 0xb4c316868d04c2 0x7ee17d8a8e80c7))))) (q (q (q (q (w 0x154a11dcbb70ec1 0x18c0fc42619756 0x26a031c2d30d5e 0x15d42e74247848e) (w 0x5bc1fc860284d3 0x2eae0c38776951f 0x20ca33cc02f0cf1 0xa925e0c6090c3a)) (q (w 0x1c925e1c1b30612 0x14ec3ea4bc58522 0x12fa3eac5a1093e 0x3bc05f4bc983a6) (w 0x186c40340bf825e 0x17a4296800881df 0x4be08486e08013 0x29322f4ca851015))) (q (q (w 0x149c0e34a4d81e2 0x2f3613885589797 0x53e0a7814b06f9 0x1c925e7c0fd0dc1) (w 0xcdc348400b8016 0x1adc1a0847297a3 0xda410f44738d8a 0x2945cb816e8d8b)) (q (w 0x15d41534b978206 0x68634981a097a7 0xa9c3ae822306f5 0xbd417e869097ab) (w 0x2f66183877c97af 0x142a5e9cbd30ba5 0xfe40b7450b8102 0x2eae0c88baa97b7)))) (q (q (q (w 0x87a47bc8f70ef9 0x6da13cc27904fe 0xd7410f427f8ce2 0xfbc565435d86c6) (w 0x56e09a815a9597 0x1552097c12f103d 0x6643ac45558a5e 0x14bc2ab47598322)) (q (w 0xc5c4cf821e97bb 0x2f7e13a8284933f 0x5ba0edc24103b5 0x3f40ad4be18662) (w 0x2f8e29885ec82b7 0x223a0adc01902b5 0x8a41534be58ae2 0x17b43e1837a97cf))) (q (q (w 0xd74317821e8f87 0x2fa6534837a8c5f 0xe25f5c3f10995 0x12fa5f6c4b11706) (w 0x2fbe29688dd137e 0x23fa0ddc1bb130d 0x5ba4c3c0fd0206 0xa6a5f8c25304a2)) (q (w 0x126214dc21f12ea 0x15142b24bf3882a 0x2fd603488fe8a8b 0x12aa4e9c52d13a5) (w 0x5ba5fbc5230a02 0x3f437d4bf9849e 0x2ff629484aa97f7 0x2ffe29781d70975)))))) (q (q (q (q (q (w 0x1fea47dc51b11f5 0x17b218ec77f063a 0x152c3014245848a 0x151c2d0841a8a97) (w 0x2fa619e8be89803 0x26f25e7c103179d 0x1a7c5ea4c03886a 0x40c5fd4c058d86)) (q (w 0x40c07e86f497f7 0x147e384851e980f 0x1c26208891f0a15 0x1504292c5250ac9) (w 0x302e17484969813 0x30361ad847f0316 0x1b62607c28f1405 0x2dc2608c0ff0212))) (q (q (w 0x7640b24b7188fe 0x190e321837a9827 0xaa415582fd036d 0xccc19b8164982b) (w 0x2f461998bd082cb 0x305e2318317116d 0x1b6a60cc33f15b9 0x1f4a60dc0fd0206)) (q (w 0x22325fbc1a917ee 0x1b242fd488d836a 0xfc412a45fb8b86 0x30765e186ac8d93) (w 0x12b20c5c18b0f31 0x1eaa5e5c4a91796 0x14c2674c1f81ee 0x308e50f87e89843)))) (q (q (q (w 0x30963fb84e510e5 0x309e40384e50fc1 0x30a63f684e510bd 0x30ae48b88a316cd) (w 0x2c5a616cbeb099d 0x67c10f4b1788fa 0x1d2e3a58988833f 0x15fc2c08b6313cd)) (q (w 0x2d8e27e86170a46 0x23421b0c3610d89 0x41409546c59146 0x2b962758ae491a3) (w 0x67a617c23902ad 0x67e2f1852706ba 0x259a618c21706d9 0x1ab2619c5dd0b0e))) (q (q (w 0x1a9456e4c35867a 0x22341534c37918a 0x30ee1ef81f69873 0xc9a61ec1910931) (w 0x238c42e432785ce 0x145628985151492 0x1e82471c47d092d 0x1e861b3810517b6)) (q (w 0xa92524c1b3054d 0x1d2c4b84bdb9192 0x23f44c482a88e97 0xdec35c86bb1146) (w 0x310602e81fc987f 0xd745ed8527149d 0x23241544bdb8662 0x133a464c28f0676))))) (q (q (q (q (w 0xc40484c438776 0x2fee0828bfa988b 0x2eb24b1c59312c5 0x6044db4bad89ca) (w 0x2a660cc8a98936f 0x2baa5fbc1af17ed 0x16545874c478c3e 0x2e662cb8b98961f)) (q (w 0x27ea106c5930419 0x137c49d49fb89ae 0x1f1e2d287c69277 0x2fa4d6c5971359) (w 0xc4c14d40bf8832 0xc4e2cb8aba8537 0x2e5a20cc5971739 0x144447d4015802a))) (q (q (w 0x2aee30a8c0c91f7 0x8f22b4c5950ad1 0xadc2f5423d83ae 0xe461c88bb08bd7) (w 0x56a380c5970e01 0x179c2f540d381a6 0x67e18b819e82b7 0x311a2f5c17513f1)) (q (w 0x28125cbc17108ce 0x61c55f4a0582e2 0x1d5c2bc897e957f 0x25fe2968add1536) (w 0x2a6e27384e110bd 0x1a945cec46f1831 0xb0a5d8c33b1136 0x18ba2c5c57f0b16)))) (q (q (q (w 0x12f2317c35d13ea 0x7e24fac2b91552 0x1c5c29c4c0d89b6 0x1c5e3a5837c8a73) (w 0x152a3a5cb630b69 0x4aa1b4c48706d2 0x14b45e4454b80de 0xb9c1b54c478746)) (q (w 0xc9210dc21b0bf6 0x1c1450b42e797f2 0x1b9e37586e70d56 0x1fc2375cb5f111d) (w 0x308a50bc4d709be 0x3a2571ca1f15c6 0x2cdc5724bf9880e 0xed400d4b37893e))) (q (q (w 0x201c26b88029847 0x82c17a875c9893 0x312e0758af28417 0x2112626c0811091) (w 0x16d2627c84909ae 0xcc5634c518c32 0x13bc1cc89491796 0x2cdc41c4bcb893e)) (q (w 0x124241cc4eb0a46 0x107c47a4c53881a 0xcc21848f581b2 0x170c513889c98ab) (w 0x289e19e8be2913b 0x5ba62bcbcb0f0d 0x316e23e8c598146 0x317624f84ef1291))))))) (q (q (q (q (q (q (w 0x317e11482230ab1 0x31861f583e709a5 0x2aa631c3ff0aa5 0x6fc4c84247848e) (w 0x265c3ff4c65893e 0xbe4184869098cf 0x31ae14882a898d3 0x31b61cc841307ad)) (q (w 0xbf415282230705 0xbf413688c898df 0x10dc53d8ade98e3 0xcec579896501f2) (w 0x2b7e30c8b4494f7 0x7fa639c4e30aa5 0x6cc0024c7584de 0x1615b8045051e))) (q (q (w 0x3e413882650cf5 0x1b0c57980d512ca 0x196c0684c778d56 0x2582313c2d30c4e) (w 0x2f3232dc3490396 0x177424c851907fa 0x2ecc61a8c3e98f3 0x30fe5e586d8986b)) (q (w 0x225263dc3f50921 0x2346018802d11a2 0x31f613882750ebd 0xa1463e89fd0fe1) (w 0x18ca63fc1710332 0xfe402c4c81819a 0x1ac1da81e509a6 0xfe62d487870e42)))) (q (q (q (w 0x7942698549062d 0x27a402584a3165a 0x4ac61f85a9002e 0x162456383f90322) (w 0x12e39a841f0b1a 0x1f4401689130f0d 0x12e563845f0096 0x1c8418bc2ff161d)) (q (w 0xc5c40d43f98df6 0x2f7c5d543178f1a 0x61c0b887a90eb6 0x4ac03a8bf48e43) (w 0xa9c0118c769757 0x1a7c1478595161e 0x2f7e3558af301e2 0x2207cc0f914b5))) (q (q (w 0x2a3415d85ef087a 0x223431983430b82 0x2614780f91146 0x186c21ec45f16f5) (w 0x296e3498a90911b 0x2a4606680cf0c65 0x31a25fac03b0d59 0xb6c4194a919522)) (q (w 0x31a627e860a987f 0x31de16d82d50ff5 0x2cda641c0d70ded 0xbfc3c04b3789d6) (w 0x85c1b54c85901e 0x14242da4c878426 0x6bc10787cc9913 0x322e2c48428841f))))) (q (q (q (q (w 0x10be2578a6f085d 0xc4418d827b0a89 0xc46227884e84f7 0x87a18dc35b1655) (w 0x17140dd82790eaa 0x6ee28085230b0e 0x9e622f8bf71126 0x117c2a2c19b16f5)) (q (w 0x224445983268b8b 0x123c0c883eb05d2 0x134a3aac47b16f6 0x15240f18c8d8776) (w 0x15265c78c4e83c7 0x69a420c5891081 0x15fc6284b8f84de 0x2dde22f8b76989f))) (q (q (w 0x17942f084a31081 0x117c2f08c4f08be 0x212426d88449083 0x13643f64a9b9536) (w 0x313e54d87f10fd2 0x20b441284d91051 0x324620588e2991f 0x9a600c47b1801)) (q (w 0x31d213ec21304fa 0x107c56a4c7580c2 0x324e3e8842b0256 0x324a64ac0a3004d) (w 0x1194453c7d1114e 0xc6418e4c9381c2 0x26f4171834e8633 0x16dc53f42e395ba)))) (q (q (q (w 0xd3e64585e0863b 0x1ad22f0c1d31855 0xc744fd42118422 0x1c7c39788a3137a) (w 0xe64217431d8e6e 0x30cc2c385890a1e 0x12cc4fd85190bba 0x75431b442f8b5a)) (q (w 0x2f0c0fc80cd019e 0xf7c1ec81f70366 0x14b44fd85bf0aae 0x228c39d869f0d0e) (w 0x16bc39b871f0e5e 0x29e443646b58b2a 0x2eb65d6886694ff 0xe0a13ec0a104f9))) (q (q (w 0xb8a181c30304ce 0x228c6158add0482 0x2f0e070843085c7 0x213c3c9839908ca) (w 0x322e2c684ae9867 0xa14637825f0d59 0x32c01d859505fe 0x54c21886f7100e)) (q (w 0x2cfc1cc82d30fa2 0x79402c4c6f90ce 0x1e340be8c9280b3 0xab2649c7a90fa6) (w 0x16fa0a6c14d0296 0x38c6414c978a5a 0x326601186269907 0xf5a649cc931091)))))) (q (q (q (q (q (w 0x326e1cc80810a0e 0x18ea078c0f116dd 0x3845744b6f8666 0x15dc21d84b8993b) (w 0x327e04e86f48877 0x2cfc1cc8c2307a5 0x31740d48c650102 0x2045918c9a9847)) (q (w 0x13542a48b238732 0x219426e884e9943 0x200c26e87fe9947 0x329e2278824994b) (w 0x225a654c44f0ffd 0x117c4468523024e 0x62c3f248978c36 0x170413582108317))) (q (q (w 0x26f418e82e3039e 0x84639788a31856 0x117c45b889d0ea9 0x30ae2e28ca685c7) (w 0x329a655c44f1089 0x24c2615cc2b0c3a 0x170c45b8c7905e6 0x88461d493184e2)) (q (w 0x10bc4fd82b30b7e 0x1c7c498884f0a5a 0x1cbc39b86c31146 0x9c42ca85af0e76) (w 0x113c3f488490ffe 0x117c57185cb05a6 0x1e8a217cc2b112e 0x213c0b8818713f2)))) (q (q (q (w 0xbcc190875516f6 0xdc422f80e50b3e 0x113c3f4884904e2 0x10be6158897085e) (w 0x3a2498c0e31649 0xacc3d183fd030e 0x1cdc451871f173a 0x3a6296845f0e5e)) (q (w 0x245c4518c030971 0x27e62b6856b0a5a 0x27ec28c8b730bc5 0x16242c689f90e32) (w 0x16bc2ca87ff1166 0x213c138845f01d2 0x182422787e91092 0x225c2878ae3085e))) (q (q (w 0x3a66558c2b0b5a 0x10be22f861d0a89 0xb0c3fb833115b9 0x1f8c23386091146) (w 0x1264397805500ae 0x16bc1e882ad0922 0x165403582ff18fe 0x6c06584070efa)) (q (w 0x2f0c3f085830b1e 0x54c4cb8ae9167e 0x1f4421787e50732 0x225c3f887b3142e) (w 0x2e425b9c0e908be 0x2dd42ab4b918af2 0x14b439b871f063a 0x2dd6217882c863b))))) (q (q (q (q (w 0x20ca171c5c505c5 0x28f418e45c58a8a 0x245c15282a90af2 0x16bc39d872f0d3e) (w 0x1c6251ec52d0b2a 0xc744fd85af13f2 0xf841ed8024863b 0x170405f86b700c6)) (q (w 0x7540f881f50aea 0x17845b389bd0422 0xff4247846714fe 0x228c38f85bf0aa6) (w 0x1ce439b8687122e 0xb4c39d87310e5e 0xc74131826b0a5a 0xe8409283d0804b))) (q (q (w 0x26f43a887030972 0xff4247849908ce 0x15b44fc87190aa6 0xc6401285af0ad6) (w 0xb8c2e2852d147a 0xd3c2ee82f30a32 0x16241cc8a170782 0x117c57480cb132e)) (q (w 0x2ed43b2402596ea 0xf4412e827300a2 0x1e0c03584070d6a 0x54c5e186db0ff6) (w 0x18745e0882b0fa2 0x172c1698b75004a 0x265c20f8399142e 0x31fc3c6402588be)))) (q (q (q (w 0x18e4748bc316f6 0xd3c11b83710ea9 0x265c2c485dd0732 0x31fc24c40bf88be) (w 0x2fc20388b11866 0xf040318271063a 0x941cc8ae9142e 0x177428c889716e6)) (q (w 0x117c07489970b12 0x30d41bb898880c7 0x228c2338c6f0552 0x1cbc24886c30d3e) (w 0x101c17f8c7f0e76 0x1bdc3c685af0076 0x21cc3e88bc30b2a 0x107c1cc886711d2))) (q (q (w 0xb4c57480cb132e 0xaa45c886ac817f 0x1bd417f803b06f6 0xb4c1e087d11866) (w 0x8bc53741259766 0x27ec28c84af0bc6 0x245c38f8bad024a 0x1cbc39b86c30d3e)) (q (w 0xa8c2ca85af0e76 0x9c40658399142e 0x1c4c0358a52824b 0x107c1cc87d102a6) (w 0x4940a9c45f132e 0x16245748a17017e 0x117c4cb841f0b1a 0x2dcc0318609004a)))))))))) (q (q (w 0xb0a012c0e9112e 0x15c3d3881717b6 0xf440ba82ad00aa 0x1ac203828505fe) (w 0x54c5e1801b0f16 0x160c1cc87cd0fa2 0x265c20f858d0b1e 0x9c422f8ae90196)) (w 0x1fb442f842f1052 0x225c07480251852 0x4b 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,421967749017621098016838501415330152333316),(4,309071608233921923618160052616493259210473781279735812),(5,124836238139507920731783218),(6,1805979735667294212),(7,963870386419851397),(10,999887088878059655),(15,10920940888539839766533),(18,1139537160837210199),(19,62870636648581770155008142),(33,129659876868988179732037639),(34,1491011),(35,122060220211335),(37,5132021613337020294868688855171100),(44,69822771817639228533178503),(57,936859236700397701),(70,108313439240333),(79,7674638256168252801159),(99,116010960257179),(105,8191345248616664244371),(106,11806488200064943972400),(111,14765711561),(119,1157564204535644212),(120,14647106643980540108804),(124,11437373169107428777991),(135,118210789040275),(136,118210990170247),(138,968389382095954055),(139,7896021713497137275014),(151,9297839136966555172918),(152,389300641935207681905832873525591345864708),(153,262466260354250703736790032411),(157,14765711541),(166,36573843384974869593858077),(167,11806335077677747380245),(169,16980189236),(173,103670074928323276749135894),(177,86441664369572614550798343),(178,2150098845719631841347876782391300),(179,128107198849172),(185,9372081014208897974367),(197,756693252379574302),(207,626473225859519980254772060317),(208,3911169165218134999084),(209,1148557009375518910),(210,17114734812),(211,26296534901074886576562205),(219,1315075283132653572),(220,1315079681447600132),(221,9445872514449899069602),(227,810742502202318980),(237,10847144917140509089798),(238,262474118076966323544475885574),(239,13245334269153927553118),(241,1108012517094187143),(243,819750800968704134),(244,1035923583082487942),(245,1035927981128999046),(246,1035927981531652230),(251,4575283472122476249132),(253,11363757363134139375652),(260,945899833727092297571810943031),(261,51177630760661017107759202681168740358),(262,1693422187489140777),(263,1148554810351706214),(269,42540468506038255009589655972930109596),(278,1017921279804940452),(285,72844422252359552084639760),(286,108210298305266000844955695),(289,1396146124410445839),(290,14093884496541143916583),(291,45199228305369574268095242958748581894),(293,128452426897000134244352014),(298,609136625549358428175966994566),(299,51509329287318229683920250671667920900),(304,61151302975540655438338051547618222121),(308,14020088509751603462195),(316,1153060609002381424),(317,633901773564598933445877932194),(318,72845455265533977341165713),(319,1747420847360221188),(320,19647332235249081641205782),(321,72845455256526777146785932),(322,36573843258872980180303901),(332,37783212016539602115731488),(333,77075699505508196780597405),(335,1071984270166769830),(338,1387141674136010772),(342,4464580473187998277652),(343,136905774579798),(344,1148557009979580604),(345,111225344864159681416273961),(352,128150822743997068924469279),(359,138554573168829),(361,67),(364,1108003719121903763),(369,17181958397),(370,130870721258093759498174490),(371,5152281742740121750094793346826382),(372,140754602827966),(373,105013830705298),(374,15938558905564990767164),(375,1108009767241474203),(376,14429691997),(385,11806208965891655467037),(392,1144024264971591767),(393,14020088513050138124341),(394,1139514621721690274),(395,6247576424155452194721461730451476),(397,1153061708514205855),(402,5152281742740121736583994464714894),(403,7084410015749225414812),(404,9298023808193998979227),(405,1135012671898681500),(407,287228385538451353318900097044),(424,16712081623),(425,869299742987010207),(426,1148524020670759074),(427,3416349),(430,860288145685758111),(431,1148522920622260386),(432,1148522919883980959),(436,1148555360443162783),(441,1035937876733272169),(453,1157531217173840008),(455,75264155684704446714396840),(456,2150190460838805019490860472279079),(462,131406069547158),(468,1468229558448218118),(482,911158025127196106314228301833),(490,140752388227265),(492,1837526928123854914),(494,933444573054567718107344601165),(508,51178969622548548704590263383719583764),(524,15385147558008279416877),(525,1148557009711120606),(529,886458763938104537795170590758),(535,2072769),(541,108202919607636519708975187),(542,17181941920),(543,130869725246509817381969958),(547,122060220711062),(550,122060220735638),(554,108202919607636519910301769),(565,122407650373614628820762655),(569,2150170653798176430891213466746924),(586,1153043564357484701),(590,1144032512986611838),(594,3121529),(608,140753663410321),(610,16980304020),(611,122060556263584),(614,1396163716931960851),(616,1648386740300070951),(634,1085494517279801540),(635,1148557009912447198),(636,38385793119740276307787798),(645,132504641650857),(650,69517404073944176476626992),(655,33853944816841031409844268),(656,1639378441399271468),(658,9445818464105330507949),(666,1648379043718676526),(667,8781695141208057847974),(668,38085258972482822010683436),(671,1153054011597586608),(673,633902378211998707192077582498),(674,17181671617),(676,1080990367828877417),(677,720658413684662405),(682,111225344855152483704897583),(689,210564597842024),(692,314474553374930038865783070751),(697,1720444882952806462),(702,14765162643),(709,1130507972356915350),(719,140754468438164),(735,1720444884026613847),(752,1022576860013929463193736241193),(754,140754468831420),(756,138546787041332),(757,2576145825245690521095919175458845),(765,1153061709319946430),(767,1153061708313116862),(768,105015844151461),(771,11437553330685045162015),(773,140204444623080),(775,905316444572663956),(787,126112335646474244),(788,3481897),(789,1769950938648330244),(790,1787965337157812228),(791,4503148070054836992469201363058833),(792,1751958533056086060),(793,1823994134176776196),(794,3318039),(795,1842008532686258180),(796,7748447747163028619411),(797,1769972931565568044),(798,126035128903311657187844116),(799,12655038443398636167190),(800,9150202127933975830577),(801,279807093712908628154984661040),(802,2576128491667288936085707345477676),(803,124826092160020613624643610),(804,1319612968828518444),(805,1139547611097530583),(808,3318031),(810,3481873),(811,3514641),(812,126035017979635242799349786),(813,11437553313092724973609),(814,3318037),(816,3252503),(818,4295393320),(819,172884213875445638383925584918761343156265),(820,3383583),(821,3514655),(822,11363757332347545362452),(823,3318049),(825,3252517),(828,98967322140813),(829,252559716987521837668862312452),(832,3449129),(833,11437373174605322436639),(835,3547433),(836,1751958535203815490),(837,1769972933713297474),(838,1783483730447679532),(839,1806001730732261442),(840,1819512527466643500),(841,1842030525603495980),(842,1824016129241743426),(845,14765162629),(847,3547445),(848,11474343214599618478088),(850,3137847),(853,3547447),(855,2150190453584585897409895756611588),(856,15385134060406556999730),(857,11806488200064943783967),(859,32039854976030800305569836),(865,3547457),(866,15237582629113283747895),(868,609138741206458775315741474950),(869,3449161),(870,3481929),(871,16174997705),(872,93091568047714663261249556),(873,124804368744580),(874,1783483732595408962),(875,756685010740740136),(876,900800198816596040),(877,864771401797632064),(880,1134987379439861884),(881,3383639),(882,16846127252),(883,103669226418631032005124134),(884,3514711),(885,7748766872050630666602952947908646),(887,3911128627874894463004),(889,419247152002633912475140212974032112369668),(890,1143994578694602878),(891,1080944183911415920),(892,963850593599782998),(893,819735405523927094),(894,1035908187637710950),(895,77380661434359816989802658),(896,4237560836368527143661732119190180075340447750),(897,3449191),(898,3481959),(900,1153054009248260256),(901,117653515976744),(902,136900472389672),(905,810728206269186100),(907,2576153250165031468994611160285204),(910,279807698323500495343442067494),(911,3481969),(912,72541489573462218836975646),(914,15237560107816880586802),(915,114855184725738376880095292),(916,36574286156377732552196128),(917,108202698242201285311119367),(918,314473344264642967556124311583),(921,38388007003782237251141692),(922,16980263060),(926,132506654941319),(927,1139521217516175494),(929,16174882952),(930,1134992872366907445),(933,77380587629366378151444648),(934,1724914395572043808),(938,9445881504603435409580),(940,10804756496),(941,10804772880),(942,51177630760659505729110241412768743430),(947,13208440776058102145091),(956,136905774579814),(970,13208364209916566986790),(976,9408965499556786864287),(984,38387896273748508990152742),(986,4686022490505305563183),(988,8744747577974843482260),(989,999917325514866823),(990,8560329705974398263431),(991,16174882949),(993,63478060952964682481458105456945250364),(995,77078245444448234050519202),(997,19647258425752038611853334),(1002,140203907670182),(1004,9076870068535266394247),(1006,36574286156376082949226518),(1032,1004413231111372936),(1050,9408663734191356371094),(1052,9335137995815587840168),(1055,140204713058524),(1056,140754468937916),(1077,14020660472952130461788),(1085,11806208974138932191261),(1086,626473226892776309469433274421),(1087,1720444885033271358),(1088,14093884498192558907423),(1089,6383316631413488566420),(1090,140202162667718),(1091,886458763716739087168616841238),(1092,3383607),(1093,3416445),(1094,16980517024),(1095,14093884496544566927422),(1096,1153061708313116883),(1097,1153060609606951132),(1098,66496823748563254385983628),(1099,2072817),(1100,1396149973036736534),(1101,11437373172956055117855),(1102,1153061709319733421),(1103,140202162667670),(1104,140202162667679),(1105,3383679),(1106,314474553190408551085539557407),(1107,8117472705028484751508),(1108,14430052502),(1109,115462211281029),(1110,8053588008),(1111,141303955292224),(1112,139647976980532),(1113,14765670581),(1114,3121473),(1115,140204712886460),(1116,1580821749363736642),(1117,8053489704),(1118,87421241950344),(1119,140204713124072),(1120,111225640025578959729721392),(1121,2548021),(1122,11437445230550093045801),(1123,12952453160),(1124,314471831225602389870454898708),(1125,1040449725517078678),(1126,1108003719927292054),(1127,1711506404651393084),(1128,544753163634412334682140196997),(1129,1724914395571945504),(1130,2629943),(1131,85769960357916),(1132,9999646748),(1133,85766202261532),(1134,14093884498193834369086),(1135,11363739315200122454036),(1136,92368976379944),(1137,140751448309919),(1138,136349442048052),(1139,1153060609002799292),(1141,140752387833937),(1142,3088693),(1143,14765711508),(1144,17114833132),(1145,716158662482231432),(1146,16979828883),(1147,756693250768879644),(1148,3624304680),(1149,37783101318059661904527406),(1150,3416373),(1151,1116972980930379896),(1152,7181090856),(1153,11342381110),(1154,98966851551284),(1155,117658549403712),(1156,3449209),(1157,3088705),(1158,299616552193046385068060434461),(1159,299616552525263421529548652561),(1160,140754468716703),(1161,86321730322568),(1162,118210788843670),(1163,3383655),(1164,140751448309853),(1165,17114833084),(1166,140754602819743),(1167,140751448629408),(1168,314474553079777614144353992736),(1169,711649014467035166),(1170,118207634505758),(1171,83021986971678),(1172,19647332235249081842450464),(1173,140754468946108),(1174,14094508180),(1175,905310946343420049),(1176,8560239617486827618453),(1177,14094073989),(1178,2576175539735826751410799137669158),(1179,16710549556),(1180,11437553318590417354790),(1181,89464975227449398050234376),(1182,38385793119740276106379296),(1183,314474553190408538990710325280),(1184,2353017023687608002572683399430152),(1185,10957658747848140128288),(1186,968384434092408967),(1187,13355974813),(1188,127558517072036),(1189,1652879343401664578),(1190,277332120402588647808542720046),(1191,544750443661998666759114227858),(1192,129757943185445),(1193,9445881522749001547998),(1194,38387896201690914952200230),(1195,9445881521099197178046),(1196,1135039063063806148),(1197,14130777986341454708796),(1198,1135039063063806085),(1199,11363716799950899028004),(1200,1396149973036736550),(1201,14020097521899533074524),(1202,11437553318590417379366),(1203,8707908162161353261224),(1204,14020097521899197399100),(1205,1396198901304148006),(1206,314474552304843223513463832608),(1207,6973540362734121967669),(1208,287221736446443471758726266900),(1209,9445818464106941382829),(1210,1148555905367113890),(1211,37783433354935644281241632),(1212,114852565098911132782436397),(1213,63478344428853673977795467738436042801),(1214,33853944816848729199362092),(1215,314470925970277392872976605222),(1216,14020592970635370512500),(1217,314473344264642967556124303389),(1218,13909417040410885677094),(1219,1116980128896811128),(1221,16980304005),(1222,1396146124611698710),(1223,14093623317),(1224,127558516768901),(1225,8855148793948214386743),(1226,8523395679379461947524),(1227,14765670601),(1228,824246153520529555),(1229,9408947493956987871391),(1230,7674566190327676371077),(1231,5131994375935777747448446611333268),(1232,8892267485169968095374),(1233,9297807599670038765609),(1234,138555176222760),(1235,11437274089915827929119),(1236,287221736446443471758726299680),(1237,135254830145686),(1238,14020088513050473570349),(1239,7084252354570109820981),(1240,549702808282049995722986807438),(1241,14093884498192089227295),(1242,49186425787276915460773513363131277320),(1243,118211459932317),(1244,139654687866932),(1245,14430011540),(1246,14093884496544566927454),(1247,3137895),(1248,136904701427878),(1249,135254360342726),(1250,2150190453584401461496005454520324),(1251,66497856833789775383339156),(1252,13208337187767704928294),(1253,933445176853336168330711982121),(1254,100616186814596),(1255,12618018854463328534550),(1256,14093884498192089145375),(1257,108203546882508916916019270),(1258,140751448309855),(1259,122607626518558),(1260,129757540024453),(1261,140753663410336),(1262,1153039716066787487),(1263,140753663352992),(1264,1035937873579024425),(1265,283148163548245416895346518546648470175876),(1266,1116993323036344440),(1267,1153060609606951100),(1268,9076843046387410083975),(1269,13490094227),(1270,8781690634858913120422),(1271,14430011573),(1272,15503909023),(1273,9372026932528314458153),(1274,257522661627091298389806432294),(1275,38387453479834795660148768),(1277,111225861422538290866479152),(1278,1080943079768596521),(1279,9408924972108614082722),(1280,9298239956233342033961),(1281,11437373174605322534943),(1282,140752253083681),(1283,1108016365787996358),(1284,115458654150789),(1285,8855301925678172479529),(1286,140748226551901),(1287,1720444885033402430),(1288,9297978754048064987190),(1289,9298194926832661831741),(1290,9298059818841827450941),(1291,1080956277666685031),(1292,38388006850631808615448607),(1293,1135039063063847113),(1294,933445176853336177676560818217),(1295,1080973869852729385),(1296,9297978755151536250903),(1297,999920077515251869),(1298,4686035992508094652447),(1299,14093884496544566616111),(1300,11437553330685045284895),(1301,14020097521899197530172),(1302,36574286156377732686512160),(1303,314474553079777614694311190581),(1304,314473344264642967556929617951),(1305,92368977051688),(1306,8855473082259450224692),(1307,1144014365272825887),(1308,810733703222796349),(1309,140753663410396),(1311,990891434696556676),(1312,287228385649131817761157406740),(1313,1153060608666992797),(1314,2576123542324171682469133957726216),(1315,11806425149670160670752),(1316,93091568025196665124528169),(1317,314474553079777614144354091056),(1318,1396163717401862163),(1319,129757540286501),(1320,108202698242201285109932073),(1322,17114521801),(1323,14094708658021262041135),(1324,11437553318590417354774),(1325,33854018603831619899211820),(1326,108203546837467972772839494),(1327,1720444882952609823),(1328,1657386792460812368),(1329,1711436585663029340),(1330,14020088509750529499195),(1331,1892567),(1332,1720444884831576111),(1333,127008492937417),(1334,9408979023553701462238),(1336,11437229051170506792998),(1337,77681601346915056227614860),(1338,13208337187768711176199),(1339,77380661380308928101482672),(1340,210015244607582),(1341,4259864304158117591572888042621919925507555368),(1342,14429888669),(1344,11806488233050628382752),(1345,108312969494662),(1346,138550612820022),(1347,127008023060630),(1348,118207567093831),(1349,118203875909655),(1350,1720444884026376251),(1351,631424986976067842368691495062),(1352,262463237855265752723526688774),(1353,1720444884026400827),(1354,11843278096073809510408),(1355,257511175503540295367743766536),(1356,122060556279953),(1357,1080990367828746281),(1358,15237582613718174720022),(1359,1860056473280430142),(1360,17613609726801645310645872814238875652),(1361,122060219670551),(1362,314474553190408538990576066592),(1363,11806425149670295044137),(1364,2941239),(1365,115461875736723),(1366,14093884498193834369118),(1367,93699942342885263777652774),(1368,140203907670214),(1369,1720444885033402462),(1370,11437445232199360462895),(1371,11437445226701466550279),(1372,7674638256168252850309),(1373,17114341535),(1374,140752388169888),(1375,17181515935),(1376,226507516444776),(1377,4686036011203080994878),(1378,139105000104156),(1379,16980148372),(1380,11806479219254303899693),(1381,1153061709118619847),(1382,140754602918048),(1383,135254360342687),(1384,127558516547717),(1385,7342560826347343609896),(1386,905312595342336132),(1387,135254360342678),(1388,262474118076930293647676858374),(1389,136903627292819),(1390,14093884491596093440062),(1391,16980582631),(1392,1085495068713197741),(1393,1080973873006977129),(1394,132506990731428),(1395,135254360244374),(1396,14765596820),(1397,1153054010657808544),(1398,14905541226988472623148),(1399,1126035162276708530),(1400,14765670533),(1401,11437553318590417379350),(1402,111225344864159680946511889),(1403,1153061708312854687),(1404,8191295725513504710806),(1405,140754200477897),(1406,38388006967726499579748405),(1407,120959769223301),(1408,9408947490108965699750),(1409,9445881521099398504670),(1410,1148545463832297673),(1411,17114521759),(1412,14430052500),(1413,122060555944017),(1414,120960709091488),(1415,11363739317949035880468),(1416,140754603065534),(1417,7748766872050630666602952947974206),(1418,140754603090110),(1419,1153025968950206614),(1420,1720477),(1421,1040449725517054102),(1422,945894393560867997995703517246),(1423,14094508169),(1424,120956212289669),(1425,15570903209),(1426,8560239617486827618436),(1427,127556839309448),(1428,114855369193179113975611452),(1429,1153061708514181279),(1430,1139548160517439645),(1431,140752387834001),(1432,140204444623049),(1433,14899929271),(1434,14765236357),(1435,8892393620046341374120),(1436,140754200355017),(1437,136903627784342),(1438,1085495067035598984),(1439,1646739),(1440,19647332235249081641074710),(1441,11806208975237504303121),(1442,17181909223),(1443,14093884498192558989367),(1444,16980263069),(1445,299612923976687449788758859793),(1446,17114800360),(1447,17114800359),(1448,16510541974),(1449,1108007568553951367),(1450,135254360342663),(1451,16510541959),(1452,16980304029),(1453,14899929223),(1454,136904097587335),(1455,13208422760010325221414),(1456,136903627784327),(1457,9335174033410109112488),(1458,9187523510829668032647),(1459,945894393560867997995703713830),(1460,1761463),(1461,136905708413160),(1462,136905372795095),(1463,118780872779649556926545964),(1464,1153061707104641181),(1467,140754468937876),(1468,119687567144360528807575596),(1469,17181671584),(1470,140754602426525),(1471,905312595342336134),(1472,1646727),(1473,138554573168781),(1474,623994323687819662659058466949),(1475,87970862522377),(1476,8191295709020763144342),(1477,89464680084053315413131272),(1478,1396180210076278806),(1479,215421213909605466986906886161),(1481,77380587633858430155210914),(1482,716158662347915399),(1483,1121528811856060449),(1484,14020088513049064284205),(1485,8782570580117619737042018246213673),(1486,115457101755155196991250463),(1487,136904097587350),(1488,111225344855152482161532945),(1489,108202698242201286250930214),(1490,11363487112520337170452),(1491,9298064316948259307644),(1492,309521584107501446457467330589),(1493,74959636536262336344899704),(1495,11806208975238779363357),(1496,314470925933311831188131192863),(1497,11363487112520941248532),(1499,1085464276951482504),(1500,89464532510089730620424200),(1501,132504641650884),(1502,14093884491595489198127),(1503,16980304053),(1504,141304223744064),(1506,124826092403235885767155765),(1507,1400689311288770622),(1508,108202919607636518030991401),(1509,1139537712808100008),(1510,111225344855152482161532969),(1511,1134994527406293116),(1512,14905446628856175190060),(1513,940927521757207821935511511076),(1514,3568538478916091037698768639644746277009375238),(1515,14905446628856040955950),(1516,6198808639032118452264),(1518,111225344837137533896097839),(1519,589390163455949871579596216163832078721077),(1520,8191075032088662097983),(1521,14093884496544566591535),(1522,14093884491596093481022),(1523,93091568245876895357747245),(1524,115464222261428487545389103),(1525,9076843046387410591910),(1526,623994323909180582197724250245),(1527,314474553079782138635239276582),(1528,8191142590481790394518),(1529,1153054010523254929),(1530,419250309122047034703644909542538930888724),(1531,139099563647088),(1532,120959769247903),(1533,87421308928054),(1534,9298240004618699767972),(1535,108203030288100962167349295),(1536,17114833127),(1538,589388334651804284785403324724320158236678),(1539,1144001726661034110),(1540,9445881516149381136557),(1541,1153061707239112864),(1542,89464680079540369936924708),(1543,11437373174605322559519),(1544,900820540922560584),(1545,17614360195764928077432756408097587204),(1546,6247705149968904236928393518678020),(1547,1148557004878659741),(1548,115457101755155197461012511),(1549,864778549764063296),(1550,419247152002633912475140212972383449022470),(1551,9150296695277598728215),(1552,74357498236005667501695111),(1553,127558852616361),(1554,9372026945722454581353),(1555,8855247895680609230900),(1556,8855473075661977755750),(1558,1108013067185963174),(1559,71635791567149200395419796),(1560,9371810785588483047597),(1563,314470925933343354736255344681),(1564,231997675199934759797019894270635839692972843073683462),(1566,140752254009501),(1567,139654687866944),(1568,89464347903039054343880711),(1569,9076843046387410321543),(1570,108313439338637),(1571,7261417109033268289162141384499241),(1572,8855473082259047522356),(1573,11437661439067005837365),(1574,1080956828496298056),(1575,1080990367829262441),(1576,139104933036264),(1577,122060555944081),(1578,120959433744517),(1579,76473081297127651486007324),(1580,8191210140627843072145),(1581,855771900802154641),(1582,15503794340),(1583,13577312602188096577573),(1584,1108012517094465702),(1585,111225344864161882050240585),(1586,127558852354181),(1587,990907378822610996),(1588,17114800369),(1589,11363716799951167463444),(1590,127556838891656),(1592,314471832996512338944708681748),(1593,111225640025578960065265737),(1594,89464347903048400192700433),(1595,16710631476),(1597,131406405173408),(1598,756683909819277361),(1600,122406174444905658178387972),(1601,131951395651696),(1602,7084369465202650300469),(1603,864796144030818462),(1604,1153058410315260105),(1605,129756533653668),(1606,9076870067985174544519),(1607,8855473093258928529472),(1608,140753662902431),(1609,9335133426785085276188),(1610,62870636648581770356424849),(1611,14093884491596093415511),(1612,166648580784930822),(1613,13960290473),(1614,14765596829),(1615,76772656267749662018011262),(1616,1080990365748502633),(1617,9371981927318366920809),(1618,8486403092796035375156),(1619,900825486711251008),(1620,900818889641484340),(1621,1035937873578999895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539998,get4 s2539998 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539998 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ada031c2ff175d 0x2f44346863301e2 0x32c18b40bf8666 0x3134649812b0286) (w 0x1c84075843715ba 0x1a7c451889b15e6 0x16bc39d872f0d56 0xcec22782b70b2a)) (q (w 0x11bc07b8a9c81d3 0x7563b3883a824b 0x20ca0f8c54d04f1 0x2f0417181f585ae) (w 0x9e62838b228423 0x1d52171c3ff08d5 0x149c22f88b70c12 0x9e4188431791e2))) (q (q (w 0x941088371062e 0x113c16b88248423 0x7c218cc02504f2 0xb2440941f18c36) (w 0x9e422780e9063b 0x940f883190422 0x8460f88ca081d3 0x1ffa18ccbe508a9)) (q (w 0x228c18c434f85a2 0xd3a18cc52d122e 0x8440748279089e 0xa4410540e9804a) (w 0xbf45f389fa8417 0x9e4655421184da 0x189a012c0e9004a 0x129c15a40e98176)))) (q (q (q (w 0xc5213cc5e304db 0x276218ac01b03c6 0x16c4da4377838a 0xf6e39a812b0b1e) (w 0x38c5d98bf50db1 0x4141ed80cb01ae 0xcf419f85a90f46 0xdec40981710662)) (q (w 0xb4c2598bdf0706 0x9c434386c3108e 0x213c3f48849104a 0x1cec34f842f062e) (w 0x1ffc2ca8ae30b5e 0x113c012845f1072 0xb7c608804a87b7 0xbfc62b80e1166a))) (q (q (w 0x1ffc217882507b6 0x113c22f80250b5a 0xe7c18a82788097 0x16242c7841f158e) (w 0x12c45980e50b06 0x9424f844f0f8a 0x784621404b88be 0x1cd42c1841f0036)) (q (w 0x7862788c65093e 0x2c3c3ab88c314f5 0xc742ca8bdf18e2 0x32c070878705fe) (w 0x209418b884f03c2 0x1f141a7884905ae 0x12cc169844f108e 0x12c01281f103de))))) (q (q (q (q (w 0x13bc6118bca8097 0x12a012c04b004a 0x9601282a302a6 0x1f8a025c1250d71) (w 0x133a0a9c7f70676 0x24ca0f0c3b109f6 0x43444f4279883a 0x21b44298819083a)) (q (w 0xc7625285ae862b 0x211a1a7c41d0889 0x137c274885d1196 0x29e43a889090b5e) (w 0x165420e844908ce 0x16ac1628901100a 0x20641658869021a 0xf8627e864a87b7))) (q (q (w 0x26aa1ffc53d140d 0x13b426441138226 0x214c1ed8314894b 0xf6e47d85d0862b) (w 0x72415c856f052a 0x200c295849f0996 0x223c2f68be308da 0x203440385b9168e)) (q (w 0x222c19c860d0c3e 0x1ae435d88891146 0x2fc2267c30710f6 0x15c15f81e701d6) (w 0x127c26484cb0392 0x2d1c2f684670a56 0x200c35c88891146 0xcec1388a4b06f6)))) (q (q (q (w 0x61c40688070b72 0x133c3cd860d0c3e 0x202c3f08937060e 0x16c4169877f0ff6) (w 0xb2c2d982dd05b6 0x72c55044cf85aa 0x52432382b909f7 0x1ae444482d30ba6)) (q (w 0xa9c0da81b31116 0xa3c2cb82a9019a 0x9c41bd86bb11fa 0x16f427d89608a0f) (w 0x222416980cd0a0e 0x6d40d982a90d72 0x23f41478597054e 0x141e138837b0d76))) (q (q (w 0x12ac2dc85190625 0x1e2c306849f0f26 0xa9c46781b10a0e 0x23f414785b30b2e) (w 0x222446286bb1116 0x1d14138837b0d72 0x154e5f589c08a0f 0x183443c89650392)) (q (w 0x16c42838863093e 0x1ae444488c50b66 0x133c3a2827106f6 0x1b5422c86268a0f) (w 0x1e4a2e2c2d30c5a 0x187c3c645dd8c1a 0x1ab630f88708c4f 0x24f432381b309f5)))))) (q (q (q (q (q (w 0x53c0a586b91352 0x33c066828f0292 0x1a7c1728c38829f 0x1d240a281d10d56) (w 0x53c4b48aa5126a 0x16e42cb828f019a 0x51c32386b6828b 0x25a4189845307c6)) (q (w 0x99c4518749168e 0x232434c869f04be 0x16e40a289710552 0x183430f886710e6) (w 0x189c3568597051e 0x133c3a282d30a0e 0x17b42a78312828b 0x1a6434f88a30e92))) (q (q (w 0x165c14782a91192 0x127c4a841478b72 0xc4c0a585191352 0x53e2dc859712d2) (w 0x25945f1803f0cf5 0x1d0435588a315e6 0x334067814f0e92 0x16e451787ed028e)) (q (w 0x183430f87f70fe2 0xb4c0a287f50efa 0xa3c3a285b305ba 0x2d340a94145899e) (w 0x1a7c00282a6829f 0x176212fc28f0d56 0x1aec28e83030296 0xa9c31988fd17a2)))) (q (q (q (w 0x1d24147800501f2 0x165c06680cf04be 0x5ba133c3370666 0x189e223850787e6) (w 0x23ea323c5b31699 0xb4c2e986ad8b76 0x23ea35ac8730b2e 0x21cc169872188b2)) (q (w 0x216c2c68ace8e73 0xaa40d882670956 0x1d24355869f054e 0xb4c28c87390d6a) (w 0x21b41998337051e 0x21cc2cb83390f5e 0x11e45cf46b58676 0x99c39cc85b020e))) (q (q (w 0xb4c355869f0552 0xcec3d7886d051e 0x1ada133c5970672 0x21b416982a70366) (w 0x24c421447558b2e 0x11f462947658862 0xe0c0bc87750ecf 0x11643aa88fd0d76)) (q (w 0x1d242ec845708b6 0x21cc13886b504ce 0x1ebc30f8597030e 0x17740a7864710f2) (w 0xcec19c83370666 0xb742d8828f028a 0x133c3a282cb0b66 0x11f457c8490828b))))) (q (q (q (q (w 0x259c1098c30829f 0x222c24f83130a32 0xdec52586bb102e 0x9c441085b90662) (w 0x61c0a742678fc6 0x16c41cf8bfa8b63 0x2e0c25845b18eca 0x2fec058839f005e)) (q (w 0x1d8c62d80a30246 0x1d24361838302f2 0x16c422b848d12d2 0x165c3c08745030e) (w 0x1f8c40f881b04e2 0x35c5b286fa891b 0x115c477849f01c6 0x292c49f8815102e))) (q (q (w 0x1e740ba8a371432 0x206c1388267091a 0x165c306861f1042 0x5143f18781103e) (w 0xb2c2d982dd05b6 0x516267874505aa 0x12ec0d8849b0955 0x99e314870503f2)) (q (w 0x79a246c7431099 0x12c626584c900ae 0x209a264c2ff1461 0x5e45a545b1804a) (w 0x6b40d785908bbb 0x12ac11889668c8f 0x1d5623a8abc8d6b 0x2cba20dc5a30835)))) (q (q (q (w 0x15bc13447d188ea 0x17542b585d884d3 0x20e628e875c8bab 0x24fc1be88d51719) (w 0x2f44140483b8676 0x28e43a2880a8503 0x127c25248678e52 0x31dc40444a58b36)) (q (w 0x1d8403e87fe916f 0x2ac402b87d49187 0x23261858a4880af 0xbae249846105d5) (w 0x2d12465c4671585 0x2e342d748e98c3e 0x1ae435e88891212 0x1a4c38785209203))) (q (q (w 0x1c3e54f86b88a43 0x9bc030894303fd 0x16f62de86ac9263 0x292a356c30106f5) (w 0x293c152493384e2 0x2ba44cb80cb0b1a 0x174c2e884570a32 0x9440049438732)) (q (w 0x6bc0d589ec92a3 0x25545cb893c9313 0xb2c37d833b051e 0x1c4c3ed83010b72) (w 0x1bdc28482d50c96 0x5c00980190a5a 0x85445f8bfc8a13 0x2cc428181af0352))))))) (q (q (q (q (q (q (w 0x1bf40e98508936b 0xb2c36b838f0df6 0x5c009801905ba 0x1b6c4da87df035e) (w 0x142600b80130032 0x1bf419d8bc71189 0x1b5c1c787130df6 0x16e416e82d50596)) (q (w 0x4c00c86db035e 0x2d7a4e0c509002e 0x192c3e9888f09b6 0x1aac38287570a06) (w 0x1bf40e988c50d4e 0x1c4c37d838f0676 0x1b5c0d782d50596 0x6400b801305ba))) (q (q (w 0x1b6c3ef89c10fb6 0x142400b80130032 0x13b45fe438f936a 0x6bc0d482150b96) (w 0x1f6c27688be8a13 0x83e3e6820f0a12 0x13dc325c3f1088d 0x17ea447c485020e)) (q (w 0x864302888f06d6 0x223e165859d043a 0x1ae427e8aa70fa5 0xc0419c89a71112) (w 0x162432585f8917f 0x1e5c49388a1090a 0x167421985b3117e 0xb5438982dd0dae)))) (q (q (q (w 0x5c00982cb0df6 0x182c29444858032 0x223c3ed84850956 0x1b5c37d820f03a6) (w 0x6a410a82dd0596 0x4c00c86db035e 0x2db437b420f802e 0xb5438987c1145e)) (q (w 0x121600c8013002e 0xfc05d80230cf5 0x192e16586fa8c17 0x19ee00b80130032) (w 0x6bc0d58c2d0f99 0xb743d9488f8b3a 0x19ec242888e917f 0x5c00980190db6))) (q (q (w 0x1bda242c20f0fbe 0x4c00c8a2f09fa 0x1422447c7c1002e 0x13ce44787cd09e6) (w 0x121427982d50f6d 0x5c00980190db6 0x121633d820f0fbe 0x1c7c0fe83c5097d)) (q (w 0x231435386290e0a 0x2d1437e852d03a6 0x1f4c27382710c32 0xb5438987df0676) (w 0x4c16e86d70cf6 0x1f6c1f08019002e 0xe3c36c820f090a 0x5c00980190db6))))) (q (q (q (q (w 0x166c29e84ca841f 0xe3e0d784fd0356 0x2f521e2c4fd16d5 0x259452688c503b2) (w 0x1d2436186ab0d3e 0xcec2dc828f0ba2 0xf142cc87df0cf6 0x165c180838f0dfa)) (q (w 0x12ac28c85230fb6 0x1f040d781a909fa 0x1c4c10787c90db6 0x4c00b87d705aa) (w 0xb743eb438f8032 0x1c143ab86ea87c3 0x231426d86a70d56 0xcec1f086d703a6))) (q (q (w 0x1c4c36d852d0cf6 0x64009801705aa 0xf863eb838f0fa6 0x13dc2fd848706d5) (w 0x14ac35687db0c0a 0x26d436c83a3097e 0x1a9c44487050d72 0x1f2410e8219118a)) (q (w 0xf8437a8599041e 0x1f5c16a8713056e 0x1b6c13884db03a6 0x1f4c00b80130032) (w 0x18142fd4219871e 0x3340bd436b8b32 0x1745e8866f0c66 0x232415481b500c2)))) (q (q (q (w 0x19f434c81f903fa 0x74c14787cf0f82 0x5ee18085970672 0x12fc242c52b15ed) (w 0xe0a279c3a3122e 0x5ee18086b902f6 0x1b640bd860d09e5 0x1e5c1b587db136a)) (q (w 0x9c410c83310672 0xe3c3e981d309b6 0xf8437a820f0f92 0x1b6c3eb82d50e26) (w 0x22fc00b80130032 0x5c3eb864b0fae 0x154a0bdc0190026 0x1f34107c59b09da))) (q (q (w 0x6bc0d587d702f6 0x8662d38c2c82f7 0x164c2dc85630bd9 0x6bc0d5821886d7) (w 0x113c3e442198f9a 0x4c36c8219071f 0x25a210cc019002e 0x236415a43e19472)) (q (w 0xbcc18083070f6e 0x1b62279c1a9035a 0x6400b8013071e 0x11c645c847089ef) (w 0x262220dc4770835 0x13de3e684f7076e 0x130c1f883f5069d 0xe3c3e6821909ee)))))) (q (q (q (q (q (w 0x5c00980190db2 0x1f340d48c5c8433 0x15d44a142198432 0x32c07287130552) (w 0x2ca400b80130032 0x1cec398869f1116 0x6a426a85af09e6 0x1b6c01287db0b26)) (q (w 0xe3e00b80130032 0x2522261c46102b9 0xe3e1c781af0352 0x13de0d781a90955) (w 0xe3c284c44f0db1 0x5c009801902f6 0x13744a487c4871f 0x154e0d781a909aa))) (q (q (w 0x1bd42db85a30c8d 0x10ac22b89690ba6 0x10742798b0f0196 0x165400b80190026) (w 0xfe4065873489e7 0x1bec27987db16b2 0x64009841d16d2 0x1cc434f888b002e)) (q (w 0x16542a985af0e76 0x6436d86f90432 0xcb210cc0170026 0x4ec15a845f08c2) (w 0x85410c87b701ca 0x1be410e81a9035a 0x6b600b80130032 0x86626f89cb0b5d)))) (q (q (q (w 0x8642d78a891309 0xac2196c1d30676 0xe3c0d642b18b86 0xfcc0b4417b82f6) (w 0x4fc0b441ad888e 0x87400c844307e6 0x23342218506827f 0xcc410ec915083a)) (q (w 0x231436b438f918a 0x110e217817a87f3 0xf9c4d589b7027d 0x249c0c28479088e) (w 0x10cc0bd80130f2e 0xb5c35583f8827f 0x642a985af0e76 0x16540bd80170026))) (q (q (w 0x4fe09f834b07f3 0x11dc24b83e7069d 0x168c0bd819b0c2a 0x6409f86f509e7) (w 0x2af209fc0170026 0x11ca2fdc61508f6 0x2ab44d683dd0b7e 0x2af431187d30a5a)) (q (w 0x1cbc44588a308fa 0x1e5c3da85af0e62 0x1f7c51285b907f2 0x1f142a9819b0bf6) (w 0x1f6c09f87c9089e 0x1f3c3e085950886 0xb6c3eb413f82f6 0x2b0a09fc17b027e))))) (q (q (q (q (w 0xb1c37d43f988de 0x5c0098019027e 0xb343db413f82f6 0x125a09fc17b027e) (w 0x2ff2221c61508ee 0x8560d781a9042a 0x1f322a9c3431519 0x191e0d4813f18ba)) (q (w 0x5ea325c4610861 0x135410a466f85b6 0x19ee166817a842b 0x1f143d985a703c1) (w 0x135c27184e50f9a 0x19bc47f81af0356 0x78600b80190026 0x16e419d897b01a9))) (q (q (w 0x153410a46db8b26 0x12bc1cc8508842b 0x1cc444585d10a32 0x16540d781a90b5e) (w 0x1f7c2dc867b0e26 0x23fc01282150fb6 0x5c00c80130cde 0x113c62e87c4835f)) (q (w 0x19bc47f81a90f9a 0x6a60098019002e 0x19145348b0b1181 0x14b455683dd08ce) (w 0x1dec0ca84610352 0xc3417d88a30e3e 0x6bc39787370616 0x1f7c2dc82150b5e)))) (q (q (q (w 0x1c4c2ca87cf0f82 0x23fc01287db0cf6 0x5c00c80130cde 0x17ec28441a982f6) (w 0x4c33788ff0336 0x6a40bd80170032 0x6a427986f88353 0x6be00b80190026)) (q (w 0x1bec147834b0fb9 0x16544d58b3301d6 0x85620e8acf1246 0x2b3c23385691245) (w 0x1f7c2d3841d042a 0x6400980170df2 0x1f343ed82c70df6 0x19ec389813f085e))) (q (q (w 0x6bc0d486f903c2 0x64009866f11fe 0x11120d4c17b002e 0x41c48a41af8b3a) (w 0x135c296836a83c3 0xa3c1808b40842b 0x142626d85e089e7 0x1aac382875716cd)) (q (w 0x14a425745698d4e 0x19ee11789c68cdf 0x8b2375c7b9095e 0x14b422a422d8456) (w 0xf74120864488ab 0x6a37dc4bf11ba 0x61c00a46fd8352 0x5dc50c401588fa)))))))) (q (q (q (q (q (q (q (w 0x1e5e273886e8ef7 0x1f065768bbd0d21 0x1a4c47d830f0ba1 0x1f3e071842c8f8b) (w 0x42607f81090df1 0x1f7603780650df1 0x1752447c60d16e1 0x291a45cc6bb1116)) (q (w 0x2f4a45fc5d5116a 0xe0a460c8fd1116 0x124a466c26f02ee 0x248e23e891588c2) (w 0x245c25e85710ba5 0x7f433f867d1116 0x2d1443283a303a6 0x117c43c8597061a))) (q (q (w 0x18423e849308ae 0x213c273877513e6 0x208439c8873080e 0x1e4c16a82cb101a) (w 0xffa39cc40d1246 0x8cc29f43ff876e 0x26e443b453f8456 0x165c18089409287)) (q (w 0x21cc43c827109ce 0x188430f86191066 0xe6459289969283 0x252657480330a06) (w 0x31524bdc1d31319 0x13f429f4985806e 0x2dc1f680ae8a7f 0x21e452187929313)))) (q (q (q (w 0x16d24d5c30105fe 0x177c2bf858902ce 0x257c065859710f2 0x8bc4d581b1054a) (w 0x20cc15181c70466 0x9c460645df85b6 0x18a429f88731357 0x21940e985df0d3a)) (q (w 0x20cc3fb81b1168a 0x14fe15181c705b6 0x4ac05780d7193d 0xc044d440af8306) (w 0x261429f45df8b2e 0x1dd24dac61908be 0x250402d8061015e 0x14fc603822b0462))) (q (q (w 0x25244c2884f038e 0xa3c3fb82a30362 0x125c2058738815f 0x2bc230847d028a) (w 0x222450187af030e 0x165c180895f0d32 0x6c414789b510f2 0x2be16d88330fee)) (q (w 0x1ab229fc2cb1041 0x23a4439873984e2 0x222435d88c510ca 0x1ebc34c88fd146e) (w 0xc0420e8acf12be 0x21e442d82af0b2e 0x14fc15b89b5015e 0x6c43fb82db1066))))) (q (q (q (q (w 0xb7443b40af90ee 0x1bd2057c943015e 0x1efc427453f837e 0x216c1068873089e) (w 0x6fc21687f7083a 0x261422b88c10e62 0x16540d880370066 0x23044c782a49283)) (q (w 0x1cec34f87310602 0x1e4c0658ba49287 0x250c43c8b490e6a 0x16ba4a1c73b0d3e) (w 0xecc1e9894989aa 0xe6459f86f500d6 0x1fda1d9cb090066 0x328c274849f0f7a))) (q (q (w 0x20321e9c84f09aa 0x164c2ca8879177e 0xf4c29f87f68f7b 0x16ba1e9c84f09d2) (w 0x4045a8453f8f7a 0xf4e65183d30b4e 0x20340de86cf1849 0x14fc1e983b30b2a)) (q (w 0x45441043b3815e 0x22c459f88df0dea 0x32c20e80af0362 0x1cec34f8b090066) (w 0xf9c24b40338766 0x23f439883b2822b 0x22c45b4882111be 0xf4e05781b10196)))) (q (q (q (w 0x704095860113c5 0x61c0b78139037a 0x24344a187af101a 0x1ef40d883070766) (w 0x1cd443c84610f26 0x328c599882107ce 0x2bc01987df132a 0xee437a80c907e6)) (q (w 0x11242c284470856 0x10b401b849d08ea 0x2ca0dec41d07a6 0xb3404183890d6a) (w 0x66c095849705ae 0xee41f981bd1066 0x59c23a844707ce 0x127425384a10066))) (q (q (w 0xf4c20e842d006e 0xde1f8839c8067 0x270a059cc2104a9 0x55a0b3c5a7076e) (w 0x2aaa0abc0c1018a 0xa9445841bd883e 0x20821cec1b10196 0x9d43ba43b38592)) (q (w 0xe0c3a18c6d10e6 0x20344af88fd0d76 0x2041d9820305a2 0x164c0d8844f109e) (w 0x216c0128879060e 0x1ca2101c0af0066 0x21cc61283b384e2 0x1ac37a43b78fee)))))) (q (q (q (q (q (w 0xee659f87bf0e86 0x21e42c98307076e 0x8c462243b7804a 0x80c1db831087a7) (w 0x80e057803310b6 0x34a1dbc07d0621 0x327418840d382fa 0x2bc019885b08c2)) (q (w 0x80e10187930623 0x2c4115802f0121 0xedc20680a3016a 0x5e40ba87750f5e) (w 0x216c05783110f26 0x24610181710066 0x2c60ac832902b9 0x20320acc09103e9))) (q (q (w 0x7d60488833059a 0x21cc22783b9109d 0x80e0128879041a 0x257c18684c30f25) (w 0x2084101873b0d3e 0x6c40e3822f058e 0x1fdc01288790b26 0x8ae15186790336)) (q (w 0x11843c9830d1281 0x9443c822b130a 0x23b4101422b90b6 0x3843c9830d073a) (w 0x5643fb81f50456 0x9443c80911066 0xce057803310b6 0x16c0f9896b0255)))) (q (q (q (w 0xc1c0bc83828123 0x5661cd87ce815f 0xbfc3c98b4910f1 0x185c3a541f38602) (w 0x38432541f589fa 0x8ae23084908407 0x36e20f80db0855 0x8c066803f0b89)) (q (w 0x177c4b88b4108b6 0xcec147893d154a 0x71a188c3070b2e 0x272422043299106) (w 0x138416086e70e0a 0x3dc23787f503a6 0x5dc5a142c18746 0xede3088a76873b))) (q (q (w 0x2c221dcca39117d 0xcec52540c18182 0x1840bc8a96893b 0xba420683310ec2) (w 0x166448e8afb0ffe 0x9c426d849d101a 0x12865a2880303a6 0x133c2508c91100d)) (q (w 0x1dfc0c385cb1472 0x10f2250c5ad1176 0x3242253c1870c32 0x2d1a261c61f030e) (w 0x128229fca3912b6 0x24dc63b81871246 0x30f2250c4a71016 0x19240dc45df88c2))))) (q (q (q (q (w 0x841138ab505ee 0x7f40fc82690baa 0x1c6c35586871116 0x74c1388bcd0e46) (w 0x15e455a422789b6 0x6e4338863117fe 0x245c0fe81f90042 0x1c8c38c86ab0d0e)) (q (w 0x9a626d81d304e2 0xdd404d803d057d 0x195c05680a902ee 0x7e433e86851112) (w 0x3ea01ec1b9010a 0xafc1ce85791746 0x91a042c1d30572 0x1afc042833906ea))) (q (q (w 0x18a444489170cae 0xc000867d0d0a 0x1d84030803d03fa 0x19c457d87ff081a) (w 0x1664327865f0c9a 0x14bc406863b0c62 0xbdc13482b30a5a 0x136c0e98271100a)) (q (w 0x12143cd400187fa 0xdec46682b30662 0x18a434386bf0e46 0xf6138806103fa) (w 0x1ffc01e840d0ec1 0x1274406859915f6 0x89c28d851d0002 0x9c40a1880507fa)))) (q (q (q (w 0x2d1440184db03a6 0x11ec4bf880c8003 0x125c23389d70672 0x200c0e984db0002) (w 0x64416587f9168a 0x26cc35286068003 0x2d345b6880d1002 0x74c26184fd0f36)) (q (w 0xb2c3fc82dd0fc2 0x18c201ecb451006 0x433885cd0aaa 0x8417b8a390372) (w 0x7f40fc837b1592 0x2224314871f0d72 0x1fe40e988050d4e 0x13545a288030596))) (q (q (w 0x201c16e87e104e2 0xfc4448408589fa 0x3ac23b8449088e 0x21434182bf1002) (w 0xb743f081d30672 0x2d1440182cb0ff2 0x12843cd40858b32 0x115c0004085810a)) (q (w 0x5c451c84670926 0xcec490849d12fe 0x74c1388085101a 0xb2c3fc82dd0fc2) (w 0x201c26a8b451006 0x62d688b709fa 0x2032042c5ad116d 0x1e6c17988d90bd6))))))) (q (q (q (q (q (q (w 0x129c4208b77062e 0x202c5a288031002 0x4042827106e2 0x13f440382dd0fc2) (w 0x6e61f384468153 0x6e2113c475092e 0x11d45bd848f0242 0x1d840308a448373)) (q (w 0x106c0b88199101a 0x1ffc4018037044e 0x1a8201bc80704e2 0xce43b082bf00c2) (w 0x41c090879b0fa2 0x9c4054803701d6 0x1ffc000880b010a 0x135427e8503100e))) (q (q (w 0x1fe416e87e103a6 0x65a288030596 0x25fc333843f0ead 0x201c26d827111ba) (w 0x74c40287fd007a 0x2d1440182dd0fc2 0xcec2da859d1002 0xb2c3fc8b4d101a)) (q (w 0xde00082db0ff6 0x136c3cd846f12fd 0x202c0fa8807094e 0x1fec400833b006e) (w 0x2d3416d859d101a 0x1f840e980010b6a 0xb2c16e88030ff2 0x1e5449c4001968a)))) (q (q (q (w 0x22ec29681d309b6 0x1d5c3a886ab0e06 0x201c2d6833b11ba 0x1fec306880d0c3e) (w 0x430c880b0c42 0x84c2584037926e 0x12ac1f88529007b 0x2cc02a89591506)) (q (w 0x55a042c011093e 0xca42558b83059e 0x1540428713018a 0x166c30f80b3023a) (w 0x13b4165849f05ba 0xdc40184cf0322 0x95202ac0010c32 0x4aa042c9e9128e))) (q (q (w 0xb742cd808501c2 0x64427682cb093e 0x186401b8803099e 0x2ba000c0550002) (w 0xcfc49f40379172 0x2160cc8bf280ab 0x1c4a054c26f0ef5 0x1fea059c10b0202)) (q (w 0x2a7435c40c5830a 0x7d6071827882af 0x1c0c21142278166 0x4540d742478d56) (w 0x9cc3b041af88ea 0x125c1fe8557081a 0x201c51a8aad08ce 0x1cdc38f872f1146))))) (q (q (q (q (w 0x164c40184df0b5e 0x95621989511016 0x2aca134c4111951 0x10cc4a8880b13aa) (w 0x1cbc45185610a56 0x254440585930b5e 0xb3e3f084df0866 0xb3c28c891912c5)) (q (w 0x222c0cd825504d2 0x1f8426f85af0e62 0x254440585931006 0x95600088090866) (w 0xb3e0f783710cc9 0xb841c8425584aa 0x126c25c84bb0d62 0xb8628c851d0952))) (q (q (w 0xe64170826113f5 0x32a42c985b90782 0x2ab421d868b0dbe 0x245c451871f0b7e) (w 0x1cc4397873707ba 0xb3c3f0820d06d6 0x188c4038a351892 0x202c2dc859304aa)) (q (w 0x20143fe843312a2 0x95600088091006 0x1f1447d845d0b9d 0x11c4378834d068a) (w 0x9862dc83d90d1e 0x782089c5ab0225 0x1fe4167cbc90742 0x984236879b0226)))) (q (q (q (w 0xf7440088050ffa 0x137c1b585b90b26 0x119c48b87311116 0x83439788a3155a) (w 0x200c12a88090fc2 0x9860008807146a 0x986130842f1015 0xb86311819b13bd)) (q (w 0x95612a880104c2 0x1d42130c0011011 0x91e2f68757048e 0xc5e273826b0ab1) (w 0x1642194c4570bad 0x277a177c2ef0b92 0x5dc3964375920a 0x1ffc1cc82028723))) (q (q (w 0x5e4394441b889e 0x10ee2c9877f1472 0x201c1ffc5a707fd 0x13543ff8ca509c6) (w 0xec41f483ce887f 0x1b3c62443b194d6 0x135421f83990762 0xef4059844a8763)) (q (w 0xffa21fc5a70e26 0xc744b143ff89d6 0x1ffc27188068897 0x111c4c580b288bb) (w 0x12161f483e712a2 0x126e205840708b9 0x2002250c4d51435 0x101c3ff844f14ce)))))) (q (q (q (q (q (w 0x164c51c890c894f 0xd2c51a836a899f 0x22143fc879b101a 0x2004599841d03c2) (w 0xf9c20387ff089e 0x121440583e90816 0x22121f4c4a70936 0xfa413044859122)) (q (w 0xfac1f3848484c3 0x126e19d85ec890b 0x2c4a253c59d069d 0x155629689171146) (w 0x1cca2c8cca91001 0xecc47c45b58b26 0x1fec26a890c8767 0xbcc13d85610efe))) (q (q (w 0x2b144f383e908c6 0x17bc2f885b70a56 0x440487b70696 0x260a13dc80b0a46) (w 0x15943bf84d504ba 0x2b141f484630ac2 0x17bc2f885b70a56 0x1fe416387fb067e)) (q (w 0x148c000880904f6 0x29d455b427b9016 0x202436789508b93 0x1ac1e845cd8002) (w 0xfa407183ab0dfa 0x25445848399167e 0x173440380011012 0x173e03b8ad48b9b)))) (q (q (q (w 0x150424085a314d9 0x180613084968bd7 0x232a1dec3bd1635 0x181e2e6880b0762) (w 0xe6c1f483ab07a1 0xfa4059844c87d3 0x9521f4c34b0c0e 0xcb422387fb079a)) (q (w 0x20403b87e10166 0x181c535880307d2 0xec42e6880b0b26 0xe244f140818696) (w 0x1fec482860105ae 0x1dfc09e84cf042e 0x1cd4215880b08c2 0x57c38980d70192))) (q (q (w 0x9560718a08827b 0xe143fd8a390b69 0x202c22b860102de 0x1cd42158135030e) (w 0x4f406b80c90f36 0xf9c1f982550e26 0x107422384490b0a 0x4d659987f90762)) (q (w 0x282209ec4cf0ff5 0x107409a80b30236 0x2cc08d8b20826b 0x4d623a8134865b) (w 0x4d609a8475008d 0x202c30a813d0efd 0x262c30087f908c2 0x47c086832d0f36))))) (q (q (q (q (w 0x227c23b8b070166 0xec420e8135101a 0x46c01689ba823f 0x2cfc38940b38166) (w 0x1fe41d5810e8237 0x1dc40687130102 0x107408f889f00d6 0x1c4c061842c8103)) (q (w 0x1ac03b83cb035a 0x47c0f08479030e 0x206040879b083a 0x204061cb3b1011) (w 0x1dfa040c0b3083a 0x185430040b3899e 0x47e20e889e821f 0x2b144054135844e))) (q (q (w 0x824062413d8b26 0xd2c3cd816f0e6e 0x1c143a985ed0662 0x111c1d083f30972) (w 0x200c4038a3508ea 0x202c22f813c818b 0x1fe4062857f0b26 0x299c20e8ad70b56)) (q (w 0x4d4406856b0ada 0x9ea062c2270762 0x228c43f880b01de 0xd2c2a680c50e5e) (w 0x4f63fc8135101a 0x119c09e84830f35 0x4f61d880c50b5e 0x1c4c15c805117c1)))) (q (q (q (w 0x12f407180d70af2 0x19940c281d30256 0x8ea0d6c3a10ff6 0x28b41bd817904ba) (w 0x16bc39d86c3060e 0x1dfc46c8b948413 0x22f2028c0510412 0x28e4552420981ae)) (q (w 0x4ac22b817102fa 0x82438980e315e2 0x202a028c33b00a2 0x8643f0805103e2) (w 0x1aac3fc8081035a 0x16bc39789170e76 0xec409a880d018a 0x169c40184470742))) (q (q (w 0x89c20e813d0892 0x1fec311837480a3 0x6b6070891282fb 0x202c17980ef1255) (w 0x6b43bf80b3121a 0x15fc028879b02fa 0x10743fc813d0892 0x3141d882270102)) (q (w 0xb1c3fd40518a9a 0x1dfc46c88f281df 0x1442d58ad6827b 0xeca028c227083a) (w 0x1dfc0598a3902ea 0xec41138081035a 0x2060288807018a 0x1e6c23c81870c01))))))))) (q (q (q (q (q (q (q (q (w 0x16b41b886250102 0x2062e58051026a 0x28d42f08a891791 0x89c3328a671006) (w 0x245c3fc8051100e 0x20407785af0e5e 0xec409a880d018a 0x202c21787fa8103)) (q (w 0x61c263417d8102 0x117c104c1e108f2 0x15545448c188433 0x200c19f8ac11146) (w 0x35c10c843f0f36 0x202c0be898b0e6a 0x31402888070102 0x89c20e8135101a))) (q (q (w 0x107411380c30762 0x2062c98a2a80a3 0x17f45c9825912a5 0x64c24840c38b86) (w 0x234101808a818b 0x91c2b8871c8117 0x16209ac33b0a5a 0x20e202cc06b076a)) (q (w 0x174c2ec85710b92 0x1aac34f888b122e 0x1cec398872f019a 0x164c26b85af055a) (w 0x21c20bec30d051e 0xce42f44219891a 0x280c2f442278546 0x222448485af0ade)))) (q (q (q (w 0xe0211dc6b90d7a 0x9c4151823b044e 0x89e01288710fea 0x1bda12cc1a710b1) (w 0x6a43e9427b8dfa 0x70419082b4865b 0x1fac5c588548643 0xec623789f686eb)) (q (w 0x212a1d9c9fd1415 0xed657187f30f2e 0x2c021e5c44f1099 0xf360f285a90776) (w 0x18ec1c983951789 0x89429a87110d16 0x114c11f855107c6 0x16bc4b48313119e))) (q (q (w 0x1d242f785ed06f6 0x1a7c45186bb0e62 0x164c2e5869911fa 0x25321c9c3010b72) (w 0x17b411f854f08a6 0x1cec361837b0bde 0x172c467872f1146 0x25a42dc831307c6)) (q (w 0x1cc444585930602 0x2bc63e87f0872b 0x1fd4497875f09ea 0x38c00d43e9875a) (w 0x26645bf443f81ae 0x1e6447b877d0256 0x25241e7444d887e 0xfa435e84071212))))) (q (q (q (q (w 0x1e641d6843f089a 0x1fac01287f50b26 0xe6416587f3150e 0xeb40528058875b) (w 0x1661b8817b0f32 0x71a052c26f015d 0x12a411989590f7e 0x127c2778c5d0732)) (q (w 0xeb616285cb03de 0x57c1d682c900b1 0xf8c4a54059820a 0x164c2da85d10f86) (w 0x16e42e984530b72 0x1cc4445873b0d86 0x164c2d7872f1146 0x93c4ba415f9586))) (q (q (w 0xad21d6c3b71606 0x76c15e43cf8382 0x8942e841db8576 0x25a2112c30506f6) (w 0xcec183837b116a 0x6a60d48bf687d3 0xc6a226ca171851 0x434084431b8c26)) (q (w 0x43623c81128213 0x2dda089c18918b5 0x186442044838c32 0x110e0cd8442891b) (w 0x28ba242c4810909 0x6a40dd44bd95fa 0x6ee28885208353 0x1152263c5971191)))) (q (q (q (w 0x144c52d445589b2 0x5fe0bf862e89eb 0x83a18cc4d90631 0x165c460420f893e) (w 0xde18380368a43 0xcaa01ac03511a1 0x137440b421b8436 0x1394438432b9026)) (q (w 0x8bc0ae45358fea 0x2c2117c6790162 0x2c22a7cb830f72 0x66c5754551811a) (w 0xd7c2a145858c46 0x93426545438b4a 0x9362d0858712ea 0x1e2a2e1c40b07f5))) (q (q (w 0x1fd22e6c78709ba 0x1ffa2ecc84d09d2 0x1f822f0c813058a 0x178427487e3058a) (w 0x204114895e8bc3 0x1cec34f85930616 0x1bba2f4c7311116 0xc3e4b18081061e)) (q (w 0x23ea2fec6111239 0x16e42348081144e 0x1cbc45187311116 0x55e0ab86b28c0f) (w 0x223a30bca7103f1 0x11dc5a9462f88c2 0x186c2f2463b8b46 0x124420586248bcb)))))) (q (q (q (q (q (w 0x3642be464996f6 0x19360bc8b428c97 0x218430c846316f5 0x1232231c851004a) (w 0x2184231848302aa 0x118e5ac8851004a 0x1cbc30388a31559 0x164c52585af066a)) (q (w 0xec619f83b08c0f 0x2caa327c0250fe9 0x25ec40f46578c22 0x2c5a32fc0eb020a) (w 0x218a33ec1870662 0xfac1f388c509a6 0x1a162cc8587134a 0x247434283eb0bf1))) (q (q (w 0x25840e4859908fe 0xb54000467d8cfa 0xbac00880828d0b 0x5421f81690256) (w 0x12241f6840d162e 0x1f6c0c3840716f6 0x129c12c43ed85ba 0x102c20683e71402)) (q (w 0x96624484610f22 0x2e7c3b98b8f10b1 0x4840cc848b0f22 0x1eb412c8b7b0322) (w 0x20c44d282cb103e 0x96616a880b05b6 0x2e7c5838121092e 0x125a244c4770c1a)))) (q (q (q (w 0x2d14431448b890a 0x6644d181a6894f 0xe84252468b8f22 0x17c42b9852b0882) (w 0x303c31f86ab0eae 0x218c19d82d51016 0x7bc3d68a210582 0xcec23382b7134a)) (q (w 0x129623e847b10f2 0x12fc296840b10e1 0x1a9c0c38705092e 0xe8c16088c50f5a) (w 0x2d1443181d309c2 0x12944d281ef028a 0xb0616a880b0676 0x187c2d9854f0955))) (q (q (w 0x10ac11784930b1a 0xb040c880e108c2 0xdc44d281ef05aa 0xcc417442c1894a) (w 0x1eb432f867c894b 0x183434289a5181e 0x247431783ec8ae7 0x10b4295889087db)) (q (w 0x13541d184bf073e 0x2bec5a6884d023a 0xfb408180fd0dc2 0x26940e9859908fe) (w 0x4762b986a70e0a 0x48425fc47b092d 0x474253457384b2 0x15cc40f82db1062))))) (q (q (q (q (w 0x47624488590596 0x4741f68259097d 0x9640c8868a84b3 0x207c16d87ad1062) (w 0x1a144d282cb07da 0x47608e848910b2 0x61c0f083e713b9 0x207c160883084b3)) (q (w 0x2134160c2cb05b6 0x96442c811d10f2 0xfb60c388e3080e 0x160c4268b1f0431) (w 0x218c60c88711912 0x213435587571672 0x21640b982c11136 0x21e41a582db1062))) (q (q (w 0x207c1f687ad023a 0x47616a880b0596 0x10740d7812115ad 0x99a08ec11d0b3a) (w 0x74c13881350a32 0x12aa09ac4db0a5a 0x153c11781738b1a 0x64407084610856)) (q (w 0x188416a81450b66 0x7bc08e88af0c3e 0x22bc5a2411d934a 0x1aac48b8886835f) (w 0x2fa133c73b0e5e 0x1dc5d340bf956a 0xfb60da86368583 0x21d207fc0ff025d)))) (q (q (q (w 0x3fc40f412f8796 0x474227887481ff 0x2a4446f4489909a 0x1b82253c59512be) (w 0x29da037c06f00ca 0xb0459e45738c26 0x14d42ec8399167e 0x404370453589aa)) (q (w 0xf4c15a45d98216 0x1343708117037a 0x97420a8bb7016e 0x19341c082f30ee6) (w 0x14d4480822710f6 0x48409182d510ea 0x176442c82d10fea 0x2f3c3d6833902ea))) (q (q (w 0x1360a180eb01fe 0x664095807d0795 0xce411d864d0ee6 0x2a1415185350fea) (w 0x44a03ec2cd1062 0x18e409c827d06da 0x105403785fd083e 0x61c09582cd058a)) (q (w 0xcec32b8878816f 0x27c442c40ff8662 0x6c462e884d089e 0x1a0449d81ff10c6) (w 0x213459f82c0822f 0x5bc04980ab0806 0xcc419d887908fe 0x194c35e81790c9a))))))) (q (q (q (q (q (q (w 0x20c44388271022e 0x61c095805b059a 0xb5443a853501ca 0x24e54282d10fea) (w 0x118442c88a70795 0x1f6c049879114fa 0xb540c380e510ea 0xd8417983ce8127)) (q (w 0x125c198862506f6 0xa74206847d0226 0x1af4049877300de 0x1f6c4388271022e) (w 0x1fd41668831150a 0x4ac02d82d10a6a 0x39416a8875030e 0x2dc23080da8127))) (q (q (w 0x3940c3812b00de 0x163c1e7808a80df 0x1184215802d02ba 0x193417987910406) (w 0x9bc08b86bd06f6 0x3fc02d806f0ee6 0xb344188a850256 0x39416885350fea)) (q (w 0x22e0c382d510ea 0x22c083844f10b1 0x22e16a8875109a 0xfcc55f855f176d) (w 0x22c1cd8073167a 0x10540378bcf0246 0x24045c3811680df 0x1e4419d864d0d7a)))) (q (q (q (w 0x229c2fe846110f2 0x9bc0c387db0822 0x2a1403787730116 0x14d43fa82cd1062) (w 0xb5443a80e505a2 0x22ac2c68b8480df 0x48c5e780e50736 0x2164097806f0126)) (q (w 0xb540378093020e 0x125c08f862480df 0x2164480847501d6 0x21d429a82270702) (w 0x2a1403787ad0672 0x20c4438827105aa 0x1ce16887f5059a 0x124424c847b0c49))) (q (q (w 0x1cc0ba879108c2 0x1eb416a82cd1062 0xe64244407380de 0x4ec42c80e50862) (w 0x136026807c8117 0x21d422787bf1099 0x93c145407d823a 0x159425185668127)) (q (w 0x2244643842d0126 0x11ec2a084c10bfe 0x132049c40b0c22 0x14d4072822700fa) (w 0x5d408e887505a2 0xb34418806f0f5a 0x13604584610f22 0x16bc2b7856d13e9))))) (q (q (q (q (w 0x176203ec1d31396 0x1f41d0844704f2 0x1f608e887510f2 0x24c09083e700e5) (w 0x218c03e811f110a 0x216420e816708ea 0x14d43d68339009a 0xb4403788310fea)) (q (w 0x3941628a85059a 0x12c2026c11d10ea 0x108444f406f89d6 0x242c1ce40738202) (w 0x46a03ec3390b5e 0x1ae3ff807700d6 0xf0465284e11175 0x11ec300408b8966))) (q (q (w 0xeb205bc6110127 0x14ec2ff840b12e6 0x1d0a06dc6110f6e 0x3294045806b80d6) (w 0x202426a80db1006 0x2414087408b8002 0x9241bd40db8ff6 0x1014361871f0aae)) (q (w 0x83421d873b0e6e 0x99464d86dd0fc2 0x16ec28d85bd0d12 0x1ff440285d30baa) (w 0x1ffc00088090b26 0x984227831d01ff 0x20040a1859308ae 0x1804308880700a2)))) (q (q (q (w 0x219a087c0011012 0x5c4209876104ea 0x2ba08bc601091e 0x2a643b0411b84ea) (w 0x16bc39d86c30236 0x12ea097c7ff0b26 0x253a09cc52f039e 0x22542a88217046a)) (q (w 0x326c3f041bd8862 0x226044828283ff 0x2024106c05112a1 0x27a438942278002) (w 0x4f423080d3166a 0x124209ec49f0efe 0x16d43b08457082a 0x1b0c09e8307014a))) (q (q (w 0x16bc312873b09d6 0x1640c385e10c02 0x7bc2d482b7020a 0x2024113880b0b26) (w 0x4f61b8880d0002 0x13a42f088c318d9 0x2a4561876109aa 0x20240f7846f067e)) (q (w 0x275c09e42358002 0x203415b82350f36 0x200407782271016 0x115c2da413d80a2) (w 0x4f415b88f8844f 0x4f42778b04827b 0x20244008ca9093e 0x152a09eca670002)))))) (q (q (q (q (q (w 0x60430040dd81ba 0x1ffc1138116846b 0x200411a8a39089e 0x1444a8880b0b26) (w 0x26f208bc0011012 0x200c08b84670ac6 0x201c40585b90b26 0x1444a886251892)) (q (w 0xdc42f380011012 0x1e6c19f83f8822f 0x202c4008c49022e 0x4404805112a2) (w 0x16bc26f81fe822f 0x200c22787ff0822 0x202c2c98801027a 0x4404805112a2))) (q (q (w 0x8d622b83e083ff 0x20040008ca91011 0x1242124c0510477 0x119c0c3822b046a) (w 0x26cc3cd859310fe 0x440489511016 0x265a11ac0511002 0x164c51c896908ae)) (q (w 0x202402889511016 0x275c115424f8002 0x924208824f0302 0x222c45189b30f36) (w 0x20040ff87310e5e 0x202402889511016 0x45e09e81170002 0x1ffa0c0c2690921)))) (q (q (q (w 0x46c3b0406b80d6 0x43c3a481990d86 0x11ec3bf8a3901fe 0x984633845708c2) (w 0x203409e88071892 0x1444a8880b022e 0x113c03580011012 0x440480511002)) (q (w 0x1e6c23f87a080d7 0x1ca4406817102ea 0x106c3bf8a390c0e 0x162440187fd04e2) (w 0x254440585931002 0x3124403806b083a 0x23e40008809027a 0x173c3a140ff856e))) (q (q (w 0x1ac07f841f0f6e 0x202420e88011952 0x143a035c06b0002 0x3fe25484af037e) (w 0x18c2035c06b01dd 0x147418b40ef866e 0x4f62778a1a822f 0x2cc40585eb12a1)) (q (w 0x11ec0c8879b0116 0x440480b7030e 0x55a045c06b0ff2 0x3dc237880b1472) (w 0x1e6c028880112a2 0x1fe40b881870322 0x2034000880900d6 0x6020abc7fb0116))))) (q (q (q (q (w 0x228c400887f08ce 0xdf422b86b900a2 0x1ac3fc833b154a 0x20242c9808b101a) (w 0x26820c0ca390002 0x1e6c3b084150146 0x1dfc0c0817502f2 0x254430d89de8303)) (q (w 0x280a0ffc0011012 0x1d5c22086ab0af6 0x275c0758b4702b6 0x8ac30783a108ce) (w 0x1ac3fc84110a16 0x200446c808b101a 0x202c0c0814300a2 0x1444008ca903fe))) (q (q (w 0x1fec0ab80011012 0x1efc39e871282af 0x137c3ff8803167e 0x164c3f085af089e) (w 0x8d20adc0011012 0x1ac3fc833b0822 0x1cbc44588a30b22 0x2544405815b0e62)) (q (w 0x20340ab80511002 0x440487fb0116 0x272c55182be8117 0x1aac19d81d309be) (w 0x1c240ad41578e76 0x113c3a887ff1212 0x14440089d713a2 0x188c300806b0ff2)))) (q (q (q (w 0x440481ff1016 0xdc448280b7101a 0x101c654408b8116 0x2de00088091002) (w 0x24a062c4610189 0x31b2049c615033a 0x202426a8c2700fe 0x43a03fc08b0002)) (q (w 0x2cc097879b0312 0x3143bf8a3900fe 0x1fec11d83c108f6 0x202c03587f90126) (w 0x2024045880712a2 0x243a03fc0b70002 0x288a049c33902ee 0x1184049879b08fe))) (q (q (w 0x1cec361811b0efe 0x164c03587f90b5e 0x22c40389511016 0x1d8405b80011012) (w 0x1284624407f80fe 0x20244a8808b08ba 0x11ec06d40938002 0x144406809300fe)) (q (w 0x2024106880a80ff 0x4f465440938002 0x22c00088090b96 0x2ce02888010126) (w 0x19142df851d061d 0x1ff440280511002 0xd241a185b907ba 0x2acc398888b06d6)))))))) (q (q (q (q (q (w 0x31242d7872f1146 0x22c51a88070b26 0x202403587f900fe 0x604980b30002) (w 0x185a028c1070a0d 0x1ae0e586ab0d0e 0x203fc47b13b5 0xc34587408b859a)) (q (w 0x14ec24f806e8127 0x26042b0406f8b42 0x2ce2058b7b07ea 0x2de24f84eb15c1) (w 0x170414a83430cb1 0x4ac03d82de81b7 0x293419b8b78821f 0x19d4339865d01a2))) (q (q (w 0x25f2068c023036e 0x210a097c6b717c6 0x138c2d7415b804a 0x67616280008303) (w 0x9ea0ffc9d31379 0x107439a898b01ae 0x113c5b48826841b 0x8d608583bc8457)) (q (w 0x18c45e4869704ed 0x31cc11e84030786 0x245c38f851913f6 0x117c29685e30d56) (w 0x15fc39d872f0e6e 0xc2417c88311066 0x18ec5aa818105e6 0x9ec2ca82ad061a)))) (q (q (q (w 0x38406b80010f06 0x107441580cb01ca 0x20a4115880f0a9a 0x138c227882714ce) (w 0x2ab42338b5a8477 0x1cd4418863b1066 0x61c08a423d883a 0x11d41a584470f3e)) (q (w 0x1cc419862511ba 0x228c11e827b0202 0x20c42c981810e5e 0x10742d6823b0e6a) (w 0x20a4115880f0a9a 0x8ee227882714ce 0x1e7c0f0818700a1 0x2ab4198834b08ce))) (q (q (w 0x199211ec82911ba 0x115c23088db02fa 0x99c0e981210922 0xd3c07583a107ce) (w 0x20cc2d18477023e 0x60439788a3047a 0x8ec4c588310b26 0x8ac4078a671052)) (q (w 0x113c41384e31046 0x39c06c827a8243 0x75c52b824a81cf 0x6061a482430a66) (w 0x2c220cac1951229 0x304a0ebc10b1906 0xa3c44c82bd0482 0x8ee2308bf88457))))) (q (q (q (q (w 0x1ea422f8a2510e1 0x1d5455f8b7b10aa 0x16bc09e844c847b 0x174c16b87471212) (w 0x115c230878d061a 0x21c40cd859517f2 0x21540eb88a88483 0x16e412087a9144a)) (q (w 0x66c11e861d10e2 0x21bc0cd85fb10e6 0x75e045884905b6 0x75e0eb82c71035) (w 0xc3411ec31d0101 0x8a415242418b2a 0xd141a686b68453 0x926014801a8487))) (q (q (w 0x2ff2125c02510a1 0x93e0e384ed093e 0x220c2558237185d 0x153c11784aa84c3) (w 0x5140c8846101c2 0x187c310880f04cb 0xb745a284ed093e 0x9a4151893684d3)) (q (w 0x1ab445a831284d3 0x2d1430c826884ef 0x13b424f895c84d3 0xa2e29489668507) (w 0xc4a134c2cb04d1 0xc1434942c18aea 0xb0616082a8858b 0x267214fc3f5053d)))) (q (q (q (w 0xb743fb4197832e 0xc16032801a85f3 0x99206ec12b01ba 0x127c2768b4518a2) (w 0x23a4419859b03de 0x99616d82f905aa 0x19b217cc51915c9 0xcec0a343098602)) (q (w 0xc5e085827a861f 0x81e4a6820712f9 0x61c1418c1b029d 0x1b2401e431d8c3e) (w 0x5424f84ed0516 0xadc2cd831d08c2 0x31dc151861f04d2 0xd2c3cf8adf168a))) (q (q (w 0xcc413482650676 0xa2e2a38b10807b 0xb6c16e8b4f0079 0xc761478b9a807b) (w 0x17b422983e3040d 0x25a44678313168e 0x16e418e87490eae 0x165c18082b7008a)) (w 0xd365a78264840f 0x47413484b3040e 0x1a7c03d15be 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(2,421967749017621098016838501415330152333316),(4,309071608233921923618160052616493259210473781279735812),(5,124836238139507920731783218),(6,1805979735667294212),(7,963870386419851397),(10,10671587463),(15,10920940888539839766533),(18,16979533911),(19,62870636648581770155008142),(25,17047003262),(26,66498188920216349448487045),(27,37782916774043986040168465),(30,16711999551),(33,129659876868988179732037639),(34,1491011),(35,122060220211335),(37,11843381700307326525471),(38,16912916604),(40,8191322752061084532895),(42,314474553190408538990575878175),(43,140203907670151),(44,8523301086194899591233),(49,11806208975238309601309),(53,130870057143776410199203876),(55,9408924972107875860648),(57,17114521747),(62,299616552193046382318341840913),(63,140754603090080),(64,14020097521899533074492),(66,140753663393937),(68,72845455256526777952116878),(69,1581108),(70,108313439240333),(72,767571186850204326892520382473),(73,93091900341310668878880788),(79,7674638256168252801159),(82,11806479192864413949969),(84,38388006850631808145678353),(87,11806479192864883712017),(88,5111711971772587458231506138464396),(89,7707949547534089801222999071735924),(91,132506654777517),(95,3456759802611396243640586916833859183545827332),(96,118210990104723),(97,77380661434359819607441570),(98,122059750613137),(99,116010960257179),(104,51509734987504691061652396035407052821),(105,999920074226901139),(106,11806488200064943972400),(109,15385156547615750807578),(110,48967399359643683434676369),(111,14765711561),(115,131951932645510),(116,126113435359428612),(119,117571946960034927953240108),(120,14647106643980540108804),(124,11437373169107428777991),(127,614090803742624649063888879749),(132,100615448461398),(134,14429905055),(135,614076294640315697284552753297),(136,118210990170247),(137,104464276177041),(138,140752388153504),(139,111225787599515054718165033),(141,11806479219254303629329),(142,16913473660),(143,17114521750),(144,864757656492515392),(146,15237582609869884022815),(151,519972560624350932325441728745117017653292),(152,389300641935207681905832873525591345864708),(153,262466260354250703736790032411),(154,1052319155776092840265718882345),(156,108203030288100962167283753),(157,14765711541),(158,138554573119689),(159,1335399),(162,1157563659410702401),(163,2576175538828136249009048058765332),(166,36573843384974869593858077),(167,990896382364868758),(169,9371765736939972976680),(171,7647018130938571280943393435738153),(172,14094508165),(173,1139528366891671624),(175,172884214037719771400932070998304895778876),(177,86441664369572614550798343),(178,2150098845719631841347876782391300),(179,15503909074),(185,129757943062692),(189,1573027),(190,20771641885506934479092479140827562013),(191,549700692145365843257385468049),(192,1052364497245899770231578312751),(197,756693252379574302),(202,140752388104349),(203,7674714809115379597445),(206,1499188),(207,626473225859519980254772060317),(208,3911169165218134999084),(209,1148557009375518910),(210,17114734812),(211,26296534901074886576562205),(212,1153060609674059945),(214,10537320584),(215,136904700821568),(219,1315075283132653572),(220,17181671639),(221,4575283464424686731308),(222,41875144472761036015101633318016401552),(227,810742502202318980),(234,13208949690512576405571),(235,131954348261448),(237,767611684168060962188527058950),(238,262474118076966323544475885574),(239,13245334269153927553118),(240,14430027935),(241,1108012517094187143),(243,819750800968704134),(244,1035923583082487942),(245,1035927981128999046),(246,1035927981531652230),(248,16980517033),(249,9371891814639795150901),(250,1761413),(251,4575283472122476249132),(253,11363757363134139375652),(255,945894393560867997995703713862),(257,1605789),(259,41873258042763377266336601142496501801),(260,14765711519),(261,6247269379963503064912011374772230),(262,139104328802438),(263,16711999654),(264,500946821961624773695481621470613831303213),(266,4686036011203685048382),(268,1134981881210470472),(269,5192928282310885479775090806866076),(270,968378384228016278),(274,940931148534693700615275003949),(275,8154032906459895627836),(276,11363685274753373151252),(277,421967749342159459622661977496996930535428),(278,124257968726189),(279,5111711971772587440219856609452180),(282,127008023134343),(285,110511657312413),(286,38388007003782237519675452),(288,38388007003777839204311069),(289,314468809833462620625018650655),(290,14093884496541143916583),(291,314473646274736963220564008998),(292,729665063049306246),(293,1139537163924217958),(294,631425288912419899384035377314),(295,623997044287580255077382029444),(298,14093983877),(299,51509329287318229683920250671667920900),(300,17181630623),(303,4828269244114166887945519191159154856819834884),(304,70126036245180515852959892),(306,139654688727166),(307,113945095885355379520225302),(308,16711999542),(310,8744644003431160627348),(315,37783433354935644885262384),(316,14429618309),(317,131951194325124),(318,72845455265533977341165713),(319,1747420847360221188),(320,8194355942810861777645007886712854),(321,1135044011403042949),(322,36573843258872980180303901),(325,140754603008190),(332,37783212016539602115731488),(333,77075699505508196780597405),(335,1044962122109862054),(338,1387141674136010772),(342,4464580473187998277652),(343,136905774579798),(344,140204713058492),(345,111225344864159681416273961),(352,7708078258235046549356053585633300),(354,123617277219031559224901678),(359,886430053757696631726078877737),(361,67),(364,1108003719121903763),(368,16174997697),(369,8214655695967844510660144619077663),(370,130870721258093759498174490),(371,5152281742740121750094793346826382),(372,140754602827966),(373,9445732869870665818258),(374,15938558905564990767164),(375,76776087812551869449257115),(376,14429691997),(380,132506654638189),(385,11806208965891655467037),(386,729663413714755716),(388,11363757335096324431892),(391,314474553079606474609265123348),(392,314474552821352054828417941533),(393,14020088513050138124341),(394,7181353014),(395,1080982118203539588),(396,124826276857168573095288894),(397,140203907358879),(398,1072091135268264128056886992937),(400,1139510223473844372),(402,5152281742740121736583994464714894),(403,7084410015749225414812),(404,114856106887287382635020348),(405,8486403093895547002934),(406,1966243),(407,287228385538451353318900097044),(422,16711999614),(423,9187518941798292955177),(424,16712081623),(425,869299742987010207),(426,1148524020670759074),(427,3416349),(430,860288145685758111),(431,1148522920622260386),(432,1148522919883980959),(436,1148555360443162783),(437,4686036011203483729982),(441,1035937876733272169),(442,6004187518583481351833409825325064),(443,129757540163717),(453,1157531217173840008),(455,6288079339711810069739033793568809),(456,314473344264642967556124303377),(457,765085332285368784425711026229),(458,7646782895130054670844387771531317),(462,11806208975237504294929),(468,1468229558448218118),(472,38387453448309597328900127),(473,1080969473349263401),(474,1117024662406365289),(475,9408924972660920287408),(476,3651220003732659028513435479777312),(482,16712122609),(485,1135017065582633047),(486,1148544913740587143),(490,140752388227265),(492,1837526928123854914),(493,63140865403076393025504961003912642606),(494,933444573054567718107344601165),(500,314474553190408538990240464925),(502,123615100264526885496700934),(511,16175128791),(524,15385147558008279416877),(529,886458763938104537795170590758),(535,2072769),(542,17181941920),(543,10872856710),(545,140202162651329),(547,122060220711062),(549,38388007003782237519675484),(550,1080990365681393769),(554,108203546837467422681391177),(561,139103657238630),(565,122407650373614628820762655),(568,32040039506532928508674078),(569,2150170653798176430891213466746924),(577,16980582548),(578,140754602877137),(581,1153061707239317664),(582,16980582588),(586,1153043564357484701),(589,14093884496544365289527),(590,314474553079777614144219832368),(594,140754602827839),(595,51177732271744540592822693277680771078),(600,609138438975003871658447847592),(606,38388006967746290789048373),(607,140754602819744),(608,140753663410321),(609,16712081567),(610,16980304020),(611,11363757328498919055401),(612,2576165636215955190222519139557405),(614,1396163716931960851),(615,3651220003732954158389372244975645),(616,1648386740300070951),(633,37781330218940160975044630),(634,4132570628148563394604),(635,15839592611),(636,38385793119740276307787798),(637,2150098843603716459575852614696964),(644,124826276857168573564903465),(650,69517404073944176476626992),(655,33853944816841031409844268),(656,15385147558008749203492),(658,9445818464105330507949),(667,8781695141208057847974),(668,38085258972482822010683436),(671,3651220004337564696208417439096887),(673,77380661380303427321823394),(674,17181671617),(676,1080990367828877417),(677,720658413684662405),(679,5111761502976050173715964948095124),(680,41875144485144063923347094947568451728),(681,1720444884026351671),(682,124826276857169123924820030),(692,93998668456996079970009126),(697,77077913376038258994585776),(702,14765162643),(706,132506050961601),(709,1130507972356915350),(719,140754468438164),(728,1139528366354800704),(730,4686036011203080978492),(734,4612240023311276851246),(737,1085498366979784846),(738,309517049787001539225647628292),(740,886458763716739102561779728391),(742,8486403079601895841820),(743,110511791423625),(746,1711436585126035516),(750,36573843258872979710517265),(751,17181573277),(754,139104396083388),(756,113945944534689999508381741),(757,140204713058519),(765,140201223004320),(766,140203907481759),(773,252559716987521837670137520149),(787,8191322747111268933782),(788,3481897),(789,1769950938648330244),(790,1787965337157812228),(791,140204443951261),(792,1751958533056086060),(793,1823994134176776196),(794,3318039),(795,1842008532686258180),(797,140202162667655),(798,126035128903311657187844116),(800,9150202127933975830577),(801,279807093712908628154984661040),(802,2576128491667288936085707345477676),(803,1646755),(804,76776087821556870351945888),(805,14765236371),(807,756672915240050728),(808,3318031),(810,3481873),(812,126035017979635242799349786),(813,11437553313092724973609),(816,3252503),(819,172884213875445638383925584918761343156265),(820,3383583),(821,3514655),(822,11363757332347545362452),(823,9298240001318151618724),(825,3252517),(828,98967322140813),(829,8117346605888185802900),(832,3449129),(833,11437373174605322436639),(834,2039860),(835,3547433),(838,1783483730447679532),(840,1819512527466643500),(841,1842030525603495980),(842,1824016129241743426),(845,14765162629),(847,3547445),(853,3547447),(854,11806479192865823432752),(855,2150190453584585897409895756611588),(865,3547457),(866,15237582629113283747895),(869,3449161),(870,3481929),(871,16174997705),(872,93091568047714663261249556),(873,124804368744580),(874,1783483732595408962),(875,756685010740740136),(876,900800198816596040),(877,63478344906699133715565043604680835127),(881,3383639),(882,16846127252),(883,103669226418631032005124134),(884,3514711),(885,68312426258419626032734356),(887,3911128627874894463004),(889,419247152002633912475140212974032112369668),(892,963850593599782998),(893,1287492560139368545294286688175872666754491010304598645147595415437356),(895,77380661434359816989802658),(896,4237560836368527143661732119190180075340447750),(897,3449191),(898,3481959),(901,117653515976744),(902,136900472389672),(903,1445725307562344510),(907,2576153250165031468994611160285204),(911,3481969),(912,309519165997558261120770621469),(914,15237560107816880586802),(915,114855184725738376880095292),(916,36574286156377732552196128),(917,108202698242201285311119367),(922,16980263060),(924,96718677764131257546350633),(927,1139521217516175494),(930,1134992872366907445),(934,1724914395572043808),(940,10804756496),(941,10804772880),(942,51177630760659505729110241412768743430),(946,1044956072983822504),(947,120957017776273),(956,136905774579814),(976,9408965499556786864287),(984,38387896273748508990152742),(986,4686022490505305563183),(989,999917325514866823),(991,16174882949),(992,8195039304452853096163089016373292),(995,77078245444448234050519202),(997,19647258425752038611853334),(1000,140751918071953),(1002,140203907670182),(1004,9076870068535266394247),(1006,963850594338021462),(1032,1004413231111372936),(1050,9408663734191356371094),(1053,314474552304843223513463783446),(1055,140204713058524),(1077,14020660472952130461788),(1085,11806208974138932191261),(1086,626473226892776309469433274421),(1087,1720444885033271358),(1088,14093884498192558907423),(1092,3383607),(1093,3416445),(1094,16980517024),(1096,1153061708313116883),(1097,1153060609606951132),(1098,66496823748563254385983628),(1099,2072817),(1100,1396149973036736534),(1101,11437373172956055117855),(1102,1153061709319733421),(1104,140202162667679),(1105,3383679),(1106,314474553190408551085539557407),(1108,14430052502),(1110,8053588008),(1111,141303955292224),(1113,14765670581),(1114,3121473),(1117,8053489704),(1118,87421241950344),(1122,11437445230550093045801),(1123,12952453160),(1129,1724914395571945504),(1130,2629943),(1131,85769960357916),(1135,11363739315200122454036),(1136,92368976379944),(1137,140751448309919),(1138,136349442048052),(1139,1153060609002799292),(1140,16712081639),(1141,140752387833937),(1143,14765711508),(1144,17114833132),(1146,16979828883),(1149,37783101318059661904527406),(1150,3416373),(1151,1116972980930379896),(1153,11342381110),(1155,117658549403712),(1158,299616552193046385068060434461),(1160,140754468716703),(1163,3383655),(1165,17114833084),(1166,140754602819743),(1167,140751448629408),(1170,118207634505758),(1171,83021986971678),(1172,19647332235249081842450464),(1174,14094508180),(1176,2109551357672841624852033526038545),(1177,314474553079777614144354091049),(1178,2576175539735826751410799137669158),(1180,11437553318590417354790),(1181,89464975227449398050234376),(1182,38385793119740276106379296),(1186,968384434092408967),(1194,38387896201690914952200230),(1195,9445881521099197178046),(1199,11363716799950899028004),(1200,1396149973036736550),(1202,11437553318590417379366),(1204,14020097521899197399100),(1206,314474552304843223513463832608),(1207,6973540362734121967669),(1208,287221736446443471758726266900),(1209,9445818464106941382829),(1211,37783433354935644281241632),(1212,114852565098911132782436397),(1213,11437445226701668032534),(1214,33853944816848729199362092),(1217,314473344264642967556124303389),(1219,1116980128896811128),(1220,792721505079361672),(1222,1396146124611698710),(1223,14093623317),(1224,127558516768901),(1225,8855148793948214386743),(1226,8523395679379461947524),(1229,9408947493956987871391),(1230,7674566190327676371077),(1231,5131994375935777747448446611333268),(1235,11437274089915827929119),(1236,287221736446443471758726299680),(1237,89464680079549715785760804),(1238,14020088513050473570349),(1239,7084252354570109820981),(1240,549702808282049995722986807438),(1241,14093884498192089227295),(1245,14430011540),(1246,14093884496544566927454),(1247,3137895),(1250,2150190453584401461496005454520324),(1254,100616186814596),(1255,12618018854463328534550),(1256,14093884498192089145375),(1258,140751448309855),(1263,140753663352992),(1264,1035937873579024425),(1266,1116993323036344440),(1268,9076843046387410083975),(1269,13490094227),(1271,14430011573),(1277,111225861422538290866479152),(1279,9408924972108614082722),(1281,11437373174605322534943),(1282,140752253083681),(1286,140748226551901),(1287,1720444885033402430),(1288,9297978754048064987190),(1289,9298194926832661831741),(1290,9298059818841827450941),(1294,933445176853336177676560818217),(1295,1080973869852729385),(1298,4686035992508094652447),(1300,11437553330685045284895),(1302,36574286156377732686512160),(1304,314473344264642967556929617951),(1305,92368977051688),(1309,140753663410396),(1311,990891434696556676),(1312,287228385649131817761157406740),(1315,11806425149670160670752),(1318,1396163717401862163),(1320,108202698242201285109932073),(1322,17114521801),(1324,11437553318590417354774),(1326,108203546837467972772839494),(1327,1720444882952609823),(1328,1657386792460812368),(1329,1711436585663029340),(1330,14020088509750529499195),(1331,1892567),(1337,77681601346915056227614860),(1340,210015244607582),(1342,14429888669),(1344,11806488233050628382752),(1348,118207567093831),(1349,118203875909655),(1351,631424986976067842368691495062),(1352,262463237855265752723526688774),(1353,1720444884026400827),(1354,11843278096073809510408),(1357,1080990367828746281),(1362,314474553190408538990576066592),(1363,11806425149670295044137),(1364,2941239),(1366,14093884498193834369118),(1367,93699942342885263777652774),(1370,11437445232199360462895),(1372,7674638256168252850309),(1373,17114341535),(1375,17181515935),(1377,4686036011203080994878),(1379,16980148372),(1380,11806479219254303899693),(1381,1153061709118619847),(1382,140754602918048),(1383,135254360342687),(1384,127558516547717),(1385,7342560826347343609896),(1386,905312595342336132),(1387,135254360342678),(1388,262474118076930293647676858374),(1389,136903627292819),(1390,14093884491596093440062),(1391,16980582631),(1394,132506990731428),(1395,135254360244374),(1396,14765596820),(1399,1126035162276708530),(1400,14765670533),(1401,11437553318590417379350),(1402,111225344864159680946511889),(1403,1153061708312854687),(1405,140754200477897),(1407,120959769223301),(1409,9445881521099398504670),(1411,17114521759),(1412,14430052500),(1413,122060555944017),(1414,120960709091488),(1415,11363739317949035880468),(1418,140754603090110),(1419,1153025968950206614),(1420,1720477),(1422,945894393560867997995703517246),(1427,127556839309448),(1430,1139548160517439645),(1433,14899929271),(1434,14765236357),(1435,8892393620046341374120),(1438,1085495067035598984),(1439,1646739),(1440,19647332235249081641074710),(1442,17181909223),(1443,14093884498192558989367),(1444,16980263069),(1446,17114800360),(1448,16510541974),(1449,1108007568553951367),(1450,135254360342663),(1451,16510541959),(1452,16980304029),(1454,136904097587335),(1455,13208422760010325221414),(1456,136903627784327),(1457,9335174033410109112488),(1460,1761463),(1463,118780872779649556926545964),(1464,1153061707104641181),(1469,17181671584),(1470,140754602426525),(1472,1646727),(1473,138554573168781),(1476,8191295709020763144342),(1478,1396180210076278806),(1484,14020088513049064284205),(1486,115457101755155196991250463),(1488,111225344855152482161532945),(1492,309521584107501446457467330589),(1493,74959636536262336344899704),(1496,314470925933311831188131192863),(1497,11363487112520941248532),(1499,1085464276951482504),(1500,89464532510089730620424200),(1501,132504641650884),(1502,14093884491595489198127),(1503,16980304053),(1508,108202919607636518030991401),(1510,111225344855152482161532969),(1514,3568538478916091037698768639644746277009375238),(1515,14905446628856040955950),(1516,6198808639032118452264),(1518,111225344837137533896097839),(1521,14093884496544566591535),(1523,93091568245876895357747245),(1524,115464222261428487545389103),(1526,623994323909180582197724250245),(1527,314474553079782138635239276582),(1532,120959769247903),(1536,17114833127),(1538,589388334651804284785403324724320158236678),(1540,9445881516149381136557),(1541,1153061707239112864),(1543,11437373174605322559519),(1546,6247705149968904236928393518678020),(1547,1148557004878659741),(1549,864778549764063296),(1550,419247152002633912475140212972383449022470),(1551,9150296695277598728215),(1558,1108013067185963174),(1563,314470925933343354736255344681),(1567,139654687866944),(1568,89464347903039054343880711),(1571,7261417109033268289162141384499241),(1573,11437661439067005837365),(1575,1080990367829262441),(1576,139104933036264),(1577,122060555944081),(1580,8191210140627843072145),(1583,13577312602188096577573),(1584,1108012517094465702),(1585,111225344864161882050240585),(1588,17114800369),(1589,11363716799951167463444),(1594,89464347903048400192700433),(1595,16710631476),(1597,131406405173408),(1598,756683909819277361),(1600,122406174444905658178387972),(1602,7084369465202650300469),(1605,129756533653668),(1606,9076870067985174544519),(1607,8855473093258928529472),(1608,140753662902431),(1610,62870636648581770356424849),(1611,14093884491596093415511),(1612,166648580784930822),(1613,13960290473),(1617,9371981927318366920809),(1619,900825486711251008),(1621,1035937873578999895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539998 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb741a788e90fe1 0xc5e18b8994869f 0x1c021a7c34f0d09 0x23f45a3896503a2) (w 0x1d5c05d85111112 0x9dc35c86bb0e92 0x9c439c831d09f2 0xa3c2dc82b7008a)) (q (w 0x9de18081470b2e 0x12ac0a28191045d 0x115c24f84ed168a 0x16e418985d30a32) (w 0xb5400085970602 0x2f8c305422f823a 0x228c5798965054e 0x1d243a086ab0d3e))) (q (q (w 0x51c0658277045e 0x414783010b2e 0x11425985b905aa 0x4741a78269056e) (w 0xb7416d803d15be 0x14ac3d8422f869a 0x84c10784b10392 0x2d341328283049e)) (q (w 0x166c24f84ed11d2 0x172c01e8269056e 0xd3201ec2dd0546 0x8bc63b803d0b72) (w 0x265201ec22f035e 0x81a0d7c3170202 0x3e40b242078676 0xadc02286ab063a)))) (q (q (q (w 0x172c1034165851e 0x83e2328788840f 0x1fd2117c307154d 0x1094136424f97b2) (w 0x93c3f242658b1e 0x209c1838788849f 0x1f2423d80c284d3 0xc04187426d8c32)) (q (w 0xa0e19c84f284ef 0x165c1858be70ba1 0x25a40a582a885ab 0xc1c2cb828f0622) (w 0xc5e2dc8976861f 0x25c21a6c4610c95 0x26aa1a7c28f0676 0xccc077436d83a6))) (q (q (w 0x76405d820a81df 0x2ad44b082bb0c62 0x3bc35686b91112 0xaa401181b70ce2) (w 0xa3c2cb8301054e 0xdc42d688ac8737 0xef6226836a875b 0xf3e3ab87071639)) (q (w 0xdc43cc818b1921 0xf4e5198b088317 0x31621f0c487151d 0x185425f43f5890e) (w 0x1faa202c7f707f3 0x101c3f48485089e 0x18541d687f3080a 0x1612202c19b0fee))))) (q (q (q (q (w 0x222c26a819b0166 0x27441a5874f1586 0x164c2dc818b08de 0x188c20287eb0c9e) (w 0xeb43f982c70fc6 0xadc46340b38d9e 0x1fb429683bc8317 0x1fc420283ad0fe6)) (q (w 0x1e641a581670823 0x1f8c05984050222 0x4461e9841d0316 0x115c0be813d0fd9) (w 0x4512879917f2 0x172c05987f10fce 0x1f8c20283ad0fe6 0x2ce08887eb0316))) (q (q (w 0x28943be823b0f31 0x101416680010166 0x4443f5818b0fc6 0xf4c3f540b38336) (w 0x2cc1d687f30c9e 0xe641d589448223 0x2cc32787eb0222 0x314a059c3ad0fe6)) (q (w 0x5d43af877d08c2 0x1d92088c17102ee 0xa4408413d8732 0x26ec16c810b0dae) (w 0x5de573841d088a 0x37c0bb84271611 0x1fd422f80de82ef 0x1fdc3f6852d077a)))) (q (q (q (w 0x16ac0a9854d0b4e 0x295405987e502ee 0x37e1d586cf0fe2 0x1efc59f8ad31775) (w 0x16bc26a844d167a 0x37c3f5864f0b26 0x1faa06fc7f30732 0x113c3fa8001177e)) (q (w 0xdcc2d785930b2a 0x37e3f980df0fd2 0x5de20e816706e5 0x164c3f2824f1219) (w 0x277a0bec77d0fea 0x66c1a584110c46 0x5f63fa817d080a 0x1fdc1c2824f0b69))) (q (q (w 0x7844508051022a 0x11840be8799030e 0x5dc23a88ef08ae 0x14620e87350fea) (w 0xe7c36b41779466 0x10b45aa8ad70202 0x107402887f30b3a 0x5f60ba831080a3)) (q (w 0x5f43f283ad01bd 0xc3415488fd0e62 0xa3c31d877d0fee 0x238451980e10b2e) (w 0x10743f780510196 0x29f400040518f32 0x14b401e87ec81bf 0x5f63fb87f10c4a)))))) (q (q (q (q (q (w 0x152a0c5c5970c79 0xa74000423b8306 0xa762d688ba849f 0xb3622186150909) (w 0x216cc1e509a5 0x394000431f863e 0xad615a800081cb 0x2168c2d10001)) (q (w 0x71400041c18382 0xb7e15182de838b 0x20e3c2a3038d 0x22cc00043238646) (w 0xef64f7800086e7 0x21e9ca3f0001 0x4ec0004405977e 0xa6e14d80008277))) (q (q (w 0x86a208c2a316c5 0xa8c59b421b8546 0xc9e15183268827 0x2c21bbc3770001) (w 0xa8c29f40b18546 0x108615186788837 0x15421dcc2a30771 0xc8400044258546)) (q (w 0x109e151854e8643 0x221dc2a3099d 0xa8c0de404d809a 0x43e151810e837b) (w 0x205bc0b70001 0xa8c09e400184ca 0x99607b8282827b 0x3102037c06f10a1)))) (q (q (q (w 0x11b4121428384c6 0xa8e238887e8487 0x3ec1a083470d21 0x3600686330cc6) (w 0xdc4483838716f5 0x6dc0e882828683 0x1a541ec86750c6e 0x3342dd851b0b7a)) (q (w 0x1e2420c85d30baa 0x117c2308859036f 0x20dc429834108ae 0x8c398888b0d0e) (w 0x16bc39d869f054e 0x2054156828f0b2a 0x18742cf4283858e 0x115c23081b68683))) (q (q (w 0x222c147883710a6 0x12cc0d041b78046 0x196c05e850f01b6 0x146c3f585c50956) (w 0xb5c39285d30a32 0xec2dc85e9047a 0x107c30a86f910b6 0x10ac5bd84170b1a)) (q (w 0x2164393839f036e 0x6c401182830682 0x1a1c34f888b054e 0x1cec398872f0d56) (w 0xab42ca85af0196 0x241c2d68853051e 0x1534163881506e2 0x134a05ec08b0782))))) (q (q (q (q (w 0x7941dd8c6118f6 0x132206dc58d0b06 0x291c3f941a18b2a 0x291c0c586ba836f) (w 0xa0e17b82c483cb 0xb1627d8c410c65 0xba21a3c1d312d9 0x246c247889d064e)) (q (w 0x4f41da43278c12 0x16a416c413d89aa 0xeec3d581a7103a 0x1cd216cc143002a) (w 0xb6421f801b083e 0xed6071869a85b3 0x165c47e888b0581 0xeee31586ec8583))) (q (q (w 0x922060c0c11151 0xe6449683d1008e 0x101c1d58475083a 0x30636780c1065a) (w 0x1044124c4fd18a1 0xae42bc8a508757 0x1cec39786ab122e 0x16bc29087308887)) (q (w 0x1792222c593061a 0x12dc557444d8a46 0x11dc245445d8742 0x110e0e9844288cb) (w 0x12160e880f30579 0x2b62243c1b31771 0x1a7c1058c0505fa 0xa3c17f8b408417)))) (q (q (q (w 0xbfc10788588913 0xb2c40a420f8602 0x165c18087268917 0x7f433f888b0d0a) (w 0x2164165881503a6 0xf4428826f0906 0x209a247c7eb00b6 0x1384247849985b6)) (q (w 0x1f743f588430ed6 0xac016807500ee 0x4401e88510052 0x3ac45e87a48053) (w 0x1de14782bd134e 0xe7c247c1b10e4d 0x1a8c47e888b12be 0x1fac0e9859700ee))) (q (q (w 0xc1c01e885105ba 0x128624188590932 0x187c42d813510a9 0xf442885b30c1a) (w 0x2d1c5068934826b 0xdd4030876a8963 0x2bec26a840d1086 0xabc5a68c69123a)) (q (w 0x3c09a84b110b6 0x18a43ab81910256 0x128435386ab0f12 0x20540e9828f00ee) (w 0xb743f5803d10a2 0x216434283010b2e 0x38c16584990906 0xb6c42b40298052))))))) (q (q (q (q (q (q (w 0x91c3828b5e80ef 0x259429681358d4e 0x117c13643758676 0x136c1ba885b055e) (w 0x1fac0e983ab10aa 0x6f2136c03d10a2 0x11841a6862f081a 0x6f607081910bbe)) (q (w 0xeae43d88d5134d 0x103421f80830255 0x249c0c3891d002a 0x6f43c483ab0f4a) (w 0x1f2442d82af15f6 0xf442881d30052 0x205413688590602 0x209c3f586850596))) (q (q (w 0x255422b8a048053 0xcec2dc8935127a 0x216418085970052 0x74c342828f04da) (w 0xf442882cb102a 0x91a014c8270fd6 0x122c0dec1d30676 0x21542dc84db0a5a)) (q (w 0x183430f885910b6 0x1dc41380290c32 0x215c01e88510fd6 0x1e92014c85705ba) (w 0x3bc13f40778672 0x91e180892881df 0x2312136c5bd0ba5 0x215209ac1d3026a)))) (q (q (q (w 0x1fac27284df00de 0x384049878884ff 0x14a2157c0290196 0xa5c07d448b8bb6) (w 0x110c49c82bf0082 0x13d433081d309be 0xcec39d86ab0d1a 0xafe16388268083)) (q (w 0xa9c00f81b30019 0x12661478595055a 0x1dac263805f0019 0x97414488591276) (w 0x1264179838d0562 0x23144c6848501da 0x1cec35586870d3e 0x214c0e984df0b5e))) (q (q (w 0xa3c2ca8613106e 0x174428c841280bf 0xac617987311116 0x16bc26a82e90ae5) (w 0xe3442c85b70562 0x27fc29d81a312ae 0x184c3e4805f10a2 0x1ba02fc7eb0b2a)) (q (w 0x16bc39d86ab118a 0x17c198835904fe 0x22c2ca82d70fd6 0xa440a831b0f4a) (w 0x215415f8827120e 0x1be1c582de80bf 0x1bc007835b05bd 0x12bc11c80388347))))) (q (q (q (q (w 0x1f1c0d142398386 0xb7a0d1cacb0c06 0x2b1c312427f86a6 0x21d413986668563) (w 0x215c430881d0ee2 0x129c3c5427390d2 0x263403581d103a6 0xc6e34f86ab051e)) (q (w 0xc6c3c08445103d 0x1cec398888b10d6 0xd0413985950b5e 0x23c01c81b10066) (w 0x96c55c821f026e 0x6140b68389070e 0x9fc15880b303ae 0xf0403780eb001e))) (q (q (w 0xe841eb84d505a6 0x1bea007c41d07a2 0x14b42dc81fb1732 0x205440b881f0882) (w 0x1cc4445873b0d3e 0x1cbc45189170dc6 0xc6c0c7849480df 0x1cc4445886b00de)) (q (w 0xb4c2ca85af0e76 0x4aa037c41d082e 0x9cc03780eb0336 0x6c42108033032e) (w 0x115c1698529095e 0x1cfc20e858d0472 0x13541e080b303ae 0x68c0f5800f0742)))) (q (q (q (w 0x8e42c18589083a 0x6c57484570b1a 0xfbc1f983af087e 0x13fc27783d107e2) (w 0x173c64d83d70a06 0xb7c3238399167e 0x326c1cc83d70a06 0x3e3238b3f0b9e)) (q (w 0x1fdc32783010b69 0x2972037c7eb0fca 0xa9c10c88630af2 0x14a425781b10a42) (w 0x1cec34f8731004a 0x16542d7872f122e 0xf7c10881ba811f 0x2a4c2bc89fb067a))) (q (q (w 0x9c455385b50566 0x2154413852d0972 0x1a7c361808f10a2 0x1cbc45189170e76) (w 0x16542d787370e3e 0x2ce1078826811f 0x1e0a09bc4610e89 0x4dc4188203088a)) (q (w 0x9429484af0362 0x23e22b808f0166 0x216c01980250cdd 0x1be22b806f011e) (w 0xc044528abf0f55 0x1cfc22b88750b2e 0x1bc42b882f10ee 0x13fc26a83c10562)))))) (q (q (q (q (q (w 0x8e40d18ae90742 0xfbc21f801b0b1a 0x140c27783f1075e 0x326c1cc83d107ae) (w 0x162420e8b3f0b9e 0x3c16386470b06 0xddc24582b4801f 0x2ba411c800f038a)) (q (w 0x163c1d7843f0036 0xf5c27f83d10b1a 0xe6459f86470b9e 0x1be2ba85d0801f) (w 0x23e163866d1039 0x6d42bc81390de5 0x2ce15282a90366 0x3a0b6c26317b9))) (q (q (w 0x2e0413d400f880e 0x63e0078159167e 0x13fc2048ad507ad 0xe6459f800f02b2) (w 0x27aa007c18f0c8e 0xc040f240d981b2 0x65e20e8b1882b3 0x5bc072838505bd)) (q (w 0x5dc1f981150f76 0x41c0f087e30b4e 0x61c0868acf08f2 0x43620e80c10b5a) (w 0x1fd4202842f05bd 0x43406085ad00a2 0x43620e8167056e 0x4360868b690fc5)))) (q (q (q (w 0x1fa20b3c1890921 0x4343f5844f001e 0x5de3088b14821b 0x1b420d1c1c10569) (w 0x28cc39a41b38b2a 0x16745ab41c1883a 0x7060e0810d0fe6 0x41c59980510fc5)) (q (w 0x167420e803d0892 0x1fcc0e080c10fea 0x22ea028c475021a 0x1fb416587e3097a) (w 0x1fcc1d687e5007a 0xb2c3f941c1821a 0x61c24b41e5821a 0x7043f8861f0816))) (q (q (w 0xe6a0e0c10d0fe6 0x88435d868511fa 0xd843af80af0fc6 0xba42068c7d06ce) (w 0x61c03f84970fe2 0x1fdc306862f0efa 0x1f9c3d987ef0382 0xeb43f2803d0fda)) (q (w 0x2442057c10d0fe6 0x1fcc057811d0c32 0x3dc24440af821a 0x1df438681c18672) (w 0x1f940b8829d0322 0x1fcc02887eb075a 0x7ae0578799021a 0x1fac1d8840d18f9))))) (q (q (q (q (w 0x1fcc1d687e500a2 0x1fdc3f88111021a 0x1864306861f02fa 0x1f940f584910926) (w 0x1e6408687f3075a 0xcfc3a64111815e 0x9943f1417d9366 0xeb43f286850596)) (q (w 0x4343f980510fd6 0x1f94230877d02ea 0x1fd408687f3075a 0x2bc3cc811108be) (w 0x9242088684815f 0x15b415441118fe2 0x32c1798455051e 0x120c24687030d0a))) (q (q (w 0xf3c56e869f0ea2 0xeb43f287f702a6 0x153462780af08ce 0x1fac00787e90746) (w 0x1fcc01e87ed00a2 0x7ae0f287e3021a 0x123423f80e10435 0x1a1430285990906)) (q (w 0x4343f983ad03d6 0x1fcc08881e5015e 0x29346024111821a 0x25543ab81d90d56) (w 0x165c180828f168e 0xb2c34287e302a6 0x1fb43f387f70b72 0x1fcc1d687e5007a)))) (q (q (q (w 0x119c02887eb021a 0x11ec08887f5015e 0xbd46354051815e 0x43619e8bbc815f) (w 0xf62088c22312bd 0xfc44c415388da 0xb5c028403f92c2 0x114162869083cb)) (q (w 0x61c44641eb856e 0x19dc19b8b6e841f 0x1c05d81db1132 0x1a6c4c341db851e) (w 0xe02108c187021e 0x1de0b8818700ee 0x86622f860916f5 0x30c193858306e5))) (q (q (w 0x182410c819108f6 0xb2440e421b88be 0x2ecc1f281ba843f 0x190c52f810d015a) (w 0x18445188fd0caa 0x1afc19f846f0806 0x1eac3b886b90d76 0x5c40c38199036e)) (q (w 0x17ba11cc05104e2 0x7dc2b5833508d2 0x155c2988c1d0376 0x228c13882ff0ab2) (w 0x2ecc35f871f0d72 0x17ba0ddc6bb11fa 0x30740ee856b066a 0x7f4233810d03fe)))))))) (q (q (q (q (q (q (q (w 0xff41e183c70922 0x228c48b827105fe 0x2ecc35e86810d72 0x542086c6bb11fa) (w 0x15640dd83e307ca 0x1afc1ab871f021a 0x21a441e81b70d76 0xbfc11c805104e2)) (q (w 0x5d400a87aa821b 0x4f410d8877021a 0x1e3c47f803b043e 0x32c07180e101ae) (w 0x67444b886f0b96 0xb1c41787d708be 0xc14095403b903a 0x1eac3b881050d36))) (q (q (w 0xe0c19f817102f2 0x43620f87d706f6 0x546138890300a1 0xb1c417845f0219) (w 0x53c3d5410d8e6a 0xdec4f28331067e 0x4343c78191006a 0x117c21882c7105e)) (q (w 0x2bd2086c735083e 0x36c3b888610a5a 0x4f44f2801b01ba 0x21bc0c882c9006a) (w 0x20bc3eb819d112e 0x117c218881d058e 0x36e01d8735083e 0x2e7429582d910c1)))) (q (q (q (w 0x543d581750762 0x117c3eb83b50036 0x36c3c7841f0b1a 0x1ae435f88a30e3e) (w 0xec0a88735033a 0x21bc40e82c7105e 0x37404640db912e 0x149c0c8815d13ca)) (q (w 0xbfc43e878f076a 0x20bc3eb819d05e6 0x117c218881d058e 0xec39a841f0b12) (w 0x54406d810c827b 0x2074163882f0076 0xee09e889710de 0xb1c01d821b10ed))) (q (q (w 0x1eaa01dc7d7103a 0x5c40c3837f0096 0x78c4cf404b8676 0xc643d58861002a) (w 0xc841bd86b9024a 0x6c025858f0676 0x163420f845f076a 0x86c43b87350b06)) (q (w 0xec217882f0fae 0x2eaa06dc89710de 0x36c27c82df01d6 0x21dc41782b70096) (w 0x107c3eb842f0436 0x2182025c7350076 0x1eac0298c2d1762 0x574046821101ba))))) (q (q (q (q (w 0x417f878f0322 0xbcc2f185270946 0x21dc41782b710de 0x160c218842f0436) (w 0x1f5c00d858d0b12 0x1cd420f845f076a 0x236206809e80a7 0x9d432087710332)) (q (w 0x6c029804b04ba 0x21bc3eb8735083e 0xed4217882f112e 0x2d2025c45f0076) (w 0x5d40e04053881a 0x1ae42b586c4813f 0x2d041be834f086e 0xb9a05ac28f0676))) (q (q (w 0x19404e805308fa 0x261c05a81790ee2 0xbfc04f87ab030e 0x38406b878f11fe) (w 0x21dc02580cb11ca 0x10bc41783b50436 0x1f5c22f803b056e 0x12e2d286fe8077)) (q (w 0x2224451824512c1 0xec42b40658692 0x36e14882e4816b 0x174a086c1b105f1) (w 0x164c5d44125931e 0x2cc357872a827b 0x15e41488293036a 0x2ce27082a9054a)))) (q (q (q (w 0x132a0a8c33b0729 0x67440e415d8a8e 0x6a60d48892836f 0x2e820ddc5ad0051) (w 0x16541b941c18806 0x83c3d241dd9462 0xbcc42184e903ba 0x239c007885b0b12)) (q (w 0x117c0b8883f1126 0x14444681dd8c36 0x209c30d845f0352 0x77402841a9885e) (w 0x215c217882703e2 0x20520eec88d0376 0x60c62c41f1833a 0x7de1a58ac28307))) (q (q (w 0x294209fc13f0f99 0x3c42542119552 0x40408588fe8437 0x8e6007884e843f) (w 0x2f22034c06900a1 0x14b426d8aad137e 0x9260808ada848b 0x2ca12dc00f1099)) (q (w 0x49433640b38196 0x4962cb88fd1116 0x142131c00f1025 0x8c07442738a0a) (w 0x1364271886081d3 0xa4e45182a284ff 0x23aa14ec0250f11 0x30442742a382e2)))))) (q (q (q (q (q (w 0xac60128814854b 0x4fa162c3a10885 0x14dc09f42d789d6 0x6ac36984f70ab6) (w 0x9ec16b827b0036 0xb5c13d42d98036 0x247c14f42d78036 0xb5c09f819b092e)) (q (w 0x9ec311801b0356 0x6e00d817b05b2 0x7ea01dc44f0075 0x6243b3413f8b2e) (w 0x4e626d813882f7 0x14e20c4c32d035d 0x144428f41ab8a26 0x5b626d816c835f))) (q (q (w 0x106a0fdc1430875 0x5d40d0429f8b2e 0xb5e29888fa8343 0x572160c3010581) (w 0x4401a415d8b42 0x51e1808146806b 0x37216cc5b917d1 0xb6c04740dd831a)) (q (w 0x160da8004811f 0xa02006c2d30019 0xb74028418d851e 0xb7628680508503) (w 0x14217cc50100a1 0xa1c028430589e2 0x1ee03d8050850f 0x14203ac07500a1)))) (q (q (q (w 0x19c028407180e2 0x1b6036805080cf 0x142164c2c900a1 0x1e402841bf837e) (w 0x806100805080f3 0x142168c2d100a1 0x7bc0f34051840a 0x7a60f781e883cf)) (q (w 0x143a0e3c1ef038d 0x7bc041420583de 0x7be0f782de8107 0x1b62097c511025d) (w 0x8cc0e342df801e 0x2092119c4a9095a 0x13a416f4319801e 0x79e12881e685bf))) (q (q (w 0x94601e82db1051 0xc6e42c823d10b5 0x10ac34684170015 0x113c3c3400b85f6) (w 0x3ac03481ac8643 0x16b415b889903de 0x4860908824864f 0x3f608180fd0035)) (q (w 0x1ce2028c1bf00a1 0xcb619c89a711aa 0x1b603c806d0035 0x1b5434a80f10319) (w 0x174c2ea85bb0a36 0x1203cc3010b2e 0xe5c24740f18666 0x1b2c34083c918ea))))) (q (q (q (q (w 0x109c0b9418d80c2 0x3342e241738856 0xe7c0e187268683 0x2ad4078836c8387) (w 0x222431482b9099a 0x74c14786990d3a 0xd5e1cf83bc81e3 0xc1424f81bf1321)) (q (w 0x9540c1808286b3 0x84610888c486b7 0x228c56e8a890aa9 0xdfe09286a286c3) (w 0x8ca1c3c8d30bd9 0xdc40f742338b1a 0xe2e26c8bee8713 0x32620f82ef0191))) (q (q (w 0xbbe19d86db02bd 0xc7401f8a4d17a9 0x1aac3618337051e 0xbec635438d8d3e) (w 0xe6e0d583dc872b 0x146c09f83ed07b1 0x14cc50743ad91f6 0x74c1ba43af867a)) (q (w 0x8cc214437589b6 0x108a119c5030732 0x245c39d86ab03a6 0x9bc49d43b18e5e) (w 0x11d451d43bd80c2 0x110c22e83b08783 0xec639d86ab0696 0x1cc08c82790035)))) (q (q (q (w 0x119408f841d0c76 0xedc4b9824c80e7 0x102c60441198a76 0x4c00b801a849b) (w 0xd2c46240138032 0x21e4431881f0f5a 0x6620583d4802f 0x1a603480750035)) (q (w 0xe9c07981d904cd 0xe540d782c080eb 0x3bc01f875c84cf 0x9e60ba828481df) (w 0x68a0f4c25303d1 0x1ac25341a3863e 0x16bc39d869f051e 0x7c46f406b8b2a))) (q (q (w 0x74c076800d036a 0x1a7c34388c512f6 0x36355828f090a 0x1e842c5804f03d1) (w 0x67200fc10502de 0xe6c235404f8e72 0x1a4436383a90882 0x72c0e981d10506)) (q (w 0x280c34185750af6 0x1b8c39d86ab01ee 0x203a0b7c2f70e5e 0x15c0f341e98116) (w 0xa3c26340578faa 0x94e180831c83cf 0x19e033807104f5 0x20b2038c5b70249))))))) (q (q (q (q (q (q (w 0xd640c441218242 0x4040fa801a8507 0x168c2248b530203 0xc044d74285883a) (w 0xa1624082848583 0x2ee31680bb1829 0xe05d800301f5 0x145c289849b0629)) (q (w 0x3ee11f84f48177 0x8fe2d1821f15ad 0x6a10dc27f0435 0x9fe20e80d7046a) (w 0x6a18ac3050955 0x2bc447780d716c2 0xd8206bc457083a 0xc7619d88891896))) (q (q (w 0x24cc24e833f0f39 0x74c196431f84e2 0x1e341ba8780865b 0x6e630c81b886c3) (w 0x113430d815513bd 0x21c00d4155898a 0x19c0c98989011a 0x21e4518a0e80cf)) (q (w 0xf02046c9e90105 0x14c3b841938c36 0xdec57a817104ba 0x14b435c871906fa) (w 0x86c19d831d07e6 0x8d440e844710c2 0x2ccc425810b008e 0xbfc20e80c1041a)))) (q (q (q (w 0x1e3c0c9847510de 0x35c1788457008f 0x19a40b185c480a7 0x33406781490d72) (w 0x5d419f871700c6 0x21a423384790f56 0x21d422d859705fe 0x35c178878f00a6)) (q (w 0x124420a87708217 0x2074188817102f2 0x21a422b810b1666 0xbc43c7805310ea) (w 0x5c4188410b81ae 0x11d45998493103a 0x14c43a810b0c4a 0x21a41b884570bce))) (q (q (w 0x14e06b82f10f1e 0x21dc08f83b5043d 0x14e22b80d700a6 0x42e02981e5105d) (w 0x174443782d71791 0x231431183a10686 0x245c3a48493088e 0x1a6434f84751112)) (q (w 0x138440e85b90cda 0xb3443082c710ee 0x32c071827f043e 0x165c0cd82d308ae) (w 0x212c22c830d0216 0x20bc21788750182 0x115c20e842b00a6 0x14c178878e80a7))))) (q (q (q (q (w 0x165c552405381ae 0x4c1aa40d78602 0x52600983528217 0xd720b1c01306bd) (w 0x4c14d421b8026 0xa6e0098c1684ff 0x5fa0cfc013033d 0x4c061417f8026)) (q (w 0xb5e009843e8187 0x372178c0130a85 0x4c1e940dd8026 0xd5600989cc86a7) (w 0x462025c0130095 0x117c0c940138026 0x64e2d38b508233 0x20721aecb691039))) (q (q (w 0x245c167435f8592 0x174c1a587410f56 0x14b42dc881d026a 0x21841668877058e) (w 0x10bc43a859700a6 0x622166c84b09ce 0xb340fa818988ea 0x10bc43a830d115a)) (q (w 0x11a166c86f105e 0x21bc25e887508be 0x3ac3e587aa859f 0xa3c17f811f160e) (w 0xb341678877059a 0x47e1af88610f1e 0x1eac43a817501ad 0x107411a8acf041a)))) (q (q (q (w 0x35e40e85a700a6 0x35c43b84770505 0x1e3c08f82c9059a 0x2da43c782cd0712) (w 0x47e1ff80d78182 0x83606b82e1105d 0xa3c06680cf04ad 0x117c023887684af)) (q (w 0xc22023c0d70bd6 0x764355869f04ae 0x25a449a81750e92 0xa3c17f833b0622) (w 0x184403942838b2e 0x11c43a828310ee 0x20f443480530866 0x218410680d70f1e))) (q (q (w 0x18b2023c11f06ba 0x11a039c0f301da 0x22d439c4047832e 0x35e180833f12d2) (w 0x1e9a079c2731699 0x165c414886501ae 0x8361408046823f 0x41c23c81870c4d)) (q (w 0x4d4198834b0f3e 0xb2c40741359052 0x20a4296813504e7 0x6e209ac2db007a) (w 0x4d441941b988be 0x4d601e8a9b05b6 0x6e4567811f0239 0xb6c2ce803d083a)))))) (q (q (q (q (q (w 0xc0412982ec823f 0xcb43d742538676 0x10740dc8acf023a 0x4d408f83750b3a) (w 0x47e0298047041a 0x165c06b82cb0f39 0x10740dc8acf023a 0x2da441040d78b3a)) (q (w 0x83409a811f01ae 0x206a06bc053008e 0x165c129411f8596 0x20b40dc811d026b) (w 0x21cc106805305b6 0x11c06b811f008e 0x6c2408b5c80a7 0x11c029824903ea))) (q (q (w 0x15c44aa4053801e 0x81c43140d78422 0x11c1a880528373 0x1bac01780b0808f) (w 0x9ec213839f095e 0x11f40b3402f81ce 0x2c624f831480a7 0x118424f83cd005d)) (q (w 0x9d40338770805f 0x35a033c86f04ba 0xa3c1d184e103a6 0x16e4387804e81af) (w 0x27604e82d681cf 0x3252028c2f900a1 0x22d403c4167881e 0x275203cc3010706)))) (q (q (q (w 0x52c3b8829f081a 0x21d4188814702f2 0x61c4378869087a 0x215c3c7809f0f56) (w 0x18920a3c33b008e 0x212c0a381f58076 0x21dc023837110ae 0x51e40e88ad031e)) (q (w 0x25c414c80cf00f1 0x165c0bc82750662 0x115c43a877105d2 0x124c48e843d081a) (w 0x21bc1478869107a 0x1eac23f818705fe 0x8360238857013e 0x1aec08d840d0ee1))) (q (q (w 0x4ac065830911fa 0x182443a881d115a 0x261c0c3847f0922 0x4a42be4249876a) (w 0x3fa094c24900d2 0xe42168b830b1a 0x261c1ac839f037e 0x33c0c540398256)) (q (w 0x46c14c86bb00f2 0x1ec3b8817904ea 0x115c00a82d70072 0x21bc434883d0252) (w 0x27c3d5818705fe 0x182443a859710ae 0x11c456878f041a 0x1e60c78147103a))))) (q (q (q (q (w 0x2cd403489870359 0xdc45bd862511ea 0x1e42308191115a 0x1d5c5a3887481ff) (w 0x303c23786ab0076 0x215c43b80ff0f56 0x3fe02388ad103a 0x182406980690071)) (q (w 0x11840c88b7108fe 0xd34033403981c2 0x2b3430488750d5a 0x303c19c88890d72) (w 0x118407f80390f56 0x11c456881d10ae 0x63c42580790322 0x2edc04e810e8073))) (q (q (w 0x19e0c3828700f6 0x2eda03cc40b0bf9 0x1dc4143807b0146 0x1e443b831102f2) (w 0x2074434820f10ea 0x1eaa04ec039115a 0x11c42b809d013e 0x124204ec81d115a)) (q (w 0x64407fc47d0816 0xd34034412988c2 0x18445664147835a 0x1d5c4d988770317) (w 0x4a43d58c0f0d56 0x644230888d10ea 0x11c42b809d0f1e 0xe601c88ad103a)))) (q (q (q (w 0x212c04ec0470169 0xe61648038816b 0xb5a094c4e7188d 0x28943d581bf802a) (w 0x10bc43a8143103a 0x322a106c04710ae 0x20c12a802d0056 0xae0a485290306)) (q (w 0x4ac0b580c706b5 0x20c00882ea805b 0xe1424b840d1712 0x10bc0158217005a) (w 0x5423e819b0256 0x28943d58143041a 0x207401c842f10ea 0x53a008c04710ae))) (q (q (w 0x1184015cb7b070a 0x1eac008878f0336 0x20742178875144a 0x21dc0f7804710ae) (w 0xa2c43040118072 0xcc434c888912f6 0x165c30a832f011e 0x207455d87ab01ee)) (q (w 0x21d4186804710ae 0x23e01c81ef085e 0x52630a819b1815 0x5ae0cd840d07f1) (w 0x19ac1e484350261 0x1a9c35483970d9a 0x224444d8221085a 0x5241f583310216))))))))) (q (q (q (q (q (q (q (q (w 0x42e20183f908f6 0x4ac02d816b0ee2 0x20f404780cb019e 0x212c43784e710d2) (w 0x1eac07b86150336 0x4401c81ef1576 0x23e0238857103a 0x23c0c1cb7d0f1d)) (q (w 0xe40f7819b0c2a 0x33400440118022 0x1aac34f895f0cda 0x115c2e987490e82) (w 0x21a441e830d076a 0x165c01c804710ae 0x29ca047c01d0b72 0x118410181950062))) (q (q (w 0x38c23e808f0f1e 0x261c21788750336 0x11c42b8a250f56 0xc62178875103a) (w 0xcbc198847b0291 0xc342cb804710ae 0x42a047c42f10ea 0x21a441e877100c2)) (q (w 0xe4273804710ae 0x33c06586150336 0x21bc55d87ab011e 0x66c0b581831096) (w 0x207401888770c2a 0x7bc00880eb10de 0xfdc01340118072 0x14ac14484150a4a)))) (q (q (q (w 0x79c09885f30ee2 0x33c47e866b0eae 0xcbc35186a90d56 0x1eac07b834b1136) (w 0x16e4186846708fa 0x188c43a80190b2e 0x21a441e819b085e 0x1e3c01c804710ae)) (q (w 0x9e40e803903de 0x11840f786230a89 0x9e0088039004e 0xc6308847b0031) (w 0x9bc23d84c10ee1 0xe40238857034e 0x20bc03c87ab0c22 0x6445be408f8062))) (q (q (w 0x21dc308808f0f1e 0x46008881d004e 0x27443a4027858e 0x61c3d5817d011f) (w 0x21dc023885702e2 0x2d43128b7a813b 0x9c41782ff013a 0x1b0c02740b59096)) (q (w 0x25a458b87490662 0x117c43a86250b2e 0xe400880b508ae 0x9c41782ff013a) (w 0x13e425886f10ee 0xcfc23780e7011d 0x21dc008884b0072 0x13a047c04710ae))))) (q (q (q (q (w 0x20bc04787ab020a 0x13e4378011004e 0x212c42b81f516f5 0x4416384610322) (w 0xec43a408f808e 0x13c047878e813b 0xb5c2e3802c809f 0x11fc1b3801507c2)) (q (w 0x169401c8187020a 0x174a016c011009e 0x165c2de8c1d0682 0x14641f288f110ea) (w 0x2b404a8097036a 0x100c0558c750382 0x139c434883d00c2 0x1aec44588fd04e2))) (q (q (w 0x1c7c32a86bd0d02 0xe40ba8a470d7e 0x11ec248408f85fe 0x23c3b88199081a) (w 0x212c3c7802d0f56 0x13c163882f10de 0x26402140958022 0xe9407a81cd00ba)) (q (w 0x16ec2de86d50c5a 0x174c06680cf0a36 0x25422b81590772 0x66410c88750b2e) (w 0x1b04445808f0ee2 0x1eac0ba8a470d76 0x20f43c782ff005a 0x212c01c885710d2)))) (q (q (q (w 0x13c163882f10de 0x5ca016c0470022 0x81421288950462 0x11ec01780dd0f42) (w 0x1b9459a834d06aa 0x118410180e10432 0x13c163802d0322 0x272016c0110072)) (q (w 0x20bc3d587710152 0x215c0cd81870332 0x25f2017c039008e 0x25a4243845908b6) (w 0x1aec35e888b0d02 0x9bc0bc80a5062e 0x165c1868027105e 0x21a441e888d10ea))) (q (q (w 0xbc270802d0a9a 0x1843c7887710c2 0x10e3b8884b0072 0xb4021841500a5) (w 0x1760ba817c809f 0x228c1fd852b141d 0x28c3a083bf0662 0x25a400a847d0226)) (q (w 0x1eac082804f08ae 0x21d42cb830d00ba 0xbc0238857111a 0x1054425878f10ee) (w 0xb402182c7105e 0xcf4097402f8022 0x71c09f8221035e 0x116c1da8ae50362)))))) (q (q (q (q (q (w 0x222c4b4845708b2 0x1aec28c88a311fa 0x5e405283170d72 0x1dc4013882f04de) (w 0xb42a68039107a 0x21d42dc830d0b2e 0x11c42b884b0076 0x14c3d5402790ee)) (q (w 0x20bc20a830d00ba 0x21dc008802d058e 0x215c425803b10ea 0x1e3c0178027008e) (w 0xb6406d84f48087 0x228c5078221025a 0xcc410d81690d86 0x44c05187490e82))) (q (q (w 0x10c22b896908fa 0x20bc02e87ab020a 0x16e40138199058e 0xec43a8597061a) (w 0x215c43b802f0966 0x1534008884b008e 0xb2013c78f005a 0x694016402f8062)) (q (w 0x4cc32c4031804e 0x10040e789c5035e 0x1a042eb83c903fa 0x6d41cb888b0d96) (w 0x16dc11686bb0d7a 0x9341bc89310b0e 0xbc419885f90442 0x1eac23d81770a82)))) (q (q (q (w 0x1534434883d00f2 0x442d2802d0c22 0x138442b83a305fe 0xe4137884b00c2) (w 0x9c017882f02f2 0x21d42cb84570f1e 0x11c430803108be 0x184423d84c0805f)) (q (w 0x9c01787710063 0x13ac009402f805a 0x184423d840b1606 0x9e013802d005e) (w 0x21d405480ff0f55 0x11c42b888d08c2 0xb1c41780390322 0x21dc008802d004e))) (q (q (w 0xd541a680dc805f 0x3841018191006a 0x1dc401380110073 0x2240bf4043805e) (w 0x1eac082847d0146 0x10540218457114a 0x165c42b802f0ee2 0x64444688750602)) (q (w 0x9c163882f008e 0x4643b8011005a 0x644008818b0059 0x460138461004e) (w 0x42013c1790621 0x2a441554011801e 0xa04008402d854e 0x10e16d882a805f))))) (q (q (q (q (w 0xb45e4856b03bd 0x3e426680050872 0x1a641a48343057a 0x74c2848c370ad2) (w 0x1626d852d051e 0x20b2016c2cb0021 0x119c23d8c3f000a 0xb6c40781270926)) (q (w 0x6ec22f8483115a 0xb4c023811d115e 0x16008804304a2 0xf6a027c2db0021) (w 0x228c3a48c970aa6 0x1ed415486990d3e 0x16e4296828f0b2e 0x33c1a1825e80a7))) (q (q (w 0xe2c3da8707019a 0x165c2dc812900a6 0x14e0e983a3061a 0x3dc2958af70f3d) (w 0x23144bd8bc90662 0x20a044c889122e 0x5460d812b081a 0x10b2047c187123a)) (q (w 0x23c1f5839f1122 0x23e23d860d123a 0x174c2fc84570dc9 0x29445e485710a56) (w 0x3dc4bd86a70e0a 0x32c23d808f0f3e 0x2243a086990cda 0x14c61f85990c1a)))) (q (q (q (w 0x165c02182d3115a 0xe8c01e8c8f061a 0x9440238029104a 0x14027880f0022) (w 0x14e16d882c800b 0x44029802d0009 0x120c0938b7a800b 0x474008861908be)) (q (w 0x52c18840898022 0x1aea047c13504ee 0x29444885f900e2 0x2474206876d07d6) (w 0x1de4432860d08fe 0x205c04f87a7011e 0x7fa038c2ff007a 0x146c48b88a30c8a))) (q (q (w 0x291c4bb86b90a3a 0xcf419a85b904e2 0x1034471408f9266 0x1d8c0a28095830e) (w 0x12f418f808f02f2 0x23e2e582d305fe 0x52c47d8333048d 0x14bc2e9831308b2)) (q (w 0x1d245288bc90ae2 0x33406781650e0e 0x74c07884c70552 0x25e2cb82ff051e) (w 0x115c5e6816d04d9 0x11fc48e849307fa 0x183401e8a9b030e 0x1afc38f86bb1116))))))) (q (q (q (q (q (q (w 0x63408b80b28133 0x245c35e85970806 0x1aec44588fd0d72 0x12fa04ec6bf0e3e) (w 0x2b63068199081a 0x2b43b1809d0149 0xe8c04780971042 0x145416982ff00e2)) (q (w 0xa0454d803d04e2 0x14008803d0112 0x292038c0470052 0xa0420687690132) (w 0x213c3d1860d123a 0x2242cb84bd013e 0xf403888451026 0xb4c00282ff0022))) (q (q (w 0xb601680470052 0xecc0308a950149 0x27c3d480950ede 0x217c14081d306e2) (w 0xa040a28a9b007a 0x172c0088849007a 0x11c014802d0112 0x44016811f000a)) (q (w 0x11ec3c94005801e 0xb2c09383610926 0x120c30c803d0f16 0x4408e845f11ae) (w 0xb6002804f0f06 0x1e2c25e80f30f25 0x1e0c1658781007a 0x1e340168011009e)))) (q (q (q (w 0x129439c4071800a 0x1ddc3068099123a 0xd840c7832d0f26 0x1e1401e878b0f02) (w 0x1c43c183010b2e 0x143c6802d009e 0x1600882cb0022 0x2122016caff0465)) (q (w 0x384241404f801e 0x1c60028011023a 0xe6406c806d164d 0xb6c412406d85ba) (w 0x23ec38c8c62811f 0x245c135834308e6 0x4a4333838b08d2 0x16e429682450f6a))) (q (q (w 0x1e7a04ac3a303a6 0x644249409785b6 0x29442bb844108ce 0x1a9c35487050dd2) (w 0x18bc04b80f712f6 0xe8c04a8c3f0c1a 0x94402182d308c2 0x10c16d82728087)) (q (w 0x19ec0e34043811e 0x2cd45bd85b30956 0x109c230842b0b1a 0x1184047c0e10322) (w 0x2a6c014804306e2 0x172c01e8047005e 0x10e002801100e2 0x10c008806d0009))))) (q (q (q (q (w 0x11840088043005a 0x23c017402d800a 0x1c42e5805306e2 0xb4008800508c2) (w 0x15044b98162800b 0x32644af402d82ee 0x2192021c28f0552 0x1534008803d0372)) (q (w 0xb2c131403d800a 0x115c502824680a7 0x165c19d893501ae 0x1b60e98301051e) (w 0x16e449c858306fd 0x440028239078a 0xf40e98301051e 0x273a038c02f0b96))) (q (q (w 0x11bc1a582110dce 0xe8c27080f703a6 0x9cc26180970632 0x30fc16d82510052) (w 0xbc02380050022 0x23e002801118d2 0x222c2b883290855 0x146435182110196)) (q (w 0x12ac60783391482 0x1ebc2c0858309fa 0x138403683c50066 0x187c017803d0746) (w 0xc042cb85cb0052 0x11c04484c3011e 0x1d8a019c011000a 0x22940548457010a)))) (q (q (q (w 0x130c01988210f3a 0xa404485970602 0x187c165808f005e 0xbe0088005008e) (w 0x14c047808900e2 0x146348011005e 0x92c43140058022 0xbe14e87908023)) (q (w 0xb92019c42f104d 0xa4452f834502c2 0x1cbc451873b05f6 0xcc42c403d8b72) (w 0x165403782a88067 0x77442c4047800a 0x17e02f885a80a7 0x1b640a82851041))) (q (q (w 0x1be432828510a1 0x1c643c828510b1 0x2163d282850f5d 0x2264198285104d) (w 0x23e429828510d9 0x11a04ac2b1103d 0x2ba023c30b0452 0x35204bc0050b2a)) (q (w 0xbf400285950222 0x257c01f80e88133 0xcec579830f0612 0x27618080050b2a) (w 0x15a056c44f0009 0x13ac205828b005a 0x118c3c5402d8c22 0x10bc038405790c6)))))) (q (q (q (q (q (w 0x21541428872815f 0x2d60aa88488167 0x22206bc0250065 0x2d43c340af815e) (w 0x36614282a4816b 0x36e4218285109d 0x38e3c982850f11 0x222c39d869f008d)) (q (w 0x90c4de40478e62 0x245c45189ad03aa 0x1cc439783dd1116 0x14b426b82150b5e) (w 0x16e400285950a9a 0x1654023826681cf 0x1cec34f8731000a 0x25ec5458bc8808f))) (q (q (w 0xa1c5db40f18a12 0xfc0ed820a81e7 0x1aac032809912ca 0x2043a487410d86) (w 0xaa40d880b10a32 0xcec1808393054e 0xa3c16980050b2a 0x4c58140658b72)) (q (w 0x4e308847b0816 0x209c032808190b6 0x14c42984d503ca 0x3d61648855102a) (w 0xffc07fc3590311 0x2f5207ac0f50217 0x1a8c04c803f03b6 0xe4c09282a90d76)))) (q (q (q (w 0xb4c2ca833b0602 0x4462dc8005051e 0x44408bc2e11051 0x218a088c85d083a) (w 0x217c40b81110232 0xb2407a806f10a2 0x446007884281eb 0x3fc07a800509c6)) (q (w 0x152208ec0f50a9a 0x1407a854d001e 0x95c0d940f5823a 0xa3c34f82d30342) (w 0x1cec355833b007e 0x47600285950b5e 0x47e40f842f101d 0x205c04e811d00ad))) (q (q (w 0x1aac34f888b0592 0x16542d7873b0e62 0x14037885d01ea 0x49e0f2882680af) (w 0x16bc09381510101 0x14c18282c9102a 0x142ca885110aa 0x45a040c0f505a6)) (q (w 0x42c040885f00ae 0x3ac0a340818102 0x1aac08e8a590f12 0x142ca85af0e76) (w 0xb2440a828f01ea 0x8840ed80ee8217 0x6c401180b10a52 0x172c18082ad12be))))) (q (q (q (q (w 0xa3c16980050b2a 0x2c460088588163 0x16bc39d86ab0d3e 0x42c42d82c9102a) (w 0x16544298851024e 0x2042a680f5000a 0x2042a680fe8163 0x79441440818162)) (q (w 0x6202bc08100ae 0x572040c62308fa 0x1d1415640b18402 0x3be00280cb01c2) (w 0x1407ac44f04c5 0x194227884681ff 0x3fc1e58005001e 0x3c02b80250592))) (q (q (w 0x7946534065800a 0x19402b800f000a 0x4c227823880cb 0x3fa085c005060a) (w 0x6fa07fc0570592 0x2c4095411781c2 0x2c60c3884f022e 0x2c208bc0ad00ad)) (q (w 0x6c40b940b181fa 0x32c47e846112be 0x2904351878702e2 0x1e8c607809f04ca) (w 0x165418081170162 0x3c012849f060a 0x42c002837106b2 0xf2c07f805700ca)))) (q (q (q (w 0x15c0078005004a 0x4c0f28832813f 0x24c3c14013860a 0x2c600280cb01c2) (w 0x1400780130241 0x4e032809f03ca 0x14009800f1955 0x196259801380ae)) (q (w 0x165415380e90551 0x334068409f800a 0x18444248c5f0eba 0x1654248849307fa) (w 0xc04147800505a6 0x1e8c23f81870612 0x320434840d1981e 0x115c2308a650f0e))) (q (q (w 0x211c1c686ab01a2 0x1c7c398888b05a6 0x1a7c4af80230e6e 0xab42ca85af0e76) (w 0x14012884d0602 0x1c05f803e81d3 0x211c14782d301d2 0x1a7c4af80230d56)) (q (w 0xab42ca85af0e76 0x14012884d0602 0x15c42e480d0800f 0x1c20c82d508ae) (w 0x222c48b871f12be 0x1cbc39b86ab0d3e 0x16542d7873b0e62 0x21341808847051e)))))))) (q (q (q (q (q (w 0x1fa003c005004a 0x1e43d1826502e2 0x213400385490c22 0x4c2278825109e) (w 0x794002802500ca 0x6b40e180fc800f 0x34c2068069084a 0x222c10184610922)) (q (w 0x142ca85af0e62 0x61c41383010b96 0xaea05fc85b08fe 0x7ec19c8075013e) (w 0x1cec34f86ab051e 0x142ca84dd0b5e 0x6643b540758602 0x146423d81c10926))) (q (q (w 0x2cc22f860911e2 0x34642d805310b2 0x2cc03fc61100fd 0x16b4087876b0236) (w 0x61c4138005056e 0x5341c140d390b6 0xccc11584190446 0x33406980eb1132)) (q (w 0x1e9401180bf0f12 0xc04184807512be 0xb4c41380d1055e 0x1b0c3988853051e) (w 0x1c7c39d869f0d56 0x36c26e85af0e6e 0x1942ca800700de 0x1e00781e5000a)))) (q (q (q (w 0x204a05fcca70009 0x3c00380ad0592 0x1bba003c0070e16 0x14441f18469029a) (w 0x8f42da8ac3145a 0xc0416980050b2a 0x3f409540d18676 0x11841a68b3500d2)) (q (w 0x142069c18701c2 0x3f408180a103da 0x1ec03380f3050e 0x34c3c380270ed2) (w 0x152426e88470f46 0x1942d68a2501a2 0x4e00980bf000a 0x1c00980ad1025))) (q (q (w 0x79400280250796 0xa4a009c2c9001e 0x2b0c39783e308a6 0x1d42d7823d0b6a) (w 0x214c169859509ba 0x44419d8301000a 0x19400388510e16 0x14600981270026)) (q (w 0xa3c16985950005 0xcec01f8af30d3e 0x1cec3558007000a 0x6a001c6730026) (w 0x1cc00e88f5064e 0x2f5c34686350006 0xfc017809f05ea 0xcec08e809915e6))))) (q (q (q (q (w 0x216442982d3104e 0x60434f86c300a2 0x1cbc451873b0d56 0x16bc39b8007051e) (w 0x4c428884309ba 0x10bc00280650b2a 0x3c009805110b2 0xc16480948007)) (q (w 0x1a4a001c00500a2 0x28c40a9803d044a 0x16e41698595067e 0x1cec3618301000a) (w 0x152003c7311116 0x95c021401382ea 0x1a419880b9007e 0x61c23c812b0c4e))) (q (q (w 0x1c403a8085020e 0x2c3c06580d9098a 0x2194036808903e6 0x1a7c355843305a6) (w 0xa142ca85af0e76 0xc20e800500ca 0x49423082c0803b 0x1cc42dc80b10856)) (q (w 0xbe20e873b0d3e 0xf65ac81190f19 0xf407781370855 0x2bcc18e803f013e) (w 0x1cbc147833b023a 0x16bc39d869f0d56 0x15c20e80050b2a 0x206a01ec0030866)))) (q (q (q (w 0x78410783a114ba 0xaa40d085790f3a 0x2d640658781190a 0x1a7c01e881f098a) (w 0x16bc39789170e76 0x15c00e80050b2a 0x2b0a01ec0030866 0x174c1f1833f000e)) (q (w 0x16e418985950602 0x1e398888b000a 0x115c00382090f39 0x2741d783010ba6) (w 0x1aac05d803d0b72 0x1cc4445873b0d3e 0x16542d7872f1146 0x10cc02b801d000a))) (q (q (w 0x25bc22640078006 0x4840178831098a 0x740608007101e 0x1400185950b5e) (w 0x3c05a884c800f 0x10cc02b84d709ba 0x7600280070006 0xd3c01183bb08a1)) (q (w 0x5d44d481d901da 0x7417f83ab0f96 0xcec14782d30b2a 0xc219805709ba) (w 0xec005000e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1067469123385524276),(1,14361731112),(2,983093),(3,864791190993018920),(4,309071608233921923618160052616493259210473781279735812),(5,37727464297043702824049099129246566622326893690924),(6,589389166230694606219403856973695744811039),(7,201),(8,1035945570361876582),(9,314474553190408538990575869981),(10,10671587463),(11,6288175926842787762340842975961129),(12,140753663410369),(13,9798992004),(14,3894673292463390457876907699798047),(15,631418941461381934648392933417),(18,16979533911),(19,314474552821352054828417916945),(20,14362280022),(21,990898031632310422),(22,140203907670057),(24,17114734737),(25,117656066375744),(26,8117454702174847344773),(27,37782916774043986040168465),(28,120958561263761),(29,139104864624713),(32,282116494062754068381933173272158801731332743708876830),(34,1491011),(35,933444572685452666255954001940),(37,1153061709319430316),(38,16912449588),(39,16107044936),(41,132505513459798),(43,56080864813096),(44,8523301086194899591233),(46,38388006850631809420746781),(47,963839597006733376),(49,11806208975238309601309),(50,15502581800),(51,5030634326839704490931264214704168),(53,20106723629176317131498320186482860038),(54,100064014549046),(55,126452293746774),(59,96721961500760705033756720),(60,17114734751),(62,299616552193046382318341840913),(63,17114734752),(64,16174817439),(65,7379346223155702169641),(66,86869875015710),(67,1860056473481887806),(68,105561572687936),(69,1581108),(70,4990047236500344252603828072906793),(71,8456593494),(72,767571186850204326892520382473),(73,93091900341310668878880788),(74,963870384137904182),(75,1387144423317872660),(82,11806479192864413949969),(84,38388006850631808145678353),(86,5839069237),(87,69277554753600),(89,131949851967574),(91,132506654711860),(94,529896671949560193290485702716),(96,1761481),(97,9445881522749001416924),(98,122059750613137),(99,116010960257179),(100,628949711360424896934249136275),(105,10671595560),(106,11806488200064943972400),(107,1139528361791397952),(109,109959619199048),(110,707147614802559121),(111,14429691956),(113,85770363387932),(114,1220660),(115,38388006967747942606610463),(120,4605591219357950331808006751546231492404748329),(122,100063679012918),(124,11437373169107428777991),(125,4132570628148563419180),(126,10671546500),(128,14429642886),(132,100615448461398),(134,132506654187557),(136,14362001480),(137,104464276177041),(138,140752388153504),(141,11806479219254303629329),(143,100063880151094),(146,126038264890353077132386357),(156,13208377720165357707305),(157,14765711412),(158,37783396443433098956496925),(167,990896382364868758),(171,7647018130938571280943393435738153),(173,1139528366891671624),(175,172884214037719771400932070998304895778876),(179,72844274660402461047750801),(183,18932511305225527527898190040772190203688481959332352094445599),(187,17114734782),(189,14765252753),(201,15503909014),(202,140752388104349),(203,1761437),(206,1499188),(207,76473782453554685089669277),(208,38387859353240412939870237),(209,801735851965055028),(210,17114734812),(212,1139543211238170710),(213,4649079462212430839852),(214,10537320584),(215,4132561606655657492524),(219,136347495350324),(222,314473646274736963220765335593),(223,10671587477),(224,111225344855152481691770897),(226,11074052148),(235,131954348261448),(240,14430027935),(241,1108012517094187143),(242,1581096),(243,11363757329598632009769),(244,100059853537332),(245,3300654586387551407578436753094382396029157380),(247,1116998272918396969),(248,117653515976756),(251,38388007003775639509983263),(257,1605789),(258,9150666052579047833641),(259,314474553042879622396837797929),(266,4686036011203685048382),(270,968378384228016278),(271,1117010915222388856),(274,940931148534693700615275003949),(275,8154032906459895627836),(279,96718677764131257546252317),(282,127008023134343),(284,17046683720),(285,716154814057291909),(287,9408956488511053135992),(288,38388007003777839204311069),(295,12013690932),(300,17181630623),(301,16912449608),(304,70126036245180515852959892),(305,12214403126),(308,7896071240446439505981),(316,36573843258872980180295709),(318,72845455265533977341165713),(319,9408623198495705374772),(322,2089175),(325,140754603008190),(333,140204712509597),(337,140752387186721),(343,93095183987895063867220021),(345,111225344864159681416273961),(346,846774597487591476),(351,117660025798720),(354,113948600771251126374162473),(356,1499176),(360,426024),(361,67),(364,115464222261430136812830767),(367,5387052824449145184297),(368,16174997697),(369,8214655695967844510660144619077663),(371,5152281742740121750094793346826382),(375,34897589168445561679344999926512372711103740215351),(385,11806208965891655467037),(396,12885491776),(397,5152356025789320103266586926432316),(400,900805695501951004),(401,139100905775156),(402,5152281742740121736583994464714894),(405,8486403093895547002934),(419,2576175535806817837663254319800352),(422,1286291),(425,120955272724532),(426,12282159236),(427,14429495348),(436,1148555360443162783),(437,4686036011203483729982),(438,89464680079549716725309476),(441,14765670452),(443,129757539770420),(451,38387896273750158727315488),(455,6288079339711810069739033793568809),(456,314473344264642967556124303377),(462,11806208975237504294929),(469,19647258425753688349073437),(470,3434484920534732918607458632784929769352478726),(472,7647018130938571204382199099236383),(474,1802373),(478,732897077063346542967601307665),(486,1148544913740587143),(500,314474553190408538990240464925),(506,9408695249492673478801),(511,16175128791),(514,16980303924),(530,41875144485144063628145144922815725621),(535,2072769),(547,122060220711062),(549,38388007003782237519675484),(568,32040039506532928508674078),(577,16980582548),(578,11437229051169969790983),(616,1648386740300070951),(634,4132570628148563394604),(676,1080990367828877417),(728,1139528366354800704),(730,4686036011203080978492),(734,4612240023311276851246),(737,1085498366979784846),(742,8486403079601895841820),(746,1711436585126035516),(750,36573843258872979710517265),(765,140201223004320),(787,8191322747111268933782),(804,76776087821556870351945888),(808,3318031),(810,3481873),(813,11437553313092724973609),(833,11437373174605322436639),(834,2039860),(835,3547433),(840,1819512527466643500),(842,1824016129241743426),(847,3547445),(853,3547447),(865,3547457),(881,3383639),(882,16846127252),(883,103669226418631032005124134),(892,963850593599782998),(911,3481969),(912,309519165997558261120770621469),(916,36574286156377732552196128),(924,96718677764131257546350633),(940,10804756496),(941,10804772880),(992,8195039304452853096163089016373292),(1000,140751918071953),(1004,9076870068535266394247),(1050,9408663734191356371094),(1053,314474552304843223513463783446),(1088,14093884498192558907423),(1092,3383607),(1093,3416445),(1100,1396149973036736534),(1101,11437373172956055117855),(1105,3383679),(1122,11437445230550093045801),(1144,17114833132),(1149,37783101318059661904527406),(1158,299616552193046385068060434461),(1163,3383655),(1165,17114833084),(1166,140754602819743),(1170,118207634505758),(1176,2109551357672841624852033526038545),(1180,11437553318590417354790),(1181,89464975227449398050234376),(1212,114852565098911132782436397),(1213,11437445226701668032534),(1217,314473344264642967556124303389),(1219,1116980128896811128),(1225,8855148793948214386743),(1229,9408947493956987871391),(1230,7674566190327676371077),(1240,549702808282049995722986807438),(1264,1035937873579024425),(1268,9076843046387410083975),(1281,11437373174605322534943),(1288,9297978754048064987190),(1289,9298194926832661831741),(1290,9298059818841827450941),(1294,933445176853336177676560818217),(1295,1080973869852729385),(1298,4686035992508094652447),(1300,11437553330685045284895),(1315,11806425149670160670752),(1328,1657386792460812368),(1329,1711436585663029340),(1331,1892567),(1340,210015244607582),(1344,11806488233050628382752),(1354,11843278096073809510408),(1362,314474553190408538990576066592),(1363,11806425149670295044137),(1373,17114341535),(1377,4686036011203080994878),(1380,11806479219254303899693),(1384,127558516547717),(1399,1126035162276708530),(1413,122060555944017),(1414,120960709091488),(1430,1139548160517439645),(1434,14765236357),(1444,16980263069),(1460,1761463),(1469,17181671584),(1473,138554573168781),(1478,1396180210076278806),(1526,623994323909180582197724250245),(1551,9150296695277598728215),(1606,9076870067985174544519),(1617,9371981927318366920809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539998 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x962011c0c10005 0x21342a487a30c36 0x15c26e801d0046 0xc2198065000a) (w 0x3c195401d800e 0x1940028007005f 0x137418c401d803a 0x14032803d9052)) (q (w 0x173200ec007003a 0x140328023032e 0x12d4043403f8006 0xfc03183ab0d72) (w 0x10cc02b833b0602 0x34c3d1403f8006 0x9c03387688087 0x1e8c08380430b9a))) (q (q (w 0xfc0118549108e 0x1942d6805709ba 0x1c00280030866 0x14032802f003a) (w 0x194002803d000e 0x3c651401d800e 0xa140328007003a 0xb240f280050006)) (q (w 0x1e0d080048007 0x1400185ad03dd 0x12011cb69003b 0x2782013c0030bba) (w 0x3c2017ca1f07fe 0x1cbc48b873b0d56 0x1400185950b5e 0xb84011403d8a5a)))) (q (q (q (w 0x8c0c2821c807f 0x231401e89928087 0x16542d7873b0d56 0x5a01ec0050006) (w 0x1cec3558023085e 0xc2ca82850b5e 0x1aac1c74017800a 0xc2ca85af0e76)) (q (w 0x8c0c28107000a 0x144217886280a3 0x2c3200bc023002e 0x111c1d6844b08ae) (w 0x119c23680eb01da 0x2204242819b1132 0x1e9c42e885f0696 0x228c01182d3007a))) (q (q (w 0x196c01f828f0e5e 0x16bc39d869f0d56 0x5c00280030b2a 0xc340cb878a807b) (w 0x144398841d024a 0x16bc00b85b9007a 0x2ba00bc0050b2a 0xdc4219800d03ce)) (q (w 0xa14436869f0046 0x21201ec003000a 0x3ac198803d0086 0x5c432897b118a) (w 0x16bc39d86ab0866 0x140018595050a 0x8c1b8811e802f 0xfc40d403d802e))))) (q (q (q (q (w 0xa14410803d01ce 0x5c40b88190f3a 0xcc410a881a807f 0x11e408a86270c46) (w 0x14142882103c2 0x6140838017102e 0x5e01e8023007e 0x107411a81010326)) (q (w 0xbc01182c7002e 0x5e0078003000a 0x143d280250f59 0x113c12d4023802e) (w 0xdc401980d7005f 0xf600e8005002e 0x98c00b80ad1029 0x10e00787a2807f))) (q (q (w 0x20423381f70f49 0x5c00286230032 0xcc40a787a48033 0x25ec462800d01d6) (w 0xc343c484610016 0x16e400c8855017a 0xa3c355872f0cb6 0xabc429819b03ce)) (q (w 0x16542d7873b0d3e 0x3c42180050006 0x11ec0ca400b802e 0x185405e830d01c6) (w 0x210c005885b00be 0x5c1b88005001e 0x3604080428017 0x1aac51480ad03ae)))) (q (q (q (w 0x2c2ca85af0e76 0x3f40154019800a 0x1e1c1018461073e 0xae021819b001e) (w 0x1ac06680cf0011 0x1cbc16985950126 0xa3c00280f90d3e 0x2639d86ab0006)) (q (w 0x28a4004844f0055 0x26002873b0d56 0x298422b84671615 0x640048a6314f2) (w 0x1cbc45187311116 0x16542d787370e3e 0x26005819b000a 0x18542fd828b1089))) (q (q (w 0x25ec227819b0472 0x1aac44d80f70662 0x16bc004800b0e76 0x1400e80030b2a) (w 0x2aec11c4019807a 0x2c00c844f0086 0xf4002801d0012 0x14c42a4009807e)) (q (w 0xd8c0cf400b802e 0x142ca83910046 0xd9414d40198012 0x124161801910b6) (w 0x6c06e81ad0ed6 0xd42c1858f0212 0x80c1a68b490dca 0x117c004819101c2)))))) (q (q (q (q (q (w 0x5c019827110b2 0x1daa005c00b0006 0x1c013802302f6 0x2c3c4885908be) (w 0x12a005c0170066 0x246c30488f1046e 0x2164004800b10b6 0x11f41b7400b802e)) (q (w 0x124410982170586 0x69420584250092 0x163c37c80dd035a 0x10ac1a681090b06) (w 0x5c1638191073e 0x66230820301c2 0xf340a0820504c1 0x1243128217106a))) (q (q (w 0x3740d68b7b084a 0x4242c7858d0df2 0xe7c00c842b069a 0x3841018461001e) (w 0x172c00180050b5a 0xb1c3c481910016 0x1e9200cc0170012 0x16d4003845702f6)) (q (w 0x1dac002800b061a 0x1e00b8019004e 0x1dac003803110b5 0x5c42a8019004e) (w 0x760138018800f 0x1a7c45180970f81 0x52c22c84710d2a 0x146c28e873b0e5e)))) (q (q (q (w 0x16bc39482790b6a 0xb4c2ca885b0636 0x172c00b8853000a 0x9c40058019061a) (w 0xd9c089400b8006 0x1413c87a5020a 0x1dac13880190012 0x2c00b8003003a)) (q (w 0x2400b82bf000e 0x1c012802e800f 0x118401c400b800a 0x9bc05687688033) (w 0x124161833106f6 0x642c1858f035a 0xe7c21583550036 0x3841018461069a))) (q (q (w 0x16bc39d86c30012 0x1400380030b2a 0xc84007800b0602 0x2e0028007001e) (w 0x2400ec2c70631 0x14003844f0016 0x1c012825a8017 0x2a040d74023800a)) (q (w 0x116c023814b0606 0x1b0c12085b505b2 0x16bc39788a30e76 0xc3400280030b2a) (w 0x4f419881768057 0xac11c80790086 0x2c01182c70632 0xae0278009000a))))) (q (q (q (q (w 0x16d416c83350e41 0x1cbc45182d30482 0x1cec3618739061a 0xc00285950b5e) (w 0x1640898768805f 0xbc11c847f003e 0x9e40b88043020a 0x1ce41388a470662)) (q (w 0x1cec3618009004e 0x2c011830d0056 0x142ca80030b5e 0x142278009003a) (w 0x3c0ad4007800e 0x1400384e9002e 0x5c08840098006 0xc002800709d2))) (q (q (w 0x289400683188017 0x27840168239040e 0x137c272800f143e 0x1c274800904b6) (w 0x360058003000a 0x1743b480190f0d 0xc64180800b0152 0x96c0068263058e)) (q (w 0x287c01682390012 0x1c274800f13c2 0x232005c0050006 0x11840d6803502f6) (w 0x16a424f84d50406 0x98c082800f13c2 0x2c0218187001a 0xc002800709d2)))) (q (q (q (w 0x6c15080c8802f 0x135409589e915a2 0x127c50f802d0012 0x41400789e10b52) (w 0x10c0c3800d04c6 0x1400384e90016 0x10c00b81bf0006 0x1400384e90016)) (q (w 0x1616880038006 0x28c003c27d0649 0xc202804c8013 0x3600186848017) (w 0x2c02680250351 0xc8c59640178006 0xc8c00040198006 0x3232000c0030032))) (q (q (w 0x14b415c80110392 0x1ae41c388890a56 0x260c1c0856f0ad6 0x30a008c1750676) (w 0x4442d860908f6 0x43c480150f4a 0x10c41a985830b1a 0x117c1b983b50dca)) (q (w 0x25400b885504e2 0x16c416884e9033a 0x22c072802502b6 0xc005800f009a) (w 0x461bb89868003 0x394241803b1095 0x40018029001e 0x6001804d0016))))))) (q (q (q (q (q (q (w 0xda4005c1a304fd 0x14b40de40178b1e 0x7619882c48033 0x119c0ab80df1425) (w 0x278456185b50b5e 0xc2c9833b0b96 0x1dc400387aa803f 0xd1c0b8817902ea)) (q (w 0xf9c1f9886f060e 0x111c27080190f1e 0x11d410f886101be 0x115c533801f1096) (w 0x179c15b813b06ae 0xc000800f0b72 0x1e2422b8012800f 0x314248804104d2))) (q (q (w 0x1dac20582950332 0x14cc1de88550572 0xdac429821503a6 0x1a1c3558ac308ce) (w 0x16e439d86c3044a 0x16bc398888b0676 0x4e01484e90b26 0x9a40c884610c91)) (q (w 0x222c451801305de 0x1cc439784670d86 0x13a42d78ac30e76 0xa442988430b26) (w 0x42e5833b000e 0x142f382b7008a 0x743134007801e 0x24943cf8447030e)))) (q (q (q (w 0x11d42d788290762 0x164c274835714ce 0x1c4178319104e 0x1e00180050002) (w 0x7e414681b10569 0x3ec27a81cb1272 0x57c11282f305ee 0x1b0c35586871116)) (q (w 0x144c39d8731143a 0xadc022836b0b5e 0xc2c9833b0b72 0x762c187d88027) (w 0x118459a82df06e6 0x278424f84d5069a 0x1da200fc003001e 0xfa40bc825d02ce))) (q (q (w 0x11f42488457154a 0x285402e8043030e 0x14f405b801f0f0e 0x102c00984e913c2) (w 0x39400785cb0a9a 0x7e00180010b26 0xa8c17b88fb0ab1 0x1b0c38f838101aa)) (q (w 0x14c439d873704e2 0x16bc009846708d2 0x189450f8ac306d6 0x1142e58593003e) (w 0x39400785e7056e 0x4e001833b0002 0x119c23e8c1f0881 0x11841b98491082e))))) (q (q (q (q (w 0x1dc200fc0030322 0x170c1a380a302f2 0x5424883bf08ae 0x1743d5818708fa) (w 0x14ac00f878f060e 0xe8c0e981bd0dce 0xcec21985b910c2 0xd4a00fc40b1096)) (q (w 0x118459a8373003a 0xda00ec003093e 0x5e41378931021a 0x15740084023860e) (w 0x28c0b3827d064a 0x124422b80230ee2 0x1eac0c3847d092e 0x743c7830700ba))) (q (q (w 0x127c29e80b709d6 0x42f382b7003e 0x3c009884b0676 0x20a00fc0030816) (w 0x3ac28c812b06ee 0x5e4137883b006e 0xc1c00780e5014e 0xb9a011c0030002)) (q (w 0x28c0b3855d0022 0x124422b80230ee2 0x61c23e8015092e 0x1e3c183805d0f56) (w 0x127c29e80b7003a 0x7c26a84e110c2 0x179c15b80010816 0xc00780131096)))) (q (q (q (w 0x6442308b7a8023 0x10340118770803b 0x545bd849708ae 0x1743d5818708fa) (w 0x127c00e878f060e 0x21bc273801910c2 0x4c42580110c4a 0x42dc85e70b96)) (q (w 0x113c18c4011801e 0x140038011105e 0x216a003c0030116 0x38c3ac80df00fe) (w 0x41c00440118006 0x1e423e885b0eea 0xc1c48680850eb6 0x164c15b80110286))) (q (q (w 0xc205808b0112 0x299c03c885a8013 0xef403e806f010a 0x1a1c04580890012) (w 0x36c27485af0e76 0xc0008593001e 0x1dd40cc87d08013 0xc04582850c4a)) (q (w 0x25e409c81ea8023 0x15d42bc8295052e 0x8400880770122 0x172c1de836d1276) (w 0x1a1c35586c3011e 0x245c398888b0e76 0x164c27485af0e5e 0x22c04480b304e2)))))) (q (q (q (q (q (w 0x32341a940118006 0x146423081c906ee 0x1840e080e303fa 0x36c27480010236) (w 0x22c0448271001e 0x216c2d08547093e 0x16f2009c00314ce 0x2a9c2e985d5066e)) (q (w 0x314248826908ae 0x11ec009876b081a 0x1bc533885b00ee 0x2405982710022) (w 0x1b0c343888b0e3e 0x16bc39d87310e6e 0x11404480db09d2 0x3c04580e5056e))) (q (q (w 0x2600180010b26 0x10c4f0807d0ed1 0x164c03c802d0062 0x22c00788250002) (w 0xe7c5f640118006 0x61c09580fd0027 0x1a0c0d8805b0086 0x74c1b6893b040a)) (q (w 0x9c407285cb0966 0x1aac04588251092 0x287c2d7873b0d0e 0xc0008593001e) (w 0x2b240b78aa68033 0x1b0c15b80450672 0x78c005401d8e76 0xdcc1da83530b1e)))) (q (q (q (w 0x168424f80e508c2 0x26c4089400b8006 0x2a9c3b483310146 0x2c3c38a15014a) (w 0x7402181871336 0x6442285a10a8e 0x21242d7873b0d86 0x209423d8011143e)) (q (w 0x22c2e58239108e 0x240008593001e 0x93c577400b8006 0x5a400d85f5018e) (w 0x28c072823b07ea 0xc2a385a11336 0x24227800a8023 0x8fa004c005000e))) (q (q (w 0xc014841d06ae 0x21bc117878e8017 0x1dc4018840d018a 0xc045882f073a) (w 0x110417182b28033 0x25e41d081ab0d22 0x151c43784d309ce 0x218424f802d0b42)) (q (w 0xa540e481d30396 0x1a0c5c685750af6 0x1b8c445871f1406 0x1ae435d86bf1112) (w 0x3dc15b80450032 0x20bc43b847b0672 0x3c434884b0116 0x5a00cc0030002))))) (q (q (q (q (w 0x11841b986e50b06 0x2a5200bc00301ca 0x9c4273811b00c2 0x48c0e280128037) (w 0xfec2fb8113130e 0x1dc420680a3123a 0x74c10283bf0036 0x212c00085cb0966)) (q (w 0x11f4045882f001e 0x543c7807910de 0x4e00180e5002e 0x26c26886510e29) (w 0x195438f80ab0566 0x6c35f81d10396 0x46c201806102f2 0x267200dc27109ce))) (q (q (w 0x444c383771706 0x1dc420680a3123a 0x4c430849f0036 0x21bc00b878f002a) (w 0x1eac03c818708fa 0x21dc00584330032 0x14004884b105e 0x42e5808b001e)) (q (w 0x98a003c003000e 0x89a004c003033a 0x7a403683731422 0x37c5b480030b96) (w 0x242748001083a 0x7c2000c003000a 0x672000c0010006 0x1c00040058006)))) (q (w 0x400380f48003 0x1c0db4001800a 0x680030002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h59 h64 h76 h92 h103 h106 h112 h114
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u39 := (R u103 Z1958 103)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2539998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4040,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u92 Z1023 92),Z2024,Z3262⟩,⟨(R u76 Z187 76),Z1223,(R u103 Z2425 103),Z3510⟩,⟨(R u76 Z542 76),Z1513,(R u114 Z2686 114),Z3786⟩,⟨(R u112 Z807 112),(R (R Z1631 u28 28) u64 64),(R u121 Z2936 121),Z3945⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4064,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,(R u121 Z2106 121),(R u112 Z3309 112)⟩,⟨Z334,(R u121 Z1277 121),(R u114 Z2577 114),Z3572⟩,⟨(R u92 (R u76 Z597 76) 92),Z1544,(R Z2778 u50 50),Z3830⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,(R u121 Z3036 121),Z3967⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4101,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1140 21),(R Z2196 u59 59),Z3337⟩,⟨(R u65 Z434 65),(R Z1367 u59 59),(R Z2620 u59 59),Z3618⟩,⟨(R (R Z670 u69 69) u109 109),Z1565,(R u103 Z2840 103),Z3873⟩,⟨(R u114 Z927 114),Z1818,(R u57 Z3118 57),Z3991⟩⟩,⟨⟨⟨Z160,Z4151,Z160,Z160⟩,Z1188,(R u112 (R u106 Z2368 106) 112),Z3425⟩,⟨(R u106 (R u76 Z498 76) 106),(R u21 Z1458 21),Z2657,Z3703⟩,⟨Z728,Z1595,Z2906,Z3901⟩,⟨Z972,(R u37 Z1909 37),(R Z3207 u122 122),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4047,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1045 21),(R u103 Z2043 103),(R u112 Z3293 112)⟩,⟨Z287,Z1228,(R u112 Z2463 112),Z3517⟩,⟨(R u76 Z546 76),Z1517,Z2690,Z3810⟩,⟨(R u112 Z812 112),(R u92 Z1650 92),(R u121 Z2940 121),Z3951⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4072,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1083 21),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3318⟩,⟨Z376,(R Z1311 u28 28),(R (R u114 Z2588 114) u122 122),Z3578⟩,⟨(R u92 (R u76 Z605 76) 92),Z1548,(R (R Z2803 u102 102) u117 117),Z3839⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1788 u39 39),(R u121 Z3040 121),Z3977⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4110,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1144 21),(R Z2219 u108 108),Z3351⟩,⟨Z455,(R u92 (R u76 Z1428 76) 92),Z2641,Z3652⟩,⟨Z678,Z1571,(R u103 Z2851 103),Z3879⟩,⟨Z936,Z1841,(R (R Z3155 u109 109) u117 117),Z3998⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4156,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1194,Z2394,Z3460⟩,⟨(R u106 Z505 106),(R u85 Z1481 85),Z2667,Z3722⟩,⟨Z772,Z1599,Z2911,Z3906⟩,⟨Z985,(R u103 (R u101 Z1986 101) 103),Z3225,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4051,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u112 Z2054 112),(R u112 Z3298 112)⟩,⟨(R (R Z298 u69 69) u102 102),(R u57 Z1242 57),(R u112 (R Z2483 u108 108) 112),Z3524⟩,⟨Z556,Z1530,(R u37 (R u21 Z2710 21) 37),Z3820⟩,⟨(R u112 (R u76 Z816 76) 112),(R u37 (R u1 Z1672 1) 37),(R (R u121 Z2945 121) u122 122),Z3959⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4077,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1108 85),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3323⟩,⟨Z401,(R u92 Z1325 92),(R (R u114 Z2593 114) u122 122),Z3596⟩,⟨Z621,Z1553,Z2815,Z3859⟩,⟨Z883,Z1799,(R u92 Z3085 92),Z3981⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4126,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1166 85),(R (R u44 (R (R Z2245 u12 12) u42 42) 44) u48 48),Z3388⟩,⟨(R (R Z481 u12 12) u42 42),(R u92 (R u76 Z1434 76) 92),Z2645,Z3661⟩,⟨Z697,Z1577,Z2866,Z3883⟩,⟨Z944,(R Z1866 u108 108),(R Z3180 u64 64),Z4009⟩⟩,⟨⟨⟨Z179,Z4163,Z179,Z179⟩,Z1200,(R (R Z2404 u39 39) u48 48),Z3488⟩,⟨Z528,Z1496,(R u114 Z2677 114),Z3746⟩,⟨Z777,Z1606,(R u57 Z2923 57),Z3915⟩,⟨Z990,(R u103 (R u101 Z1996 101) 103),(R (R Z3236 u59 59) u64 64),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4059,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1065 85),(R u57 Z2080 57),(R u112 Z3302 112)⟩,⟨Z317,(R u121 Z1265 121),(R u112 (R Z2487 u108 108) 112),Z3563⟩,⟨(R u76 Z592 76),Z1539,Z2753,Z3826⟩,⟨(R u112 (R u76 Z821 76) 112),(R u114 (R u106 Z1752 106) 114),(R u121 Z3026 121),Z3963⟩⟩,⟨⟨⟨Z87,Z4089,Z87,Z87⟩,(R u85 Z1112 85),(R u44 Z2179 44),Z3328⟩,⟨Z406,(R (R Z1363 u28 28) u59 59),(R Z2615 u59 59),Z3614⟩,⟨Z656,Z1559,(R Z2832 u39 39),Z3863⟩,⟨(R Z908 u50 50),(R u103 Z1809 103),(R u57 Z3106 57),Z3985⟩⟩,⟨⟨⟨Z139,Z4131,Z139,Z139⟩,(R u85 Z1170 85),Z2339,Z3408⟩,⟨(R u106 Z492 106),(R u92 Z1438 92),Z2653,Z3668⟩,⟨Z719,Z1588,(R Z2885 u64 64),Z3896⟩,⟨Z956,(R (R u37 (R Z1888 u5 5) 37) u39 39),(R Z3184 u64 64),Z4013⟩⟩,⟨⟨⟨Z183,Z4167,Z183,Z183⟩,Z1215,(R u112 Z2415 112),Z3501⟩,⟨Z532,Z1506,Z2681,Z3769⟩,⟨Z791,(R Z1627 u28 28),(R u57 Z2927 57),Z3941⟩,⟨(R Z1011 u28 28),(R u103 (R u101 Z2000 101) 103),Z3258,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4043,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u92 Z1030 92),Z2030,Z3263⟩,⟨Z190,Z1224,(R u103 Z2426 103),Z3512⟩,⟨(R u76 Z543 76),Z1514,(R u114 Z2687 114),Z3787⟩,⟨(R u76 Z808 76),(R (R Z1632 u28 28) u64 64),(R u121 Z2937 121),Z3946⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4065,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1077 21),(R u106 Z2148 106),(R u112 Z3310 112)⟩,⟨(R u103 Z335 103),Z1288,(R u114 Z2579 114),Z3574⟩,⟨(R u92 (R u76 Z599 76) 92),Z1545,(R u114 Z2790 114),Z3832⟩,⟨(R u21 (R u1 Z842 1) 21),Z1773,(R u121 Z3037 121),Z3969⟩⟩,⟨⟨⟨Z113,Z4104,Z113,Z113⟩,(R u21 Z1141 21),Z2213,Z3339⟩,⟨(R u65 Z437 65),Z1393,Z2625,Z3619⟩,⟨Z671,Z1566,Z2841,Z3874⟩,⟨(R u114 Z928 114),(R u44 Z1823 44),(R u121 Z3132 121),Z3993⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4152,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1189,(R u112 Z2371 112),Z3427⟩,⟨(R u106 (R u76 Z500 76) 106),(R u21 Z1462 21),Z2664,Z3716⟩,⟨Z747,Z1596,Z2907,Z3902⟩,⟨Z981,(R u37 Z1913 37),(R Z3209 u122 122),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4048,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1046 21),(R u112 (R u103 Z2045 103) 112),Z3295⟩,⟨(R Z294 u69 69),Z1229,(R u112 Z2470 112),Z3519⟩,⟨(R u76 Z547 76),Z1518,Z2692,Z3814⟩,⟨(R u112 Z813 112),(R u92 Z1651 92),(R u121 Z2941 121),Z3954⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4073,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1103 85),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3319⟩,⟨Z378,(R Z1312 u28 28),(R (R u114 Z2589 114) u122 122),Z3579⟩,⟨(R (R u76 Z613 76) u108 108),Z1549,Z2806,Z3840⟩,⟨(R u85 (R u65 Z868 65) 85),(R u103 Z1796 103),(R u121 Z3041 121),Z3978⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4111,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1154,(R Z2220 u108 108),Z3359⟩,⟨Z459,(R u92 (R u76 Z1430 76) 92),Z2642,Z3654⟩,⟨Z684,Z1572,(R u103 Z2852 103),Z3880⟩,⟨Z941,Z1848,Z3158,Z4003⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4158,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1195,Z2395,Z3465⟩,⟨Z512,(R u85 Z1487 85),(R u114 Z2674 114),Z3724⟩,⟨Z773,Z1600,(R u57 Z2915 57),Z3908⟩,⟨Z986,(R u103 (R u101 Z1987 101) 103),(R (R Z3232 u59 59) u64 64),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4053,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1060 85),(R u112 Z2055 112),Z3299⟩,⟨Z300,(R u57 Z1245 57),(R u112 (R Z2484 u108 108) 112),Z3525⟩,⟨Z557,Z1532,(R u37 (R u21 Z2716 21) 37),Z3823⟩,⟨(R u112 Z818 112),(R u37 (R u1 Z1677 1) 37),(R u57 Z2947 57),Z3960⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4078,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1109 85),Z2170,Z3325⟩,⟨Z403,(R u92 Z1326 92),Z2594,Z3606⟩,⟨Z622,Z1554,Z2824,Z3860⟩,⟨Z894,Z1800,(R u92 Z3096 92),Z3982⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4127,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1167 85),(R u37 Z2278 37),Z3394⟩,⟨(R u76 Z486 76),(R u92 Z1435 92),Z2646,Z3663⟩,⟨Z701,Z1582,(R Z2880 u64 64),Z3884⟩,⟨Z945,(R Z1868 u108 108),(R Z3181 u64 64),Z4010⟩⟩,⟨⟨⟨Z180,Z4164,Z180,Z180⟩,Z1201,(R (R Z2406 u39 39) u48 48),Z3491⟩,⟨Z529,Z1500,Z2678,Z3752⟩,⟨Z779,Z1608,(R u57 Z2924 57),Z3916⟩,⟨Z992,(R u103 (R u101 Z1997 101) 103),(R Z3237 u59 59),Z4031⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4061,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u85 Z1066 85),(R Z2086 u42 42),(R u112 Z3304 112)⟩,⟨(R (R Z326 u5 5) u39 39),(R u121 Z1268 121),Z2488,Z3564⟩,⟨(R u76 Z593 76),Z1541,Z2767,Z3827⟩,⟨(R u112 (R u76 Z822 76) 112),(R u106 Z1753 106),(R u121 Z3027 121),Z3964⟩⟩,⟨⟨⟨Z88,Z4095,Z88,Z88⟩,(R u21 Z1130 21),Z2181,Z3330⟩,⟨(R u1 Z408 1),(R (R Z1364 u28 28) u59 59),(R Z2616 u59 59),Z3615⟩,⟨(R (R Z666 u69 69) u109 109),Z1560,Z2837,Z3864⟩,⟨(R u114 Z922 114),(R u103 Z1810 103),(R u57 Z3111 57),Z3986⟩⟩,⟨⟨⟨Z141,Z4132,Z141,Z141⟩,Z1180,Z2349,Z3412⟩,⟨(R u106 Z495 106),(R u92 (R u76 Z1439 76) 92),Z2654,Z3670⟩,⟨Z720,Z1589,Z2888,Z3897⟩,⟨Z959,(R u37 Z1906 37),Z3204,Z4014⟩⟩,⟨⟨(R u76 Z184 76),Z1217,(R u112 (R u103 Z2416 103) 112),Z3505⟩,⟨(R Z534 u12 12),Z1507,Z2683,Z3773⟩,⟨(R (R Z799 u12 12) u48 48),(R (R Z1628 u28 28) u64 64),(R u57 Z2928 57),Z3942⟩,⟨(R Z1013 u28 28),(R u103 Z2009 103),Z3259,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4044,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1038,(R (R Z2033 u39 39) u48 48),Z3291⟩,⟨(R Z272 u5 5),Z1226,Z2427,Z3514⟩,⟨(R u76 Z544 76),Z1515,(R u114 Z2688 114),Z3789⟩,⟨(R u76 Z809 76),(R u92 Z1639 92),(R u121 Z2938 121),Z3947⟩⟩,⟨⟨⟨Z61,Z4067,Z61,Z61⟩,(R u21 Z1080 21),(R u106 Z2152 106),Z3312⟩,⟨(R u103 Z344 103),(R Z1309 u28 28),(R u114 Z2583 114),Z3575⟩,⟨(R u76 Z602 76),Z1546,(R u114 Z2792 114),Z3833⟩,⟨(R u21 (R u1 Z847 1) 21),Z1774,(R u121 Z3038 121),Z3971⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4107,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1142 21),(R Z2217 u108 108),Z3341⟩,⟨(R u65 Z443 65),(R u92 (R u76 Z1423 76) 92),Z2630,Z3620⟩,⟨Z672,Z1569,(R u103 Z2842 103),Z3875⟩,⟨(R u114 Z929 114),Z1825,(R u121 Z3138 121),Z3994⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4153,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1191,(R u106 Z2374 106),Z3428⟩,⟨(R u106 (R u76 Z501 76) 106),Z1470,Z2665,Z3719⟩,⟨Z748,Z1597,Z2909,Z3903⟩,⟨Z982,(R u37 Z1915 37),(R Z3210 u122 122),Z4019⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4049,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1049 21),(R u112 (R u103 Z2046 103) 112),(R u112 Z3296 112)⟩,⟨(R (R Z296 u69 69) u102 102),Z1235,(R u112 Z2475 112),Z3521⟩,⟨(R u76 Z548 76),Z1519,Z2693,Z3816⟩,⟨(R u76 Z814 76),Z1656,(R u121 Z2942 121),Z3957⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4075,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1106 85),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3321⟩,⟨Z379,Z1313,(R (R u114 Z2591 114) u122 122),Z3589⟩,⟨Z618,Z1550,Z2811,Z3854⟩,⟨(R u85 (R u65 Z873 65) 85),(R u103 Z1797 103),Z3052,Z3979⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4112,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1156 85),(R Z2221 u108 108),Z3372⟩,⟨Z465,(R u92 (R u76 Z1432 76) 92),Z2643,Z3656⟩,⟨Z687,Z1573,Z2859,Z3881⟩,⟨Z942,Z1854,Z3178,Z4004⟩⟩,⟨⟨⟨Z177,Z4160,Z177,Z177⟩,Z1197,Z2398,Z3467⟩,⟨Z524,(R u85 Z1490 85),(R u114 Z2675 114),Z3726⟩,⟨Z774,Z1601,(R u57 Z2916 57),Z3911⟩,⟨Z988,(R u103 (R u101 Z1988 101) 103),(R (R Z3233 u59 59) u64 64),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4055,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1061 85),(R u112 Z2057 112),(R u112 Z3300 112)⟩,⟨Z305,(R u57 Z1248 57),(R u112 Z2485 112),Z3540⟩,⟨Z558,Z1533,(R u37 (R u21 Z2719 21) 37),Z3824⟩,⟨(R u112 Z819 112),(R u37 (R u1 Z1678 1) 37),(R u57 Z2950 57),Z3961⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4079,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1110 85),(R u44 Z2175 44),Z3326⟩,⟨Z404,(R Z1339 u122 122),Z2601,Z3610⟩,⟨Z645,Z1557,(R Z2829 u39 39),Z3861⟩,⟨Z897,Z1801,(R (R Z3099 u108 108) u122 122),Z3983⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4129,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1168 85),(R u37 Z2281 37),Z3395⟩,⟨(R u76 Z488 76),(R u92 (R u76 Z1436 76) 92),Z2647,Z3665⟩,⟨Z709,Z1583,(R Z2881 u64 64),Z3885⟩,⟨Z946,(R Z1869 u108 108),(R Z3182 u64 64),Z4011⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4165,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1202,(R u112 (R u103 Z2413 103) 112),Z3495⟩,⟨Z530,Z1501,Z2679,Z3756⟩,⟨Z780,Z1609,(R u57 Z2925 57),Z3917⟩,⟨Z995,(R u103 (R u101 Z1998 101) 103),Z3241,Z4032⟩⟩⟩,⟨⟨⟨⟨Z35,Z4062,Z35,Z35⟩,(R u85 Z1069 85),(R u121 (R u106 Z2093 106) 121),(R u112 Z3306 112)⟩,⟨Z331,(R u121 Z1271 121),(R Z2511 u50 50),Z3568⟩,⟨(R u92 (R u76 Z594 76) 92),Z1542,Z2768,Z3828⟩,⟨(R u112 Z823 112),(R u114 Z1754 114),(R u121 Z3028 121),Z3965⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4097,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1131 21),Z2183,Z3331⟩,⟨(R u1 Z411 1),(R (R Z1365 u28 28) u59 59),(R Z2618 u59 59),Z3616⟩,⟨(R (R Z668 u69 69) u109 109),Z1562,(R u103 Z2838 103),Z3866⟩,⟨(R u114 Z924 114),Z1811,(R u57 Z3112 57),Z3987⟩⟩,⟨⟨⟨Z151,Z4148,Z151,Z151⟩,Z1182,(R (R Z2351 u42 42) u48 48),Z3418⟩,⟨(R u76 Z496 76),(R u92 (R u76 Z1440 76) 92),Z2655,Z3689⟩,⟨Z723,Z1591,Z2900,Z3898⟩,⟨Z962,(R u37 Z1907 37),(R Z3205 u122 122),Z4015⟩⟩,⟨⟨(R u76 Z185 76),Z1218,(R u112 (R u103 Z2417 103) 112),Z3508⟩,⟨(R u76 Z539 76),Z1511,(R u114 Z2684 114),Z3774⟩,⟨(R u76 Z804 76),(R (R Z1629 u28 28) u64 64),(R (R u57 Z2929 57) u59 59),Z3943⟩,⟨(R Z1014 u28 28),Z2011,Z3260,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4046,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1044 21),(R u112 (R u103 Z2042 103) 112),Z3292⟩,⟨Z284,Z1227,(R u103 Z2428 103),Z3515⟩,⟨(R u76 Z545 76),Z1516,(R u114 Z2689 114),Z3792⟩,⟨(R u112 (R u76 Z810 76) 112),(R u92 Z1645 92),(R u121 Z2939 121),Z3949⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4069,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1081 21),(R u106 Z2161 106),Z3317⟩,⟨Z353,(R Z1310 u28 28),(R u114 Z2586 114),Z3577⟩,⟨(R u92 (R u76 Z603 76) 92),Z1547,(R u114 Z2797 114),Z3835⟩,⟨(R u21 (R u1 Z849 1) 21),Z1775,(R u121 Z3039 121),Z3974⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4108,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1143 21),(R Z2218 u108 108),Z3347⟩,⟨(R u65 Z450 65),(R u92 (R u76 Z1426 76) 92),Z2636,Z3651⟩,⟨Z675,Z1570,(R u103 Z2849 103),Z3876⟩,⟨Z930,(R u44 Z1836 44),(R u121 Z3144 121),Z3997⟩⟩,⟨⟨⟨Z173,Z4154,Z173,Z173⟩,Z1193,Z2382,Z3452⟩,⟨(R u106 Z503 106),(R u85 Z1475 85),Z2666,Z3721⟩,⟨Z749,Z1598,Z2910,Z3904⟩,⟨Z983,(R u103 (R u101 Z1985 101) 103),Z3211,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4050,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1053 21),(R u103 Z2047 103),Z3297⟩,⟨(R (R Z297 u69 69) u102 102),(R u57 Z1239 57),(R u112 (R Z2482 u108 108) 112),Z3522⟩,⟨Z554,Z1520,Z2698,Z3817⟩,⟨(R u76 Z815 76),(R u37 (R u1 Z1666 1) 37),(R u121 Z2944 121),Z3958⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4076,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1107 85),(R (R u106 Z2168 106) u122 122),Z3322⟩,⟨Z400,(R Z1314 u28 28),(R (R u114 Z2592 114) u122 122),Z3591⟩,⟨Z619,Z1552,Z2813,Z3858⟩,⟨(R u85 (R u65 Z875 65) 85),(R u103 Z1798 103),(R (R (R Z3074 u28 28) u59 59) u64 64),Z3980⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4113,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1157 85),(R u44 Z2231 44),Z3384⟩,⟨Z476,(R u92 Z1433 92),Z2644,Z3660⟩,⟨Z690,Z1574,Z2863,Z3882⟩,⟨Z943,(R Z1865 u108 108),(R Z3179 u64 64),Z4007⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4162,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1199,Z2401,Z3473⟩,⟨Z525,(R u85 Z1493 85),(R u114 Z2676 114),Z3742⟩,⟨Z775,Z1603,(R u57 Z2918 57),Z3914⟩,⟨Z989,(R u103 (R u101 Z1995 101) 103),(R (R Z3234 u59 59) u64 64),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4058,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1062 85),Z2064,Z3301⟩,⟨Z308,(R u57 Z1251 57),(R u112 (R Z2486 u108 108) 112),Z3545⟩,⟨Z564,Z1536,(R u37 (R u21 Z2720 21) 37),Z3825⟩,⟨(R u76 Z820 76),Z1712,(R u57 Z2953 57),Z3962⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4083,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1111 85),(R u44 Z2177 44),Z3327⟩,⟨Z405,Z1341,Z2613,Z3613⟩,⟨Z647,Z1558,(R Z2830 u39 39),Z3862⟩,⟨(R Z906 u50 50),(R u103 Z1808 103),Z3105,Z3984⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4130,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1169 85),Z2329,Z3397⟩,⟨(R u106 (R u76 Z489 76) 106),(R u92 (R u76 Z1437 76) 92),Z2652,Z3666⟩,⟨Z718,Z1587,(R Z2884 u64 64),Z3886⟩,⟨Z954,(R Z1870 u108 108),Z3183,Z4012⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4166,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1203,(R u112 Z2414 112),Z3500⟩,⟨Z531,Z1504,Z2680,Z3763⟩,⟨Z785,Z1614,(R u57 Z2926 57),Z3940⟩,⟨(R Z1010 u28 28),(R u103 (R u101 Z1999 101) 103),Z3246,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4063,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R u85 (R Z1075 u69 69) 85) u117 117),(R u121 (R u106 Z2100 106) 121),(R u112 Z3307 112)⟩,⟨(R u103 Z333 103),(R u121 Z1274 121),(R u121 (R u114 Z2516 114) 121),Z3570⟩,⟨(R u76 Z596 76),Z1543,(R Z2776 u50 50),Z3829⟩,⟨Z830,(R u114 (R u106 Z1758 106) 114),(R u121 Z3029 121),Z3966⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4099,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1133 21),Z2188,Z3333⟩,⟨Z429,(R (R Z1366 u28 28) u59 59),(R Z2619 u59 59),Z3617⟩,⟨(R (R Z669 u69 69) u109 109),Z1563,Z2839,Z3868⟩,⟨(R u114 Z925 114),(R Z1815 u97 97),(R u57 Z3117 57),Z3988⟩⟩,⟨⟨⟨Z153,Z4150,Z153,Z153⟩,Z1187,(R u112 (R u106 Z2367 106) 112),Z3424⟩,⟨(R u76 Z497 76),(R u92 Z1442 92),Z2656,Z3690⟩,⟨Z724,Z1592,Z2903,Z3900⟩,⟨Z969,(R u37 Z1908 37),(R Z3206 u122 122),Z4016⟩⟩,⟨⟨Z186,Z1221,(R u112 Z2418 112),Z3509⟩,⟨(R u76 Z541 76),Z1512,(R u114 Z2685 114),Z3784⟩,⟨Z805,(R Z1630 u64 64),(R u121 Z2935 121),Z3944⟩,⟨(R Z1015 u28 28),Z2023,Z3261,Z4038⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
