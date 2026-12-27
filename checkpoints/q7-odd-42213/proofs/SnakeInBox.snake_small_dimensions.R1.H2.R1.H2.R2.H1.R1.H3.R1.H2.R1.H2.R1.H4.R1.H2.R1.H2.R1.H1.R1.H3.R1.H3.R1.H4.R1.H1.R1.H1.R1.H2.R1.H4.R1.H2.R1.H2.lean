import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2506352 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 11274616867) (lf 286725) (lf 286725)) (lf 56628540153895) (lf 12027664488512300269574) (lf 140203773452463)) (node (node (lf 1384585) (lf 131953610063926) (lf 1384585) (lf 1384585)) (lf 15906218149) (lf 13893165199) (lf 3227907)) (node (node (lf 12282159239) (lf 16107143280) (lf 12282159239) (lf 12282159239)) (lf 1387141674136125476) (lf 123709890977949) (lf 3260741)) (node (lf 122608365609119) (lf 69823216705567) (lf 61029942616103) (lf 3375485))) (node (node (node (lf 2483101701) (lf 819235) (lf 2483101701) (lf 2483101701)) (lf 8486322024707295297670) (lf 15637979273) (lf 8892402629997261095088)) (node (node (lf 87420906365063) (lf 15033172035) (lf 87420906365063) (lf 87420906365063)) (lf 11879702671) (lf 15101206733) (lf 3277079)) (node (lf 12416376969) (lf 104465886920854) (lf 69825364418591) (lf 3539287)) (node (lf 35736342732817) (lf 105015642808479) (lf 57731273498665) (lf 92368640737296))) (node (node (node (lf 2617319431) (lf 13087604776) (lf 2617319431) (lf 2617319431)) (lf 128104984289417) (lf 1925339) (lf 8255135803)) (node (node (lf 1204243) (lf 123159664394326) (lf 1204243) (lf 1204243)) (lf 35737416605713) (lf 1613973) (lf 3195179)) (node (lf 120407194837147) (lf 68723570860085) (lf 122609976598687) (lf 3457381)) (node (lf 123708011454621) (lf 106115691389105) (lf 876643) (lf 10940022812))) (node (node (node (lf 1122313) (lf 819252) (lf 1122313) (lf 1122313)) (lf 1532067) (lf 15906611405) (lf 141304358887615)) (node (node (lf 1286293) (lf 876644) (lf 1286293) (lf 1286293)) (lf 106114751733905) (lf 1794139) (lf 3424567)) (node (lf 85837127663781805736280084) (lf 105565801365676) (lf 1153045214564942032) (lf 3441009)) (node (lf 29139809902597) (lf 565315) (lf 1957999) (lf 10940039198)))) (node (node (node (node (lf 1106053) (lf 12214255651) (lf 1106053) (lf 1106053)) (lf 88858040197222780681601030) (lf 15503909063) (lf 1974385)) (node (node (lf 42333143965709) (lf 13087801408) (lf 42333143965709) (lf 42333143965709)) (lf 3288719399) (lf 8781650092566125265038) (lf 3326211)) (node (lf 118208171532435) (lf 1387141674136010772) (lf 123709890863261) (lf 3342663)) (node (lf 8191075032088930599054) (lf 69823216607263) (lf 13208364209916567142438) (lf 3473789))) (node (node (node (lf 4630814725) (lf 1335403) (lf 4630814725) (lf 4630814725)) (lf 10920940888539839889416) (lf 127557309087880) (lf 1007715)) (node (node (lf 113811198828687) (lf 15435874371) (lf 113811198828687) (lf 113811198828687)) (lf 16040452263) (lf 123709085556881) (lf 3522847)) (node (lf 87970997764232) (lf 12953526441) (lf 140202833862875) (lf 3178845)) (node (lf 10805829789) (lf 9371810785588751483038) (lf 7584161893) (lf 9664225296))) (node (node (node (lf 4765048839) (lf 126455112319016) (lf 4765048839) (lf 4765048839)) (lf 8560118005452542083208) (lf 6241787981) (lf 1711436586065690716)) (node (node (lf 10134659219) (lf 15772336214) (lf 10134659219) (lf 10134659219)) (lf 62126769446929) (lf 5839052823) (lf 3326251)) (node (lf 120407194820755) (lf 68723839311925) (lf 9371954918371161129118) (lf 3457383)) (node (lf 123708011454609) (lf 141300197744801) (lf 1941613) (lf 105563585773596))) (node (node (node (lf 9731907719) (lf 16107044916) (lf 9731907719) (lf 9731907719)) (lf 3288703013) (lf 5436465223) (lf 140754602934462)) (node (node (lf 30238650327059) (lf 17046683748) (lf 30238650327059) (lf 30238650327059)) (lf 7084346957107568115856) (lf 104576584825608357357961242) (lf 3391803)) (node (lf 6936696433977169445004) (lf 1564735) (lf 1153045214564843680) (lf 3391859)) (node (lf 55528894275589) (lf 1614019) (lf 69826572574799) (lf 105563719991326)))) (node (node (node (node (lf 1204359) (lf 548899) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 118211393151111) (lf 13577312605488510992432)) (node (node (lf 95118293082253) (lf 126456722931776) (lf 95118293082253) (lf 95118293082253)) (lf 4228243495) (lf 62128917192721) (lf 3514795)) (node (lf 118209782210711) (lf 1396146124410372118) (lf 69825498701915) (lf 3260747)) (node (lf 8191210140077751713934) (lf 140200686117051) (lf 130857454854310) (lf 3383707))) (node (node (node (lf 13221568645) (lf 1015843) (lf 13221568645) (lf 13221568645)) (lf 92919941079177) (lf 1695949) (lf 679987)) (node (node (lf 927837191354310790) (lf 1597547) (lf 927837191354310790) (lf 927837191354310790)) (lf 1450033) (lf 132506252353681) (lf 3211559)) (node (lf 101165808386184) (lf 94905178124558541550665754) (lf 123710025162911) (lf 3375457)) (node (lf 12953329823) (lf 11806208975238779502624) (lf 16175145191) (lf 9664495632))) (node (node (node (lf 13355786375) (lf 11275305000) (lf 13355786375) (lf 13355786375)) (lf 10994736881380318609442) (lf 7315497029) (lf 1711436585126035516)) (node (node (lf 1220629) (lf 15033204832) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 122609976533143) (lf 3375413)) (node (lf 981886983818403986) (lf 33538661785629) (lf 6510338081) (lf 3309933)) (node (lf 319523) (lf 141300197630113) (lf 68727060930637) (lf 123155772080156))) (node (node (node (lf 9731907717) (lf 12214362166) (lf 9731907717) (lf 9731907717)) (lf 7315234853) (lf 7449731143) (lf 141304358904001)) (node (node (lf 47832446984199) (lf 15436054630) (lf 47832446984199) (lf 47832446984199)) (lf 8855301943827497287824) (lf 122060556427418) (lf 3211583)) (node (lf 8117414157133615890572) (lf 35738356211759) (lf 59930162520101) (lf 3408249)) (node (lf 94569275629730) (lf 1679557) (lf 110620845065368920025317422) (lf 123155906297886)))) (node (node (node (node (lf 1597587) (lf 14362001443) (lf 1597587) (lf 1597587)) (lf 127005875298439) (lf 15637995717) (lf 141303419314353)) (node (node (lf 918828892453732493) (lf 12885917760) (lf 918828892453732493) (lf 918828892453732493)) (lf 7449600047) (lf 16174948559) (lf 3490067)) (node (lf 10134659209) (lf 855785096552431766) (lf 69825498701855) (lf 3211601)) (node (lf 53328528793629) (lf 140200686117039) (lf 130857387475110) (lf 3539327))) (node (node (node (lf 13221798021) (lf 11274715176) (lf 13221798021) (lf 13221798021)) (lf 101716705222821) (lf 1695939) (lf 8389615707)) (node (node (lf 7674566190327676371080) (lf 1015875) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416622097) (lf 6107586579) (lf 3408169)) (node (lf 50029859676187) (lf 1548349) (lf 140202699612375) (lf 3309923)) (node (lf 10805813393) (lf 1441187619047604256) (lf 131957033582760) (lf 9664692240))) (node (node (node (lf 11208417415) (lf 548916) (lf 11208417415) (lf 11208417415)) (lf 1925293) (lf 15906513101) (lf 1720444884832075870)) (node (node (lf 10537312403) (lf 131956428636256) (lf 10537312403) (lf 10537312403)) (lf 132503030833321) (lf 14430027926) (lf 3506485)) (node (lf 51129505521685) (lf 95507501207548606221221916) (lf 141302345490641) (lf 3285391)) (node (lf 1368227) (lf 9445602264933595480224) (lf 110016382146554406048989228) (lf 131951865233436))) (node (node (node (lf 11342520453) (lf 12214632502) (lf 11342520453) (lf 11342520453)) (lf 11879686285) (lf 16040730831) (lf 141304291655872)) (node (node (lf 14429642899) (lf 1015915) (lf 14429642899) (lf 14429642899)) (lf 3557187603) (lf 68725987057693) (lf 3522881)) (node (lf 86441664369572614550765582) (lf 69823350956079) (lf 13134568226422340206628) (lf 3506553)) (node (lf 1368103) (lf 1630279) (lf 132507192058031) (lf 15771877406))))) (node (node (node (node (node (lf 155655) (lf 11275624488) (lf 155655) (lf 155655)) (lf 56627600613383) (lf 14430101703) (lf 8855513644349823500462)) (node (node (lf 1155085) (lf 12214829110) (lf 1155085) (lf 1155085)) (lf 12684992653) (lf 16040845519) (lf 3252619)) (node (node (lf 14429642887) (lf 139654083887216) (lf 14429642887) (lf 14429642887)) (lf 1387141674136125460) (lf 14832853149) (lf 3293509)) (node (lf 105014031999119) (lf 34638307647519) (lf 13208364209916567371846) (lf 3391869))) (node (node (node (lf 4630585349) (lf 1335396) (lf 4630585349) (lf 4630585349)) (lf 1384489) (lf 127557309087940) (lf 9445818464107209818288)) (node (node (lf 113809185431687) (lf 15033983072) (lf 113809185431687) (lf 113809185431687)) (lf 16040468655) (lf 16174948557) (lf 3244315)) (node (lf 12416458901) (lf 106115288719529) (lf 69825364353055) (lf 3178841)) (node (lf 53328528777233) (lf 140200551833775) (lf 7584161895) (lf 9664102416))) (node (node (node (lf 4764803079) (lf 117659019165736) (lf 4764803079) (lf 4764803079)) (lf 6789194545579406164104) (lf 1053962173398220994) (lf 68727732019293)) (node (node (lf 1543675923) (lf 14362116182) (lf 1543675923) (lf 1543675923)) (lf 35737416572945) (lf 14765555860) (lf 3244331)) (node (lf 120407060603027) (lf 68723570860061) (lf 140202699579551) (lf 3539301)) (node (lf 12953329809) (lf 141300197744825) (lf 1007723) (lf 92369446043676))) (node (node (node (lf 22541129293831) (lf 15435874356) (lf 22541129293831) (lf 22541129293831)) (lf 1925307) (lf 14832738445) (lf 141304358756543)) (node (node (lf 1220741) (lf 1925220) (lf 1220741) (lf 1220741)) (lf 132504104607913) (lf 6376104027) (lf 3473719)) (node (lf 85837127663781805736230924) (lf 105565801365660) (lf 1013431976714698912) (lf 3457393)) (node (lf 55528894308389) (lf 581699) (lf 69826572574823) (lf 92369580261406)))) (node (node (node (node (lf 1204357) (lf 12215148598) (lf 1204357) (lf 1204357)) (lf 88859811084653856798556166) (lf 14430036103) (lf 62129856946225)) (node (node (lf 86321394720901) (lf 117660629778496) (lf 86321394720901) (lf 86321394720901)) (lf 4228259887) (lf 1712209) (lf 3350935)) (node (lf 118209782145171) (lf 1499191) (lf 14832738461) (lf 3162443)) (node (lf 8191210140627843104918) (lf 96111964126363120197550110) (lf 131407277777095) (lf 3506557))) (node (node (node (lf 9463472261) (lf 1925283) (lf 9463472261) (lf 9463472261)) (lf 10920940892388331929608) (lf 127557309071496) (lf 1007699)) (node (node (lf 783713206245908614) (lf 15436636262) (lf 783713206245908614) (lf 783713206245908614)) (lf 12819226767) (lf 16175079633) (lf 3178789)) (node (lf 101165808402580) (lf 105565532897448) (lf 123710025195679) (lf 3277149)) (node (lf 106113677910173) (lf 9371806279240076607646) (lf 62129454227497) (lf 13087408144))) (node (node (node (lf 9597689991) (lf 11275165736) (lf 9597689991) (lf 9597689991)) (lf 8560118009301034123400) (lf 7315529805) (lf 1711436586065690684)) (node (node (lf 10403094675) (lf 131955757547606) (lf 10403094675) (lf 10403094675)) (lf 91882494582086001678942224) (lf 52232641470487) (lf 3457327)) (node (lf 837756402579759250) (lf 35738221912093) (lf 9371950412022486253726) (lf 3506535)) (node (lf 8265006124671624773776) (lf 106115557105825) (lf 68727060930661) (lf 10469531676))) (node (node (node (lf 11342520455) (lf 1015860) (lf 11342520455) (lf 11342520455)) (lf 4094042157) (lf 6376005711) (lf 1153061708313116862)) (node (node (lf 47832446984211) (lf 15435915366) (lf 47832446984211) (lf 47832446984211)) (lf 8855301943827497320616) (lf 14967087323) (lf 3522875)) (node (lf 8117288054694580748428) (lf 35738356244535) (lf 1153045214430625952) (lf 3539315)) (node (lf 88253503491431971867082756) (lf 1630403) (lf 69826572574767) (lf 10603749406)))) (node (node (node (node (lf 1335431) (lf 1597475) (lf 1335431) (lf 1335431)) (lf 127004935774343) (lf 127008023044231) (lf 13577312605488242360368)) (node (node (lf 112710479126669) (lf 12885778496) (lf 112710479126669) (lf 112710479126669)) (lf 3154436111) (lf 12396644407632502292496) (lf 3547567)) (node (lf 118209782145159) (lf 1396149973036613654) (lf 69825498701911) (lf 3293515)) (node (lf 1318945) (lf 106115691372719) (lf 1071984270166769830) (lf 3408255))) (node (node (node (lf 11074117765) (lf 1335420) (lf 11074117765) (lf 11074117765)) (lf 101716705222823) (lf 1679555) (lf 1666398938913718322)) (node (node (lf 1187857) (lf 1925315) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 8855446076609906966672) (lf 3227943)) (node (lf 1269787) (lf 12819341499) (lf 140202833862863) (lf 3408225)) (node (lf 15100813471) (lf 1441187619047702576) (lf 132506789404841) (lf 126453501706256))) (node (node (node (lf 10134610055) (lf 139649252048936) (lf 10134610055) (lf 10134610055)) (lf 1433773) (lf 7315628109) (lf 2089087)) (node (node (lf 29139004465171) (lf 126458870415456) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783057) (lf 14899929286) (lf 3391797)) (node (lf 981886983952621714) (lf 68723570810925) (lf 6510321697) (lf 3342701)) (node (lf 417827) (lf 7121298999747529801888) (lf 68727060930605) (lf 10469802012))) (node (node (node (lf 9731907717) (lf 13087719478) (lf 9731907717) (lf 9731907717)) (lf 7315365933) (lf 7449862223) (lf 141304358772929)) (node (node (lf 10256777031044682629126) (lf 139653412798566) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 8855301943827363070096) (lf 1810525) (lf 3375425)) (node (lf 1302559) (lf 35738356211743) (lf 59930430971941) (lf 3424633)) (node (lf 774711505958748292) (lf 13758931077) (lf 110621361578709332567638062) (lf 10604019742)))) (node (node (node (node (lf 873787397950718084) (lf 14362632278) (lf 873787397950718084) (lf 873787397950718084)) (lf 6715398561535624495238) (lf 13356277897) (lf 132506789224625)) (node (node (lf 918828892453707908) (lf 139650862661696) (lf 918828892453707908) (lf 918828892453707908)) (lf 91277957943850287122137102) (lf 14027448465) (lf 3178773)) (node (lf 12416376981) (lf 104465954168998) (lf 69825364451415) (lf 3277139)) (node (lf 35736342749201) (lf 140200686117023) (lf 1908841) (lf 85771570872336))) (node (node (node (lf 7231862348606289805445) (lf 100066832859176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716168319113) (lf 1794255) (lf 8389615675)) (node (node (lf 7674638256168252850316) (lf 1597564) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416605737) (lf 12470404365078690807826) (lf 3457321)) (node (lf 10404369013426366930962) (lf 35738222026805) (lf 122610245099679) (lf 3375461)) (node (lf 12953329821) (lf 1441187618913386528) (lf 1925227) (lf 139647641436176))) (node (node (node (lf 13355901063) (lf 1597492) (lf 13355901063) (lf 13355901063)) (lf 1433763) (lf 14832738501) (lf 1720444884832075838)) (node (node (lf 1220755) (lf 15033401440) (lf 1220755) (lf 1220755)) (lf 106114751766673) (lf 122060220711062) (lf 3522869)) (node (lf 51131384602653) (lf 95509714830349899919622172) (lf 123710025113761) (lf 3342703)) (node (lf 1351717) (lf 9445602264933327044768) (lf 110016824881924623630434348) (lf 10469998620))) (node (node (node (lf 11342585993) (lf 126456051843126) (lf 11342585993) (lf 11342585993)) (lf 15906250925) (lf 14027448463) (lf 141303352131776)) (node (node (lf 10671546503) (lf 1925244) (lf 10671546503) (lf 10671546503)) (lf 3959873587) (lf 68725718491165) (lf 3547567)) (node (lf 105014166282395) (lf 69823350956063) (lf 13134550210374361710628) (lf 3539321)) (node (lf 30239724216359) (lf 56630687948871) (lf 140203907735759) (lf 131951999451166))))) (node (node (node (node (node (lf 286739) (lf 426019) (lf 286739) (lf 286739)) (lf 56628540203047) (lf 15503843527) (lf 9372026984762365821102)) (node (node (lf 15944059559941) (lf 139650191573046) (lf 15944059559941) (lf 15944059559941)) (lf 15906349229) (lf 14966972559) (lf 3260675)) (node (node (lf 14429905047) (lf 17046683772) (lf 14429905047) (lf 14429905047)) (lf 1387137825643986964) (lf 15101305037) (lf 3342661)) (node (lf 122606218043535) (lf 69823216672815) (lf 13208364209916567371814) (lf 3416479))) (node (node (node (lf 2483200005) (lf 15435874339) (lf 2483200005) (lf 2483200005)) (lf 26940786663461) (lf 114362498449544) (lf 9445818464106941382832)) (node (node (lf 113810124972175) (lf 819267) (lf 113810124972175) (lf 113810124972175)) (lf 12819226791) (lf 14027432081) (lf 3490077)) (node (lf 12416458889) (lf 12953526455) (lf 105784551419033653416149022) (lf 3211609)) (node (lf 53330676293661) (lf 140200551833759) (lf 62129454243881) (lf 100065222246416))) (node (node (node (lf 2617434119) (lf 123156577386536) (lf 2617434119) (lf 2617434119)) (lf 8560118009301034123428) (lf 1679437) (lf 68727732019261)) (node (node (lf 5570207763) (lf 126458199326806) (lf 5570207763) (lf 5570207763)) (lf 62126769446953) (lf 1761367) (lf 3260715)) (node (lf 120409073885339) (lf 35738221977645) (lf 140202699514015) (lf 3359079)) (node (lf 15100813457) (lf 106115691323553) (lf 1941739) (lf 10469408796))) (node (node (node (lf 1188959098322862084) (lf 876596) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1053944579064430754) (lf 8707854109071898083468) (lf 140754603065566)) (node (node (lf 10537312389) (lf 16107044964) (lf 10537312389) (lf 10537312389)) (lf 132503030800529) (lf 6241869907) (lf 3506487)) (node (lf 88521223348365) (lf 103916332482716) (lf 1153045214564941984) (lf 3482023)) (node (lf 55528088969221) (lf 680003) (lf 62129856897103) (lf 10603626526)))) (node (node (node (node (lf 1335429) (lf 12885426211) (lf 1335429) (lf 1335429)) (lf 127005338443943) (lf 15503777927) (lf 62129856913457)) (node (node (lf 95117487743109) (lf 123158187999296) (lf 95117487743109) (lf 95117487743109)) (lf 3288719375) (lf 53331750412305) (lf 3416479)) (node (lf 100615985488007) (lf 1396149973036711974) (lf 1008927827197264028) (lf 3195211)) (node (lf 8191210140627843104910) (lf 96114251527134608856825886) (lf 131407277777063) (lf 3539325))) (node (node (node (lf 10000343173) (lf 16107044899) (lf 10000343173) (lf 10000343173)) (lf 10920940892388331913224) (lf 647235) (lf 1007667)) (node (node (lf 927828394321764486) (lf 876611) (lf 927828394321764486) (lf 927828394321764486)) (lf 16040583343) (lf 15101206673) (lf 3227941)) (node (lf 101165137297544) (lf 4228358203) (lf 123710025162959) (lf 3211615)) (node (lf 123705863954589) (lf 1581121) (lf 7047258153) (lf 117657408552976))) (node (node (node (lf 10134560903) (lf 15771959336) (lf 10134560903) (lf 10134560903)) (lf 8560118009301034107016) (lf 5436448781) (lf 1711436586065559612)) (node (node (lf 10403111059) (lf 14362312790) (lf 10403111059) (lf 10403111059)) (lf 91882494649641645491191824) (lf 52232641372183) (lf 3178801)) (node (lf 981871590655615122) (lf 68723839311917) (lf 1843297) (lf 3539303)) (node (lf 1335331) (lf 141300197695665) (lf 62129722662989) (lf 13087506460))) (node (node (node (lf 1122439) (lf 17046683700) (lf 1122439) (lf 1122439)) (lf 7315267629) (lf 7449747535) (lf 140203706269886)) (node (node (lf 30238650327047) (lf 15772467302) (lf 30238650327047) (lf 30238650327047)) (lf 8855234388183685070992) (lf 14832853147) (lf 3178813)) (node (lf 8117414157133615939732) (lf 35738356244511) (lf 6913040483) (lf 3252619)) (node (lf 88255274378863047984037892) (lf 1613893) (lf 69826438291535) (lf 13087522846)))) (node (node (node (node (lf 1597575) (lf 1335363) (lf 1597575) (lf 1597575)) (lf 100617059360903) (lf 8486466157489704943750) (lf 13577312604388730732592)) (node (node (lf 112711552966797) (lf 15772155968) (lf 112711552966797) (lf 112711552966797)) (lf 7449468967) (lf 12396716465226540220432) (lf 3383707)) (node (lf 7896026205551422750854) (lf 105015777091735) (lf 53332690001951) (lf 3342667)) (node (lf 18144022470673) (lf 106115691372703) (lf 127558852591782) (lf 3441023))) (node (node (node (lf 13221601413) (lf 17046683683) (lf 13221601413) (lf 13221601413)) (lf 97318121824393) (lf 1794253) (lf 3080296)) (node (node (lf 97316511015049) (lf 16107044931) (lf 97316511015049) (lf 97316511015049)) (lf 26941189333009) (lf 6107619411) (lf 3309863)) (node (lf 17044376608787) (lf 12685107355) (lf 123710025097375) (lf 3490145)) (node (lf 123705863954577) (lf 1441187619047702560) (lf 15638257833) (lf 15771762704))) (node (node (node (lf 11208351879) (lf 12214255668) (lf 11208351879) (lf 11208351879)) (lf 1417379) (lf 14027432133) (lf 69827243663455)) (node (node (lf 29139004465157) (lf 15033262176) (lf 29139004465157) (lf 29139004465157)) (lf 132504104607919) (lf 122060220711062) (lf 3424565)) (node (lf 1286173) (lf 68723570810909) (lf 12986944728738600452128) (lf 3211631)) (node (lf 811043) (lf 9445602264933595545776) (lf 68726792429645) (lf 126454307012636))) (node (node (node (lf 11342520453) (lf 117659958689846) (lf 11342520453) (lf 11342520453)) (lf 11879686309) (lf 14027448519) (lf 141303419248833)) (node (node (lf 10671546515) (lf 16107044971) (lf 10671546515) (lf 10671546515)) (lf 3691421747) (lf 68725987057755) (lf 3408193)) (node (lf 86441664369572614550798358) (lf 69823350956087) (lf 59930162274341) (lf 3449251)) (node (lf 92370051022980) (lf 1613957) (lf 140203907735783) (lf 126454441230366)))) (node (node (node (node (lf 1089541) (lf 15033172003) (lf 1089541) (lf 1089541)) (lf 8486322024707362447522) (lf 15637995657) (lf 9445818464107210014928)) (node (node (lf 17043571204103) (lf 14362001475) (lf 17043571204103) (lf 17043571204103)) (lf 11879702695) (lf 132506252353743) (lf 3195157)) (node (lf 10805764233) (lf 104465954168982) (lf 69825364451359) (lf 3424599)) (node (lf 53328528793617) (lf 105015911309471) (lf 62129454243941) (lf 86871082516496))) (node (node (node (lf 1105927) (lf 105564391079976) (lf 1105927) (lf 1105927)) (lf 128105521160357) (lf 1925327) (lf 8523833435)) (node (node (lf 7674638256168252850312) (lf 17046683715) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 26941055115281) (lf 1810629) (lf 3522857)) (node (lf 87421711769747) (lf 68723839311931) (lf 140202699612319) (lf 3391845)) (node (lf 15100813469) (lf 106115691421873) (lf 893035) (lf 86871887822876))) (node (node (node (lf 13356032135) (lf 14362001460) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 15906480325) (lf 1720444884831944766)) (node (node (lf 10537312403) (lf 139653010145376) (lf 10537312403) (lf 10537312403)) (lf 132504104607917) (lf 794711) (lf 3359031)) (node (lf 51131384569877) (lf 106115557187741) (lf 141302345490593) (lf 3375473)) (node (lf 29140078370853) (lf 9445602263833815416992) (lf 132507057627309) (lf 139648446742556))) (node (node (node (lf 1187977) (lf 12214689846) (lf 1187977) (lf 1187977)) (lf 12684992677) (lf 14966972615) (lf 3162371)) (node (node (lf 12282224791) (lf 17046683755) (lf 12282224791) (lf 12282224791)) (lf 3691405331) (lf 12839366271999406604316) (lf 3195205)) (node (lf 105014166282391) (lf 34638576148511) (lf 13134568226422339960868) (lf 3187075)) (node (lf 56628003282983) (lf 56630151012359) (lf 140203907735727) (lf 10604216350))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1335348) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540137479) (lf 13893165191) (lf 9372022478413690945710)) (node (node (lf 24740957921293) (lf 12885450816) (lf 24740957921293) (lf 24740957921293)) (lf 8707709976289488437388) (lf 16040714383) (lf 3293443)) (node (lf 100615985488019) (lf 11363464594523139899412) (lf 15101304989) (lf 3162439)) (node (lf 7010483411371519295630) (lf 69823216672799) (lf 13208337187768711561254) (lf 3441021))) (node (node (node (lf 4630683653) (lf 15436374118) (lf 4630683653) (lf 4630683653)) (lf 10920940892388331929636) (lf 127556637982856) (lf 9445818463007429755056)) (node (node (lf 113810124955783) (lf 1597540) (lf 113810124955783) (lf 113810124955783)) (lf 11745419407) (lf 132506252353741) (lf 3522845)) (node (lf 828750302433935496) (lf 12416639145) (lf 123710025195735) (lf 3440987)) (node (lf 53330676293649) (lf 7084410014100092207262) (lf 7047274537) (lf 105562780467216))) (node (node (node (lf 4764917767) (lf 11275108392) (lf 4764917767) (lf 4764917767)) (lf 8560081976655523119240) (lf 5436448837) (lf 68726792364093)) (node (node (lf 82814444134824463330082835) (lf 14362173526) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62125695639569) (lf 6376054807) (lf 3309867)) (node (lf 102815008776339) (lf 35738221977629) (lf 8265145767599913156766) (lf 3408231)) (node (lf 15101075617) (lf 141300197744817) (lf 1958123) (lf 100066027552796))) (node (node (node (lf 9731907719) (lf 1925172) (lf 9731907719) (lf 9731907719)) (lf 1417261) (lf 1695823) (lf 140754603065534)) (node (node (lf 1237015) (lf 1015908) (lf 1237015) (lf 1237015)) (lf 132504104607889) (lf 6376087635) (lf 3522871)) (node (lf 121506840682637) (lf 105565801250972) (lf 9445746397716005126304) (lf 3359091)) (node (lf 55528894341157) (lf 811075) (lf 62129856897071) (lf 100066161770526)))) (node (node (node (node (lf 1597573) (lf 12886237248) (lf 1597573) (lf 1597573)) (lf 100616656707719) (lf 127008023109831) (lf 13577312605488510992464)) (node (node (lf 112709673787525) (lf 12885721152) (lf 112709673787525) (lf 112709673787525)) (lf 7449485359) (lf 53331750395921) (lf 3449251)) (node (lf 118208171532423) (lf 1396149973036711958) (lf 1826911) (lf 3244363)) (node (lf 8191210140627843072142) (lf 106115691405495) (lf 130857454854342) (lf 3359103))) (node (node (node (lf 11074084997) (lf 16107462768) (lf 11074084997) (lf 11074084997)) (lf 101716168335525) (lf 12175328519692063703106) (lf 811059)) (node (node (lf 927837190414786694) (lf 1925187) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452239) (lf 16174948497) (lf 3309861)) (node (lf 101165808402568) (lf 4094124083) (lf 140202833862871) (lf 3318163)) (node (lf 10805829777) (lf 35738356162593) (lf 7584161833) (lf 123154966773776))) (node (node (node (lf 11208302727) (lf 131952670539816) (lf 11208302727) (lf 11208302727)) (lf 385069) (lf 6241755205) (lf 14020088513050138345532)) (node (node (lf 84672462880915) (lf 139652339056726) (lf 84672462880915) (lf 84672462880915)) (lf 106114751783081) (lf 12617996332616565440534) (lf 3211569)) (node (lf 981886983952629915) (lf 68723839311901) (lf 53332690051153) (lf 3178861)) (node (lf 303139) (lf 141300197695649) (lf 62129722662957) (lf 117658213859356))) (node (node (node (lf 11342520455) (lf 105565330604086) (lf 11342520455) (lf 11342520455)) (lf 4094009381) (lf 6375989319) (lf 141304358904033)) (node (node (lf 47832447049751) (lf 131956831289446) (lf 47832447049751) (lf 47832447049751)) (lf 8855301943827497320592) (lf 14967070875) (lf 3277117)) (node (lf 8117414155484147122316) (lf 69823350956091) (lf 106993846205060452603936802) (lf 3375481)) (node (lf 95119098552453) (lf 1459208065340948484) (lf 69826438291503) (lf 117658348077086)))) (node (node (node (node (lf 1335443) (lf 1597603) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 14027382981) (lf 132507192074417)) (node (node (lf 918828891648401540) (lf 131954281152576) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243471) (lf 15101206735) (lf 3178761)) (node (lf 10805764245) (lf 101717107859607) (lf 69825498701903) (lf 3178833)) (node (lf 35736342749213) (lf 140200686117047) (lf 1071984270166769830) (lf 3506559))) (node (node (node (lf 11074183301) (lf 17046986878) (lf 11074183301) (lf 11074183301)) (lf 128104984289447) (lf 1925325) (lf 8523849851)) (node (node (lf 6493974569610265067656) (lf 16107724912) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695688745) (lf 5839151123) (lf 3375401)) (node (lf 32437673631771) (lf 12819325083) (lf 140202833862815) (lf 3514795)) (node (lf 123708011454623) (lf 11806208975238779502624) (lf 16175145129) (lf 131951059927056))) (node (node (node (lf 13355835527) (lf 12885426228) (lf 13355835527) (lf 13355835527)) (lf 1532077) (lf 14832771277) (lf 69826438225983)) (node (node (lf 1243008891726479364) (lf 15772418144) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 106114751766697) (lf 14899929238) (lf 3473717)) (node (lf 51129237069845) (lf 68723570745373) (lf 141302345490653) (lf 3244399)) (node (lf 1351843) (lf 9445602264933595545760) (lf 68726792429613) (lf 15771861020))) (node (node (node (lf 1122437) (lf 123157516910646) (lf 1122437) (lf 1122437)) (lf 12685025453) (lf 14966989007) (lf 141304291786944)) (node (node (lf 12282159251) (lf 16108052592) (lf 12282159251) (lf 12282159251)) (lf 3959857203) (lf 68725718605853) (lf 3440961)) (node (lf 86441664369572614550798350) (lf 35738356146207) (lf 13134568226422340206660) (lf 3473785)) (node (lf 94569074278532) (lf 13758931077) (lf 132507192058063) (lf 10604077086)))) (node (node (node (node (lf 1409359877) (lf 15033720928) (lf 1409359877) (lf 1409359877)) (lf 8486285992611741450374) (lf 14027366537) (lf 9445818464107210014896)) (node (node (lf 25840603766799) (lf 14362894422) (lf 25840603766799) (lf 25840603766799)) (lf 12819243183) (lf 123709085573265) (lf 3277077)) (node (lf 12416458903) (lf 101167352037526) (lf 69825364418639) (lf 3490135)) (node (lf 53330676293663) (lf 140200551866551) (lf 7047274597) (lf 10939924496))) (node (node (node (lf 1543577607) (lf 11274838056) (lf 1543577607) (lf 1543577607)) (lf 128105521225897) (lf 1794243) (lf 8523833403)) (node (node (lf 7674638256168252833928) (lf 17047249022) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695672361) (lf 14832672917) (lf 3162411)) (node (lf 102815008792731) (lf 33539064504349) (lf 140202699579599) (lf 3424613)) (node (lf 123705863938193) (lf 141300197744829) (lf 909419) (lf 10469269532))) (node (node (node (lf 7305658333200028598407) (lf 15033172020) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925295) (lf 13758931085) (lf 1720444884026638398)) (node (node (lf 10537312389) (lf 15435874404) (lf 10537312389) (lf 10537312389)) (lf 132503030833297) (lf 23086235734) (lf 3408183)) (node (lf 85835946946058649289785356) (lf 106115557073053) (lf 141302345474257) (lf 3408241)) (node (lf 55528357437477) (lf 1597507) (lf 130307833036972) (lf 10603487262))) (node (node (node (lf 11342585993) (lf 15772074038) (lf 11342585993) (lf 11342585993)) (lf 11611185293) (lf 16040714439) (lf 3187075)) (node (node (lf 14429708439) (lf 17047576702) (lf 14429708439) (lf 14429708439)) (lf 33538661720085) (lf 15101305051) (lf 3227973)) (node (lf 122606352326807) (lf 69823216705591) (lf 1892455) (lf 3219847)) (node (lf 30239321546759) (lf 56630687883271) (lf 140203773452495) (lf 139648580960286))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x241e0cb83730769 0x242643a84dd10ed 0xe1c485c6370cb9 0xe441cc8264921b) (w 0x243e315865c8723 0x1cf2488c6730ad5 0x117c04b473d8f0a 0x244e29f84d288bf)) (q (w 0x24562c3862f0621 0x243248bc7910db9 0x1e143c149198a32 0xc32399c7331237) (w 0x7b4128838503f6 0x19fc34186ab0d86 0x1aae003867d0d02 0xc3a48ec5e30cb5))) (q (q (w 0x248632e891f8c5a 0x1a3c34887950dca 0x110a347c71d0e3e 0xc3a38ec5350a56) (w 0x2496077892385ea 0x1e3a493c0ff09ad 0x24ae3c089298f22 0x18dc290864d0cba)) (q (w 0x3d407d801a925b 0x14b420184d4925f 0x192448d875e9263 0x6cc097475f8c1e) (w 0x24d60d8812e9267 0x24d249bc56d0b05 0x1e443b749398652 0x1e1437a493b8f1e)))) (q (q (q (w 0x24fe3bf870c927b 0x25060e381b10fe1 0x15824a1c329025e 0x1e4439849458956) (w 0x1d9c31947318f1e 0x19cc2b247678d2a 0x25260db8537128f 0x223236ac7750da9)) (q (w 0x1fa24a1c8451286 0x4bc4a181c70366 0x252e48b86d09287 0x17d4333494d861a) (w 0x25461d28318929f 0x21ba4a9c3a50639 0x20ea4aac83d064e 0x25564aa83250652))) (q (q (w 0x16524abc6950da1 0x1cdc39a49598422 0x256e49e86d28e6b 0x135a4aec40909b1) (w 0x102c26d495f8a62 0x25861ba865c89b7 0x23424b1c7910de5 0x6ec3de49658b3e)) (q (w 0x25a648b86f292cf 0x1f8a4b5c2d704c9 0xc324b6c7e90652 0x130a149c2970526) (w 0x1b74186429787e2 0x25c6255856a92df 0x1d724b9c2f50609 0x1a44352475d8f22))))) (q (q (q (q (w 0x1a9619488388d23 0x1cbc389497590ae 0x25de128842f0d8e 0xf6a4bcc40b0035) (w 0x1b224bdc1b10736 0x25ca364c2510d16 0x6ec42b494d929a 0x1b4c3c2877092fb)) (q (w 0x253617a894c92ff 0x15ea4c0c20f0631 0x150c49349838c5e 0x1554398890c924f) (w 0x26160d481288e63 0x1f8a4c3c0e10f89 0xc9c42a49898352 0x1154214498b9072))) (q (q (w 0x1e14369498d884e 0x212c193887c931f 0x264e20584d89323 0xfc428580dd0985) (w 0xe7e1cf8264932b 0xee44b1c9630f1d 0x217c0e38856932f 0x25e61f589789333)) (q (w 0x266e46081c71115 0x22324cec2e30499 0x1fc24cfc1bd0376 0x9224d0c1bd0352) (w 0x1dca4d1c1d703b2 0x269e37b89a58eea 0x26ae1dc89a98c6a 0x4a24d6c52709b5)))) (q (q (q (w 0x1e443a249af837a 0x26ce31e865c9363 0x9424dac0cb030d 0x13cc2b546c78d8e) (w 0x6cc29b8568936f 0x1d763ae878e9373 0x26ee19982a50755 0x92a4dec4ed0ac9)) (q (w 0x181a4dfc5b50426 0x117430e49c188fe 0x270e108831e88bb 0x11f4275845b0885) (w 0x13c222dc5690ad6 0xb8c1ed49c58286 0x1f843f6801a938f 0x3fc08180f90fc3))) (q (q (w 0x227c49787ee8fdb 0x202a3f6c7ed1036 0x6a497c1d9063e 0x92a4e4c10101ee) (w 0x22124e5c5b705c6 0xed24e4c8bf1392 0x1b543c349cd92d2 0x27463ba8786939f)) (q (w 0x19324e7c9cf0c99 0x142c14b49d389f2 0x275e03e812893ab 0x4ba4ecc1a30aa9) (w 0x24ac32549db80fa 0xed42a9864c93bb 0x1b743c886f30f02 0x154e31b8375061a)))))) (q (q (q (q (q (w 0xc3236ec3730765 0x1bcc1da49df86ea 0xdd44e6830c93c3 0x24f649e878293c7) (w 0x1e1435c49e5876a 0x4c24f3c2270da6 0x1a4c39049e981be 0x154a4f5c6e7099e)) (q (w 0x142c26145538692 0x13e44e7830093db 0x24fc3aa49cf86aa 0xee24f7c5f1085e) (w 0x1b824f8c19f06f6 0xc34370c7950eea 0x1db434049f38cba 0x19324fac0070d86))) (q (q (w 0xc024fbc68d0f06 0x18a42bc49f985ea 0x27f617a830c93f7 0x1a224ffc1e30af5) (w 0x1cdc38f46898d16 0x1c7e039842a8d17 0x16ac500c1e3044d 0x28161ba89fc9407)) (q (w 0x27ca503c6370c99 0x27ce31b8519070e 0x2202504c7810c99 0xed2505c8790b96) (w 0x283e1818a0d92b6 0x9ee312827b0c39 0x86a508c61d0bbe 0x192a509c29d0466)))) (q (q (q (w 0x174c325493d927a 0x285e15883ba942b 0x1a50cc60b0c95 0x25ba340c6830d02) (w 0xa741ea46838d2a 0x11642ef4695854a 0x1d6a4b7c61f0c4a 0x11443244a1b8d92)) (q (w 0x1af634986bc943b 0x992373c6930dcd 0x1a4c36d4a1f841a 0x1b6e4fa82508d27) (w 0x9424fac5c90c91 0x18bc18646c38d86 0x288e1b4866c9443 0x10ba512c6290aed))) (q (q (w 0x1d943b1470f8e1e 0x14f40a084f08ec7 0x280e1628a02944f 0x1972514c73d0d71) (w 0x19f40034a2b8c5a 0x1d9435d467d8cfe 0x1aee1cb86668cff 0x284a516c53d0cd9)) (q (w 0xbd41884a1383b2 0x28c61d2866c945f 0x5b24e6c9cd13f9 0x18b43264a33827a) (w 0x1b4c3c18303146b 0x4f4067468d8d1a 0x18b418146d381ba 0x28de03880b88f07))))) (q (q (q (q (w 0x2f23c8c7910d6d 0x5040b64a3980f6 0x28f61b989fc9477 0x1922506ca0d0601) (w 0xd4c3254a3f8b96 0x24fc3964a418ba6 0x22c51b472d885e 0x28de19a8360927f)) (q (w 0x4c2153c2a7015d 0xb0c1dd4a438102 0x291e1aa87c8948b 0xd9a51cc2e51471) (w 0xc0a1b1c36304ae 0x14c42b143679296 0x29261f684c29297 0x1484525c37b0cb9))) (q (q (w 0x293e3178578949b 0x116430f4a51860a 0x178c32c44598c4a 0x2956255862294a7) (w 0x295e09b813912ed 0x16e23aec75d0c25 0x296621284270956 0xbb23aec75d0cb1)) (q (w 0xf6c1eb82a304ee 0x296e4e8873e8547 0x14b42694a5d8c96 0xf6c0e0836494bf) (w 0x298e29384d294c3 0x189a532c10b09b1 0x19a22c6c6230b1a 0x992533c3970a5e)))) (q (q (q (w 0x19a21aec35d06be 0x1dfc37e4a698a6e 0x16c02e831e8dfb 0x29b623f860494d7) (w 0x25da537c27f02e1 0x87a538c5ed0bde 0x13c0974a73854a 0xc745358a7294eb)) (q (w 0x29ce08284d9063e 0x15aa53bc5211219 0x1dd439f4a798942 0x193c52d85788e7f) (w 0x1e3a327c5d703be 0x143c2b4477592ae 0x1d7631b875c8f1f 0x216c433871d0fc9))) (q (q (w 0x1d263b287488e3b 0x15a24abc49d0ad1 0xd5c3274a5b8a62 0x24be082892e8c9f) (w 0x14b42b44a7394e6 0x14042b24a7b893a 0x1e443a24a7d8a4e 0xa74080821e8e8b)) (q (w 0x1e4618d831d03b2 0x1b6a53fc07713d1 0x4dc09a809d013e 0x2760ca817502f2) (w 0x1ff204fc5cb0c95 0x4d646689050a42 0x4aa0bcc7650e81 0x130a3a0c12f005a))))))) (q (q (q (q (q (q (w 0xc42614a8189e6 0xe4c16e82649507 0x2a161eb83dd071e 0x19343b9c9d10ee5) (w 0x2a1e1cb831a93a3 0x29d2533c67314cd 0xeac1e94a7580b2 0x1a2634480069513)) (q (w 0x5840b1808714ad 0x16b44724087832a 0x86418f4a8b8b5e 0x220407787fa951b) (w 0x24b61bd892c951f 0x10aa1cfc3a3073d 0xaa418d4a918b36 0x2a562b685849527))) (q (q (w 0x133a54bc52f09ad 0x18423cbc7970d16 0xb0c3db4a998bc6 0x1bec37c4a9b858a) (w 0xede3cc83b70df3 0x10a254ec56d0b0d 0x24ba54fc4ab0b62 0x9741b2492f8616)) (q (w 0xb1c44b425d84a6 0x1bec35447a78f4e 0x27764ee890a8d53 0x2a7a550c6370cb5) (w 0x18dc5264aa3881a 0x2a941bd8996954b 0x1ff40778882932f 0x2aa6290890a954f)))) (q (q (q (w 0x2aae019827f03e5 0xa9a22fc03508bd 0x75c555405580aa 0x8760ec821c854f) (w 0x1052303c5c70c0d 0x171c301441587d6 0x86e0ec821a8c07 0x87a110c1d90441)) (q (w 0x171c302421f83b2 0x177e2e285de8c0b 0x7d20f9c1d703e5 0x75c0fb41f583ae) (w 0x7c60eb81f083ef 0x29b24e0c5c71381 0x16f42ed4a6d8b8e 0x17662de85d88bb7))) (q (q (w 0x82a104c1d10411 0xf9425d420b83a2 0x10061f184008977 0x17ca0f5c1cf03d5) (w 0xf841f745f38b7e 0x17c62df85f087df 0x7b22b7c5c10add 0x1bc4df41ed839e)) (q (w 0x26fe41b89c880df 0x116a49fc1b9127d 0x16fc538445b87d2 0x29c61858a729393) (w 0x1a355c1cf0d55 0x1a1400346878d0e 0x31e34c80c6800f 0x942342c6bf04a1))))) (q (q (q (q (w 0x1b1412846998d82 0xa6e365829a84a3 0xcc235fc6e90661 0x1c2c21743318dd6) (w 0x1b16386842e8d83 0x10ba365c711085d 0x1c5421746e98e26 0x12ee38d84ba885f)) (q (w 0x15ba274c72709d1 0x1da4319456f8e72 0x18ce3b586328dd7 0x1baa35fc7850d7d) (w 0x1d9414d46eb8f0a 0x31e39b80c68537 0xcc2353c6fb0d4d 0x1df438343318df6))) (q (q (w 0x1a163be86848df7 0x1a72360c77d0d81 0x1dfc34c469d8efe 0x1b163bf86c48d33) (w 0x1aca356c76d0d59 0x1db437f46b38eda 0x1c063ac87008dff 0x942003c759000d)) (q (w 0x1d6436542518eb2 0x1c0e39787028d97 0x1ba2343c72f0d0d 0x22cc00d46e98e5e) (w 0x10e621c801a8e0f 0x6a1f4c3e90035 0x22c400d470b9026 0xf7e1ef801a8e1b)))) (q (q (q (w 0x6a1f5c3eb0035 0x10fc00d44338866 0x1c46420801a887f 0x6a389c8a70035) (w 0x22ec00d47159112 0x1c9e45f801a8e37 0x6a397c8b70035 0x21cc00d4737913e)) (q (w 0x1d66455801a8e73 0x6a3b2c8a30035 0x1eac00d476990b6 0x6e3e6801a8ed7) (w 0x110a00cc0190885 0x3c221476d902e 0x5600a8442801f 0x1c1a221c82b0ed9))) (q (q (w 0x73438547079056 0x1c2e414870c839b 0x15ba1efc81507bd 0x200c388456f83aa) (w 0x1c4641187128e1b 0x1c6a389c80f0e29 0x20dc39347159066 0x1c9e417872e8e37)) (q (w 0x1ce2397c81b0e6d 0x209c3ac47379016 0x1d6640f87648e73 0x1daa3b2c8070ed1) (w 0x1f0400d47698f3e 0x1dae0f18a508037 0x15f23b6c9a90775 0x260c180477d83c6)))))) (q (q (q (q (q (w 0xdec4d5477f83c6 0x1e7e0368aa28f0b 0x1eae1a383490fb5 0x1f3617c82f70db5) (w 0x202e184830303c2 0x1dfe4c7873d0efd 0xfa2407c73d0af1 0xc02409c10101ee)) (q (w 0x1e1c349873f149e 0x16ac2e5864b0f1a 0x3bc187473f83c6 0x1b9c187481786e6) (w 0xbd41c38a770f32 0x14cc00a484181de 0xa7c177485b8a52 0x21ce13a81f6853f))) (q (q (w 0x84c2da806f0492 0x22261c3892480df 0xbd431a897f0605 0x228e1cf831c913f) (w 0x1db2453c9a70769 0x229c31a48ab868e 0x1c32458c37b114f 0x10a2459c0db01c6)) (q (w 0x187a45bc4ab0b6e 0x218a45dc5b30bea 0x221245fc8690bc6 0x205a4c1c37b06e6) (w 0x29464408a4f85ea 0x241a4d5c2c91355 0xfac21349a99352 0x29ce07b81011026)))) (q (q (q (w 0x2aae43485a910c1 0x2ab647485a91205 0x2abe43c85a91101 0x2ac647385a91201) (w 0x2ace2cf85a911dd 0x2ad61a4834f0f89 0x2ade299849d0ac1 0xdcc17a83671249)) (q (w 0x40407b870c86cf 0x40407b87649573 0x1b5c0bc85789577 0x16ac39f83010c52) (w 0xf6a55ec5cb03c6 0x18b455e4abf8732 0x178432d473f8e7e 0x15e43148648957b))) (q (q (w 0x1662560c73d1236 0x80c36d4ac38812 0xb4c1324ac583fa 0x14444d942d385b6) (w 0x2b1e1008a949367 0xc3a564c2c50775 0x44426b4acb85fa 0x2b3e1008586959b)) (q (w 0x2b461c385190cbd 0x244a569c4070849 0x643894ad58806 0xc3256bc00f002a) (w 0x7fc1884ad98c5a 0x3c00a871a95b7 0x1cc05f4add91fe 0xe6c1ec4adf8116))))) (q (q (q (q (w 0x2b8e2f1858295c3 0xe0432e4ae58ada 0x16f42df860e95cf 0x2bae20487d495d3) (w 0x5d2087c10f09b5 0x172c2bb41758d52 0xf9c45288b909b7 0x192c47c4aed87c2)) (q (w 0x27a577c5bd0b86 0x1bb41ac4af18c6e 0x1bb62e1864886b3 0xd0c579c63b0c99) (w 0x2bde1fa842a95eb 0x2be6145828f0cb5 0x2b66145828915b2 0x1b32570c67115c1))) (q (q (w 0x15f2166c2cd0d0a 0x1b0438b4afb804e 0x10242694495892a 0x176e13685da8e2f) (w 0x1c161f786890e09 0x15e257ec3e1004e 0x18bc2c34aff8b82 0x2c0e145830c9603)) (q (w 0x2bca376c5bd0dd9 0x28943244b05867a 0x226a583c5d5088e 0x161a584c7e90a86) (w 0xa2454a4047808e 0x5e43bb4b0b851e 0x11e0228046961b 0xfba587c5430ff9)))) (q (q (q (w 0x2c3c4824b11888e 0x2c4e1b4830c961f 0x15da58ac5f50c49 0x4ec0bb4b178ada) (w 0x5de0f28afa8277 0x16f42ed86c90ea5 0x170c2df86588bb7 0x2bee38183ee8ea7)) (q (w 0x2c661b7863f0cb9 0x163a58dc5f50cd5 0x17d42d88b1d8812 0x2c862b68046963f) (w 0x2bfa591c5430fcd 0x9ac3254aff8b7a 0xdbc1da4b258bae 0x190c2b88766964f))) (q (q (w 0x2ca6512864a8c87 0xfa2591cb231109 0xdb41da4b2b8072 0xa3409d4b2d867a) (w 0x175c4fd8b248277 0x2cbe0128228851b 0x3c00c80150e21 0x19b42fa867a9663)) (q (w 0x17d42cb4b338cd2 0x2cde10c8320966b 0xc82595c1d71655 0x143c26a4b398222) (w 0x2b5e44a8ad69677 0x39c59dc3f91675 0x2cfe28b865c967b 0x1dda5a0c63f0cb5)))))))) (q (q (q (q (q (q (q (w 0x7e41904b438e92 0x2d1e00c83ea968b 0x2d2637487510bb1 0x16425a5c3910ccd) (w 0x2d3e2d88b4d8bea 0x1642593c33d164d 0x1cba5a8c5f9042e 0x232400c800f002a)) (q (w 0x2d5608984d896a7 0xfc42124b578816 0x2d6e37c83b496b3 0xed25aecb1912ed) (w 0x258c32f4b5f8dee 0x18b44b04b618772 0x2d8e48b8929061e 0x2d9633883910cd1))) (q (q (w 0x2d2a3a2c7450455 0x8a25a5c67105ba 0x15b4100857b1452 0x2b1c23885869453) (w 0x2d9e100856d0b42 0x2d2c2d885f508b1 0x161a5b4c6710bea 0x10242144b6b8e8e)) (q (w 0x281a5b7c5b116db 0x2dc61ba89e593ca 0xed25b9c6e70e99 0x1444374493d927a) (w 0x10142cb45118a2e 0x1ada5bac5f70b2f 0x6456e46838d06 0x1d142c34add91fe)))) (q (q (q (w 0x1d162d0856d0402 0x2dde2e3866511fd 0x2d1a209c41309b1 0x1c9a5a3c4030816) (w 0x2de647b8019002a 0x2dee3798917061d 0x134a5bec3f30855 0x2d8a5bfc4030a82)) (q (w 0x1cc2144b6386ea 0xaa410d4b81895e 0x1d125c1c5950b1e 0x12bc21447458562) (w 0xc42114b8580d2 0xab43014b878852 0x2e2e02684249713 0x19625c6c44f07dd))) (q (q (w 0x9d405b4b8f8c6e 0x2e4e2fd8a109723 0x286e1028a1b0be5 0x2e561b882050619) (w 0x160a5cbc2070621 0x2ea234c46d08d2 0x161a05dc0bd0056 0x134a1fec3fd040e)) (q (w 0x16c42c74b998a72 0xd243254b9b8bea 0x54e0668152973b 0x1dc5cfc0e30261) (w 0x2e8e24b85689743 0x18dc3af4ba58a6a 0x1bac3c9475f8bc6 0x2ea606d812a974f))))) (q (q (q (q (w 0x2c25d5cab90e1a 0x10525d6c48500a6 0x12fc2124baf88fa 0x3d407d870c9763) (w 0x2ed62e58b289767 0x2d2a5dbc1050255 0x3fc4af4bb98bea 0x1cce399855492bf)) (q (w 0x2ed25ddc0f90e19 0x41426b4bb58692 0x211c2d4884e977b 0x18dc4fb8792977f) (w 0x27de27c83551216 0x180a5e0c10509b1 0x124430a458b8b16 0x2f1607d812e9787))) (q (q (w 0x4c25e3c5e30cbd 0x7ca5e4c12b009a 0xab45494bcb87ea 0x2a4e5e584c2855b) (w 0x136a5e5c059043d 0x12ac31344db8ada 0x15b42ce8578979b 0x15841e78562979f)) (q (w 0x15a25e8c52d092e 0x74c1864bd38956 0x18dc45c4bd583a2 0x2f5e2b28673117a) (w 0x1cfa5ecc9170edd 0x1d44f44bdb8692 0x2f7e06583de97bb 0x1e5a50cca190cb5)))) (q (q (q (w 0xf8c0778aa50a42 0x38c5ef479787ca 0x135c06683de97bf 0x1374261889d07ea) (w 0x2f8627784ed17be 0x1d9c2d4873b15d9 0x22d442c82f5114a 0xf942b28bd70cea)) (q (w 0x2f8445081c707ce 0x2bb643884ef09da 0x2f5e07283f50985 0x2c3631a8b0d0aed) (w 0x2f8e1f383e10b52 0x2f8a5f2c4ad0ac5 0x1d9c4f04be38b96 0x19bc45e863706ea))) (q (q (w 0xf942b185610326 0x27861a482f507ce 0x22945f188b50956 0x21c427684ef17cf) (w 0x216457688871172 0x2fa626e889c95db 0x2bb65768be11141 0x17fc5f0c4050b1d)) (q (w 0x2fb62d6857a97d7 0x1c825f7c5f50cc9 0x27b4007417582ea 0x22bc1ef814d07ea) (w 0x22942cf89a88e43 0x21643e588b90692 0x102426188a90a16 0x33400c84d907e2)))))) (q (q (q (q (q (w 0x249c56a87eb0e42 0x2822390cbdf115e 0xf9417a83490ece 0x27b631b885907ce) (w 0x13cc4438721117a 0x33426c47219172 0xfd41f883df168e 0x22745ef87210986)) (q (w 0x22bc40a88a109ba 0x62390caed10e2 0xfc44f083df0a5a 0x22d445784ab07ea) (w 0x216445c88a517c6 0x158a504cbdf0986 0x6cc0a64bf18916 0x125c2b14bf3837a))) (q (q (w 0x5d42674bf58a5a 0x22e20bac3e507c6 0x5d4287885917ce 0x6cc3f5837301de) (w 0x282444e81330326 0x130c018812882eb 0x4ac040832a9413 0xf7c0668be78252)) (q (w 0x5d45ef84c307ea 0x21c457688870e42 0x17ec299866a82eb 0x53c00c833717ef) (w 0x3c1ef4bf9829a 0x115c24e8bfb8032 0x141c5fc4bfd915e 0x22bc33789b90a0a)))) (q (q (q (w 0x13cc4f688b897f3 0x5d45fe8bf9117a 0x21c44438aed0e42 0x1c865f188a482eb) (w 0x5d445a89ed9172 0x2fe623d818e82eb 0x28a25fec1b10255 0x22a42d388a503c6)) (q (w 0x1841f084d90812 0x137444e8081107e 0x4ac09681c71142 0x5325ffc859019a) (w 0x4c2600c1bb0362 0x2ffc60083df00ee 0x2bb40ba887117be 0xf840f18bec95db))) (q (q (w 0x16b44524bdf87ce 0x1dc431a4bed907e 0x300631b86eb17ff 0x2f7c601c73d17fd) (w 0x2fb4602c8a517bf 0x2bb4194883f10b2 0xca45fe417582ea 0x301e040812c95db)) (q (w 0x2f8c45a4c098652 0x14dc3354c0b8cea 0x303e2048426981b 0x15162fd85450cd5) (w 0x1d0a534c66f14d1 0x100c26c4c118d26 0x30560d789d69827 0x244a60bc2e5017d))))) (q (q (q (q (w 0x2dec1da4913881e 0x306616183b896f7 0x258260dc5e10b05 0x27ac49249618c6e) (w 0x1fac44e837301de 0xf941f185370a5e 0x2e9c4b04c1d8a1e 0x143c60e88bd0c6e)) (q (w 0x307e17a83e707ca 0x308624584f30ac5 0x308e269805b09ad 0xee2208c41109a9) (w 0x264a612c373033e 0x19142bb4c278206 0x30ae24186049853 0x1592616c05909b1))) (q (q (w 0x3ec0c74c2f835a 0x19a2618c01117e6 0xc0a5c4c6651712 0xd1c1814c3385ea) (w 0x4a41e7812c986b 0x30de1aa8302879f 0x5d261cc4990855 0x160a61dcbe9184e)) (q (w 0x26b261ec6351686 0x12ac33b49ad8206 0x1fac0d985650ac6 0x22e41d686530f2e) (w 0x205a3cbc4ed09de 0x1fac3e5890712d2 0x22d261fc1b3037a 0x30fc2b2866f0e42)))) (q (q (q (w 0x22f442c82f50692 0x13b427788b90f2e 0x43a390c9ad113a 0x307c42c47978a62) (w 0x40c20584d5183f 0x29c4c680149883 0xcdc2cd8c3100ae 0x5340a88ab5113e)) (q (w 0x22bc06880e110b2 0x307e0088c1f00da 0x76c158859b048d 0x1dbc18083b30c6a) (w 0x1b7c48b898f0de6 0xbd41a489250656 0x1fac42c8373075a 0x4c4094805901f6))) (q (q (w 0x1b4620889d183e 0x1c8400888b917e6 0x21c40ba8c3b1142 0xda419a83d68e43) (w 0x39c07d830f0296 0x18d20a5c011025e 0x19cc0a5832917da 0x1d9c3b88637117a)) (q (w 0xc0c368898f122e 0x21643e582f506aa 0xf9c1f280d101c2 0x26f20a5c06d038e) (w 0x128442d49bd89de 0x53428389110aca 0x210445e8673137a 0x3ec44e87eb10b2))))))) (q (q (q (q (q (q (w 0x22bc0a581290206 0x52e03681c70022 0x221a0a6c4a10ac5 0x228445c87210296) (w 0x52e43881751876 0x5d64d8876f0c69 0x1c86457801517f5 0x158a208c1030821)) (q (w 0xdd41d949bd8a6a 0x2fee2db883e97e7 0x307e23b84790cd5 0x1014454859f1149) (w 0x16b4040883e9863 0x1c846188429114a 0x30c62cd850509fe 0x30061f383e51801))) (q (q (w 0x71c3f589a9110d 0x19bc29985691372 0x22d46188c01117a 0x1c843e5835513da) (w 0x13fc28385051172 0x125c39049ed85ea 0x27b64f6845709fe 0x2fb420180810851)) (q (w 0x30fc4d4889d0b36 0x1f2c44387eb068e 0xbd40de81c70366 0x100c2694c3190b2) (w 0x125c61885629877 0x2222618c85913da 0x22744f5c0ef13d6 0x14cc29687eb117a)))) (q (q (q (w 0xf8c618850f0a6a 0x27aa618c85907ca 0x221a4f5c3e507c6 0x227c0c383470786) (w 0x1094499859b00ae 0xf7c03680fb0856 0x38406d856b0f96 0x12841f880d101c6)) (q (w 0x6cc2958721052e 0x30c442c89ed0296 0x71c53c4c3f90e2 0x14a444387210ce6) (w 0x1fac4f588bd183a 0x30c442c89ed187e 0x24324f5c50f10e2 0xf9c1f28637174e))) (q (q (w 0x14bc3f588bd1172 0x143c4f5889d0a62 0x1fae438885905ea 0x27842b08c0b110d) (w 0x22945f188b5094e 0x30c43f584f10e42 0x52c438885913da 0x1dc21247219172)) (q (w 0x27860e385688fd7 0x158a4f5c34d1429 0xdd418749ed835a 0xf7a5d3c2f5142b) (w 0x1892605c0e301b6 0x10142144c1d8932 0x30fe0d283b49863 0x310608180f907bd))))) (q (q (q (q (w 0x102c44f859b084d 0xf7c3e5835500da 0x36c07084bf10b2 0x22e443880d101c6) (w 0x1c8445084dd113a 0x33c20583de9887 0x52e0a58c4109b2 0x2a742c181e71435)) (q (w 0x1bac4d8857b0c76 0x30043b8876f0e7a 0x10b41f1859f0c6a 0xf84456881107ca) (w 0x21c417a8be307ce 0x22a42d88c0e885b 0x22d40a58077085a 0x229425e8be310b2))) (q (q (w 0x228426e889d1886 0x52a216c8b90e42 0x52e21684c307ea 0x36c620899307bd) (w 0x22845f4814b01c6 0xda4190414b8e42 0x12f6071812c885b 0xf7a390c4ab0855)) (q (w 0x4bc06d80e30202 0x1b409748118262 0xa5a456c10110e3 0x2fa60718a1b8a0a) (w 0x216441f85ad17bd 0x29c2600c14b064e 0x2574605812d0102 0x30040a5810516ae)))) (q (q (q (w 0x310645284dd113a 0x20fa621c3970631 0x167c2d688a90422 0x2042154c458296) (w 0x22d441f84ab188f 0x228445285a90b5a 0x2f7c41f4c499882 0x52a5efc8a50102)) (q (w 0x2f7c39048119022 0x22d46248c411142 0x22d2624c8a517c6 0x22ac5f182c317f6) (w 0x6f444387a90f96 0x20440c981c7038a 0x229462088a117be 0x2ffa408cc490b36))) (q (q (w 0x20fc1a485ad0efe 0x20441928327110e 0x22e4452814b07c2 0x1445e0481190b2) (w 0x22a43bf8b6a9173 0x83c10c8c45107e 0xf9c1f083e303f2 0x1f2c1a3831f0296)) (q (w 0x22b40e381bd110e 0x52c1fa8813114a 0x22aa1f0c811102a 0x221c3e588a98586) (w 0x6f43d4883f17da 0x1f40408193038e 0xf84605812d0256 0x205442c83f51026)))))) (q (q (q (q (q (w 0x20fa1f0c8110296 0xf8442c8327180a 0xf841938bed0296 0x300409643e18296) (w 0x2d5c452841b1816 0x137444e810509b2 0x20440a583e11142 0x1ea6040812e87c3)) (q (w 0x2b8a408c52f0cc9 0x9221f1c3e707c6 0xed2443c5b500f2 0x1cc21248a58692) (w 0x10c424e8b9280e7 0x30c36d4ae38cde 0xc345ca831106d6 0x25ae167896a96d7))) (q (q (w 0x10ac23f80510829 0x67c3ce447f8846 0xcdc0a84b93834e 0x125c250801482a3) (w 0x23dc0078b78866f 0x14c07e80ac96f3 0x2b602a83250632 0x2f7e285850316f1)) (q (w 0x26123e6c7cd0605 0x5440c44be381f6 0x18dc1aa89d282a3 0x274e1a9864c8313) (w 0x1ab40788adb03d9 0x2fb636386c30d0e 0x180a5fdc2710ca1 0xc02157c2af090e)))) (q (q (q (w 0x246c4c7835317f6 0xd3c0cb88a697f7 0x83c080831e9803 0x19fc3bb8634980b) (w 0x40407b81cc9817 0x31160cb83b49883 0x27d2624c4ab0c41 0x4144ae49f589e6)) (q (w 0x12c40e280bc9897 0x313e45c812e989b 0x12ea5eccbd90c69 0x71c1ed4c518d96) (w 0xc1c1aa87be98a7 0x73c0e980d101c2 0x17541f74c55900a 0x73c000857b0af2))) (q (q (w 0xca452141d583aa 0x7542d6880118af 0xc1406b869f0e02 0xd5440687bf0376) (w 0x1400081d30692 0x315439e8805039e 0x74c4108301131e 0x64c78805039e)) (q (w 0x2082002c397138d 0x16a441041cf8b5a 0x307234fc82d03ab 0x73c40047018bf6) (w 0x271e073812a8f7f 0x1a7a60ec1ef0499 0x38c0e68057116e 0x62c0c781290196))))) (q (q (q (q (w 0x20740d985370102 0x20d4195863509ba 0x1dc4402880d140a 0x1f7c0738bd506d2) (w 0x1b7c404831101de 0x15e0e981d10002 0x18d234fc5af0c69 0xca40e7c801039e)) (q (w 0x15e000877100ae 0x1dc402b8327039d 0xc4440440578002 0x4b40738c41039f) (w 0x209403781cd01b6 0x10ac41083f50b3e 0x7443df80810956 0x15c36f859b03a6))) (q (q (w 0x18d400084dd103a 0x18d202bc0010ee2 0x20b4000877103aa 0x344524405780ae) (w 0x73639a874a80df 0x4a20eac98f17fd 0x15c418474b8102 0x1efe23b856a80af)) (q (w 0x20923efc37b0769 0x4c2400c8210b3e 0x2572402c32900ea 0x4140e7480981f2) (w 0x20640e981d101ce 0x11e430341cf80ae 0x301a0e8c61f0c4e 0x12c42b441d381a2)))) (q (q (q (w 0x2574400480d838a 0x15c40c8635039e 0x20c400086df0ee2 0x15e29784d28003) (w 0x2eb20e7c3e70add 0x19bc55b456f830a 0x20662cf8a9c9003 0x2c8240ec59f1529)) (q (w 0x167457248218b3e 0x20b621e8ae2904b 0xa32418c5a11451 0x94c179428d84d2) (w 0x168456342f185e2 0x20d621b8b6885e7 0x237a514c449160d 0x1362524c5a70b5a))) (q (q (w 0x15b44ff4a9d8192 0x30c02386da93ff 0xc14180828b065a 0x1a4c4fe8311044e) (w 0x80417a86e70d7a 0x9ac18046db8002 0x1af434986db044e 0x89a36dc20105ea)) (q (w 0x168458582990d06 0x1a1a341c2f30402 0xc4401380470186 0x1cf448b83050af6) (w 0xbd435c86b7131e 0x78c2b6830b0296 0x2ade00082010b42 0x1a4c36d801f0609))))))))) (q (q (q (q (q (q (q (q (w 0x1b6e185814b05ea 0x15e4011845107dd 0x8a436d87430af6 0x16843638703156e) (w 0xbd4341856d0402 0x417985bf03c6 0x190425c86328d07 0x1c3c37f83ee8973)) (q (w 0x1c12320c4510c67 0x9b434186410972 0x1d0c2bd857908a2 0x2d9c185814b0db6) (w 0x10c11382f30b7e 0x8042d085870452 0x17ca021c0010ada 0x1d5c2df86c30b9e))) (q (q (w 0x7a418244b98002 0xc14608857a8c83 0xa2c51085848dff 0x238c5984705851e) (w 0x141c0e0856a8eaf 0x922510c6750956 0x1c6a55bc06b041e 0x214a563c10301f2)) (q (w 0xbf41884ae38b5a 0x71c0984ae581d6 0x2c862318098960f 0x145628c8515119d) (w 0x14543f785130ffd 0x14564fd809e8a27 0x3d43ac4b318b96 0x300c5e74b6981f6)))) (q (q (q (w 0x68c3de4bad8b96 0x6743cd4bd58f3a 0x154a5eacbd50332 0x643b4455385ea) (w 0x30463da8015001e 0x184a3dfc7bf0ac9 0x1daa620c289052a 0x114079476b8e7a)) (q (w 0x135262ac30f061a 0x135262cc05900ba 0x18d262dc04d00a2 0x3176486893b9276) (w 0x14c4084c10909ad 0x31862048a6298bf 0x318e1c380ef0625 0x1962039c3f500e5))) (q (q (w 0x1a3a632c63d0a36 0x147c4bb4c679306 0xeca634c0010a36 0x31b63c68c6b8df2) (w 0x295a04ec0010139 0x40434a578002 0x272600089c8810f 0x2b12405c0011015)) (q (w 0x433e4ac58002 0x1e00080068cfb 0x1a02344c0010d11 0x434346818002) (w 0x1b1e00086c68d0f 0x1b0a364c0010d91 0x434246c38002 0x1a6600086988d0b))))) (q (q (q (q (w 0x2d72128c00104a1 0x44bb4b5d8002 0xb3600082cc92ef 0x176a57ec00115f9) (w 0x45b545db8002 0x1f3600087cc96d7 0x151a000c00117d9 0xfd42134bed89d6)) (q (w 0x28ac0cf8a0e98df 0x82a638c37b0a32 0x160435ac6870d6a 0x281406180ed052a) (w 0x31ce48b851916c6 0x31d643c859f10f5 0x4b263bc3271105 0x220c4668081020a))) (q (q (w 0x18d426e8c7318ee 0x1464485865f07c2 0x1bcc012822301a2 0x31c41da86f7134a) (w 0xc02638c19f06f6 0x14645158c710daa 0xdec0cf8b5f06f6 0x2d7e27585488dab)) (q (w 0x242c42881e311cd 0x263c180837b0a32 0x67c36a83b50dea 0x1b561bd85191456) (w 0xfaa638c6870d8d 0x78c4214c7381c6 0x2041264c779186 0x2d6e5ad879898f3)))) (q (q (q (w 0x1b560cf837b0daa 0x1aba34bc67d0d2d 0x4ea357c1ed0d0e 0x1a1c34086c70d46) (w 0x6e403d812e8277 0x1b0c35982088d47 0x3c00a87588413 0x135a359c8d70032)) (q (w 0x78c1824c7b8216 0x92c017824498fb 0x32060e3856a98ff 0x4a250fc1d9143d) (w 0x13f262dc10318b6 0x1aba360c6c10e52 0x1abe1808303004a 0x1c4169808d016d))) (q (q (w 0x1964235860e85a7 0x1d8c3b789290bd2 0xe7c33647298eee 0xc3c4b489069907) (w 0x2ddc007496986e6 0xfd407184c296ef 0x130c0168424990b 0xb8c4264c8787ea)) (q (w 0x16a42d68c8991ee 0x171c255861c9917 0x39c4ae4c8d8b8a 0x1dec373830f191f) (w 0x1c5a648c2f50c6a 0x10f41cb83950a92 0x324443f4c938882 0xda426e8b531926)))))) (q (q (q (q (q (w 0x110421b843d0d66 0x2a5c29883aa9923 0x1b9c18780e709ae 0x21fc17a86350ef6) (w 0x324e1b4826304be 0x24a438b850f1215 0xe5c47f86350ede 0x1f5a649c3691926)) (q (w 0x246c3268c9586aa 0x15943c984f30a0e 0x1fe42a586371552 0x10f41cb839511fe) (w 0x325e46483690882 0x24cc2c8841d0b31 0xc3c3fc81f901ce 0x1dec373892513fa))) (q (q (w 0x325c43f82f50c6a 0xda42e38c931192 0x23ec1e283c11922 0x322c47143c7878e) (w 0x1fe21e3c3c71917 0x1742c74c919552 0x325e2e38c938b22 0xc7a1e3c3c710cd)) (q (w 0x78c4714c99820a 0x344100894d1937 0x22b443f4c9d9792 0xc3a64ec369193a) (w 0x327e43f82f517b2 0x4bc2d180e70202 0x2134171806b11ee 0xf141e08369193a)))) (q (q (q (w 0x327643383c711da 0x34406c8c950605 0x1a4c18780e70256 0x23ec31a877b0dce) (w 0x325647685a305ea 0x21fc650c0f71751 0xda417188f7192a 0x219c1e383c50782)) (q (w 0x4c264acc9d0e0e 0x184651c12f0192 0x27f4371867f0456 0x169c650887f0402) (w 0x32743838c95109a 0xf141e083690562 0xf1e43383c711da 0x325607b81010e0d))) (q (q (w 0xf041e28ba1078d 0x8044f38304878f 0x8044fe49e785ea 0x168c2d38c889743) (w 0x27464e886349913 0x302c1164c9d8c6e 0x329662e887e9943 0x328c09781030e0d)) (q (w 0x32a66058226994f 0x1c1a655c5d312ed 0xf1c3334cad81b6 0x38c6534caf8b8e) (w 0x2d4c03e8ca78262 0x19cc17686b309ba 0x32bc33883cd07a2 0x10f421b825f04b2))))) (q (q (q (q (w 0x2ef465243d18882 0x1fe42a488fb0a32 0x1534220843d0362 0x3e40954ca591fe) (w 0x1dc036870701b6 0x8aa652cca5194e 0x16846524caf8402 0x2d4c42683d111c6)) (q (w 0x329621b843d0882 0x168411681e310cd 0x219c0f189e69963 0x4c408280d110fe) (w 0xac403081c7025e 0x279e471884d0b42 0x235c4f38c0b1961 0x21342d082b1194a))) (q (q (w 0x10dc21e844116a6 0x78c65449e791c6 0xc9443f88670402 0x238c2d082b113ce) (w 0x9cc34149e7909a 0xbd45d0830106fe 0x1adc4d88917131e 0x78c35c873d0af2)) (q (w 0xc7235bc5a10ada 0x2c1a35cc31b1796 0x329603b8bcb81c6 0x22b410f8319192a) (w 0x97c26e88d7038e 0x279e4f3857f078e 0x21fc10086b7044d 0xac443381e313ce)))) (q (q (q (w 0x23fc42688e30b42 0xc9443f49e787a2 0x32a2658c6b71953 0x78c65882270402) (w 0x23fc42685a10562 0x219c47189e707a2 0x235c339866687a3 0x1ddc3b186150922)) (q (w 0x23ec2e385cb0c6a 0x227c0688a4293cf 0x304415889e69953 0x10dc220843d05c2) (w 0x32241e882e311ee 0x238a4f3c8e3078e 0x1ddc3b18a990b96 0x279c47f8c890c6a))) (q (q (w 0xac41e882e311ee 0x16c417643d191f6 0x18dc32449e78b6a 0x3226068889e9823) (w 0x31ca658cc950639 0x10740988c739946 0x3d45d44cb39056 0x137446b8ca507d6)) (q (w 0x2ea60d8882b1192 0x32c0c380b5015d 0x1d04095812f07d6 0x97c4158ba901fe) (w 0x2d60d883c7087a 0x3d42838c8507d5 0x3441aa81290fae 0x8b44b9830100c2))))))) (q (q (q (q (q (q (w 0x18d43bd86bd0d26 0x322c47188fb03c6 0x102446484dd11ae 0xc94426887f05ea) (w 0x6c443380b50652 0xf4447682b11056 0x23fc42088fa816b 0xf34192866710fe)) (q (w 0x3232065c3c70b8e 0x20403e82ed0cea 0x32cc65283eb1946 0x71c12f882b04b2) (w 0x8b40658866845b 0x2d646480b50ff2 0x232405a84dd11ad 0x32e06d83ea816b))) (q (q (w 0xf4447684090169 0x2d61e888ed081a 0x279c02c81c3025d 0x171c12c8c970b32) (w 0x2d41e888ed04be 0x2e7c658422d80da 0x279c10d807d0386 0x8b42cc858f046e)) (q (w 0xf1c12f85c704b2 0x8b605a83d111da 0x78c11381f90b31 0x18d43bd88e30d7a) (w 0xca4433884d1916 0x23b415885c7045a 0x86a05ac0b507a2 0xc945db422d80b2)))) (q (q (q (w 0x16c42da82ea85db 0xf1e05a825f04b2 0x235c0e28c731485 0x20ac20488c909ba) (w 0x6cc4cb87f8879b 0x23ec47f8ca30326 0x32341fa866f07d6 0x20ac26e88d70e42)) (q (w 0xf4605a88950562 0x279e07c80db0259 0xbbc1e884091191 0x96411a8233079a) (w 0x325c2c880b504be 0xf362e383c70b1e 0xc5c1fa80cb0251 0x235c1e8842b038a))) (q (q (w 0x232426e807d095e 0xba4175821b0812 0x164464b858f079a 0x20ac2e38259078e) (w 0x1fe2065c0b504be 0xc3218bc3b9033e 0x1dbc37389291456 0x19b447f43c78ef6)) (q (w 0xf362e3836906ea 0x32b21e8c34911f5 0x3f44994ba981c6 0x11a45ca8976976f) (w 0x18a431e844b04e6 0x2a643098b410c5a 0x16ec2d185e3123a 0x32c47682b1115e))))) (q (q (q (q (w 0xdd449489b1122e 0x10aa225c0b5112a 0x150c336491d80fe 0x14bc3364c7391fe) (w 0xf441d94c8b8b8e 0x32c62668312992f 0xdcc1ba8c730ff1 0x15e2639c5c706d2)) (q (w 0x2252659c26f04e6 0x4c265ac0b518e6 0x32de11c81f7006e 0x105465ccc6f0e0d) (w 0x1fe409480fb01ea 0x21fc44f837301a2 0xecc65b8249064e 0x1db43bd81930df2))) (q (q (w 0xf44471859f0c6a 0xac421e82590102 0x225443380cb11da 0xc9c18c4cb7816a) (w 0xda465a887f020a 0x2d444a82b10766 0x32ee2cf88e2996b 0x18d43bd86f91969)) (q (w 0x32c47683d11976 0x32dc05a889510ce 0x20462e38810996b 0x10a24adc95b0765) (w 0xbe45624cb780fa 0x2c044ef4cbd85ee 0x26c43bd86e70402 0x292c3fc4b018ede)))) (q (q (q (w 0x292e5de895f0a1e 0x11c420086890e11 0xfc01082fd099a 0x2c0411383130cb6) (w 0xdd44b08caf13be 0x1af437386370402 0x18d43b789290ef6 0x2e141f440218b4e)) (q (w 0xfe2118b8114ca 0x31ec29883a90641 0x11c6131825f0216 0x1c7c20583f50e0d) (w 0xfc20584710e0e 0x8443f86531056 0xbac17484b111f6 0x213446b825f04b2))) (q (q (w 0x225406588ed196a 0x8645782b1016a 0x32c21e8415196d 0x238c4ff886688e3) (w 0x11c4034872107da 0x18d43b8873d0042 0xbac17488d70962 0x21342d3825f04b2)) (q (w 0x2d406588ed196a 0x11c626e88c88043 0x10b41dc44cd8042 0x225415881930d13) (w 0x1a22384c111016a 0x2d444a82b1034a 0xfc20587068d13 0x1f5c4eb80d901be)))))) (q (q (q (q (q (w 0x21fc08887090d12 0x20ac3bd8b010df2 0x32c476884d0b4e 0xba42578021112a) (w 0x2d412c8cb505d6 0x32da01fc4cd04be 0x27c43fc803f07f2 0x12bc31a877b0df2)) (q (w 0x96417582e90562 0x32d442685a704be 0x2d444a80cb11da 0xe9418b40218042) (w 0x2d444a82b106d2 0x3f40828546807f 0x187218bc441087a 0x17142e384b10cde))) (q (q (w 0x31cc4fe8866899b 0x192344c0b5112a 0x1a2423840658d2e 0x19b418b83208d13) (w 0x1a2418bc87f007e 0x1dec37386f90b8e 0x23b442685a70c6a 0x23fc26688d70196)) (q (w 0x32d417482eb0042 0x1a2605a825f04b2 0x1be43448201062d 0x171c2d386350ef6) (w 0x235c42680cb11da 0xbac01088ff099a 0x96405a8cb505d2 0x150c238402184be)))) (q (q (q (w 0xfc1d385c70cca 0x1dec37c825f04c6 0x2d4010859b0c6a 0x19ea01fc5c70cce) (w 0x2d42a6803f0c32 0x1ab4361403f8042 0x1bf458841eb83d6 0x111c23484930e32)) (q (w 0x15e42bb86150052 0x1ddc39e89b10ec6 0x15b415887710ede 0x18d42e580cb11da) (w 0x23ec059859b11c6 0x124e29b866c862f 0x133647b831705dd 0x2d412f82590c32))) (q (q (w 0x199a344c03f0042 0x31aa34bc5c706d2 0x18d43eb877b069e 0x71447d89710a0e) (w 0x97c12c82e905d6 0x225434b859b0562 0x16dc26646fd816a 0x1bf405a825f04b2)) (q (w 0xfc46b86890042 0x13360c9812e807f 0x2d842f185b711ed 0x8406588ed0562) (w 0x225401f88ff06ea 0x90428784cd016a 0x18d2120c4d70042 0x842cd83f91602))))) (q (q (q (q (w 0xfc47f80cb11da 0x135405a884d112a 0xf1c31a44cd8482 0x213410084cd0a1e) (w 0x23b4010859b0482 0xfc47f83750196 0x90607f80b5112a 0x21342878201078d)) (q (w 0x186430d82e50ad2 0x66c46b88f70f6a 0xee44f8844b0326 0x1ddc37c876317e6) (w 0x84158877b0ede 0x23fc1ba80cb11da 0x18d405a8895007e 0x18d2225c0210b36))) (q (q (w 0xf1a266c0210b36 0x8042668b011676 0x90411f884d01fe 0x166c1ba844b0ff2) (w 0x225406588ed0042 0x8fe01f88ff016a 0x135c287890b11f5 0x24a411f887f0222)) (q (w 0x90601f88ff0ede 0xea4225c1050641 0x21fc01f82630482 0x90612f80b5047e) (w 0xda41bd8b390ff1 0x23fc05a88950482 0x18d411f887f007e 0x325a11fc0210b36)))) (q (q (q (w 0x1dec37c82b106d2 0x22542cd88670c6a 0xeca120c021016a 0x3f43fc83d106f6) (w 0x18d43bd86f90562 0x2d444a80210b36 0xc821d4c03f11fe 0x90643383a90482)) (q (w 0x23dc17784dd062d 0x2324010825f04b2 0x8218bc0b5047e 0x32c218bc3170b6e) (w 0x1dec58083c70dce 0x213431a820106ea 0x166c120887f062e 0x225406588ed0042))) (q (q (w 0x232401f88ff016a 0xd3c4e84021847e 0x141c3eb88fb0c6e 0x235c0e2856b09e6) (w 0x105201fc59b09ba 0x714256842914ea 0x10f426284dd11ae 0x8d411b82ef0196)) (q (w 0x2d412c82eb0466 0x88211fc02104be 0x9060978a75020a 0x1dbc4d88a9511c5) (w 0x23b401081f90c6a 0x23dc2d185e30196 0x1db2175c0cb11da 0x2d5c10e42ef87a2)))))))) (q (q (q (q (q (q (q (w 0x2d544644317843e 0x12bc5c28619007e 0x225412c82e905d6 0x87c02e821d016a) (w 0xfe01080cb04be 0x9040c982ef10cd 0x2d444a82b104be 0x105205ac0cb0042)) (q (w 0x137446b88b700ba 0xbac065843d1192 0x876010803f046a 0x32c4768cbb0169) (w 0xfc11a8233043a 0x2ef41d3403f8042 0x98c12f852f1916 0x8d410f40b5924e))) (q (q (w 0x174616421d809e 0x8d65328cb88467 0x8d41fc81751031 0x32ec47182330442) (w 0x7e44768317046e 0x97c0658021043a 0x323411b86fc8197 0x137411f88d70cde)) (q (w 0x23fc01080cb1192 0x179c4bb4021807e 0x32e31b864a807f 0x98c12c8a6107a9) (w 0x18e44bb42358042 0x8fe070812a846f 0xc02120c3ed1501 0x171c35d42e983c6)))) (q (q (q (w 0xbbe17b830085d7 0xea628b85ed0cb1 0x1b4a1e3c6850e9d 0xffc40c4107820e) (w 0x7fc34044cd8406 0xb141d945178d86 0x124e1d284928c37 0x1a2631c84e30c91)) (q (w 0x192a11bc63b046d 0x25da35dc63b0682 0x171c24946fd84d6 0x1c2631b8a528927) (w 0x242a175c67305d5 0x16a447147199276 0x20ae34c86b08e3f 0x174432484490c1d))) (q (q (w 0x1ddc3b187711236 0x20ae415820a8893 0x18d24e8c09f11c5 0xdbc36349df934a) (w 0x6841da49f186f2 0xe546484a618f6a 0x24343fc4b0186d2 0x5c2588c50f0a62)) (q (w 0x2d141154b39812e 0x1be41d98b3b86d2 0x2d5631a877b0d7a 0x2d541618c150f69) (w 0x1c1c06d812900c2 0x1fe40d980fd0692 0x18d43b78929154a 0x202a5aac84d10ce))))) (q (q (q (q (w 0x22bc2dd830903ba 0x1f5c0338b3896c3 0x2d8406881590252 0x9641dd83b306f2) (w 0x2ce601e84f3086e 0x1ed406880670251 0xaec57c82c31016 0x16ec5aa803d1672)) (q (w 0x1dec34986f9115e 0x246c1a48a070c6e 0x1fe40d980fd0ee2 0x18d43b78929154a) (w 0x2e06193884d10ce 0x13cc5c080e31411 0x1dc448d8349140e 0x2a943fc81b301fa))) (q (q (w 0x219c31a876f1252 0x2ce457c8b609413 0x4ac5aa80d1007a 0x18dc349884d0e82) (w 0x3f450481b3140e 0x24a41a48aa50ff2 0x1be43b8891b0ede 0xd8443386350ef6)) (q (w 0x225447d825904c6 0x1ac6564b3991ae 0x2ce409787410256 0x1fe407e81b31412) (w 0x18d43b78929154a 0x98c47d8361112a 0x2322504c8d704b2 0x1dbc4948a091496)))) (q (q (q (w 0x225446b86350c6e 0x5643604a0991f6 0x196c1da847309c6 0x21fc1ba8961113e) (w 0x192c50384531412 0x24a447d86370692 0x1dc43b786f91236 0x16ec44a86350ef6)) (q (w 0x32b2504c867115e 0xc643a0812b14ea 0xce44e888f69497 0x2c0411a83d30cea) (w 0x246c31b81c70042 0x18d43b789290ee2 0x32b211ac32511f6 0x4bc3a0812b1172))) (q (q (w 0xc9411a88c9020a 0x1d43834235838e 0x2bb45e4813101ea 0x34464d884d0652) (w 0x1a4c0e3889f0602 0x1fe417a86350ef6 0x21fc43388fb1082 0x19c5f149d1846a)) (q (w 0x4f401a845f0e0e 0x384261816d02e2 0x1f5c580c2590a0e 0x1fe44e8833906aa) (w 0x219c47d81c71082 0x1fe24e8c23510fe 0x39c07f830f070e 0x1b9c17a84d71673)))))) (q (q (q (q (q (w 0x2c4443386350ef6 0x8d443f89d11192 0x23ec31a876f1252 0x241a11ac8d71412) (w 0x6f43fc87d7069e 0x24943fc49d18366 0x188a504c3690736 0x23dc3da866f0962)) (q (w 0x17142e382c50586 0x2f6c4714b118042 0xecc34b866f11ee 0x1dec37c83491622) (w 0x66c1da4b558c6a 0x292c35183690f6a 0xd240de8bdd192a 0x2ec3da46a3864e))) (q (q (w 0x292c1648c950ade 0x19bc2ae855911ee 0xeec1b486970cda 0x1a8c3eb8197076a) (w 0x1be45aa884d064e 0x23ec1a486350ef6 0x97c2e384930ff2 0x2ee43388950042)) (q (w 0x213458883cd0765 0x18521e6c87f112a 0x9c45fd82691842 0x1b0c31d809e8927) (w 0x22bc2dd84930d5e 0x11434083011236 0xecc4fe830f0512 0x1d8c3738771115e)))) (q (q (q (w 0x9437c89d10eee 0x18d43bd86930602 0x288c1a4889f05ea 0x205c3fc85370b8e) (w 0x23ec31a877b0dce 0x1a5c530449385ea 0x23dc33786230962 0x2c043eb80d30926)) (q (w 0x1fe429b83cd0446 0x1be437389d1102e 0xd2431a889f0ef6 0x21fc17a88fb06c2) (w 0x171c12c88950176 0x235c01085c504c6 0x2ee433823511fe 0x19cc2e38a090ccd))) (q (q (w 0x23da12cc2eb10fe 0x245c3b7869f14aa 0x842e285c704b2 0x20458342598ce6) (w 0x1b7c4c7830301a2 0xf741ed83391412 0xbd412c884d0652 0x71c175867310fe)) (q (w 0x235c01088670176 0x2d205dc23511fe 0x2ec46488110ce6 0x2d646b823511fe) (w 0x842e285c71891 0x2ee05a859b11ae 0x23da05ac71f0169 0x161205ac0b50176))))) (q (q (q (q (w 0x178c52980bb8c52 0x9660d288aa846b 0x35a175c0f10d01 0x16121e6c67d0d36) (w 0x2d2249c2910532 0xc9c18b455989ba 0xda44ae831d0642 0x1564464810504be)) (q (w 0x1f5c07089d68adf 0xb0c0c981a50f6a 0x1dec37c83b3076a 0x41405a884d0c6a) (w 0x15bc44a85591192 0x2d5c07187068b8b 0x19f6040812d13ce 0x232408285c5064e))) (q (q (w 0x89418045c58ab2 0x1b9c34983b313fa 0x1c35046978df2 0x38460a469b98aa) (w 0x1fe43eb87b501fe 0xed40cf81a5034e 0x31cc31a877b0df2 0x2d444a85c510fe)) (q (w 0x87a2e2c5591192 0xc6426c82330812 0x232412f8105064a 0x1662351c5c50ab2) (w 0x80433688ed09a2 0x8b459c831111fe 0x213412f85c701ce 0x326c180422d90fe)))) (q (q (q (w 0xbd431a877b0d26 0xda4351887f10ce 0x1d4121471f909a 0x3e4188870703f2) (w 0x301c01080e70206 0x1b9c349830103b6 0x227c31a80d10ef6 0x23242b7887f05ea)) (q (w 0x171438f83290ab2 0x2b0c476402190ce 0x27f45d081f90adf 0x171c31a877b0dce) (w 0x23ea38fc5591192 0x1a8c1cb88ff0e32 0x842e2871f10fe 0x19f2351c867109a))) (q (q (w 0x74c44f467d8652 0x1564464867d10fe 0x1714351832910ce 0x39c0828c9e83a7) (w 0x842ac88c903a6 0x8042b7402190ce 0x25da0e9c5c703f2 0xf44433448d891a)) (q (w 0x15221e8c021112a 0x2ef418c8397072a 0x1534220843d064a 0x1b6c114456f816a) (w 0x238c2e2c1e30ada 0x1dbc0e986bd1362 0x15bc31a887f0ef6 0x97c4ae88ed062e))))))) (q (q (q (q (q (q (w 0x213443383d10b76 0x8b20e9c5591192 0x21fc073830f06d2 0x21fc17a8bd9020a) (w 0x156446481d3020a 0x264c5d441d390ce 0x8fa116c329180e 0x8b4464423f8376)) (q (w 0x8b61e881d30ab2 0x6ec3eb835511f5 0x3e43838075194e 0x74c194822d0206) (w 0x232401083d110ce 0x69c60c40218ab2 0x143c2e3866c83a7 0x135c464422d8042))) (q (q (w 0xf46010850f0ab2 0xe9c28c822d11fd 0x2d4131825f0ff2 0x5a4286425f8042) (w 0x329c018802b0986 0xefc1e183c91752 0x146447f8b77045a 0x54c3fc825f0e0e)) (q (w 0x3fc082810301f2 0x2324010850f07a2 0x10f421b82630ab2 0x8605a854d0882) (w 0x23b458e84710169 0x171c010859b1976 0x1ba40ef86c68043 0x11cc23586128057)))) (q (q (q (w 0x8b62eb864a816b 0x192a12fc6f10719 0xb2430a42638c76 0x78c1a38308871b) (w 0xd6c12886ee874f 0xd140f3830884a3 0x8b61a6822c86b7 0xefe2d884ab0845)) (q (w 0x2de21e8c5b10845 0xc9462144378942 0xc941cb831c887b 0x11ae10c85948883) (w 0xe3c1c981d904c9 0x11c6010831d063e 0x2cd22acc01f165d 0xd14184456f8b62))) (q (q (w 0x18fc57345bb83ba 0x197e2f5865e8b8f 0x78c17a81dd0d55 0x1a8e050805e8cfb) (w 0x1aae31f832d0cb9 0x1d9a377c26b044d 0xc9409541cf839e 0x237444281c70e0f)) (q (w 0xadc361471f9136 0xd0417747b5857e 0xdb41bb86c285df 0x1fe631686488faf) (w 0xc6a408c1b30f79 0x184115484d83b2 0x7741a8830890cf 0x1d9e17b876690ff))))) (q (q (q (q (w 0x19a2063c0eb018d 0x8042c44895872e 0x22be1928a868b13 0x1db2464c1010eb1) (w 0x178c0e748d78342 0x40438a41cf8caa 0x238e0758aca8cab 0xed2476c0230451)) (q (w 0xe420aec15d02b2 0x8413243918042 0x116e010845a84cb 0xd7247bc02112dd) (w 0x84508435d8042 0xe7e010839e91f7 0x228a47fc0211509 0x8400748a38042))) (q (q (w 0x560108014801f 0x216a00cc0210031 0x845a5485b8042 0x27460108b6492df) (w 0x2d1a504c0211771 0x844b54a118042 0xcde010833692d7 0xb4a511c0211905)) (q (w 0x8450f42d38042 0x232607b88c88043 0x2f2409580f50e29 0x6ec0e387d0943f) (w 0x295600787649497 0x1b1a530c2c50c29 0x22bc39b4a8586e2 0xd663428358915f)))) (q (q (q (w 0x2b0e00780190e6d 0x1ce2565c0190e29 0x2b9e0078019002a 0x2362580c5b50845) (w 0x1c82588c6730ce2 0x295258ec0810b6e 0xe42597c019002a 0x2cd61eb83dd05ae)) (q (w 0x3400981d9115d 0x6438648af802e 0x6c44b34b39801e 0x2d1e2b6857892cf) (w 0x3ec0538151031d 0x2d2e1a4865082a3 0x1eea5aac62d0601 0x17d447d4b61834e))) (q (q (w 0x3c00a8aca96cb 0x1abc13483b29597 0xd143634b778602 0xd3c3e14b818676) (w 0x2ea65aa864c970b 0x15ea45bc081116d 0x12c460b4bb98ada 0xabc0c74bdd838a)) (q (w 0x268440887d0855f 0x305e03d81309023 0x1f0a610c5b71799 0x1dc38649899312) (w 0x15f62e5857c985b 0x1d624c0c1011301 0x1fa2621c0d901be 0x1f224b3c9670352)))))) (q (q (q (q (q (w 0x992624c1c7037a 0x6a1cec3a1073a 0x31560078019002a 0x1892635c66f1201) (w 0x220a312c4ab0b6e 0x79c18046558caa 0x6f44eb4c73868a 0x1e6a641c7c30f42)) (q (w 0x2ce2645c1bd038a 0x545614b39802a 0xe3e1c782649587 0x82a646c2c91155) (w 0x11fc3124c918522 0x1fc223fc2e30b6e 0xe4c1c7462596d2 0x2da62f5865a871f))) (q (q (w 0x2fc64ac27f03ed 0x2cba56fc24715be 0x2b7a64bc52b0a6a 0xeca03fc07f095a) (w 0x17ac3084adf95f2 0x327e0de874a9937 0x329e07e81b30255 0x1092536ca6d0b21)) (q (w 0x295a1f9c4a107e6 0x17e42c84cad87f6 0x32c607a87368bf3 0x1c6a512ca25147d) (w 0x3d43f94cb580d6 0x2be464d4cb78e22 0x179c10285849973 0x32ae2e88caa8bcf)))) (q (q (q (w 0x31a265dc0f50ec9 0xde456f4cbf8bae 0x10ac23a841495bf 0x3ec6584475884e) (w 0x3ec07a871a9963 0x29ae53583ea9983 0x924661c29d0441 0x12042124cc5849a)) (q (w 0xf1e1e385d88903 0x12ac45b845b1639 0xe861d08320998f 0x189a664c4a70ad5) (w 0x14dc6174ccb8946 0x333e0a0816a999b 0xf72668c35d1669 0x3342669c1bb06ba))) (q (q (w 0xb3c1ed4cd18376 0x33460dd8cd10732 0x1852638c20718e1 0xdac5424cd58ec6) (w 0x3d407d8712950b 0x33664d8804299af 0x336233ec1e10cf9 0x15e43a1873b0d7a)) (q (w 0x336617a856d03c6 0x1ae230bc61712dd 0x202a34ac31b0d2a 0x21fe349880b90fe) (w 0x23424b7c1b70fc5 0x2efa66dc8450b5a 0x25ac1254bbf9516 0x2b8c4744cdd9346))))) (q (q (q (q (w 0x214c2d7890295c7 0x33862d488d099bf 0x2044d14ce391b2 0x21842d688389347) (w 0x21a42d7883899cb 0x21242d788ee99cf 0x2040108cdc99d3 0x24a411a40218652)) (q (w 0x2240434cdd9362 0x168c46f408782c6 0x17dc5f0408991ca 0x2d1e2d08b4697c3) (w 0x197432c836f1391 0x17840fc859299d7 0x33be3438b8099db 0xe824f8c6e913e1))) (q (q (w 0x179401f4217842e 0x3f41578a30807f 0x77418042af874a 0x87614e821c8743) (w 0x259a14ec3271301 0x3f4658496782aa 0x28c62d88b749303 0x27fa55bc327156d)) (q (w 0x7145f249ff8b42 0x2f7603d8bdc9963 0x176a5f0c5b117c1 0x168c54c45db84da) (w 0x32be2d38cae9533 0x31a032c3e100c9 0x19c400240c785fa 0x33461948cd0800b)))) (q (q (q (w 0xb4a010c5b50041 0x440a842d3801a 0x32ae2de8caa82a3 0x1c1201fc5bf007d) (w 0x168466c4705840a 0x10e0f1804299b3 0x1fa633c30b18cd 0x12dc063407f837e)) (q (w 0x161918004818f 0x542169c1c305a5 0x194c63341518876 0x2e960d98ba4896f) (w 0x319e4d8867f0085 0x3a678c06d0851 0x4c2679c4a1092e 0x6452a4bb19762))) (q (q (w 0x14cc52ac52910b6 0x33de3738ba699eb 0x1fca67cc45f02e1 0x212267dc7e30b5a) (w 0x33f652488470b3e 0x33fe2d185a7109d 0x340642285af11b1 0x340e42985a711e5)) (q (w 0x23ca4dec4971379 0x218a682c8e90b3e 0x228a683c8610b3e 0x259446948a3864e) (w 0x208c2cf88269a13 0x7645a688369a17 0x2265598088969b 0x2ace3e985a90fb1)))))))))) (q (q (q (q (w 0x3436108839f0635 0x343e41785a91045 0x344643485a310c5 0x2de265dc0fb1975) (w 0x7a43e64d138a52 0x1daa1adc35b0612 0x127c2b1476b931e 0x345603486a28f9b)) (q (w 0x345268bc0370985 0x1daa68ac219081a 0xa040fb4d198b5a 0x256263fc24518fe) (w 0x18f4274495987d6 0x1b1a25ac51b096a 0xc0a274c33f06a2 0x374519463d85ee))) (q (q (w 0x78c0ee80009467 0x6185814b05ea 0x151e21884350a8d 0x346e01a80310171) (w 0x27f21e6c3e10799 0x96268ec38503f6 0x114457d4259858a 0xb1416487a095f7)) (q (w 0xc9c07b89c29a3f 0x348e192812e9a43 0x349606d80e30eb1 0x2b6a693c0a10171) (w 0x132c0e74adb81e2 0x18fc5a0830f0cba 0x24a433e868706fe 0x15e20e7c2f515b6)))) (q (q (q (w 0x1bc18444cb83c6 0xe3c18e406f8efe 0x34c06a86869a53 0x256c1744d2b89d2) (w 0x34b617a82e892b7 0x2bf2320c0d50c81 0x1c9a697c30905f2 0x3540214d3181b6)) (q (w 0x263c33f874918fa 0x34ce17a86df0dc6 0x34d619480811395 0x34de171832907a9) (w 0xeaa69cc4af0179 0x1f1a1d5c25304ae 0x31f269dc86f068e 0x1d0c35e86930ab2))) (w 0x16840f18cd9168e 0x66cc20105ea 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(2,9408924951217222000800),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,1040437629278322857),(21,17614319690372888063741565640026431525),(31,279808000370424893023302664236),(33,7261835529744121302002566739337220),(35,13208337187768711176199),(42,113260906021007),(43,140202833797318),(50,81073589989720068),(55,8458527442281703817503829112725540),(57,114362498031749),(63,70125999365208115722297489),(67,3166850113202627106908418604445470220431294481),(68,16108011625),(78,389300641935207681905832873525591345864708),(79,14020088513050473963580),(86,7600927857562304512143),(90,13577312602189103489072),(93,13208422760010325221414),(99,15827698258648691277843),(101,1711437685778645052),(131,100615985537171),(132,122060220391571),(135,122060220391559),(154,1144031963700494431),(157,1753254225954763819422961832527388271059811970501207703556),(165,1491011),(166,1013431976714674336),(168,8191286701821508419719),(169,981886983952621719),(174,11806335077677747380245),(186,2941032),(187,107598382910851807147368453),(188,3481957),(196,14020097521897922011165),(230,2941281),(231,309071608233917839066560810585508399901809738808180740),(232,633902075796053850299794063534),(233,11806353092076256960529),(234,2531432),(245,262460819671553603842240454660),(246,10773348923201055662084),(248,11544101029),(249,94569275629700),(250,11275640964),(251,11544076420),(260,262460819745340580137078677510),(261,10847144907794660253702),(267,1040432130981879958),(269,819750800968704134),(270,126455716831369),(271,1035923583082487942),(272,1035927981531652230),(278,14020088513049668362285),(281,14429773959),(282,945894393560867997995703713830),(283,309522188201359284755134529580),(287,106115221397654),(288,9932873797),(296,307041168638452088749129302044),(300,34155991763765507312132125),(302,12685009052),(303,118479379190005248588890142),(305,1711436585125773371),(306,102266259734690),(317,9445818464106941382829),(326,114861087508177387602190381),(329,1396146124410445839),(331,14765629588),(333,128452426897000134244352014),(334,104465886945415),(335,8855301951524280041616),(337,5192891141994123632034088530215056),(339,11275640973),(342,131403989049519),(343,77077876473537962840424607),(358,277330607695589446404865884176),(361,7121280977100065587333),(372,11363649245956354228265),(373,119989097627488584571437060),(374,968380035038970004),(375,1387177408666705956),(376,1080969475564830864),(377,13208364209366676987945),(395,1035946123473518759),(408,130870721258093759498174490),(411,123709689569415),(428,262462633392378466706752110620),(429,51177428023221085793878941840464576518),(430,869298643609600157),(433,12886450332),(435,26296534923593984560586772),(454,111225344855152482161532945),(455,869299743725289634),(456,1148524020670759074),(462,860288145685758111),(463,1148522920622260386),(464,11363464594523139973161),(467,93091014645392451370721300),(468,14093884496543895789647),(469,1144019320927789214),(475,14130498728526183006240),(479,1085494518890414276),(483,277331515939669825596911108140),(486,126112335646474244),(487,1157531217173840008),(488,1085494517749563588),(495,80273342496835),(496,67),(497,13208440776058102145091),(500,887298196832829572),(501,896305396087570564),(503,178125984538628),(505,1013422629388877957),(510,108202698242201285713911815),(512,1468220762757849094),(520,122060220784775),(521,127008022642823),(522,1035945575865442438),(534,100616455241791),(535,15053020595190753755202),(537,923326993851793540),(539,8855450585157538005104),(540,932334193106534532),(542,1148524020133838998),(543,986377388634980484),(544,140200686051478),(545,119860593524899),(548,113945870734198511432958029),(549,118210252169382),(556,9445818464106941358256),(557,9445746390018014355616),(558,77380144857964063808397509),(559,108313439240333),(564,13208337187768711651407),(565,1044962120432017543),(568,869295895434592406),(570,8560325195776425787526),(575,5192893615155299808382027172421801),(576,936862535101046920),(582,17614238560735380151424580822902341649),(585,13208337187768711503919),(586,277330608654923736974124138512),(602,15495837029652341907482),(603,103670074928323276749135894),(604,980486596373007170792585642030),(605,1801489334743490578),(606,101165137199237),(613,107598382910851810972835881),(614,13208332683068834127879),(621,107599010140684363347304516),(628,14905446626656480772125),(648,122408425186410819356295234),(649,1144031963700273247),(650,7708197100478707265419444872511524),(651,17613609726801645310645872814238875652),(674,9445881516149314142367),(675,1008928926440464542),(681,38388006895667805359087654),(684,10920940888539839766533),(695,1148550411634393254),(702,107599010140684363212816420),(708,108202919607636518030991401),(709,8855513643798457016494),(710,77380144848956314797605031),(715,1071984270166843558),(733,11363487112520941248532),(738,589428548463732511108972005697780283940902),(739,1720444882952609823),(748,13429734148748914294828),(749,37480832969660160073408558),(751,15906472108),(755,108203030288100962167349295),(760,13503521126143398363182),(761,13503584177088541343790),(764,1085495069048692902),(769,1080995317645164718),(770,1144046262788145326),(771,1144045712428351662),(779,9408924973208125710498),(781,11806425149670295044137),(786,1008889338518044702),(793,32039854985043497856811012),(798,1387141674538803220),(800,11363649242107862032389),(801,1022576255403432186992226877477),(807,2535603289261842429467073706270749),(810,680123816941158454),(815,14093884491595489198127),(830,421971238626495623837783361260723659489286),(831,3481897),(832,1787965337157812228),(833,886396201694690895436865437737),(834,1751958533056086060),(835,1823994134176776196),(836,1711436585126060123),(837,3514711),(838,15385147558008749203476),(839,12655038443398636167190),(840,3514653),(841,3547445),(842,633894820470041541673427067048),(843,1072075721353374567144484126761),(844,1769972931565568044),(845,51509329287318229683920250671667920900),(846,3219733),(847,25233858601),(849,59847953106111429574983815),(850,106115287646248),(851,3547421),(852,3547423),(853,1720444882952626235),(854,3252517),(855,51177306242105847302383458256748167174),(857,1008926177124515936),(858,252559716987521837668862312452),(859,89767428043307229095829545),(860,8486358059002946240680),(861,1711436585125765173),(862,3547433),(863,126035017979635242799349786),(864,262472305979671133941301526556),(865,1783483730447679532),(866,14499618272979467206722),(867,1819512527466643500),(868,1842030525603495980),(869,14794766178158820032578),(873,87421711728787),(874,4685909879624235917343),(877,589428544610069734352581354115625377890313),(878,11806208974138932330527),(880,3137847),(883,3547447),(884,14942340130748496445506),(885,1878068121400131634),(886,208915598762076),(887,89464347848994209547993124),(892,3547457),(893,3187015),(894,2150158270771006118243477641109550),(895,257522057164172478927826354196),(896,9445881516150992003248),(897,3318085),(898,108210298305266000844955695),(899,869295344135094420),(900,14093884498193834369118),(901,80273342496875),(902,756685010740740136),(903,14610298737421724516418),(904,80273342496868),(905,864771401797632064),(906,80273342496892),(907,15503966423),(908,572025879132880958),(909,1143994578694602878),(910,1013432525395492894),(911,76772324235353085985685558),(912,1085495068646211720),(915,1080944183911415920),(916,113945944521174806136946767),(918,12950091770787864870978),(919,963850593599782998),(920,2576175533993503016825790451154975),(921,14056855885013754445856),(922,3514721),(923,819735405523927094),(924,1035908187637710950),(926,3416421),(927,4612194980714644938793),(928,101165808402565),(930,53498768002128574111096840),(932,3481959),(933,92919471194260),(937,210015244607582),(939,119860593524836),(940,1008886589873487968),(942,314474553079809160784370073648),(943,314474553079800153585719410768),(945,3481969),(946,80273342496820),(947,15237560097920202006581),(948,657604719426961424),(949,126034501659974902867107860),(950,468410099401359392),(953,3121529),(954,3137845),(958,107598382910851808959569961),(959,126034354072493372836585513),(961,1387176309222187028),(962,4685941404820822032415),(967,1153045213624926303),(968,8486358059002946265256),(971,123709487833223),(975,132506655137927),(979,8855301925678172479529),(980,101166412464278),(981,85766269542453),(986,14610330271413866733609),(991,1153045214430617760),(998,8302034753246746378385),(1003,14610298723676822274079),(1007,11806488200064943783967),(1008,711649014467035166),(1013,114362498449541),(1014,83021986971678),(1020,1711436585126035507),(1024,1148550411231920335),(1026,869287647553683589),(1028,15503909011),(1029,51177427936563469212387985891740778502),(1030,1153054010859307153),(1031,15385071003414905503780),(1032,88517128732700),(1033,887309742778802308),(1035,11437373174605322534943),(1036,1612345298226036774),(1038,1612349146651205670),(1040,1612345298225651719),(1042,13208440776058035019846),(1045,262474118076930293647676858374),(1046,1148550411701723343),(1048,31133566403654604560826376),(1050,9408924972109419520162),(1056,4686035992508094652447),(1062,104465954168995),(1069,1148541615004549255),(1075,10921089541962830520358),(1080,101165808402567),(1081,11879620740),(1087,71946615370702779726509971208621162502),(1091,8523224517305122979973),(1092,11437553330685045284895),(1098,1153061707239137463),(1103,468407350286786580),(1105,9408663730893022838934),(1106,11806479192865823432736),(1107,468410099535675424),(1108,31434469625423263170797585),(1109,3837215530447645442077),(1110,101167351988359),(1111,140200685887542),(1112,4685941404821627338783),(1113,92368977051688),(1115,132506252263593),(1116,118209782030471),(1117,77380661380311127124476073),(1119,1080990362929848372),(1124,1008906931979452512),(1131,3837215534295936114705),(1137,1396163717401862163),(1142,89464347885020807342358533),(1147,9445818464106941120684),(1149,9445818464106941382860),(1151,633898145016036472505312231584),(1155,11806208974138932191261),(1156,123159665098806),(1157,1720444885033271358),(1158,14093884498192558907423),(1159,1720444882952806462),(1160,9408852908468268966048),(1161,140203236450511),(1162,886458763716739087168616841238),(1163,3383607),(1164,14093884498192760234015),(1165,3416445),(1166,1044949475913965713),(1167,1396183508611162134),(1168,115463853326531619990200342),(1169,1396149973036736534),(1170,11437373172956055117855),(1171,17114521759),(1172,3383679),(1173,3137917),(1174,38388006873161902521286687),(1175,118209849516195),(1176,123709488226454),(1177,1013411081899655304),(1178,869295893823799432),(1179,13208364209916567396422),(1180,869287647486591112),(1181,3137640),(1182,37783433354935644885319712),(1183,936835043887792261),(1184,106113677393950),(1185,55616122338037385077784606),(1186,1153054010859307228),(1187,9408852909568585900192),(1188,1148541614803132575),(1189,8302025743298779676831),(1190,2287643992259098345492),(1191,1153061708514517182),(1192,9408668240539762811030),(1193,1148519072331456662),(1194,101709120978984),(1195,9445818456959444705440),(1196,574474000446768720772995268740),(1197,250083535267882063511752671273),(1198,15503909014),(1199,15101255839),(1200,14093884498192558989367),(1201,3137857),(1202,123152349585504),(1203,88521222651934),(1204,19647258425752038611853334),(1205,869296994543542434),(1206,833252796777431070),(1207,8301904120267162320926),(1208,1153054010859290784),(1209,1387138925356941332),(1210,101709120962600),(1211,262470492037476332793191841836),(1212,968383332164452484),(1213,9445881489759491457183),(1214,88521222651956),(1215,3088693),(1216,87421308928054),(1217,1144014365272825887),(1218,716158662482231432),(1219,9999646748),(1220,756693250768879644),(1221,101708449873960),(1222,127557107761288),(1223,3416373),(1224,101712006660136),(1225,14429634695),(1226,13758603411),(1227,38388006850631808615448607),(1228,88517129011252),(1229,963858837386477632),(1230,72846340790327503502999688),(1231,88521222914112),(1232,88521222914078),(1233,127555698237603),(1234,3449209),(1235,3088705),(1236,3837215534296405893149),(1237,4169432570757894111249),(1238,123709756727431),(1239,1013396237888684168),(1240,3383655),(1241,1720444883154198590),(1242,57429880105953286979477646),(1243,1153045213624926301),(1244,1153061707440586911),(1245,9371806280889343991966),(1246,1013430876330262687),(1247,1143997327339405366),(1248,1144045712428294318),(1249,1040432681274646678),(1250,999920078253432979),(1251,101165808386071),(1252,314470321470415540720478142508),(1253,8892199939422498898056),(1254,19647332235249081842450464),(1255,37783433305389451108974621),(1256,9408924967160811716770),(1257,14020088513049064284205),(1258,13758603412),(1259,87970997764241),(1260,106389051217826614903808017),(1261,101165808402577),(1262,38388007008281438160666684),(1263,3448936),(1264,1153045214564843713),(1265,38385793119740276106379296),(1266,38388006873149807692054560),(1267,118209849221256),(1268,828750302903599237),(1269,14020088513050473668653),(1270,8302034753246813479069),(1271,2271904730338006202848682145497134),(1272,2576128490155799620174094575067180),(1273,38388006895662307465281567),(1274,1711498165360763002),(1275,38388006895683748747452445),(1276,1387141674270367780),(1277,13134635782615975370788),(1278,1396149973036736550),(1279,13134545706772720951337),(1280,89464348029142593159110694),(1281,89464680070542517336350758),(1282,11437553318590417379366),(1283,1711437685778513980),(1284,9408924972108614082722),(1285,1080963974516547638),(1286,19647332235247982129479712),(1287,19647332235247982129446932),(1288,8043748802220791185540),(1289,833265998501306502),(1290,11437553318590417354774),(1291,1441249191900184608),(1292,7748821341412801999240958117904433),(1293,15101173908),(1294,14020088513049064480837),(1295,6789122482486601875580),(1296,132506252222621),(1297,9408911456361258516642),(1298,7708197100478707265419444872773700),(1299,1148538865956675741),(1300,114861087508177387602452557),(1301,1720444882952634419),(1302,1148548761561579679),(1303,1396146124611698710),(1304,132506654990502),(1305,8117414157133750182035),(1306,1711436584052031539),(1307,105565801250971),(1308,8892267485169968095374),(1309,66499000599473590939918484),(1310,11437274089915827929119),(1311,14020088513050473963612),(1312,14020088513050473570349),(1313,101166412464276),(1314,11806208974137992675345),(1315,7084252354570109820981),(1316,15435898921),(1317,106113677393948),(1318,14093884496542821785631),(1319,11437373174605322559519),(1320,767595366621231942009599991839),(1321,14093884496544566927454),(1322,9408852910117402279988),(1323,2150128559605231334346751075393563),(1324,8486515692687357968520),(1325,9445746393866908729503),(1326,1607853794636169276),(1327,123709488226502),(1328,111225344855152482161532969),(1329,123709756727494),(1330,118210789040275),(1331,1148541614467588279),(1332,1148550411231674527),(1333,7342632904284024488068),(1334,76775645027646453677670566),(1335,66497856833789775383339156),(1336,1035946124144730280),(1337,8560113498003617153156),(1338,101166278246535),(1339,14093884498192089145375),(1340,1153045214430601376),(1341,9445818456958974943392),(1342,9445746396066401747101),(1343,101165808459909),(1344,13154549853),(1345,120956212289669),(1346,14905446628856175190060),(1347,1148524020201087142),(1348,42206903836746260348224330628091609246),(1349,16106987561),(1350,1040432681274491015),(1351,8855256897381701705751),(1352,114362363740265),(1353,990886487297138836),(1354,13208364209916567396390),(1355,140202833797270),(1356,13577375657532561612848),(1357,1080943079768596521),(1358,118210788761747),(1359,1085494518890414216),(1360,1720444885033402430),(1361,1085494518889906311),(1362,14093884498192089227295),(1363,819742001922236439),(1364,14093884498192089202719),(1365,16106987572),(1366,139654083887209),(1367,131953610006582),(1368,16107143273),(1369,131951865176092),(1370,85770296107069),(1371,1044935730206638215),(1372,824251100920053800),(1373,100615448461364),(1374,1720506457818873918),(1375,77380661164109754017374368),(1376,126035128867289459990429732),(1377,981897982156128310),(1378,2150190453584585897409895756611588),(1379,1144032512986611838),(1380,11806425149670160670752),(1381,119860593524860),(1382,122060220588191),(1383,108202698242201285109932073),(1384,14093884489946423025695),(1385,936862535100989575),(1386,17114521807),(1387,981897982156210240),(1388,14094708658021262041135),(1389,11437373169107428777991),(1390,1144034165945630846),(1391,115464222261428487545389103),(1392,77077913200374231879385247),(1393,139649252049001),(1394,1396163716931960851),(1395,1035947774888738918),(1396,1657386792460812368),(1397,968383331761438748),(1398,869287647486591124),(1399,25502244924),(1400,14020097521898996146236),(1401,1711436584052031547),(1402,1711436584052023325),(1403,127557308579973),(1404,1720444884831576111),(1405,222658420056068),(1406,342311506240749574),(1407,1603340298196131876),(1408,1040445876421034153),(1409,11437229051170506792998),(1410,1711436584052072507),(1411,1013416031379685512),(1412,8228216236355917185054),(1413,13208337187768912715823),(1414,486445941139456068),(1415,1004420922860339230),(1416,1157565304919687264),(1417,1396220891536703526),(1418,77380661380308928101482672),(1419,13134568226422474448964),(1420,1720444882952659003),(1421,9445881516150925017278),(1422,132506252247209),(1423,140203907670231),(1424,995390086119030925),(1425,8228216230858358964254),(1426,14020088513049668231213),(1427,11806488233050628382752),(1428,940942028867007175288410374204),(1429,108312969494662),(1430,11806479192865621934111),(1431,119860593524788),(1432,940942028867029693286547161124),(1433,9408879932265995960510),(1434,633902376256405123706484179104),(1435,1040435979809374343),(1436,981897982156013608),(1437,732915817147684123136974200840),(1438,118203875909655),(1439,14093884496543492988990),(1440,1720444884026376251),(1441,3088743),(1442,104465886789671),(1443,13134568225872583925796),(1444,2271899778577775274351287710793772),(1445,14020088505352482988085),(1446,1085495069048594558),(1447,140203907670182),(1448,1085495069048758447),(1449,981902380337037398),(1450,1387176309222187044),(1451,14429905031),(1452,114362968227976),(1453,1724914395572043808),(1454,519972560299795235629690440237428496515116),(1455,9371954918371362455710),(1456,9371594577066536214561),(1457,15237582613718174720022),(1458,77380661380308928101482700),(1459,13208332683068297371689),(1460,14093884496544566591535),(1461,3456759802610970310560007358970267057571020804),(1462,1044962121573073032),(1463,1085494518219407496),(1464,38388006873149807557795872),(1465,2941239),(1466,1085495069048955046),(1467,3568538476257635046128936893837132156448686086),(1468,1080983771162443888),(1469,19647332235249081641074710),(1470,1044949476517675141),(1471,14430101663),(1472,14905446628856040955950),(1473,8560329690579020873862),(1474,6198808639032118452264),(1475,127557309087877),(1476,9445881515601102094542),(1477,936857587298787463),(1478,178127125389316),(1479,1720444885033402462),(1480,52292129844532700460974216),(1481,711647912471830561),(1482,11437445232199360462895),(1483,11437445226701466550279),(1484,140202431144134),(1485,140203907670214),(1486,14020088513050138124341),(1487,101165808287877),(1488,11437445230550093045801),(1489,1153045214564835488),(1490,140752589545631),(1491,11437553318590417379350),(1492,114859316620739711664037924),(1493,55617339967296627054510120),(1494,4612194982366798454820),(1495,1035950524204638342),(1496,8154397738166115369096),(1497,756692158707171368),(1498,7708197100478707247403394881036341),(1499,1013411083510341768),(1500,13134550211474074664996),(1501,7932856639454627004456),(1502,14899929271),(1503,16107503721),(1504,14430027959),(1505,111225344855152483302244369),(1506,828750303037816967),(1507,14093884491596093440062),(1508,101165808386183),(1509,1013416031379587205),(1510,9445818463007429894320),(1511,13134590746619634556964),(1512,8302025743298712838329),(1513,1153054010859307168),(1514,711654512695975969),(1515,14765236357),(1516,2547816),(1517,4612194980714980483113),(1518,1085491216597000332),(1519,1080985420429500528),(1520,16175128783),(1521,716158662347915399),(1522,1013431976714305681),(1523,864791194751910036),(1524,15101173893),(1525,140203303690447),(1526,8265145769249180598430),(1527,1153061708514517214),(1528,1013431976714305617),(1529,11806488200064943972400),(1530,1013430876867518624),(1531,9445881516150522241214),(1532,67103094659984316997820566),(1533,15385147558008279416877),(1534,869295893823799444),(1535,3407976),(1536,4612154428526923341853),(1537,2924648),(1538,101167352062087),(1539,101166412382356),(1540,106114214707348),(1541,2433128),(1542,9445881514501254660255),(1543,1044962121572974728),(1544,1711437685778645084),(1545,14430101654),(1546,87421241950353),(1547,828755250907349137),(1548,11806208975237504303121),(1549,13208945174268498165830),(1550,70124486732196270763475077),(1551,1153061706366836926),(1552,9445818463006959730857),(1553,14899929223),(1554,11806353092075787255839),(1555,1761415),(1556,881451091441421184915596673085),(1557,1144046262788284590),(1558,756685010942083112),(1559,9445746397716004724893),(1560,1044962121103302792),(1561,1387141674270367764),(1562,11363487112521276694548),(1563,11363757328498918924308),(1564,1085495067438252168),(1565,14899929295),(1566,495453140528414790),(1567,11806353092076257116189),(1568,13577312602188096593959),(1569,1008892638194090080),(1570,11806208975238779363357),(1571,127557309071529),(1572,123705863176220),(1573,15503909047),(1574,8892344050210917433480),(1575,7932928714642595954823),(1576,262470492332655769768214151186),(1577,9445746381771073061040),(1578,981897982155915292),(1579,106114214789268),(1580,122060220457095),(1581,999917325514866823),(1582,4686036001856560750623),(1583,123709487833235),(1584,127008694296791),(1585,11437553330685045162015),(1586,1720444884026613847),(1587,8621046651157975999391358970568708),(1588,2576128491667288936085707345477676),(1589,1157565307067269232),(1590,1715907196317302832),(1591,127556637491333),(1592,17614360195764928077432756408097587204),(1593,11363649248705133297709),(1594,126456051867702),(1595,963862685005815845),(1596,1044936280432255140),(1597,122060220588179),(1598,11363649242107862130708),(1599,8744801627218759721126),(1600,1153045214430625985),(1601,68008276134952968137179152),(1602,1802373),(1603,120960239321221),(1604,671093523109830709),(1605,123705862881296),(1606,34155991619643720757125137),(1607,15503908887),(1608,10847144917140509089798),(1609,130857454854279),(1610,11074117764),(1611,1013432525396369460),(1612,118209849516198),(1613,111225861386506744799559727),(1614,572025879132864572),(1615,1013402835428229268),(1616,468400752277356552),(1617,101165808377992),(1618,123708011643013),(1619,1013411083510341780),(1620,55616823422402974875836469),(1621,309519165997544756919495245870),(1622,144296839149681463164869650319338067173403),(1623,10920936392637465042952),(1624,123709958094993),(1625,13134550210374361653293),(1626,9371707178055021658238),(1627,680117219871195166),(1628,945897415875457571913424764975),(1629,87421308928052),(1630,2150190453584401461496005454520324),(1631,172884213794315999365151217887529065201710),(1632,1144001726661034110),(1633,1035927981732978822),(1634,574473698252265855907775185030),(1635,1153054010858872992),(1636,9445818456959310471328),(1637,9445818463007429730480),(1638,9445881507354093281437),(1639,66499000473372251483439244),(1640,9445881489758484709533),(1641,77378373727307819205804189),(1642,15680241428791619616816),(1643,864778549764063296),(1644,3984960646211910934569),(1645,123156577460320),(1646,124826276857169123925016614),(1647,1144046258022760553),(1648,123152886472800),(1649,131956428578912),(1650,11275149364),(1651,131952670482484),(1652,1080990365681262694),(1653,63473212966837899587181743815665393708),(1654,1044962120431427623),(1655,2150098845719558045365482201071620),(1656,127557309087879),(1657,123709689569413),(1658,1148541615004549172),(1659,15975452360722967076886),(1660,544753163818933820264635596944),(1661,92369580793886),(1662,15436415081),(1663,131952670482535),(1664,1080987067146379360),(1665,1144040760464621673),(1666,139653412798569),(1667,15435898932),(1668,126458870440032),(1669,15436374121),(1670,77077544224957611994587298),(1671,16107462761),(1672,131956831232052),(1673,77077876451020516003250288),(1674,8523220008206863573127),(1675,120959433744517),(1676,15385071001762416369684),(1677,7674732831760427630725),(1678,11437553313092724973609),(1679,756683909819277361),(1680,127005875314835),(1681,869295344135094408),(1682,123155302629472),(1683,62870046294216368882516103),(1684,7121271975400181088406),(1685,262463237855265752723526688774),(1686,11363649245956488470569),(1687,762594036336287854582221275142),(1688,1080945833178857584),(1689,93997782959210404992327709),(1690,132504104542374),(1691,9445818439365111021737),(1692,8892123365033083256968),(1693,7084369465202650300469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506352,get4 s2506352 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506352 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fba69ec3ed0ef9 0xe6c2a24d3f8a52 0x35060e387be8a8b 0x219a6a1c4a10ac1) (w 0x14d42b448678562 0x8042e24d45893a 0x71c66345c58d7a 0x78c57f85c49a8f)) (q (w 0x2d1c112881c95ff 0x1dc439e8a990bc6 0x1ddc3b1876f1362 0x352e03e84249a93) (w 0x33726a6c07d0855 0x3540004cdd8402 0x34bc3bf4d4f81a6 0xeea697c1e305d2))) (q (q (w 0x17c21a5c34b0576 0x130a6a8c6590532 0x86402f4d5381c2 0x35560ec8d3480bf) (w 0x56e0ad8159113d 0x4b2698c0e31a61 0x4526abc4c31026 0x3ac1754d59819a)) (q (w 0xbae1b5869881d7 0x1c6a618c49b1861 0x28438d4d5b81c6 0x22442cf888e9abb) (w 0x1f542d187d89abf 0x225c2d4888e9ac3 0x25be4b7883c9ac7 0x14621580510845)))) (q (q (q (w 0x2e5a622c3471889 0x2a14361868701d6 0x3bc5b14d6586d6 0x36c65a4d678a42) (w 0x35a63a0812f196b 0x35ae24c84a3001d 0x26fa1f1c3e31169 0x714098812f01c6)) (q (w 0x35b6442832700f6 0xf32689c5331a25 0x34ac1744d6f8186 0x33644744d7198fa) (w 0x6945064d7391e6 0x69c3cd4d75868e 0xcec1804d77834a 0x1ad435881e90d32))) (q (q (w 0xc3c0788c730416 0x1b9c34989fd11c6 0x19c44a7420b85ea 0x132c4704d79872e) (w 0x10242da85948997 0x35ee297871691c3 0x231c43e8c4b11d5 0x35fe03b84bc9afb)) (q (w 0x264461ec5a71879 0x29c24c8c5c10b7e 0x1c2a6c0c57f0446 0x20460389e701c6) (w 0xfe44c88d811096 0x231c0828b5709b2 0x18d24c8cd7d10fa 0x5d449b47738ee6))))) (q (q (q (q (w 0x21945ce88929afb 0x258e4b1865a9b03 0x145a6c1c40910c5 0x13dc1e6451783f6) (w 0x1c3e1f086810e1e 0x158a09bc1370d7d 0x1f3235fc52b09fe 0x2fe42b147cd8a6a)) (q (w 0x16ac3084bf98a6a 0x17410d4d858b96 0x22c26c3c5910b1e 0x6844544d89868e) (w 0x362e29488949153 0x2e8a61dc52d1875 0x28441df4d8d8a5a 0x3c5bc8ae707d2))) (q (q (w 0x230a573c0150032 0x289a6c7c8430b5a 0x42c1f44a278a06 0x172c3574d918226) (w 0x1eac43546af8ba6 0x1e8a6c9c76d156a 0xd4c1d04d9580fa 0x365e08580ce8743)) (q (w 0x1c626ccc3eb09a5 0x300c5944d9b8a1e 0x1b526cec9df0f0e 0xd2436a4d9f868e) (w 0x2adc03a89588dab 0x348419382110492 0x2ade0ec859492b3 0x2cba6d0c81b0812)))) (q (q (q (w 0x16626d1c53f0a72 0xd241d9459983b2 0x369e193892e9b4b 0x36a631b893b0cb5) (w 0x201a6d5cab5140d 0x1cb42924dad8692 0x36144ef87608a4b 0x1c44417870d058a)) (q (w 0x3400b85b10b6a 0x311c401472d8026 0x183c1f682c50916 0x36be2e58d9d0c22) (w 0xde43258453197d 0x18dc5038b8f06de 0x36bc3938b4d1b52 0x1ddc48d89290ec6))) (q (q (w 0x18d438887710ede 0x5c3968da11b5a 0x20a440a8013001a 0xdd44b18bf28e5b) (w 0x91c19382b10e6e 0x200c31b80811346 0x1c4468785ad169a 0x4c00680171b5a)) (q (w 0x1cb42cd81d903ae 0x4c00680170e26 0x1cb62f08833104e 0x19422ccc4090b31) (w 0x201a4b1c4c309e6 0x1c44417870d17b6 0x20cc2c885b10b6a 0x1c4c0ec88270e5a)))))) (q (q (q (q (q (w 0x1cb6009800d002e 0x27c40185b70e4d 0xc24316871103c6 0x5c06887650606) (w 0x201a5a6c013001a 0x1c9c2db870d03c6 0xfb42b6809f0af6 0x193427984c30e22)) (q (w 0x166c009800d002e 0x2ed41208650997f 0x200c2db882f0b96 0x18b43b2871105d2) (w 0x1cf448d8b4d197e 0x36b43bd87710d26 0x20cc396859b0c6a 0x4c00680170e26))) (q (q (w 0x18b41748764969b 0x204279870d0c9a 0x36b426284750986 0x246c3bd86930e22) (w 0x15fc68586350ee2 0x4c419872d0e26 0x5c265fc00d002e 0x69c3e0881f0a0e)) (q (w 0x1da422f81930342 0x91c15882e50eda 0xd8417488030102 0x9840ec82550eca) (w 0x1c9c3bd86931b5a 0x32fc1f68b170b96 0x1c4c31a87710e7a 0x20cc396857f1a16)))) (q (q (q (w 0x3400b81d70e22 0xc9c4d143618026 0x78c17a88030e6e 0x268e009800d002e) (w 0xfb42bd8361100e 0x18d43b8873d197e 0x15fc3888d0b0ada 0x4c00680170e5a)) (q (w 0x268c1844361969a 0x18d43bd86930606 0x36b43b287111a16 0x15fc5a6836101a2) (w 0x5c38988330e5a 0x258a1b0c013001a 0x1b2a2bac3ed0aea 0x31425d800707fa))) (q (q (w 0x20a440a864309ca 0x1f821fec9b10ada 0x91c49382b10dba 0x1c9c50385b70e36) (w 0x2ed404085d507fa 0x7a42ba88031b3a 0x75c17a89f90b8a 0x1be46d6882903b2)) (q (w 0x246c39e877b0d26 0x18d43b789b10ee2 0x5c006872f0b3e 0x9c65e43fd8026) (w 0x27fc174828d1032 0x136438683b307f2 0x112c0828da706d2 0x20540ec83fd0e6e))))) (q (q (q (q (w 0x1a4c37c8dad1052 0x1dc448d873d0ef6 0x167c31a876f1362 0x4c00b800d0e5e) (w 0x78c6d3880287fb 0x5c44f83090e6e 0xff225dc013001a 0x1dec34984bb01a2)) (q (w 0x343978dad0c6a 0x20cc2cf8013002e 0x5c00687130e5a 0xff640388230026) (w 0x12ee29c853f0885 0x25da0a6c5090299 0x2084188446f88de 0x1ab434081ed040e))) (q (q (w 0x139641488150d86 0x13621b0c36107f9 0x15fc68543fd883a 0x190e61b801a883b) (w 0x2fec57a80d309c9 0xd5427c8c3313f2 0x139648d82f50c82 0x5c06880e10c85)) (q (w 0x6a321c013001a 0x6ec2f3881f09ca 0x204521882f160e 0x2bfc40183291aaa) (w 0x3400b87110ada 0x1b9c20e83610026 0x26c4321873d0d26 0x1dec3b8876f0d26)))) (q (q (q (w 0x20cc17a841d0c6a 0x141424b844289cb 0x190e2b2856909fe 0x110c361c50514f1) (w 0x19cc32185330a52 0x141433a89708c87 0x205629087188dbb 0x21344c083690fc2)) (q (w 0x22bc41b825508e2 0xc94497881b1066 0x5c009873706c2 0x201c272841d001a) (w 0x19cc2978568883b 0x20862e58cd489cb 0x1cfa414c325125d 0xdfc5a0484d86aa))) (q (q (w 0x1f042858d52915f 0x1cfc30283550976 0x1d9438687110906 0x209c01085990e2e) (w 0x13741b0841d0e5e 0x3400b82550c12 0x20cc130825b0026 0x1c5c25d8c2a925f)) (q (w 0x1cbc41383f10b32 0x3400b84dd083a 0x1824497825b0026 0xfb42798d528977) (w 0x16bc0f1877d1582 0x107441380210e1a 0x34130825506c2 0x1cf42e580170026))))))) (q (q (q (q (q (q (w 0x1b4463386d68043 0x141c261426185ea 0x24be0db8a5a8b33 0x149c4b1c4ff0ac9) (w 0x296e2e58d9c9347 0x18dc1ba8a1917e5 0x209c5368ab69433 0x764304859b0b46)) (q (w 0x27c411425b84b6 0x18dc31a87711236 0x29b612d8833106e 0x18d43b880211045) (w 0x96c53683550f82 0x5c00988330eca 0x13fc2214021801a 0x71c321425b8a0a))) (q (q (w 0xd8425d8643903e 0x31743f040218042 0x2b3225dc95f0a1e 0x178c6d447c18a62) (w 0x846cc48238b46 0x1b9c5d3876494db 0x41439b89610f32 0x14bc38d84d901ce)) (q (w 0xfac38a8a6d0a1e 0xfac26c4a6d8042 0x67c3f68a798042 0x10e421f8a6d0d66) (w 0x29b626280210866 0x2ade01083eb1781 0x2b3617a834916f5 0x1cdc26c80e70eca)))) (q (q (q (w 0x8453683eb156e 0x150c6cc4a6d8e2a 0x2adc39b83730fc2 0x1ce255bca6d0042) (w 0xfac2cd85a30b2a 0x1fb426c4b418042 0x2adc38d8a6d06f6 0x29b6262802107d6)) (q (w 0x4143f683870e6d 0x29e653c8ab7898a 0x16542c782a90c09 0x16962d28cdc8c0b) (w 0x166c2d186050e71 0x8421c83eb0c12 0x1c6438a4b4d8ca6 0x134c53c8b4d0a1e))) (q (q (w 0x1da253cc02107d6 0xfa424584911a96 0x1c525a6c02107d6 0x13cc6a9801b09f2) (w 0x194417f8d189857 0xca42e58ac10e1a 0x1c5403e81310e22 0x67462a876901c2)) (q (w 0x2d042aa81930332 0x246c39a831103f2 0x1dec3b887790dce 0x1f842878a6d15ae) (w 0xbd40738b4d0a86 0xfac26c81050e6e 0x14bc3598c2b0eca 0x10cc21c8a790e36))))) (q (q (q (q (w 0x67601083e9087e 0x108c213807d0965 0x18240ce86350b36 0x1c6c29783eb07d2) (w 0x84219843914f2 0x841f584d3033b 0x1f860688a8085ff 0x172c0f18d191582)) (q (w 0x16bc34f87710e22 0x29b638a802107d2 0x29041a981e716a9 0x18e427d803e94f3) (w 0x27c328860f03ce 0x246c3b18bcf0d76 0x172c3b887770e7a 0x16d439c863506aa))) (q (q (w 0x1094213801b0916 0x1c542d480811aa6 0xfac1f483df0e22 0xfe536870d0042) (w 0xd541efc7730ca1 0x29b627985070036 0x172c53684dd0d65 0x2d4c38887150b52)) (q (w 0x10cc21c843f05fe 0xfe3b2803f0042 0x25da17fc27d14dd 0x13dc1a183571972) (w 0xc9c602434389f6 0x14d40d9815094db 0x2a062968c2294df 0x265a4a3c1c7128d)))) (q (q (q (w 0x17a45c74ad78336 0xd5c32540b5816a 0x27a2f4c6c91956 0x18dc60887290686) (w 0x24a43b8891b0b96 0xd0e3bb87630ede 0x2d0607b81010e5d 0x2d3603580750e5d)) (q (w 0x15b42498b0b0761 0x1dbc4d8877b0df2 0x19bc2838ccc8763 0x2de4007803e9617) (w 0x128419b801916ab 0x1a60348d26980b 0x263c48d8a3505d1 0x29160d38a44946b))) (q (q (w 0x2ea64c7891b1751 0x30ae161819b0775 0x30de24f84a915b9 0x161c11583ff00c9) (w 0x23f44298d03158a 0x742032c8f3117a 0x74612982750502 0x345a1ffc201145d)) (q (w 0x36c6ae4ac58072 0x2de0d78129016e 0x2832633c53b09ad 0x115c2594a0d8692) (w 0x32f61628da49973 0x33040978cb50255 0x38c0178130996b 0x283265ac1b3196a)))))) (q (q (q (q (q (w 0x32fe442898305ea 0x94c12b827d1511 0x33361608a849513 0x2b7266ac62d013d) (w 0x2ab45984cdd8a76 0x2cc6482890311d2 0x18d42cd87211559 0x13cc5d487711a17)) (q (w 0x76c0178039158a 0x142c281800e9a1f 0x6ec0a981689a2f 0xd243ee889b0a06) (w 0x18d43b88ba906aa 0x7c412b827d120a 0x2b1401b84f310da 0xa9c0ed80ff158e))) (q (q (w 0x103c52f415395c6 0x141427f800e82d3 0x163418b440f958a 0x19e45ed844b1206) (w 0x6040d8889b0656 0x11f456e854908ae 0x136426b890509d6 0x214c094812d158a)) (q (w 0xa044368037005e 0x7d40f8825304ea 0xbe0a988e90a9a 0x23740fa8931081d) (w 0x135a017c153005e 0x341431a41538a4e 0x13ac26b418192ba 0x1cf43b8818083e3)))) (q (q (q (w 0x23cc682856d0af6 0xfb447481db12ba 0x60401c8ac68303 0xc5e2b686fe8303) (w 0x240c4828c030af9 0x109c11888e08897 0x8c62cd8d050812 0x74412583290cf1)) (q (w 0x7460fc81f704ea 0x1c0c5d484e90fb9 0xfbc43684f30a06 0xa540e8801d158a) (w 0x15e42c3893708a2 0x1dbc39e89b10af6 0x15b448286350ee2 0x102425188f315ba))) (q (q (w 0x10ac39083f90806 0x23f42db8081084e 0x60411888e903b6 0x11dc30241d1805e) (w 0x102438b85b51602 0x240c5d6890489d3 0x76c0e884e911e6 0xbc0c0823111d2)) (q (w 0x6062828cc8805f 0x29ec0c089a315b9 0x8c66b4870683a3 0x301a274c5071525) (w 0xe4595881301b6 0xda4481829d163a 0x20dc1dd83b50592 0x35b43dd8885064e))))) (q (q (q (q (w 0x344184886c853b 0xe4685458d83b6 0x26942c6812d137e 0xa7437a86f7131e) (w 0xa760408885064e 0x1ffc2c6ccbf10d9 0x1816185890503b6 0x1c6c598879f1a09)) (q (w 0x1e343a5863501b6 0x1a4c66081790ee2 0x27e468786d7131e 0xa7430281b310da) (w 0xd3c0ed84dd11ba 0xa7601788cf120a 0x240c66f82c50ed9 0x1f405f460590a6))) (q (q (w 0xac416187bb038a 0x12ac57182a70eda 0x2372302c60510a6 0xd3c30288e189ba) (w 0xbc467829d120a 0xb0c5718ca0853b 0x1eec040806110a6 0x32fa302c1db00fa)) (q (w 0x3343ff8c07064e 0x9f413f816f027a 0x3840ed886d03ee 0x5be28388e0827b) (w 0x4f64678905027a 0x163213fc16f119d 0x137446e8c9f1026 0x20dc6a98be30ffe)))) (q (q (q (w 0x1c6c13f80e1120a 0x181446781db027a 0xd2468788e0827b 0x233c482813d10da) (w 0x4f614e87dd005e 0x141c27481bd05fd 0x9fe07084dd11ba 0x233c14e87dd027a)) (q (w 0x9fc467413d805e 0xcc04d427f805e 0x29405e80b904ea 0x141427f8add186e) (w 0x7cc0508b90853b 0x4a406d871b054e 0x1f414e8ac51982 0x6943dd87ff11ba))) (q (q (w 0x9fc3ee81a1032e 0x2da0f9c13d0326 0x2b1411c8cc1192a 0x237403d829d196a) (w 0x65c0d287bb0ffe 0x2de0c987dd0342 0x1fc3ff819b0f75 0x8f411782391982)) (q (w 0x1374098812911ba 0x1fe05b80e10326 0x8be0b58a3702e1 0xeb403f803303de) (w 0x5bc05b80e10326 0x32d43ff4033816e 0x1eec0d3819b11ba 0x7cc019823b00f6)))))))) (q (q (q (q (q (q (q (w 0xce01788cf027a 0x8c201bc0371009 0x1fe1948885137e 0xc2c0fb82751511) (w 0x71c65a803700fe 0x2384019889b0652 0x233a019c02f119e 0x343a017c02f11c2)) (q (w 0x2b1428387dd06aa 0xbc436890503ea 0xc94456402f8066 0x1dec3498c33110a) (w 0x2b4c56e4033838e 0x12ac4b884ff097e 0x240c33a818100da 0x1f741aa80330d3e))) (q (q (w 0x21b406d80e10e36 0x71c482885301a2 0xde69983108067 0x39c4df82f50402) (w 0x804077803680ff 0x23cc03f871f05ea 0x120c3ff88fb0b62 0x2f4c27f8add174a)) (q (w 0x19d40c084ab12e2 0x153434f890311d2 0xde0e383ad10a6 0x23a203fc9bf0e3d) (w 0x153403f82f505d2 0x78c225407f90a6 0x130c66f83ed11d2 0x2de42985071442)))) (q (q (q (w 0xdc3bd869300fd 0x241405b87dd06aa 0xce4368033075a 0xde1a781a10775) (w 0xb0c0d08ae31155 0x2b8c31a407f90a6 0x28d4120877e816f 0xd244748ae3027b)) (q (w 0x1dc4482885310da 0x5be019889b016e 0xecc0328369166d 0xbe444289bf0566) (w 0x202c0f0862f05ee 0xc0c619803d00fe 0xd2438d87dd0612 0x21b406d80e10b76))) (q (q (w 0x1a4c4d8816f01a2 0x1dec3b786f90d7a 0x2414019889b016e 0xce42988bd11fa) (w 0x23a457181d5074d 0x34443680e10fba 0x4f43b8406590a6 0x214c4748ae30c6a)) (q (w 0x194436890500ff 0x1941a4886c80cb 0xc946274065920a 0x4f633a81d0816f) (w 0x5be429873f11d1 0x130c5e883f115b9 0x384283823f02a6 0x21b40b783550fba))))) (q (q (q (q (w 0x71c482813d1206 0x233c56380651136 0x78c18b40338066 0x1e2466a830680cb) (w 0x2f3c3a181790d26 0x10241df413d8b96 0x7466258a7082df 0x20460389e71ab5)) (q (w 0x7565ab810503a2 0x26340e5849919b9 0x102c62c80e119e2 0x2b1c38d87a9180e) (w 0x7ce04089e70b6e 0x241fa8c0f1989 0x93417182e503e6 0x7542db80810492))) (q (q (w 0x1f741aa807e83e7 0x4c44368167120a 0x38c64280770076 0x264c38d416787ea) (w 0x8a2118cac713ce 0x21b447481e31816 0x340c100823100c2 0x59c563895d11e6)) (q (w 0x75444281f310a6 0x153401784dd119e 0x75607087dc82cf 0x2574563812118dd) (w 0x1a0a090c4090b62 0x24141a086351686 0x7413089f904e6 0x142c3ee41f383c6)))) (q (q (q (w 0x2414508807f06aa 0x20dc26181f109b2 0x26c436d407f958e 0x27fc41887430e76) (w 0x2b8c0f9807f07da 0x35cc0f1822311fa 0x233c09088f30ada 0x1fe474816709ba)) (q (w 0x1b5c130867f11d9 0x16840688c7d00ca 0x484479820100fe 0x78c26e88cf02ce) (w 0x2412032c2f511d2 0x80c697807f8692 0x27fc5a3881908a2 0x1dbc349873d1362))) (q (q (w 0xfe431a877b0ee2 0x226c47984d915c6 0x22141928121020a 0x59c11181e300ca) (w 0x19647484dd119e 0x15e45c0802715f5 0x7c64fc89730af6 0x109c1fa8ac709b1)) (q (w 0xb945b0876c83e7 0x160c2f0861f0562 0x2ca42e481f307f2 0x34448286790aea) (w 0x2e540f8807f113e 0x1a4c39e891b1362 0x1dec3b8876f0dce 0x167c2b682f50c6a)))))) (q (q (q (q (q (w 0x20444d88f3110a 0x23f41948121064e 0x137446781670a9a 0x19442985b711d2) (w 0x18a4614406590da 0x486070859880ff 0x196a0b3c5070ac5 0x24a4387896108e6)) (q (w 0x1bcc01280d3008a 0x28345078b7b09f6 0xbd44f18b71076a 0x7c61a783750c6e) (w 0x2c520f9c19b1831 0x177466542318cde 0x14140e389708473 0x57c1d88cac8477))) (q (q (w 0x30f437c86a70696 0x15b43bd87c5156a 0x20c06881650fca 0x64c29b88610c6a) (w 0x25c44a284650986 0x20e442b850507e2 0x2164610823b10d6 0x166c2f0844510ca)) (q (w 0x188c2fa88630c4e 0x3e426c4083894e 0x10c421d850c82cb 0x2844201800e8477) (w 0x11dc22b8b2e847b 0x127c597424189d6 0x1dc094427f8952 0x24ac51f40df81be)))) (q (q (q (w 0x199a14ec637121a 0x141459742a38546 0xbde1618ad6854f 0xbe608180f90ec9) (w 0x24fa17fcd1f006d 0xc1e03b849b0902 0x2cba18bcb630de5 0x35221d8c49d094e)) (q (w 0xb1c3d1444b8b96 0x122c27f861304fe 0x1c2428785690aca 0x1dbc4948869117e) (w 0x169c31a87770ec6 0x2e3a228c86b10c6 0x18742f0886b0f1e 0x169c31a876f1252))) (q (q (w 0x26dc60844819072 0x114425584810b92 0x18d43b8891b038e 0x21ac43188390b4e) (w 0x21aa240cd4708a3 0x11ec057449b9b52 0x1f940c6818b00a6 0xcd43ae850f0a42)) (q (w 0xac416782e112d6 0x122c40383db07ae 0xcd611186a4831b 0x1e4c48d89b70c99) (w 0xce42b4850f171e 0xda419a83d7031a 0x21a445f8d110936 0x114443586370902))))) (q (q (q (q (w 0xb5c0fb418d838e 0x1d9402c824b0492 0x2664652812f1946 0xcd42a683ad0102) (w 0x1a7c225886080b3 0x19d443480591072 0x166431886b031a 0x17a465584fd0c91)) (q (w 0x149439583890702 0x63631b842f0d96 0xcd630e82d50c0d 0x173c54c8269179d) (w 0xa742798c84885f 0x4143f288550a32 0x145a225c0ff05f2 0x307c2b4445185f6))) (q (q (w 0x6ec55f8cd28903 0x13a62998b2e8937 0x189a27ec4eb0a0a 0x1745094335866a) (w 0x33e2292c58f0b22 0xd74090850701c2 0x16360cd87848af7 0x163e3e28ab511ad)) (q (w 0x2dba1dbc3b71215 0x321417c45998102 0x25742cc82410b77 0x2aac6838ce50e2e) (w 0x173e6d184d68b33 0x130a2f4c7731821 0x125c5974605883e 0x217a309c45709fe)))) (q (q (q (w 0x2174309867989ba 0x125c33c467f8b32 0x1c5c42e8457165e 0x13fc33c46a58482) (w 0x90438b885d0d4a 0x21b422588608d4b 0x126456a84d510d2 0x9044038b2f047a)) (q (w 0x30f2225c86b08ae 0xf0c4ba866d0bc2 0x38c1d681c30262 0x2e2417c83f90cf6) (w 0x1d7c43685cf1732 0x1f443085cb0ada 0x13cc24588690966 0x19fc43584570482))) (q (q (w 0xf0e21d86a510c6 0x178469a8c3d1071 0x19c412986650442 0x1b2e431880713a2) (w 0x1cc236dcab51351 0x215c365886d0a32 0x1f94430856d0db6 0x2ef442a886301fe)) (q (w 0x135c20583f90f8a 0x19fc12084f30916 0x12bc3d181a30d4a 0x1f142a6886b0786) (w 0x2174269844b0a06 0x217a0d1c24109ba 0x196a0d1c1a30c26 0x172c430424186ea))))))) (q (q (q (q (q (q (w 0x112e26e885c8787 0x2762309c2c90b19 0x24ec5e344918922 0x1a962db8c468cff) (w 0x3052023c047172d 0xfe42c146cb81fe 0x1c7e03684248e1f 0x2572395c91f0481)) (q (w 0x36c3b247318222 0x1d766a8865c8e77 0x1d7e2b481a30ac9 0x31627380c518a1) (w 0x8f2273c10b063d 0x59426b80cf09de 0x130c1f888070b76 0x1e260a9823c8f0b))) (q (q (w 0x1c623c7c0e31505 0x1dc17c480b86f6 0x161c1fc8164906f 0x21843b7856d1362) (w 0x1d9443182010c6a 0x20403b895d1072 0x21542cc8837184e 0x215c161858e917b)) (q (w 0x29c411e83250a16 0x22f45de8a6509d6 0x21ac41c80db0f0a 0x20403b895d0eca) (w 0x16644038c271b2a 0x1b6c3e24785906e 0x22f6339875e906f 0x238610081750b0d)))) (q (q (q (w 0x7aa476c5990c69 0x19442f3863b1966 0x246c56089b1147e 0x23b43b8876f0e7a) (w 0x20e435288690b96 0x1024431856d11c2 0x68c430842507f2 0x16ec1fa886b09e6)) (q (w 0x41400e88550b32 0x7ae3c2886505f2 0x32cc2798237147d 0x246c39e85750986) (w 0x309c0ce423787da 0x7ac26b80e301b6 0x2c5c11b8bce833b 0x17940ce886b0b96))) (q (q (w 0x11142cc886510b2 0x15b439e81eb0b9e 0x2c144be87c4833b 0x1924139869915ea) (w 0x1b1431c84f50c9a 0x219442c85f30eaa 0x15542798296846f 0x4a40c9823708da)) (q (w 0x1cd43b8891b088a 0x309c3b242378ef2 0x8dc139c0e301b6 0x206414a819d10d6) (w 0x173c2cc8785126e 0x143c54b885f0ca6 0x7ac26c83f909ae 0x360c3b789b10ee2))))) (q (q (q (q (w 0x18d443081eb09b2 0x242c435419d8b32 0x21b41c3876f1252 0x4a211bc855033a) (w 0x258442b81b104e6 0x143c11b87e510d6 0x24a442a81eb0f0a 0x67443686350ede)) (q (w 0x3844d742378b32 0x7ac11b84d684e7 0x143c2cc880a846f 0x4b4071897885f3) (w 0x201c42b832513ce 0x16ee0f584d90f0a 0x261217cc2f910d9 0x32722e7c7c5130e))) (q (q (w 0x1f942e7834f09f2 0x16ec2cc878505f2 0x8dc5de81eb10d6 0x22c217cc19d10da) (w 0x1f943e28ab5032e 0xbe442f895f04e6 0x1e1411b886b0b76 0x674436859903d6)) (q (w 0x7ae0fc8818833b 0x2c6a11bc503199d 0x6fc2b142f98ce2 0xaae15580b08b33) (w 0x2ca2153c4ff054d 0x17a2ddc73d1236 0x24d202fc06d081a 0x11c35745e581fe)))) (q (q (q (w 0x26c432686510c52 0x34c37386931236 0x227c3bd87710ede 0xd5417a85a30c6a) (w 0x1a625280688c93 0x4fc1908055030d 0xddc1b6868480ab 0x61e206846a827f)) (q (w 0x20ba235c03f0e4d 0x2a6c3d346a58042 0xc941cb83d28d5f 0x1ebc0cd87f08e4f) (w 0xf941f387668f0b 0x17c43aa86c50d32 0xa3c306845304da 0x2e74577847309c6))) (q (q (w 0x196c1d98635140e 0x1bd43b8878d0cba 0x1b444c786931252 0x27ba1f3c3490c6e) (w 0xa3c305847309c6 0x1be41d9865d0cb6 0x2bbc3b789290ef6 0x281c31b8b9d08a6)) (q (w 0xa3e3b8891b0692 0x2ce406d8149019d 0x17c61fa83f107d2 0x182e06d80e30871) (w 0x183627f85051671 0x1834362c4dd1089 0x1b4c61647678986 0x1f8c4c487c30252)))))) (q (q (q (q (q (w 0x17c43b347a79166 0x235a2f8c8b30fc6 0xd3c3d08d1f177e 0x1f8c45987a7182a) (w 0x17a3b3c84f10a2 0x1f8c5188767014e 0x20e41a48d9c80bf 0xfb44238bbf0b96)) (q (w 0x20843bb40a7909e 0x122c2cd8635108e 0x347c0538425084e 0x1e7c36240a7909e) (w 0x103468a806d014e 0x17c44ae884310a2 0x1f8c4ae884300be 0x270a02fc3ad06c2))) (q (q (w 0x13743ac40a7864e 0x33c0bd831c8f4f 0xefc3d3417b81b6 0x11ac405c3eb07d2) (w 0xd2445348219afe 0x5ec1b487e519f6 0x36c095831d0326 0x5ec546882082f7)) (q (w 0x10b4453417b8446 0x137466d48218432 0x16b467888e50956 0x88c410859b0b5e) (w 0x12ac4684821881a 0x16bc2d68cf111ca 0xeca470c40d0b36 0x61c2d88a9b085a)))) (q (q (q (w 0x238431a877b0df2 0x38410c8d151aee 0x238603681930252 0x1dec34983a70fe5) (w 0x1f9467d87bd0c6a 0x4a406880e111c2 0x1b411188210326 0xd242e787e49043)) (q (w 0x1b441085cf869e 0x2b8c1d28a689043 0xfc400c48e1940e 0x238427984c3137a) (w 0x1c4406d871119b6 0x6cc47084f3190a 0x2386672834919b6 0x2384476c1b30d7d))) (q (q (w 0x18d426e85ad19b6 0x1bd437b891b134a 0x1dc3b446f78446 0x3843698129182a) (w 0x1b4c03b87648ed3 0x173e1a48ab50b9e 0x1d641f483bf08d5 0x4a40d3807707d6)) (q (w 0x64c07086d30ed2 0x16b40f18ca091c3 0xb0c0d087d30f8a 0x28d40ae83a6923f) (w 0x1dc41d786f70d26 0x18d465084ab0ef6 0x2f6c2d681e30f6e 0x1ebc3d88d950f36))))) (q (q (q (q (w 0x18403e8d77123e 0x69454f86b282bb 0xfac219843f08d6 0x36c071860b0036) (w 0x64c470815d0252 0x11ac2d8842682bb 0x2b8a1d7c3eb07d2 0xda41d288a713ca)) (q (w 0x13b45a880af0322 0x16c42158d6b09d6 0x38c60a83f50446 0x2be64284f301fa) (w 0x2a6c3b684dd1a01 0x6cc60a8223015e 0x2be07e80e30252 0x321409481b30476))) (q (q (w 0x3f40b985cf01c6 0x2a6c545876c8323 0xfc4251842a8f37 0x16c45f0801911c3) (w 0x33c60a81490f36 0x173c0c883af01b6 0xeb41b080fd02e6 0x31dc6c78ca08323)) (q (w 0xeea48fc22310ba 0xd842e7815d0dee 0x247c0b980fd075a 0x118414382b105e2) (w 0xfc4261846308ae 0x1b40308c1512ba 0x4a403b822303ea 0x51c13286d306c6)))) (q (q (q (w 0xd8407e8217019e 0xb0c46b4147875a 0x88c3e78d8f0f5a 0x51c5f0801883eb) (w 0x5740c8879b024a 0x30540a481f502f6 0x36c06786d30b9e 0x3f44ae81730022)) (q (w 0x109a008c3ad06c2 0xfd403b80af080a 0x443cd85b11016 0x5cc41085cf02ba) (w 0x2be1d6836101fa 0x1f40d787690321 0x173c0ae80af0166 0xd8407e81731042))) (q (q (w 0x6a40fa40af875a 0x38c03b8c150252 0x1cba059c85d0692 0x232c2d880b3030e) (w 0x2bc42e88c317b6 0x4600880fd12ba 0x8642f88be10ecd 0x44053805f1086)) (q (w 0xd8407e817312ba 0x2c7c4134011875a 0x86010882f083a 0x8440d84dd0c85) (w 0x324418840218722 0x306c336405f861e 0x9b432540af8c52 0x2e3a059c34d0766))))))))) (q (q (q (q (q (q (q (q (w 0x265a092c90b0532 0x3f46914147832e 0x57667f8ce88293 0x2d020bdc6710a89) (w 0x95c1694187820a 0x6be2828d428323 0x13920fac6751a8d 0x6c40a44217838e)) (q (w 0x9b60818ab68293 0x10a05bc101016d 0x110c573404385ea 0x7060e0857a850f) (w 0x1712169c5a115fd 0x16a41a142f18b42 0x21e0ca80868687 0x2fc05c82a10161))) (q (q (w 0xe43908aaa832b 0x166c053895914e6 0x167c3f940398102 0x167c47342a18fea) (w 0x117c117434d91e2 0xe460e38bd286c7 0x16f46c0445f8cea 0x15163378d3e89cb)) (q (w 0x71c22f84eb12e1 0x841b0839e8af7 0x117622e88fa873f 0x1222118ca090461) (w 0xd5c36045c5893a 0x1db21abcc110196 0x19bc4dc45cf8b4e 0xfac5e087368be3)))) (q (q (q (w 0x23444ff88d28c87 0xc5e18b87de8da7 0x25604a85dd08c9 0x89a232c637147d) (w 0x40c3ac42279606 0xcb418746f781f2 0x24c034432f865e 0x8c00f86fe80d3)) (q (w 0x1adc4fc822904c2 0x78c2b682f50402 0x8e2978c22803f 0x1efc2b1849d0ced) (w 0x24a455e86208127 0x24f4379859b0b92 0x98631b83b5114e 0x305a310c52b12c5))) (q (q (w 0x141c5f246ff838a 0x1da62838c2e8ecf 0xbce17985e111f5 0x1c823a4c7490085) (w 0x141c5eb445b88b6 0x1b9c4d889148f37 0x13c23efc77b0ede 0x74a280c1410a02)) (q (w 0x30720e9c635134e 0xca41ed480b80f2 0x2e546b2482185c6 0xa8e1cb82a2905f) (w 0x235e44180f70ca9 0x24564fc8d2b12e5 0x247e08180f90e29 0x21c24acc1930ed9))))) (q (q (q (q (w 0xe1c49048718206 0x257e20384289243 0x258e2cf856d1619 0x17c2225c19d0895) (w 0x112c42f45f18956 0x18124bec5f112d7 0x2a140e949858346 0x19bc338885f10ae)) (q (w 0x219426682f30d0e 0x7940ef817510b2 0xc2c5c188631062 0x2cec0f941d39072) (w 0x18d43bd86f90d7a 0x1f9422088570586 0x74c42a897d1576 0xfb41f884210836))) (q (q (w 0x1840ce885d0986 0x218406088391b2a 0x36c4c2808119ca 0x74e03b806d0eca) (w 0xb0c2c785070cf1 0x215455d844110ae 0x36540ce885d10d6 0x20403b8ce51072)) (q (w 0x7e45a742f383a6 0x184657822b10c6 0x19e427e845e8457 0x67442e82c310ae) (w 0x1084605822a8843 0x20e467281d305e6 0x4c20e9c0811b2a 0x295c25a422b81c2)))) (q (q (q (w 0x49432785d51392 0x21b431b8c11171e 0x1c7457a84670a66 0x1f1427982a70a1e) (w 0x28844b8875f0dba 0x19d40ce885d038e 0x166c435885910ca 0x218c2b685b71072)) (q (w 0x1dc448d89a50b62 0x2172092c76f1252 0x33d43af42f3833a 0x173a210c66f0302) (w 0x20e443184b58586 0xfc42158b1d0b62 0x2cbc4358ab503a6 0x64c2ad85290a66))) (q (q (w 0x7143d18999037a 0x19bc5f741d390be 0x22f22adcd07099b 0x163e42f88571332) (w 0x1dcc1e1c3c30ca1 0x1d7c337886909e6 0x19bc4a245cf90be 0x1e8c1648d928c9f)) (q (w 0x1d7c2b08193095a 0x22f616480368cf3 0x1be445e8cb10f45 0x98a4bec6350ef6) (w 0xcf619e836f18da 0x18dc2d5877313d5 0x264e0e189da930b 0x79431c863300fd)))))) (q (q (q (q (q (w 0x16ac5608a3f0ca2 0x1fe48d873d0b96 0x18e414c802b0af1 0x98c04f83b30c52) (w 0x3614236877b0df2 0x1d8c5308a29058a 0x1cf448d85cb0eee 0x158a015c5ab0ee2)) (q (w 0x261c0de89d509d2 0x1fc27986c109c2 0x217c514846d0916 0x1d8c6c28a610896) (w 0x1cf448d82c50eee 0xac55a834f0ee2 0x21642d585cb0c6a 0x15aa015c86b10ca))) (q (q (w 0x1c641bd87e5035a 0x25dc27a868910be 0x326c279848b1452 0x1d8c3e2846514c2) (w 0xd0c394873d1236 0xcf434f87710eee 0x21b433b8637130a 0x182442c88650056)) (q (w 0x21ac1d685cb0b56 0x1aac1ac402b858a 0x1f12131caf10686 0x216443283430ece) (w 0x21ac34f850f10be 0x304214cc2c70f46 0x163c2b1886d09e6 0x1fa19ec85f1332)))) (q (q (q (w 0x2194287833d0a9e 0x28a424585cb10b2 0x1cf4435891b0056 0x28a403f433d8b56) (w 0x1fe2d5873d1236 0x4840ef83ed0af9 0x326c35587c506b2 0x24444368af10686)) (q (w 0x217c4cc807f09e6 0x11b4245833d0896 0x24a43b18d850c2a 0x1dbc3bb873d1236) (w 0x2164432869f0ee2 0xac42b85cb0b56 0x3ac188407f90d6 0xce439387b510aa))) (q (q (w 0x794112886d0c76 0x304451f87f90ca2 0x16ac42c88651582 0x1e8c0e182b10b96) (w 0x1dec373807f058e 0x217434f87711236 0x21ac0158857033a 0x251c294827e81d7)) (q (w 0x98a0efc1c31222 0x217c0ef886d0532 0x24a407584f30896 0x1a7c3b8876f1236) (w 0xadc15f87a30386 0xac42b807f058e 0xae435885910ca 0x29fc651805b08d5))))) (q (q (q (q (w 0xac430407f825e 0x77e1fb84c281d7 0xc8402a821504c9 0x1562a5810d073a) (w 0x2df2086c2ad0d71 0x17ec47d407980f2 0xdd461f41e58862 0x896301866c842b)) (q (w 0x25c2131c1ef110d 0x1d9213fc675036e 0x1d0418c80db0432 0xc9407e8395194e) (w 0x2aec3c78bca8433 0xb743268d2909e6 0x19d447f83db0672 0x215c4cc8369064a))) (q (q (w 0x217c4038aa51552 0x67442e886d0c6e 0xab62798c9c8533 0x6cc10c801110ad) (w 0xac43482990fca 0x24a43b8891b10c2 0x88c67286350ede 0x866225885f10d6)) (q (w 0x844185898b1931 0x20e214cc2191072 0x27215bc219014e 0x1aa439e891b051a) (w 0x2ad43cc8793076e 0x6f4552837b0f8a 0x14843d188570326 0x218437f8b070262)))) (q (q (q (w 0x7403a80e30fca 0xadc0738abb01fa 0x217c14c885d10d6 0x21b442c88650896) (w 0xc2c10c898b1072 0x27401c896a813b 0xe610c8839100e 0x270c68682631575)) (q (w 0x262c1088039100e 0x19aa04ec2230616 0x217c337842103a6 0xac43485f50896) (w 0x218401c809d1072 0xac58f88688433 0x5c2131c83910c2 0x64c2838091130e))) (q (q (w 0x1e8c19c834f156a 0x1be40f983b30772 0x246162869f0ef6 0x1be416f81f30f45) (w 0x18d42ee877b0106 0x9ec299859b165e 0x151433783b1099a 0x217404888690bea)) (q (w 0x20e4131896b10d6 0xe7c1d288570fca 0x27410c8369072e 0x6b43af40398072) (w 0x2ad415686788107 0x294a048c86b0106 0x218c048850f1276 0x3444434886b0c6e))))))) (q (q (q (q (q (q (w 0x2461d686530cee 0x2443f2837b1029 0x2174688844b10be 0x18d2048c19d10d6) (w 0x86601c809d9a0e 0x2a52131c0391a0d 0xa363b789b1168a 0x218214cc4f31b55)) (q (w 0x196c1b48263051a 0x218c10c876f1252 0xa3643586370072 0x6cc0b382990ac5) (w 0x2a943f2890b0a1e 0xa660ce885d10d6 0x13ec5ae822d10c1 0x1f1455a8a0709ee))) (q (q (w 0x21ac31b885910ca 0x1a404a8054845b 0x2fe43b2871d07e2 0x6b45eb81670d7e) (w 0x195c1168507020e 0x17b4255829906d2 0x2a943f2828d0bde 0x1dc43b7891b1252)) (q (w 0x194c43188070432 0x2440ce886b10ba 0x156225885f0072 0x272034c4ab0ac5) (w 0x1f945528795134a 0x21ac42e803901fa 0x20e202ac055033a 0x2ad441685b7096a)))) (q (q (q (w 0x64c0de87a3054e 0x19bc210880d0c9e 0x22f43d1409190d6 0x173c3c681c50df2) (w 0x2563e28ab50786 0x301c06d8a6d0ec9 0x218401588391316 0x21a41858c851576)) (q (w 0x141c2998094813b 0x344404e84f3054e 0x154436803910d2 0x256435896b0a9a) (w 0x25421081d30121 0x154436803910c6 0xc6202ac96b0a9a 0x3f449983db043a))) (q (q (w 0x1082048c395064a 0x217c02a8857038e 0x49443040958896 0x18d404a886d00b2) (w 0x98c02a88570072 0xe6179844b10be 0xc8c02cc0eb1071 0xe4434805510ae)) (q (w 0x329455d87a8812b 0x218401588391332 0x112c42f805510ae 0xe604a803910d2) (w 0x334202ac6711041 0x10844b540958ce2 0x156c41b886a813b 0x6cc0e981bd0fca))))) (q (q (q (q (w 0x153401c8855013a 0x2ad418b40eb92d6 0x2174077852110d6 0x6cc0de87e5033a) (w 0xe44b588550326 0x49642b80eb10da 0x24a4485850f00d1 0x2dc41da84f30de6)) (q (w 0xe442a837512d6 0x74e55a80eb10da 0x614047873b0251 0xa9c35f8563165e) (w 0x28e405280a112d6 0x1e8c2588bdd00f6 0x74c0cb81a10fca 0x205a050c7c512d6))) (q (q (w 0x1e6426786e70c62 0x1c740738961096e 0x27543a583f90a1e 0x215425588b702ce) (w 0x261c075886d0072 0x5544b5819d10ba 0x215c092886b0142 0x49667286348143)) (q (w 0xdd44b584ab0531 0x246c494803910aa 0x28409287710ede 0x28642b80eb10da) (w 0x1e544d28cc70249 0x1b7442e871d14ee 0x1d7c01c8855033a 0x274436886b0cea)))) (q (q (q (w 0x153405083ad1332 0x350452a409d92d6 0x2864b58673128e 0x1e8a075ccf512d5) (w 0x277c2568761071a 0x21ac4308aab0b96 0x25ac245809d10d2 0x130c22a80a110ae)) (q (w 0x2aac4be41258346 0x21a405080eb10ae 0x261c0d1886b013a 0x25ac250896b024a) (w 0x49628385988143 0x7243af84fd1221 0x20da0c2c96b0ce6 0x25ac01c88550242))) (q (q (w 0x247467341a390d6 0x1f941f881a30b36 0x215c04e853701d6 0x3ae4b580a1030a) (w 0x173a0d1c09d1555 0x20dc4be87e5036a 0x4943e28ab50346 0x21540c2885701d6)) (q (w 0x21ac4b5854d0072 0x3ae050809d10d2 0x61629b81ad02cd 0x6d61b9819b1355) (w 0x6d43f2853713d9 0x1be445e87c50a0e 0xe442a86350ef6 0x274434886b12d6)))))) (q (q (q (q (q (w 0x3ae07587a30142 0x215c05081c71221 0x2864b581a301d6 0x28415385330b1d) (w 0x25ac2a681a301d6 0x10ec5c440a190da 0xfc4580805881d7 0x274434896b0942)) (q (w 0x20e44c38aec80b3 0x2164432802b0686 0xae050809d10d2 0x1f944b58059192d) (w 0x21543b7892914ee 0x21ac0ce885d0072 0x39c01540598142 0x18545928359065e))) (q (q (w 0xd0c27985630916 0x218457885cb147e 0x29dc3f281b700b2 0x1b9c48d89290ec6) (w 0x1dec3b8876f0eee 0x215442c88650c6a 0x215c43586370072 0x27443480a10bd6)) (q (w 0x2aac4b5819d10ba 0x174c1ab4059813a 0x21746348c650a3e 0x24a45c781b5833a) (w 0x1dbc1bf83851236 0x18d46d484490ee2 0x216443280590346 0x25ac2a6803910aa)))) (q (q (q (w 0x21ac31b809d10d2 0x21940da40598142 0x11244b5854d10b2 0x36a41c2837f0c6e) (w 0x24a45c787711236 0x21a468886350ede 0x2154050809d117e 0x21ac02c81b58072)) (q (w 0x2ad404187e480b3 0x24a442e8a1914ee 0x67428786f91236 0x1c643bd87710ede) (w 0xdd433b81a30c6a 0x21544358059075a 0x284329896b0072 0x2ad202cc09d10d2))) (q (q (w 0xeb450c86770ed2 0x1dec37c865312d6 0x1dbc49487711236 0x28401c88550c6a) (w 0x261a041c09d10d2 0x105c43084c30686 0x219420282a70ac6 0x27443480a110b2)) (q (w 0x215c0db896b00b2 0x217455487e50106 0x18d43b7892912d6 0x20e05087190a1e) (w 0x20a0d1c0ff0251 0xac4304083833a 0x10141538c851976 0x215c3f2805912d6))))) (q (q (q (q (w 0x18d40418375070e 0x2aac050803910aa 0x21aa015c86b013a 0x8f2015c02b036a) (w 0x1af411340398886 0x255a02cc1fb0dce 0xd5461940838a66 0xc943c883da813b)) (q (w 0x67629489468143 0x16c411841b589fe 0x12ac23f41d38956 0x8762278a1c8433) (w 0x1efc24189f50c39 0x2a0400a4227893a 0x3b41e6422d935a 0x283c5bd802501d2))) (q (q (w 0x3ec65b4231941a 0x14d43ab426382e6 0x140c51d428d8a56 0x22c1318c148533) (w 0x29c5df408b81c2 0x2da45a440a78112 0x242c32d847312ee 0xa9e2e5877c84c7)) (q (w 0x104a156c50503bd 0xbf422842b78206 0xb7e0368bc4857f 0xbce16f80f508d5) (w 0xbf66898ba316f1 0x15942b58527086d 0x14e407543179b1a 0xcf631b89dc865f)))) (q (q (q (w 0x14021abc355113d 0x2dfc68b43598a56 0x43c084846b17ae 0x814382829a8213) (w 0x43e1c282930bde 0x17bc1028ad90535 0x2392149c3850526 0x1d2c427815d003e)) (q (w 0x33fa00fc95d11de 0x34c444f806d1272 0x2574477801f01a2 0x7a14dc1b101fe) (w 0x6ec070892301ce 0x27dc3cc87d90dce 0x1fec1c385191232 0x240426e88cb0536))) (q (q (w 0x18d451a87708537 0x213c5df84f3070b 0x11ac4028c8511ca 0xe3607c81031a62) (w 0x22442784f90709 0x27543a587d911ca 0x14e4205823d1a62 0xe344ae84d709b2)) (q (w 0x213a1c2c9010d4a 0x18d43b88a351812 0x102c69888e50112 0x2c821cec95d09b2) (w 0x7e401d824304f2 0x1b9c5d4831103b6 0xe9617a877b0ee2 0xec62cd8c0f0111)))))))) (q (q (q (q (q (q (w 0x1dc41d28a35109d 0xfd464283b10c6a 0x40c08f846b11ca 0x39c08e811701f2) (w 0x6ec3ec84f9073a 0x47648083850386 0x47408fc4dd1195 0x130a08ec29b1206)) (q (w 0xa6e27986471a7a 0x1d7414c846716f1 0x23d448c85110ff6 0x2b544654385916a) (w 0x1c5c08f43a589ba 0x2f7c5bc816d09de 0x17541c28903074a 0x23bc14d8ac10c8a))) (q (q (w 0x1b1c36482f10eb6 0x1dbc02c89b11252 0x2efc0f186350ef6 0xd0419c82f511ea) (w 0x315c42789d506a6 0xd543ec81bb01c2 0x2ffc39e8901023a 0x38462b88e5177e)) (q (w 0x4741aa87d90376 0x1c7c235411d9202 0x31c21c2c8090812 0xbd449183110522) (w 0xec629c84d6874b 0x2c44250832f16f1 0xc5a10bc8d9042e 0x13fc5bc432f8a0a)))) (q (q (q (w 0xc5e2018317065e 0xf3c06f80d908d5 0x80431a87df01ce 0x1fc194884f02ba) (w 0x130a03fc8ef07f2 0x13fc2b184171a62 0xcbe20581c70a4e 0xd54698838d003d)) (q (w 0x1fec0ae8c5c803f 0x1fc28785310102 0x8f400f87d9029a 0x85c4818317065e) (w 0x1024201840b1202 0x7e46c81c70d4a 0x26f420b86bf16f1 0x384283812113aa))) (q (q (w 0x227c206808880ff 0x105c26180d11a62 0x1f641aa84ff0d7e 0x33fc3b9421780fe) (w 0x13cc4778c570c9a 0x26f453784050c16 0xc5e0e3807f0d4a 0x34c444f806d1521)) (q (w 0x14141f884c301a2 0x85c18b8b790942 0x1fec03f87d906aa 0x71c48186371082) (w 0x13fc4a3407f9202 0x2c443618d1305fa 0x71c00f88cb00fe 0x2efc44f401f91b2))))) (q (q (q (q (w 0x3ec3ec893906aa 0x34469880e100da 0x33407d846a80ff 0x1fc302812909e2) (w 0x134c465407f990a 0x240403f87fb1082 0x67448181c70ac6 0x2104480407f89fe)) (q (w 0x14ac29387fb1196 0x13fc0ce890300fe 0x2c4436182fc80ff 0xba4472421791b2) (w 0x315c3c6884f0d26 0x5441aa8d310c9a 0x14d427985070fb2 0x54648081c7137a))) (q (q (w 0x1fec4208a5f1195 0xbd4480863702a2 0x130c0368d3082a3 0x128428283f1084a) (w 0x85c481815116f2 0x23640e3801f00fe 0x108a00fc02b023a 0x47c46c407f880e)) (q (w 0x232c082839c823b 0x24041aa84f909ba 0x7c44081bb0fb2 0x29c208fc02b11b2) (w 0x1ea43a0846b1012 0xc9408e810510e2 0x47608f801f1102 0x47e4568d310e0d)))) (q (q (q (w 0x54602e804f0849 0x85e089810b08d5 0x47c65280f708d5 0x4740e38325115a) (w 0x177a00fc01f1102 0x16dc5e680791016 0x12ac33a832305c6 0x4763b980ca80f3)) (q (w 0x3c1f9802d0559 0x11c4296852709a2 0xab623085de823f 0x2f3431185b10219) (w 0x43625586750796 0xba62d88409170d 0xbf630389c114bd 0xc5e201852d0911))) (q (q (w 0x3c29384ff0ac1 0xbf431185dd062e 0xe3c1cb83930156 0x23fc34a81c9078a) (w 0x3433a892f0012 0x2ae03c84ab05d2 0xef414282fd0c45 0x12ac33a838f0726)) (q (w 0xc5e16a86b885fb 0x43633a810d07b5 0xa14156811f1289 0xc5c086411f8cea) (w 0x3434a811f05fa 0x1e425582e914ce 0xbf405540798cea 0xba40068a6700f2)))))) (q (q (q (w 0xd5408e40798956 0x1e619280788157 0x1052086c2dd0471 0x9fc643854b106a) (w 0x10c421a81af0a0a 0x2400684ab0cea 0x16c4390411f80f2 0x321c2618415005a)) (q (w 0x24255800f09fe 0x10141df402d87ea 0x245d7845e84ff 0xb61fa802d04fe) (w 0xab664e83550055 0x12ac1fa802d0fd5 0x15a4275856a805b 0x1e408f802c85fb))) (w 0x71c050402d803e 0x640e983e90432 0x362c5fb8443002a 0x3cc675072e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(2,9408924951217222000800),(3,1805979735667294212),(7,119860593524869),(8,1040432129907859521),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,16107708528),(16,140200686117036),(17,140202833797255),(21,52),(22,1013416031312453744),(23,17047003262),(25,1144038011685601406),(27,11806479192864883712017),(28,981902930092851399),(31,80273342496881),(33,886454532439467932373360123908),(35,886458763716739102561779728391),(40,127557309071495),(42,9408924951217691762848),(43,140202833797318),(44,130870057143776410199203876),(47,767611684168060962188527058950),(50,139654150996065),(52,1085491220154384544),(55,8458527442281703817503829112725540),(57,114362498031749),(60,631422266118174437259024457860),(63,1044949476652384391),(65,9445881516150522241184),(67,386578382959305066761281567924922548912145),(68,16108011625),(69,716158662146629732),(72,77379738971026204887613599),(73,76775091580282199340482720),(74,9408924951216282419357),(78,11363757329598631878676),(79,14020088513050473963580),(80,77379738826909367544381600),(83,131953677484137),(85,4686036004056255078429),(86,7600927857562304512143),(87,886442145340542829720847048774),(89,114859759342613973703311405),(90,945897415875471082712038236208),(91,968380035038969991),(93,13208422760010325221414),(98,262472003489930288054682533909),(99,15827698258648691277843),(101,1711437685778645052),(111,87971467542661),(117,9445881515601102094555),(131,100615985537171),(132,1080985970789310621),(134,9445818460806594437293),(135,8620910540316525224013882622099503),(142,572025879401398332),(144,15101100189),(146,1013431975908974737),(154,1144031963700494431),(155,1032478867289171909012273487901),(157,1753254225954763819422961832527388271059811970501207703556),(158,309519165776233357734404456468),(159,14352044306644888551455),(163,38388006850631808615440413),(164,106115154305160),(165,1491011),(166,1013431975707672733),(168,114362363994247),(169,123709756727446),(173,3837341632337058996253),(174,131956831748201),(178,14430027923),(179,1013431975908999325),(180,127008694264015),(183,1085494518890553540),(186,2941032),(187,107598382910851807147368453),(188,3481957),(189,1148550410023739551),(192,1153054010859167904),(194,1148541613997547677),(195,100615448461398),(196,14020097521897922011165),(198,34712080154089011957989827153442979962748488138815),(200,869289845570257029),(202,515045321926098099812703469702),(206,1148541614803345601),(209,968361891486400648),(215,140752589668557),(218,140202833830081),(224,68009198580256246999523472),(230,2941281),(231,309071608233917839066560810585508399901809738808180740),(232,118209849516200),(234,139647976980508),(239,120960037585029),(242,9445881516150992011471),(245,1612380482732597318),(246,10773348923201055662084),(248,314474552821352054828417941533),(249,11806208975237504294929),(250,132506252222633),(251,11544076420),(260,262460819745340580137078677510),(261,4828255632155160073100154185134072239816556584),(266,96718751479049958212427805),(267,1080982120351064196),(269,819750800968704134),(270,1711436586065436741),(271,1035923583082487942),(272,1035927981531652230),(274,77077876473537964384174254),(275,63143522693399263725689556549550186618),(277,101165808459912),(278,123709488201863),(279,66498004403236016451911820),(280,20770505944286248660761481791565717532),(281,14429773959),(282,945894393560867997995703713830),(283,8080394567646874599564),(284,9445818460806594298029),(285,123160135065756),(286,981902929958592674),(287,106115221397654),(288,14093884496544365289527),(296,307041168638452088749129302044),(300,34155991763765507312132125),(301,123709890871459),(302,12685009052),(303,118479379190005248588890142),(304,4888575750733817389389743219245088),(305,34894767858756870265132534910787480476180216758316),(306,102266259734690),(310,7932780075512048377919),(313,123705595445384),(317,9445818464106941382829),(319,1085494518890488004),(323,68010121102126211715170406),(326,1013432525396369508),(327,933445177628094913627862581301),(329,1052364497245899770231578312751),(331,14765629588),(332,8080520668986331078804),(333,7220904286934392384125778644082729),(334,314474553079768622890031177759),(335,8855301951524280041616),(336,126454441254942),(337,5192928280497533621323845277581456),(339,881451091072486303439392251945),(341,927846537203146886),(342,572025879132864541),(343,77077876473537962840424607),(347,15503908999),(351,262463237633895815541051154436),(358,277330607695589446404865884176),(361,1072164286016540534145626316841),(367,101165808476295),(372,1085494518219407493),(373,118780872779649556926545964),(374,968380035038970004),(375,1387177408666705956),(376,1072164276793168497290850508841),(377,8855265905683622715524),(379,38388006850631808145678353),(380,9408924972110560370878),(382,1153045214363517088),(383,792332405340292495669318623249),(387,932352885542494341),(408,130870721258093759498174490),(410,5192925804921273141655915116216513),(411,123709689569415),(414,4686036004055584063548),(417,933445177628144475216412164125),(421,11806208965891655467037),(422,15436054633),(427,4612154423028761206804),(428,123709756268701),(429,51177428023221085793878941840464576518),(430,869298643609600157),(432,1573027),(433,544753163966507772854312009872),(435,26296534923593984560586772),(450,8855477605105967595652),(455,869299743725289634),(456,1153054010859307201),(463,140200551833772),(464,11363757328498919055401),(466,421967749342159459622661977496996930535428),(467,93091014645392451370721300),(468,14093884496543895789647),(469,1144019320927789214),(471,8523125425466923597956),(472,140202431144086),(479,1085494518890414276),(483,277331515939669825596911108140),(486,126112335646474244),(488,1085494517749563588),(495,563009334029287484),(496,67),(497,13208949690512576405571),(499,93394205601230858849075253),(500,887298196832829572),(501,896305396087570564),(503,178125984538628),(510,128107534270601),(511,11437445226701668032534),(512,1468220762757849094),(519,123708883902597),(520,122060220784775),(521,127008022642823),(522,1035945575865442438),(526,1335399),(534,100616455241791),(535,111234310058345647269781549),(537,923326993851793540),(540,932334193106534532),(542,1148524020133838998),(543,986377388634980484),(544,140200686051478),(545,119860593524899),(548,113945870734198511432958029),(556,9445818464106941358256),(557,633898146455049156636083224712),(558,9445818464106941382853),(559,132506252460225),(564,13208337187768711651407),(565,131951194325124),(567,2150170653798176453410861072367660),(568,869295895434592406),(570,8560325195776425787526),(576,77380661308245834894655648),(582,17614238560735380151424580822902341649),(584,106389641527148872808505361),(585,13208337187768711503919),(586,277330608654923736974124138512),(589,77380661164109754017267869),(604,980486596373007170792585642030),(605,37389060891150720877375522711272226871),(606,101165137199237),(613,107598382924364259122389033),(621,107599010140684363347304516),(626,1711473419906662507),(627,968375087236694163),(648,122408425186410819356295234),(649,1144031963700273247),(650,7708197100478707265419444872511524),(651,2150098843603716459575852614696964),(658,8781695141205306163377),(674,1148550411634614491),(675,1008928926440464542),(681,38388006895667805359087654),(684,10920940888539839766533),(695,1148550411634393254),(698,114853413662641073013882917),(701,1153054010859282625),(702,107599010140684363212816420),(708,108202919607636518030991401),(709,8855513643798457016494),(710,4685941404820822024209),(715,1071984270166843558),(722,124826276857168573564903465),(733,126035128867289459990233148),(738,72846562295392469364818062),(739,1720444882952609823),(748,13429734148748914294828),(749,37480832969660160073408558),(751,15906472108),(754,968380035106070664),(755,108203030288100962167349295),(756,572025879401398364),(760,140203907621023),(761,13503584177088541343790),(764,1085495069048692902),(769,1080995317645164718),(771,1144045712428351662),(773,113810326331526),(774,1013431426019033128),(777,4685981958659085950993),(779,9408924973208125710498),(781,11806425149670295044137),(784,1153045214363123871),(786,1008889338518044702),(798,1387141674538803220),(800,11363649242107862032389),(801,7932829615108083712054),(804,2535581006038571652189612952322077),(807,1148550411231936732),(810,680123816941158454),(815,14093884491595489198127),(830,421971238626495623837783361260723659489286),(831,4685981958661636603966),(832,1787965337157812228),(833,886396201694690895436865437737),(834,1751958533056086060),(835,1823994134176776196),(836,1711436585126060123),(837,3514711),(838,15385147558008749203476),(839,12655038443398636167190),(840,3514653),(841,3547445),(842,633894820470041541673427067048),(843,1072075721353374567144484126761),(844,1769972931565568044),(845,51509329287318229683920250671667920900),(846,3219733),(847,25233858601),(849,59847953106111429574983815),(851,3547421),(852,3547423),(854,3252517),(855,1080969473349263401),(857,1008926177124515936),(858,252559716987521837668862312452),(859,89767428043307229095829545),(861,1711436585125765173),(862,3547433),(864,262472305979671133941301526556),(865,140752589529248),(866,123156577312808),(867,1819512527466643500),(868,1842030525603495980),(869,118208171507857),(873,107602884456835000595554345),(874,4686035998006323879967),(877,47152719119399064267120669),(878,1085491219013312672),(880,3137847),(883,3547447),(884,14942340130748496445506),(885,1878068121400131634),(886,208915598762076),(887,89464347848994209547993124),(891,1008924524165496928),(892,3547457),(893,3187015),(894,2150158270771006118243477641109550),(896,9445881516150992003248),(897,3318085),(899,869295344135094420),(900,14093884498193834369118),(901,80273342496875),(902,756685010740740136),(903,13208765033582005379170),(904,80273342496868),(905,864771401797632064),(906,80273342496892),(907,15503966423),(908,572025879132880958),(909,1143994578694602878),(912,1085495068646211720),(916,113945944521174806136946767),(917,945879886451019090203496603670),(918,12886237286),(919,963850593599782998),(920,127008022913183),(921,14056855885013754445856),(922,3514721),(923,819735405523927094),(924,1035908187637710950),(926,3416421),(927,4612194980714644938793),(928,101165808402565),(930,53498768002128574111096840),(932,1052338497703708889209842769924),(937,210015244607582),(939,119860593524836),(940,1008886589873487968),(942,945896811412547764048678862926),(945,3481969),(949,126034501659974902867107860),(950,468410099401359392),(953,3121256),(954,3137845),(958,107598382910851808959569961),(959,126034354072493372836585513),(961,1387176309222187028),(962,8264852992934283845665),(964,8302003219252724908182),(971,123709487833223),(973,15100780677),(975,132506655137927),(979,1008886589873487959),(981,85766269542453),(991,1153045214430617760),(992,123709488029855),(998,8302025738897511932049),(1003,14610298723676822274079),(1007,113945095885355379520225302),(1008,13154099221),(1013,114362498449541),(1014,83021986971678),(1024,1148550411231920335),(1028,15503909011),(1031,15385071003414905503780),(1032,88517128732700),(1033,887309742778802308),(1035,11437373174605322534943),(1036,1612345298226036774),(1038,1612349146651205670),(1041,572025879736934462),(1042,13208440776058035019846),(1044,118210453495971),(1045,262474118076930293647676858374),(1046,1148550411701723343),(1047,3456759802611396243640586916833859183545827332),(1048,31133566403654604560826376),(1050,9408924972109419520162),(1056,4686035992508094652447),(1062,4612194980714175078429),(1069,1148541615004549255),(1075,10921269704093625294886),(1080,118209849327751),(1081,11879620740),(1087,71946615370702779726509971208621162502),(1092,11437553330685045284895),(1098,1153061707239137463),(1103,468407350286786580),(1105,9408663730893022838934),(1106,11806479192865823432736),(1107,468410099535675424),(1108,3837215530447175655441),(1109,3837215530447645442077),(1110,101167351988359),(1111,1720444884026351671),(1112,4685941404821627338783),(1113,92368977051688),(1115,132506252263593),(1116,118209782030471),(1117,77380661380311127124476073),(1118,11806479219254303629329),(1124,1008906931979452512),(1131,83021987282998),(1136,132506722082952),(1137,1396163717401862163),(1142,123709756670111),(1147,9445818464106941120684),(1149,9445818464106941382860),(1151,633898145016036472505312231584),(1155,11806208974138932191261),(1156,123159665098806),(1157,1720444885033271358),(1158,14093884498192558907423),(1159,1720444882952806462),(1161,140203236450511),(1162,6247244621162348395399592877989894),(1163,3383607),(1164,14093884498192760234015),(1165,3416445),(1167,118207634505852),(1168,115463853326531619520241686),(1169,1396149973036736534),(1170,11437373172956055117855),(1171,17114521759),(1172,3383679),(1173,3137917),(1174,38388006873161902521286687),(1175,9445746393866908999839),(1176,123709488226454),(1178,869295893823799432),(1179,13208364209916567396422),(1182,37783433354935644885319712),(1183,936835043887792261),(1184,106113677393950),(1185,55616122338037385077784606),(1186,1153054010859307228),(1188,1148541614803132575),(1189,8302025743298779676831),(1190,2287643992259098345492),(1191,1153061708514517182),(1192,9408668240539762811030),(1193,1148519072331456662),(1194,101709120978984),(1196,725136718973861936),(1197,250083535267882063511752671273),(1198,15503909014),(1199,1044949476651892871),(1200,14093884498192558989367),(1201,59380540940356),(1202,123152349585504),(1203,88521222651934),(1204,19647258425752038611853334),(1206,833252796777431070),(1207,8301791526421677801502),(1208,1153054010859290784),(1209,1387138925356941332),(1210,101709120962600),(1211,262470492037476332793191841836),(1212,968383332164452484),(1213,9445881489759491457183),(1215,3088693),(1216,87421308928054),(1217,1144014365272825887),(1220,756693250768879644),(1221,101708449873960),(1222,127557107761288),(1223,3416373),(1224,7181353014),(1225,106115221340305),(1226,13758603411),(1229,963858837386477632),(1230,72846340790327503502999688),(1231,88521222914112),(1232,88521222914078),(1234,3449209),(1236,3837215534296405893149),(1238,123709756727431),(1240,3383655),(1241,1720444883154198590),(1242,57429880105953286979477646),(1245,9371806280889343991966),(1246,1013430876330262687),(1250,999920078253432979),(1251,101165808386071),(1252,314470321470415540720478142508),(1253,8892199939422498898056),(1254,19647332235249081842450464),(1255,37783433305389451108974621),(1256,9408924967160811716770),(1257,14020088513049064284205),(1258,13758603412),(1259,87970997764241),(1264,1153045214564843713),(1265,38385793119740276106379296),(1267,118209849221256),(1268,828750302903599237),(1271,2271904730338006202848682145497134),(1272,2576128490155799620174094575067180),(1273,38388006895662307465281567),(1275,38388006895683748747452445),(1276,1387141674270367780),(1277,13134635782615975370788),(1278,1396149973036736550),(1279,13134545706772720951337),(1280,89464348029142593159110694),(1281,89464680070542517336350758),(1282,11437553318590417379366),(1283,1711437685778513980),(1284,9408924972108614082722),(1285,1080963974516547638),(1286,37781330218939061262123040),(1287,19647332235247982129446932),(1290,11437553318590417354774),(1291,1441249191900184608),(1293,15101173908),(1295,6789122482486601875580),(1296,132506252222621),(1297,9408911456361258516642),(1298,7708197100478707265419444872773700),(1299,140202430685341),(1301,1720444882952634419),(1302,1148548761561579679),(1303,1396146124611698710),(1304,132506654990502),(1305,8117414157133750182035),(1306,126035128835757662777286697),(1310,11437274089915827929119),(1311,14020088513050473963612),(1312,14020088513050473570349),(1313,101166412464276),(1314,11806353092076122742801),(1315,7084252354570109820981),(1316,15435898921),(1317,106113677393948),(1318,14093884496542821785631),(1319,11437373174605322559519),(1320,767595366621231942009599991839),(1321,14093884496544566927454),(1324,8486515692687357968520),(1325,4612194982366663966780),(1326,1607853794636169276),(1329,123709756727494),(1330,118210789040275),(1331,1148541614467588279),(1333,7342632904284024488068),(1336,1035946124144730280),(1337,8560113498003617153156),(1338,101166278246535),(1339,14093884498192089145375),(1340,114859316620751259287593005),(1341,9445818456958974943392),(1342,9445746396066401747101),(1343,101165808459909),(1346,14905446628856175190060),(1347,1148524020201087142),(1349,16106987561),(1351,8855256897381701705751),(1354,13208364209916567396390),(1358,118210788761747),(1359,1085494518890414216),(1360,1720444885033402430),(1361,1085494518889906311),(1362,14093884498192089227295),(1363,819742001922236439),(1364,14093884498192089202719),(1366,139654083887209),(1367,131953610006582),(1368,16107143273),(1369,131951865176092),(1372,824251100920053800),(1376,126035128867289459990429732),(1377,981897982156128310),(1379,1144032512986611838),(1380,11806425149670160670752),(1381,119860593524860),(1382,37781330218940160975044630),(1383,108202698242201285109932073),(1384,14093884489946423025695),(1386,17114521807),(1387,38388006850631808615440401),(1389,11437373169107428777991),(1390,1144034165945630846),(1391,115464222261428487545389103),(1392,77077913200374231879385247),(1394,1396163716931960851),(1396,1657386792460812368),(1397,968383331761438748),(1399,25502244924),(1400,14020097521898996146236),(1401,1711436584052031547),(1402,1711436584052023325),(1403,127557308579973),(1404,1720444884831576111),(1406,342311506240749574),(1410,1711436584052072507),(1411,1013416031379685512),(1412,8228216236355917185054),(1413,1148550411231420573),(1415,1004420922860339230),(1416,1157565304919687264),(1417,1396220891536703526),(1420,1720444882952659003),(1423,140203907670231),(1425,8228216230858358964254),(1427,11806488233050628382752),(1430,11806479192865621934111),(1433,9408879932265995960510),(1434,633902376256405123706484179104),(1436,981897982156013608),(1438,118203875909655),(1439,14093884496543492988990),(1445,14020088505352482988085),(1446,963863238788849750),(1447,140203907670182),(1449,981902380337037398),(1450,8855419053362740609158),(1451,14429905031),(1452,114362968227976),(1453,1724914395572043808),(1455,9371954918371362455710),(1458,77380661380308928101482700),(1459,13208332683068297371689),(1461,3456759802610970310560007358970267057571020804),(1462,1044962121573073032),(1465,2941239),(1466,1085495069048955046),(1467,3568538476257635046128936893837132156448686086),(1469,19647332235249081641074710),(1471,14430101663),(1474,6198808639032118452264),(1475,127557309087877),(1476,9445881515601102094542),(1477,936857587298787463),(1478,178127125389316),(1479,1720444885033402462),(1481,711647912471830561),(1482,11437445232199360462895),(1484,140202431144134),(1485,140203907670214),(1486,14020088513050138124341),(1487,101165808287877),(1488,11437445230550093045801),(1491,11437553318590417379350),(1492,15385147558008749203492),(1493,55617339967296627054510120),(1495,1035950524204638342),(1496,8154397738166115369096),(1497,756692158707171368),(1498,7708197100478707247403394881036341),(1499,1013411083510341768),(1500,13134550211474074664996),(1501,7932856639454627004456),(1502,14899929271),(1503,16107503721),(1504,14430027959),(1505,111225344855152483302244369),(1508,101165808386183),(1509,1013416031379587205),(1514,711654512695975969),(1515,14765236357),(1516,2547816),(1517,4612194980714980483113),(1520,16175128783),(1521,716158662347915399),(1523,864791194751910036),(1524,15101173893),(1525,140203303690447),(1526,8265145769249180598430),(1528,1013431976714305617),(1529,11806488200064943972400),(1530,1013430876867518624),(1531,9445881516150522241214),(1533,15385147558008279416877),(1534,869295893823799444),(1535,3407976),(1536,4612154428526923341853),(1538,1080987620258488526),(1542,9445881514501254660255),(1545,14430101654),(1546,87421241950353),(1551,1153061706366836926),(1552,9445818463006959730857),(1553,14899929223),(1554,11806353092075787255839),(1555,1761415),(1557,11806208974137992667153),(1558,756685010942083112),(1560,1044962121035686024),(1561,1387141674270367764),(1562,11363487112521276694548),(1564,1085495067438252168),(1565,15101255887),(1567,11806353092076257116189),(1568,13577312602188096593959),(1569,1008892638194090080),(1570,11806208975238309601309),(1571,127557309071529),(1572,123705863176220),(1573,15503909047),(1574,8892344050210917433480),(1577,9445746381771073061040),(1578,981897982155915292),(1581,999917325514866823),(1582,4686036001856560750623),(1583,123709487833235),(1584,127008694296791),(1585,11437553330685045162015),(1587,120410952949910),(1588,2576128491667288936085707345477676),(1589,1157565307067269232),(1591,127556637491333),(1593,11363649248705133297709),(1594,126456051867702),(1595,963862685005815845),(1596,1044936280432255140),(1597,122060220588179),(1598,11363649242107862130708),(1599,8744801627218759721126),(1600,1153045214430625985),(1601,68008276134952968137179152),(1602,1802373),(1603,120960239321221),(1604,671093523109830709),(1605,123705862881296),(1606,34155991619643720757125137),(1607,15503908887),(1609,130857454854279),(1612,118209849516198),(1614,572025879132864572),(1616,468400752277356552),(1617,101165808377992),(1618,123708011643013),(1619,1013411083510341780),(1620,55616823422402974875836469),(1621,309519165997544756919495245870),(1623,10920936392637465042952),(1624,123709958094993),(1625,13134550210374361653293),(1628,8855446083207178076304),(1630,96718677764131257546350633),(1633,1035927981732978822),(1638,122105418783589787157012497),(1643,864778549764063296),(1644,3984960646211910934569),(1648,123152886472800),(1649,131956428578912),(1653,63473212966837899587181743815665393708),(1654,1044962120431427623),(1655,2150098845719558045365482201071620),(1657,123709689569413),(1659,15975452360722967076886),(1662,15436415081),(1666,139653412798569),(1668,126458870440032),(1673,9408920465212465315952),(1675,121509860581509),(1677,7674732831760427630725),(1678,11437553313092724973609),(1679,756683909819277361),(1680,127005875314835),(1682,123155302629472),(1685,262463237855265752723526688774),(1686,11363649245956488470569),(1689,93997782959210404992327709),(1690,132504104542374),(1691,9445818439365111021737),(1692,8892123365033083256968),(1693,7084369465202650300469),(1694,107601666449312979251273769),(1698,9445818456958437687455),(1702,127557309071505),(1703,421967749017621098016838501415330152423445),(1705,14765555869),(1707,66497709304871531907711108),(1708,7896026205551691227270),(1711,126456722956352),(1712,1080990364875956252),(1713,131954281095232),(1715,15237582609869884022815),(1717,132505782591621),(1719,126113435359428612),(1720,51177428023221085351112044226535464966),(1722,29318849481636657039179805),(1724,1148550411634352311),(1725,140203236532439),(1726,495453140528439366),(1727,12349259909),(1731,8781695141205104771240),(1732,38387231988294922868613149),(1733,9445881507354026451127),(1734,1153045214095073440),(1735,117659019321430),(1736,7932987261437885997188),(1739,968374535534575763),(1741,1004372544281444414),(1743,4685909879623765975069),(1744,127558852304982),(1748,572025879535616062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506352 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71c22f80910a95 0xfa41f583bf0cea 0x1e422180150032 0x13c02683188123) (w 0x23ec2fb8cfc823f 0xce419283d683a7 0xda43b8891b0c9a 0x86631b87190c6a)) (q (w 0x1c1a0e9c59b03a5 0x235c19288ad0c16 0x143c0e982191066 0x71c4b8856909e6) (w 0x12ac33a830b0066 0x15ec03c809103ea 0xce016801f0cea 0x1e6085878914c9))) (q (q (w 0x44c4d689310029 0xc2c03c86428123 0x149c4a240918122 0x24461d844304b6) (w 0xb400f86750066 0xce2d88da0805b 0x16c43118a670c0d 0x94c16e82390bba)) (q (w 0x10c4255867508e2 0x42c2194091864a 0x24641480910226 0x19d401681c70d85) (w 0x36c383402d803e 0x9c4184411381ee 0xe041c4897683a7 0x1a64378838a83eb)))) (q (q (q (w 0x8e64de8ac28433 0x8ba138c62d1739 0x34414d422f835a 0x78c39e8ac10ed6) (w 0xc5e0cd87a48537 0xd6a197c0ff0fcd 0x9c4181435b807a 0xe061f88b3884e3)) (q (w 0xe2e3e98bdb0f91 0x1ba1c6c4a91671 0x28d2037c1e3131e 0xfba1c9c06f09e6) (w 0x1cf448d857d043a 0x1cf448d8514873b 0x12ac22d43b78b96 0xa1614285de877f))) (q (q (w 0x172c39e891b1449 0x3c68b81de8787 0xf161a48c3283bf 0x1a1a1e7c2890415) (w 0x31cc54280f1004a 0xc4457283010606 0x52c373869313fa 0x2d2a078c2f50616)) (q (w 0xafc18943ef9236 0xafe185814b061e 0x17621f9c2f50d2d 0x1d4412782b312b6) (w 0x114c23986e913de 0x2e744b0865b09c6 0x1e343cc8a0715de 0xc2c0a5863707e6))))) (q (q (q (q (w 0xe32127c34905ea 0x15942b587bf0a52 0x2b6c6b842b3838a 0x52c373869300b2) (w 0xe360f182f50616 0xeda1fbc0e113a9 0x246c2e585bb0aea 0x93e1ba824e882f)) (q (w 0x2e72210c0e10f85 0x67c566443793f6 0x33cc5c3444386e6 0x20f45c288508897) (w 0x2e413c809a889f 0x545aa409b817a 0x1b8412040b98032 0x114619d882a84f3))) (q (q (w 0x9e631b8279174d 0x111e3be84470c29 0x1a4c0bc878d086d 0x5e61a483010dae) (w 0x2e221bc3731599 0x15ac2b284a90a52 0x24ac57841c98392 0x56418144558e12)) (q (w 0xd3c17a81f1140e 0x116e1ba8acc83e3 0x119617a8375141d 0x11b605c833712bd) (w 0x12ac3d088bd109d 0xfd423a4471895a 0x12262938b3888ff 0x2ce20aec15d1b51)))) (q (q (q (w 0x25bc31086dd1a8a 0x2e22254c3ad0fc6 0x136a256cad50a5e 0x40c61644b58b3a) (w 0x12de26c8165084a 0x1a0410284690971 0x194440c89370aaa 0x26c439a804715ea)) (q (w 0x1dbc3bc86e71236 0x34c06a877b0ee2 0x33f42b6889f0c6a 0x20fc1fc84091092) (w 0x211c1aa82f509f2 0x11a622b8c84840b 0x59425b81030e1a 0xfc4015820509b2))) (q (q (w 0x14e43f18b390332 0x214c428850f0a86 0x1dec3738922840b 0x33f4334863506d2) (w 0x1c5c26b80e70056 0xd542e583de896f 0x213c0158847177e 0x13e410284b70ce2)) (q (w 0x214c56a885310a2 0xf7e26e8842840b 0x3fc5fe4205840a 0x12e667e8634896f) (w 0x2b54266cd171909 0x135c07c870d09b7 0x13860dd80e118b6 0x14fc29c83f71671)))))) (q (q (q (q (q (w 0x214c10287c309c2 0x2ae4095420587be 0x25540dd8c8501c2 0x1102270c83b075a) (w 0xf7c41d84e3820a 0x1832102c853040a 0x13a62b4856b0a66 0x214c10288450ce6)) (q (w 0x2ce4306819c89eb 0x211442984a1092e 0x21140e384f5040a 0x14a42b24205840a) (w 0x13a424e860d1672 0x89c2a544f58302 0x166c0e3845f0af6 0xe1c3c987191236))) (q (q (w 0x12a40b9852114ee 0x194c42188510c6e 0xb441d8675040a 0xe040b742278c12) (w 0x18344a28cfd0a4e 0x21421c0c2270cea 0x8141c381af1b36 0x1824016883b0702)) (q (w 0x19d4255892f0fc6 0x12244a241af844e 0x89c33a860d035e 0x6bc0e38a7a835f) (w 0x21120d7c675044e 0x2eea113c1af07be 0x100c20884d5170e 0x89e2cd8499044e)))) (q (q (q (w 0x1b4386880919f9 0x166c24c8b870852 0x21141ef822708fa 0x242c4284227835e) (w 0xe063b78929040a 0x211411386350a32 0x20ea113c205035e 0x100c11383871782)) (q (w 0x6bc42284dd1086 0x2dfc1ef4227840a 0x211411384118fc6 0x40c3864227835e) (w 0x29c2244c95d1012 0xe041c3883b12aa 0xeb464284890972 0x8140d788450a32))) (q (q (w 0xe1c67e87188703 0x2d7c5de87171076 0x89c329838110a2 0x6bc422851902e6) (w 0x6bc42283df040a 0x504067870c8703 0xfc40948b3900da 0x32146a980e11766)) (q (w 0x8dc1af80968283 0x6ae21a81ab0532 0x1f0c3b8891b0311 0x6c410281410972) (w 0x210c07f895d0056 0xe043f1885109ba 0x8de0d78845044e 0x6243c389a50971))))) (q (q (q (q (w 0x3fc4ae802b040a 0x1f8c42884dd1086 0x6be0d788450702 0x1f0c1fb85031671) (w 0x6be1138237035e 0x2efc3f1851918b9 0x2ce4281814109c2 0x27540dd81af040a)) (q (w 0x2efc38c422781c2 0x6bc10284e1070e 0xa7614e8846846f 0xe060d7884f040a) (w 0x255426e81d11085 0x8dc27983811076 0x104410283ad0a32 0x19244244227844e))) (q (q (w 0x20fc07f802b12ba 0x13e41ef81af109e 0x4aa11bc2270f86 0x255407e88ad1166) (w 0xeb40d882371076 0x74619281d0846f 0xf7c0e8829d1075 0x13e411b87e30a32)) (q (w 0x6bc42782270f86 0x32945d541d1840a 0xeb44aa81c7115a 0x89e0e888450616) (w 0x81442485e302b9 0x1345ac415d909e 0x5a44ae83371672 0x1f8c1c3815d18c2)))) (q (q (q (w 0x6bc10287970816 0x89c41d81d1108a 0x1c340a18b3882bb 0x1f0c6428bf502da) (w 0x47405584f30672 0x211c5df85cb0bd2 0x71c4598a1b0056 0x6bc427820502ba)) (q (w 0x1f0a0aec1d1108a 0x172c3f180ab06b2 0xac4238bbf1082 0x6bc42782051672) (w 0x57442182271076 0x74442288b31436 0x26945df863482d3 0x26f4279864d0f0e))) (q (q (w 0xac42083550fc6 0x21141028637035e 0x210c113883b03a2 0x141c4de423782ba) (w 0x8dc42087c30fc6 0x20ec10281690056 0x71c0ae8843044e 0x1f8a0b4c1d1108a)) (q (w 0x24a42798a77137a 0x211c3b8876f0786 0x10942cd83ed0c6a 0x10ec24b840708da) (w 0x8140d7884f0862 0x57442182271076 0x1b40e88845038e 0x34404e423782d2))))))) (q (q (q (q (q (q (w 0xb7c3e1812912ea 0x29dc3f1814101f6 0x1dec3b786931252 0x8dc3068bbf0c6a) (w 0xeb40e3816900da 0x7444228205035e 0x57442182271076 0x3184225415d90a2)) (q (w 0x6cc306806882d3 0xd6c4234069908a 0x113c01580d11166 0xde434981411436) (w 0x1b7431a883d0ef6 0x14ac4298b390e32 0x20fc034850f0a6e 0x6cc428860d1096))) (q (q (w 0x103467e4069908a 0x130c459806d131a 0xcaa0d7c59b07e2 0x74609881291572) (w 0x1caa113c5cb108d 0x1dec3b786e71252 0x113c4d4423786ea 0x119214ec7c3107a)) (q (w 0xcde06888390692 0xcde19b81970841 0xcde19b815d1079 0xd241b380231085) (w 0x214c06888391166 0xd6e19b8205107a 0x20f41b3c3490055 0x20e44c78c328703)))) (q (q (q (w 0x67c1c083b50dea 0x20f41b9835b108a 0xcde0688337040a 0x6221adc5411671) (w 0x286a1e1c7091256 0x2fa455c831d0246 0x129c27488a706d2 0x19bc3e189a91076)) (q (w 0xeb422788b110a6 0xf7e2d488c28247 0xaaa203c0ef086d 0xb1c65041838306) (w 0x2ec44b842ab8b5e 0xb1e0e384ab0cea 0x7d6291851d03e9 0x1d8c3b789290169))) (q (q (w 0x219c09340b58eee 0xe0c363441187b6 0x1a1c35080f306fa 0x19cc2404007800e) (w 0x182a079c533072e 0xc94383831914ea 0x2c1c07087ce8633 0x34844618b4d0686)) (q (w 0xc94466889d118e 0xd0e01685e3118a 0x172c578829b0055 0xb41a188431186) (w 0x233431a87711236 0x2be437e43439182 0x1ca43088689065a 0x1d8c3b8891b023a))))) (q (q (q (q (w 0x24a45c78da90eee 0x18dc31a84490ede 0x36c025872e865b 0x524653818f0e82) (w 0x632025c32501fa 0x12c3f7851d0a46 0x2e3c22483690a1e 0x246c49483431b52)) (q (w 0x18dc31a87710ede 0xeb44cd889d118e 0x12e46088cd005a 0x7240c388a30545) (w 0x9dc05c850517d2 0x3cc1eb83db1b16 0x3ce19283970ce6 0x63646083251949))) (q (q (w 0x2d3442185af0095 0x61c383812f01b6 0x182407988cf031a 0xc94460881b005a) (w 0x1ec2025c3ad1336 0x125c60240f3917a 0x10243f58384831b 0x13e43998188831f)) (q (w 0x263c48d82708393 0x9de6bd808884e3 0xbd449e85731419 0xa8e1a4863706ea) (w 0x33f21a1c52f0c9d 0x10ca1c2c59b188e 0x8d206ecbd701ba 0x26c449488df03f2)))) (q (q (q (w 0xda43b785cb0642 0x22438c86350156 0x2c015802d0122 0x102463d850f0192) (w 0x2092048ca1b153a 0xd34478802d02ea 0x10241fc809111ce 0xc7a048ca1b153a)) (q (w 0x1dbc19189b103d6 0xd5439f863510a6 0x23a44798d05005a 0x299c0158091120a) (w 0x2a7420483f90192 0x172c19640919436 0xb42cf81758bc6 0x1f6c3e987d50fba))) (q (q (w 0x2a7420480910f96 0x13141858991132a 0xfa048ca671436 0x7ae5ab802d190a) (w 0x8d66438a630319 0x7ac00b809100f1 0x1e406d8a1a8123 0xd843214079802e)) (q (w 0x2d5c1858c8503d7 0x2e203cc0790122 0x2242048c2870c12 0x23cc33a819308b6) (w 0x12ac1a189450ac6 0x1e4630887b0a4e 0x2d2c0f48b8c850f 0x5e62e58179176a)))))) (q (q (q (q (q (w 0xe1c57581090fe9 0x19cc07541098156 0x5e4448810911e6 0x1aec14886c70e06) (w 0x246c491831114f2 0x1dc437386930e7a 0x23bc2e586350ef6 0xbd447882870112)) (q (w 0x298c26b802b01ce 0x21ec29388df11d6 0x2242075c07918c2 0x1f541a480891442) (w 0x1dbc04e8c330c6a 0x42636f8917131e 0x22443fa81b71295 0x5e64918ba7070e))) (q (q (w 0x14c43fa838518b9 0x5e407384d70a1e 0x128403c887b0212 0x3441f8802b11e2) (w 0xd3c44841099436 0x37433987d5113e 0x8c1a18277095a 0xac068810911e6)) (q (w 0x1e443d8a1b11e2 0x3ac0484023904e 0x8e01180799876 0x324212804d08d5) (w 0x5bc4ae8409046a 0x12841f88a1b0046 0x2e2c26c402380f2 0x10741f540798816)))) (q (q (q (w 0x1c52048cc8501b6 0x107421940c98976 0x286c03c8c8501b6 0x1e601184a107e2) (w 0xe60a9803909b1 0x136445b811914b1 0x8b4048846b07d2 0x36c64280790afe)) (q (w 0xfa206ec023083a 0x130c1fa8023083a 0x8e03c80dd045a 0x149c26b80cd09e1) (w 0x1e461d80230032 0x1e62008ace8047 0x37633a82e31841 0x141427f8c3b0031))) (q (q (w 0x7c44b40eb8046 0x13fc61d80b88213 0xab208cc0230a0a 0x15c2118add0b36) (w 0x2b2c62a83eb07d2 0x30ec00a825b001e 0x141c07581190956 0x8c27984ff0a0a)) (q (w 0xc343178ace8047 0x1dec3b786e71362 0x19941e4866c80af 0x18d45d4877081d7) (w 0x25fc696411986aa 0x23343e0888282a7 0x31ba0b7c8db0ffa 0x80402b417980ee))))) (q (q (q (q (w 0x7fc076831080af 0x6de53f818681db 0x2dea0ffcd8f0c69 0x1762116c2f5068e) (w 0xd243268b9d08a6 0x96e1008552846b 0x10a13bc3491399 0xbd463e89ff004e)) (q (w 0x1b9c4e389228087 0xab60ff82878ef6 0x232c14383df0c69 0xda440d82ad012a) (w 0x31dc48a40958056 0x1a4c4fe80ed03f6 0x210c0ff877b0dce 0x1fbc1b4889d118e))) (q (q (w 0x290c0ffc2f50736 0x25601580950f9e 0xd5446583df113d 0x206c59a88cd0ce2) (w 0x227c1aa88cc850f 0x3843e782871b1e 0x25604a80d10056 0xac1af81ff0f9d)) (q (w 0x9320ffc021012a 0x36c44f8b4d0b36 0x9f40ff8a4301a2 0x25419c802b077a) (w 0x32a401540958042 0x172c46141ff8672 0x18d43bb87631786 0x23043d688cd1196)))) (q (q (q (w 0xf4c33982b105c2 0x25402a81ff07ae 0x15446583df119e 0x1f3a0ffc8cf012a) (w 0xa1e06880e1013a 0x1b1c31487030739 0x164177857902ee 0x230c0f18c7d0b96)) (q (w 0x1dc4349873d0742 0x231c34f85af0ef6 0xab617a81ff1086 0x1af451780e70821) (w 0x804068877b0dce 0x363c462889f0c6a 0xf6c1eb8a090672 0x210c04a881b0ce2))) (q (q (w 0x232c15688cc812b 0xac0ff88cf012a 0x10c424f809a812b 0x18d40a988c283ff) (w 0x2d4c19c84590b36 0x28242fa853d15c2 0xe6c338881b05f2 0x10c461415382f6)) (q (w 0x1af4349873d1362 0x18d43bd87710ede 0x54c462817b8b4e 0xac1cd80551086) (w 0x35e405041538362 0xe6c02a815310ea 0x46202ac6710362 0x15520a9c5b718ee)))))))) (q (q (q (q (q (q (q (w 0x7e42458585039a 0xa1421e856d0c4e 0x199c0c385e11186 0x143c2a38bed190a) (w 0x23141cb804b00aa 0x225433887011af2 0x233427c802b02a6 0xb402586710796)) (q (w 0x6ec3e781931196 0x34dc34a41539116 0x167c46141cd864a 0x35e40e688c502a6) (w 0x222c4658671072e 0x54c00280a082a7 0x222c33883971af2 0x253c46240059196))) (q (q (w 0x286421867102f6 0x5dc2e485b10c3d 0x31dc63e8915079a 0x3a40fd85f51186) (w 0x3b4187830d118a 0x1b9c349873d1742 0x363c31a877b0ee2 0x210c05083690782)) (q (w 0xac04a82f50652 0x19c4329889d118e 0x28643a80550fde 0x16c447b82531b0d) (w 0x19c440d8a090bea 0x78400341539116 0xe0c074891503ba 0x1a4c5d08a2f01da)))) (q (q (q (w 0xbd431a877b0dce 0x54c46282010056 0x1543f7889d118e 0x222c05081bb0f9e) (w 0x54e6c788751086 0x11642ef828118f1 0x19c42fa88bb0b66 0x1a0bbc2e30652)) (q (w 0x79c4fe8a2f01d2 0x172463f857903f2 0x190402385b70c3e 0x1b9c349873d1362) (w 0x18d43bd87710ede 0x231c461859f0ada 0x1543f78671113a 0xac17a82e30652))) (q (q (w 0x6ec3e78177118a 0x7e469a40559116 0x18d43b789b1103a 0x1542f088c30b3e) (w 0x2840a98177118a 0x232c445800510ea 0x21441a48c9c800b 0x236a02ac83d10a6)) (q (w 0x2861a487ab0a0e 0x220a0a9c62d0c95 0x14320bbc7c706aa 0x13e4346417b88ae) (w 0x126403f41fb86aa 0x128c028407f802a 0x12ac0b3405180fe 0x19c051809a80ff))))) (q (q (q (q (w 0x182c0e280e101c6 0x19e24f84311006 0x10142dc86190ad1 0x346c0398d4d08fa) (w 0x71424f81ff017a 0x29dc102829c80e7 0x2ecc41d87e30137 0x18d43b789291572)) (q (w 0x24a404d40bd90a2 0x26e42886350ede 0x288a039c07d00e5 0x262c0a7805504ae) (w 0x2f40958707019e 0x20ec21d88030872 0x53e42187e30136 0x262c192866d00a9))) (q (q (w 0x1c40948131062a 0x13cc04d883b029e 0x29405185630fc6 0x210c0398485090e) (w 0x714033849f0046 0x20ec55c831880ab 0x293453b8369107a 0x214c49f86371552)) (q (w 0x1f3429984850fc6 0x71402a8507024a 0x18d43b789291006 0x127c011884310a2) (w 0x19e3378bf680ab 0x327427d84f713e1 0xb041b4806710a6 0x68401b83b5109e)))) (q (q (q (w 0x212c41e844f117a 0x5743e18467107e 0x214431a877b0df2 0x24a01bc0550f42) (w 0x29343f18535035a 0x15641e86530c6e 0x20040de818d0ac5 0x57402a88530a66)) (q (w 0x1dbc49480370a0e 0x8c42188510c6a 0x20045df40378876 0x66c1b383b480e7) (w 0x1e643f186f906f6 0x214c04980550a6a 0x210c42881bd00e6 0x20f428380370046))) (q (q (w 0x20ec55c8c8280ab 0x38449f81f918c6 0x33f43cc85930dce 0x121423e8853154a) (w 0x158c03987e30906 0x1e8424f81bf0f9a 0x210c428883d00aa 0x55401b859b0046)) (q (w 0x98202ac15d0a0e 0x1ce0a3837b0562 0x64c03981b30fc5 0x65c039409390a2) (w 0x24c2b185350fc6 0x214c0ae883d089e 0x210c428849d1002 0x2efc02a87c30046)))))) (q (q (q (q (q (w 0x4410d4093806e 0x24b42e287e30152 0x117402788530aae 0x28c441e844f105a) (w 0x574202827f153e 0x166c011884310a2 0x127404984f300aa 0xdc5df8cfd0bee)) (q (w 0xa0c03e8362806f 0x13bc0b5816d03a2 0x6f42b181410a96 0x12ac3cd80e10242) (w 0x57401b860d0046 0x12ac039404f8ca6 0x8c4218851032e 0x23b43f140558f86))) (q (q (w 0x20f4027844f00aa 0x6bc034407382ba 0x18342a680731672 0x113c02a87e3006e) (w 0x12ac0ae883d009e 0x3840d78122809f 0x14a43f18b391436 0x13d40c9864f0a6e)) (q (w 0x20f402788530cde 0x13e01b860d02ba 0xe043b682b31a3d 0xdc30688510aba) (w 0x20f40278bbf109e 0x1e8202ac19302ba 0x6f465887c305fe 0x211c5da802a80d3)))) (q (q (q (w 0x20f430684c307da 0x154034407382ba 0x20f43bd86f90c1a 0x213c5df863502ba) (w 0x1564288037009e 0x22cc05e81510641 0xfc441d8121190a 0x14a43f180b9066e)) (q (w 0x15ac2b186630a6e 0x246c039860d00aa 0x2efc31a87710e7a 0x214401b804f109e) (w 0x47202ac0231086 0xe0402a8853044e 0x574027884f177e 0x11c4210405590a2))) (q (q (w 0x57441e807300aa 0x1dec37c884f006e 0x18d43b8891b0e7a 0xde428804f177e) (w 0x1b12027c03d1055 0x12341654055806e 0x143c2e585d50aaa 0x1ab43668bbd03da)) (q (w 0xddc3eb813f1076 0x1cd461f83bb120e 0x212c3bd87790df2 0x13e402a8843107e) (w 0x1a601b8845034a 0x1a431a8573108d 0x7ec5d48bfb01aa 0xdc42284f90692))))) (q (q (q (q (w 0x4144ae8cfc80d3 0x1dc448386351076 0x249c3f180690dea 0x2bd4326862d0c72) (w 0xdc42284f91696 0xd2442980551086 0x10fa034c205107a 0x140c29c89c51846)) (q (w 0xfdc26d8b3900e7 0x154421880315aa 0x214c03487c30127 0x26e29d835a80d3) (w 0x2f9a051c5190b8d 0x262407f809b177a 0x57441e86d50fc6 0x6243e180e107ee))) (q (q (w 0x210c01b884500d2 0x12e2034c02b00aa 0x29602a88430e2e 0x12e45df82e90911) (w 0x143c2aa848b0c6a 0x57441e81a5014a 0x210c01b884509f2 0x1cd43c389a500aa)) (q (w 0x1f8a01bc0690f16 0x242c04d883d06f6 0x214c28783f702ba 0x1544218093014a) (w 0x1e1c4d287811252 0x214401b87c300d2 0xdcc077822c806f 0x2a941bd8b5a80ab)))) (q (q (q (w 0x126024820880d3 0x27e2049c3790cbd 0x114491409b84d2 0x18b45fd40a593fa) (w 0x2f619480368153 0x248c358837105d5 0xbd400180c300be 0x1560cb80548007)) (q (w 0xa3a02fc37d1249 0xca44ce40c386ea 0x496133822e8247 0x4fe27983550c99) (w 0x22520a0c09510e9 0x35ac212414797da 0x5461268036829f 0x1ef43e38c5d0fb9))) (q (q (w 0x59e20e882682bb 0x6be1d7803308d5 0x11520dfcb73159d 0x6c416f41d18a42) (w 0x1ae035803683db 0x2c20ffc5190391 0xb6c0c880bf08f6 0x1c603881c304a6)) (q (w 0x2fe28484a71901 0x6461aa84f90ca1 0x190a102c97909b1 0x812104c7371052) (w 0x279c10480130206 0x89e4f382048437 0xda117c1030026 0xd5c46d42498492))))))) (q (q (q (q (q (q (w 0x9864e58036849b 0x2802133c69312e5 0x20240d7427f8bb6 0x41418e41af898a) (w 0x361c04081228507 0x17d42d8861f0502 0x8440f8a090ce2 0x17d433383970732)) (q (w 0xa2435a41238ce2 0x1b9c1e789fc850b 0xab63178cb2853b 0x1e62b68b6700f1) (w 0xace2a0853b0d65 0x48216dc0251add 0x3dc080801b1026 0x6940cf87bc85bf))) (q (q (w 0xbae5c9878485c3 0xeaa17cc02311b9 0x13fc0e3819d0c42 0x1dec1c6802a833b) (w 0x16b401686350e6e 0x288406e801b006e 0xfc23587110bbe 0x1cbc1f482550e16)) (q (w 0xfa41b083f10046 0x11ac0198166807f 0xfc3d3403387d2 0x16dc01b40338066) (w 0x14e0298182807f 0xaca06ec4ab0319 0x3e413641838a62 0x9562e184e4831b)))) (q (q (q (w 0xf1a072c0e503bd 0x2403841df8b7a 0x3161f280c480e3 0x36220aac1550db5) (w 0xd24138426d832e 0xace31b8ade84e3 0x111a000c1e10001 0xf8400342ff8b9a)) (q (w 0xa6e14d8392800f 0xda16bc2d7006d 0x7bc01b42d985b2 0xb3e167803683df) (w 0xda171c2e3006d 0x16d401b43158b66 0xc8e19180368633 0xda172c2e5006d))) (q (q (w 0x1ec01b42d185a2 0x206040803680f7 0xda03ac075006d 0x83401b4327864e) (w 0x84e1098036841b 0xda108c211006d 0x91401b420f841e 0x90e1218036848b)) (q (w 0xda125c24b006d 0x88c10f4037848e 0x91e11185b8843f 0x98a111c2230655) (w 0xb8c12542638b7a 0xcae04084268653 0xcb6437820f0e25 0xcde040803f084d))))) (q (q (q (q (w 0x59c05e83150489 0x75c0ec841d0e5a 0xe5c33881cc82cf 0xce41a487370e26) (w 0x1cf41c989b10086 0x1dc43b786bd0d26 0xcdc2cf86350ef6 0x2e6c39c87110056)) (q (w 0xfac38a803308d6 0xd841718166839b 0x59c1f5833682cf 0x2d7a0ebc03308d6) (w 0x2c7c4ae8be101fe 0x34439c84c30e2e 0x1cf44d88c7d05a6 0x1dec3b8876f0d26))) (q (q (w 0x11ac01187110c6a 0x82417a81d70066 0x16b438841d98e5e 0x1c441c987708413) (w 0xcde38983490c6a 0x75c104871503b2 0x82419b871483b3 0x13cc08c433783ae)) (q (w 0x71c33a801b12e2 0xcc23587150242 0x1c440f183370412 0xac0ec87a703ae) (w 0x324297871a8037 0x3261c389228067 0x72a0ebc3230651 0x4c468b80fd05ca)))) (q (q (q (w 0x32146bf824b0e42 0x72e0eb83f5064e 0x76619380810491 0xe3a104c4ab16d9) (w 0xc8c124831b03de 0xcde1938c988653 0x99616c82d104c9 0x10a2168c00908fd)) (q (w 0x2a1a16cc081007e 0x9ca1a1c2110646 0x13dc655435780c2 0xd7e03a8bca86b7) (w 0x328c09781010035 0xd8408f801a86c3 0x4c401882de823f 0x71c09080e1047e))) (q (q (w 0x1ac00d4363864a 0x36400d436786c2 0x6ec1768741016e 0x12f205bc105064a) (w 0xe06082837980ea 0x13521c2c5cb0535 0x39c28786290e1e 0xe1c491867f0cb6)) (q (w 0x24a44d8877b0dce 0xe3e2f186350ede 0x6a1cec06b045d 0x32443b43ab81b6) (w 0x236a064c0e7020a 0xe1c3cc865d0c6e 0x134c43b86e70a1e 0x102426c81050192)))))) (q (q (q (q (q (w 0xef637b84d8875f 0x8f427784c11b2d 0x364426b875909b2 0x2d5c40f83f507e2) (w 0x2b5426680728783 0x1cc56a86b280e7 0xc8443b43c7903e 0xd24453840706d2)) (q (w 0x34240948193133e 0x16e206805b00ba 0x16440b6860106b9 0x205c0fc888d133e) (w 0x17617a881f145e 0xd245ce857313f1 0x18d46718123111a 0x1a2c3b784cf0c56))) (q (q (w 0x1b9448b898f1236 0x3dc43b805d0dbe 0x2714067850f01ce 0x16c0e684150286) (w 0x207c1fc84190836 0xf1c46d88c111a2 0x140c6a9802b099a 0x27543598a270fe2)) (q (w 0x267c0b6405b81c2 0x296a02ec3390692 0xc8646888d919c6 0x17c4fc81e90749) (w 0x175c3bd86e70d26 0x234c68489630c6a 0x21dc02e83211736 0x50c06780e701ee)))) (q (q (q (w 0x234446a88a10182 0x223451e88768287 0xdc05e832703f2 0x76c132803f02a2) (w 0x1b4c25a8bb911b2 0x996468881f11a6 0xc64190c2130b29 0xd765cd88d9070a)) (q (w 0xac443b832702a1 0x64c4cf876d149e 0xfc257809702d6 0x23640ed805d05b2) (w 0x12d45dc8257028a 0xd7446986d304ca 0x1dec3b886e70e7a 0x1d6403688d10c6a))) (q (q (w 0x354c1f6805b0286 0x1acc2818a270fe2 0xf1c46088db0056 0x25e26680e113aa) (w 0x166c2d683211a11 0x16c0a18759012e 0xf1c46d88c111a2 0x289c3f8802b099a)) (q (w 0x1acc2818d5307da 0x4c202dc0e113aa 0x25e446899f017a 0x21dc08080f70035) (w 0x4b40c989a1080e 0x101c4d041438262 0x30c468441458326 0xbac3b786350b36))))) (q (q (q (q (w 0x5cc5278407122e 0x3ec07a801a82d7 0x4a40b5862484af 0x50c1938877028a) (w 0x338a0a1c081012e 0x11d20a2c59b1872 0x23640a7803f080a 0x51431a8771082e)) (q (w 0xd240a1800907ea 0x23440708081012e 0x25e21d88db1182 0x16b41a4839317fd) (w 0x23641c287708287 0x22342d681230c6a 0x1dc434f41458286 0x23fa0b5c5ad070a))) (q (q (w 0x10c19c8877064a 0x1a4c39e83931362 0x1dec3b8876f0d7a 0x22342d6881f0c6a) (w 0x2c440b588d90286 0x267c0a288d302d6 0x234404b8143111a 0x3844ea83c711b6)) (q (w 0x87a02dc02b00b6 0x2024273831d0746 0x1dc040806d0036 0x18d204bc105025a) (w 0x21dc2d382010fbe 0x1024073810511a6 0x9965cc83b107f2 0x229a02bc0570c69)))) (q (q (q (w 0x14fc26a432186e6 0xec440f823d0d66 0xc442648ace86bb 0xc4610089171362) (w 0x23421d1c35511b5 0x48c46c88db0e7e 0xf1e3e883a3111a 0x236a1e5c14311a1)) (q (w 0x108a1e6c8d1028a 0xfc42518051082a 0x204c21e43cf8d66 0x18410f883110ee) (w 0x2e1c21483ed0bfa 0x234440f842308ba 0x11021e9c67111a6 0x1d0c1c6887714e6))) (q (q (w 0xfb41fa841f0da6 0x234c2d088d5103e 0x34cc49143d791a2 0x2254073836910ee) (w 0x13ac3ac80cf0cd2 0x11d4261807709da 0x349420a83d307ae 0x50c446867103c6)) (q (w 0x23040b588d9079e 0x33e46888db11a6 0xbd469683110da1 0x2072188c5a10ada) (w 0x7e403785e10e8e 0x225421e84eb0cce 0x33c004806d14e6 0xd542d0881f079e))))))))) (q (q (q (q (q (q (q (q (w 0xe5c0b588d90ce2 0x236c4698143111a 0x307c0f2406f91a2 0xc4443b839700de) (w 0x50c46c888d0ce2 0x234c46088d102d6 0x1f4446d8355079a 0x1d14313406f80b6)) (q (w 0x130c220846110ee 0x34941fc806109a2 0x1441e9842b13a2 0x223433884a3021a) (w 0x236c0b5814311b2 0x2b5413286b307e2 0x78c1e688d300de 0x1e2028c81f11a2))) (q (q (w 0x34cc07686d11362 0x86a037c2f51a5a 0x41419283fd1afe 0x1c8c37d806f10ee) (w 0x166c0a1888d09be 0x14446888d3098a 0x1fc402d87d10746 0xf1a037c8db124e)) (q (w 0x16c46d806f0796 0x3214464844080df 0x1e411d814680f3 0x21dc192861712f6) (w 0x23644698b110622 0x50c39f8145111a 0x230446d835511a2 0x16c3e8881f00de)))) (q (q (q (w 0x19b2028c02b00a2 0x2b3c2f0862f1626 0x80448b89b10b12 0x3443c1802a80df) (w 0x1e648d8417013e 0x21dc0ed820f03b1 0x344692889f0612 0x26041938952813f)) (q (w 0x4b2067c89f10ee 0x51643b8981064e 0x76c1d982b1006d 0x27e4639882f03f2) (w 0x34c0a282f501e2 0x228404f80cf01aa 0xb4437386f911aa 0x1a4c03c88d9007e))) (q (q (w 0x230431a87710ef6 0x249c46d88d1069e 0x1f4401580810afe 0x25943f8805100b6) (w 0x5fc0be8b32819f 0x324c692812d0262 0x10341098592828b 0x1ebc0298d38828f)) (q (w 0x9dc0c981a117ce 0x23843598a2d06d2 0xac0a28be10a4a 0x51c6928b4f03f2) (w 0x20446d801110ee 0x16c3e88ce30bea 0x1442cd87f1075a 0xaa029c0cf11a6))))) (q (q (q (q (w 0x23645a781f901e2 0x1dec3b8869300f2 0xd3c008863510ee 0x2304468805311b6) (w 0x1fc406788d3124e 0x14e02d87d111aa 0x92c13a839f0635 0x21dc108832703b2)) (q (w 0x236c1a780811352 0x3dc53540cf8632 0x15bc518831f0396 0x15443b8211064e) (w 0x17d40a38d250056 0x207c18c80cf19c6 0x33e46080810fa2 0x3494158820f0495))) (q (q (w 0xb44539812d0eda 0xc9c6848081103e 0x76c158824281e3 0xac09e820f1156) (w 0x234404080d11a4a 0x2ffa09ec327069e 0x236409e8145882e 0x26a443b80f1007e)) (q (w 0xd3c06788d31a12 0x23443e8819711b6 0xdcc60088da819f 0x25e684809710ee) (w 0x25c07186f70409 0x21da04bc81f13ce 0xac19383a31352 0x25e0408d09012e)))) (q (q (q (w 0x102437b83f50655 0x33c04b831912ba 0x16c02980510fa2 0x404107843c80a7) (w 0x76c1db8bfe812f 0x236c46c8ce311a2 0x3c606d8144819f 0x18d406884170ee1)) (q (w 0x162c3364101913e 0x12cc129842b084a 0x8ec2318bed0132 0x32141fa803b0386) (w 0x25c692801b0262 0x40443b83970292 0x236467180cf01e2 0x236c1aa8081017a))) (q (q (w 0xee468802b0fa2 0x21dc54a8b7313f9 0x187c1b483970bc2 0x7e413e828107aa) (w 0xb44125815103ee 0xb8c01f88d31a12 0x234401d81230ce2 0x2f4015805b0102)) (q (w 0xee029888d00a2 0x884086810306b9 0x48c1cb80210732 0x102c11040998ce2) (w 0x14e43598283131a 0xf5413e825d13a2 0x1c0412581510132 0x48c40f8081007e)))))) (q (q (q (q (q (w 0x26605e867105c6 0x262067c2330441 0x14c446805100b6 0x14404040998076) (w 0x2344671810081e3 0x4b446d810510ee 0xadc46c83a31a4a 0x2f4015805b0fa2)) (q (w 0xec029888d00a2 0x86a086c0f10132 0x223405e88770702 0x48c08088d08247) (w 0x234c2d183a311b6 0x26446c80f1021a 0x144029802b0076 0x109201dc05b0fa2))) (q (q (w 0x2bc51f405182f6 0x1dc43b7891b1362 0x85c18e40538b46 0x102c02684d880b7) (w 0x1ac05e8942809b 0x234c1aa84548133 0x312c46d87d10a1e 0x237443b80b7177a)) (q (w 0x2364446802b0076 0x22bc34c40b791a2 0x1d8c2f18293085e 0x257407f87f081e3) (w 0x24a407888d3075e 0x1dbc3bb86e70e7a 0xbd431a877b0ee2 0x137c4688725016e)))) (q (q (q (w 0x2374262802b11aa 0x2de01d88d919c2 0x3c605e80811285 0x102c1e080910985) (w 0x6c45af840911a6 0xec4468bbd0806 0x24469282ec8123 0x41426c888d0816)) (q (w 0x2445c822e8123 0x3243f8410d864a 0x2405e839c8193 0x3fc6338d6a8247) (w 0x16c43f8801b170e 0x23741d788090812 0x309c05b802b0076 0x1fc44a081a2827b))) (q (q (w 0x5f61718150828b 0x309c0bc81650eb1 0x1b8c2ac874882cb 0x5141c38ba1129a) (w 0x1adc11480611a4a 0xfc10088d103c6 0x2dc01d88dd0b36 0x2234015809110ee)) (q (w 0x5e609e88d3184e 0x20620bfc1bf1741 0x92c0fc830d16e6 0x15b40bf80bd05c6) (w 0x234401582f50b3e 0x22340488877016e 0x5941fc813d11a6 0x169c02b40b782f2))))) (q (q (q (q (w 0x24443b80b70102 0x5941fc813d11a6 0x1840a2405782f2 0x78c35b8d250452) (w 0x3c42d3820111a2 0x15c1c387f101fe 0x21dc613813d11a6 0xac01d88dd0122)) (q (w 0x28c43594057911a 0xbc43f888d30356 0x44c4858877070e 0x1f445258c6913aa) (w 0xbbc1aa85d503f2 0xa6c4d889290452 0xad435e86930726 0x1dec3b8876f057a))) (q (q (w 0x1d6446c86351942 0x16b40f187af1a4a 0x1f4036807702d6 0x235445080610102) (w 0xec46d88dd0056 0x223402b88c111a2 0x234c5188d168123 0x7e464288d90fa2)) (q (w 0x6c0b5838d0086 0x3d407d80bd145e 0x2354094813101ce 0x1af4373802b11a2) (w 0x9343e840438d26 0x26c402180d101c2 0x1dec3b8876f0e7a 0x25043f880910c6a)))) (q (q (q (w 0x15c46d88c11082 0x2234015803b11ba 0x7b469281308087 0x250402185ad017a) (w 0xec46e88410fe2 0x230446888db0056 0x10e048888d00ae 0x338c684821103ad)) (q (w 0x2de468859b0b5a 0x92416b832903ed 0x3ee18c82110496 0x92c12482d703ed) (w 0x83c692812c827b 0xfc16881d714e6 0x3ec469817511b2 0x236c46a881f1142))) (q (q (w 0xec46e832511a2 0x2440218877016e 0x8aa02bc88d00ae 0xe4c1aa87d11496) (w 0x2dc02b86350ee2 0x2440218877064a 0x223401588db11a2 0x236401f809e8087)) (q (w 0x172c6428d570d26 0x18d408e84f30ef6 0xc9c1a4881f193a 0xec46e88db0286) (w 0xb9417540578086 0x8443f8824b00d2 0x166c6718d090022 0xd240a1832700ae))))))) (q (q (q (q (q (q (w 0x234401d88dd11b6 0x50c46d40578086 0xde453540918086 0x1364048832713ce) (w 0x207c02b88c1020a 0x229a02bc02b11a2 0x27e0c98811068e 0xaa05bcc350fa1)) (q (w 0x257407f87f1075e 0x51601d88dd1a12 0xdd411b8ced0625 0x2374647877b0dce) (w 0x59620480430076 0xafa0bac223025d 0x5d40738a15055a 0xb1430d83b90326))) (q (q (w 0x59418c85b111b2 0x1be41ba83ad11aa 0x1dc439e877b0dce 0x15c43b81450c6a) (w 0xec46e804311a2 0x310c05b4165803a 0x3a467740b781a2 0x4a40c9809f114e)) (q (w 0x29408780e7016e 0x235445082f5174e 0x1a4c373877706ea 0x18d43b789b10ef6) (w 0x2374021805710ee 0x594469802b0076 0x260a28009003a 0x236a00ec40b077a)))) (q (q (q (w 0x2dc0948193114a 0x1be41ba82f5003a 0x51431a877b0d26 0x2374021805710ee) (w 0xac00486f70076 0x175410e85768013 0x18bc17d829518d2 0x246c50a83130166)) (q (w 0x131c37c86e70e7a 0x1c646d4877b0ee2 0x7631b83750c6a 0x2e740738cf70f19) (w 0x64c06885730252 0xa8c1a483c513f2 0x742cf802b07ce 0x2446088db0c6e))) (q (q (w 0x15c43b837511a2 0xec46e88d51142 0x2e7c1b040098086 0x20404888d0803b) (w 0x87a004c02b0012 0x42c273831d054a 0x54466182488087 0x2e5414e8b7680af)) (q (w 0xfcc05283b311c6 0x1b9c37c837105ea 0x16b450040918d26 0x1c60468070813f) (w 0x9e014802712e5 0x18f2014c69904bd 0x3dc220408d8682 0x2de107831e8167))))) (q (q (q (q (w 0x24dc5c7849308dd 0x18dc2b689c90cb6 0x175c0f385788217 0xd4c2eb8a5d021f) (w 0x8a403182cc828b 0x245406985171402 0x31f402c8351067e 0x190435e8d2d03c6)) (q (w 0xda031c2f50d26 0x1d44e8816583de 0x166c5248d5f05c6 0x2744171816482eb) (w 0xbc20b2c075007e 0x5e63bd876f1362 0x9fa0d1c27d03ed 0x1d341be83830d7a))) (q (q (w 0xfe42228acf02fe 0x15b41d884d91596 0x1f6a0bfccd90402 0x247c51784db1a66) (w 0x2b54100817f01ce 0x17e20bfc9270ffa 0x32ba0dfc315041a 0x2cc08f41d78586)) (q (w 0xc8c1cb81c706be 0x2f40e383dc83cb 0x7be05e8c5283cf 0x3c00c80150035) (w 0xd940ce8083001f 0x79c0f781810666 0x2f40e381670936 0x6d4007401585c6)))) (q (q (q (w 0x159a00cc1c70302 0x6a0b3c4ff0a52 0x3600b800d0026 0x1ff4009c3871741) (w 0x5e48288f11106 0x44c192835f06cd 0x14d4007419d838e 0x2fc00741b58c42)) (q (w 0x2fe0e38a7b14fa 0x67412289bb03dd 0xc5417180bd03ce 0x71c1c88181036a) (w 0x159427f80dc83df 0x816299801883ef 0x3a0fbc1f70ad1 0x7dc299820d8a52))) (q (q (w 0x1184007420f8d86 0x85e6c682fd0ad6 0x23ec0da84830a95 0x87636e856905fa) (w 0x1ae03580750035 0xaba10fc25511f1 0x27a2110c1b30a6e 0x21c40e642298376)) (q (w 0xe920e6ca7f1946 0x77c138422f81ce 0x29fc1b04233811a 0x8de0de8081064e) (w 0x732122c0f90035 0x73605e80810376 0xb1a0c8c5cb0321 0x20405e81c7077e)))))) (q (q (q (q (q (w 0x9ac228424d807e 0x309414483b5014a 0x97651e819f06e6 0x2e64489898d0171) (w 0x2e620483190102 0xc542fa82110b21 0x4c407a806a84bf 0x17d429b866484cb)) (q (w 0x65c455427d8cde 0xbd402c891484ff 0x16631a877b0d26 0x1c0f0855912e5) (w 0x2e841ff820101d2 0xbd407686930d7a 0x1d0408f40078dce 0x220c1cb8898823f))) (q (q (w 0xa0617a83a083c3 0xfca141c34115e5 0xd2403c42898692 0x220443788791106) (w 0xa9656a8b88853b 0x4140408d7f044d 0x5543e84227864e 0xb3c0108224855b)) (q (w 0x19ec5c4422585ae 0x239a15ac02315aa 0x1f4a15ec8f11afa 0x2ea41aa8aeb00a6) (w 0x76c15e86350ee2 0x178430182a90486 0x4c427983c901d6 0x2f40e680e3190a)))) (q (q (q (w 0xa9404080f90036 0x134c1fc8c2309ae 0x2b5415a8225003e 0x14e0158089001a) (w 0x14a075c6f5142d 0x265411e40538e2e 0x2b54266807312f2 0x1eac4d44073801a)) (q (w 0x220c44c87fd0fb6 0xd241708320839b 0x8963e487c70f7a 0x2bc43d89a90fe9) (w 0xda448d89b10c9a 0x18d445387710ede 0x2be27c835505c2 0x246c5fd8af50749))) (q (q (w 0x34c3bd87710dce 0xbd444f863501aa 0x2bc43788931122 0x52c112835509f2) (w 0x223415687f0815f 0x2be0e680af10ee 0x39c1fc8073124e 0x25e20a5c4d709a6)) (q (w 0x134c067816501f2 0x52c4e8825309ae 0xac38b800d00a6 0x31d407384428297) (w 0xd3426b8d5f0542 0x9120b2c14b1a12 0x135c61180cf02ea 0x5941d689d104a6))))) (q (q (q (q (w 0xac006814b00a6 0x8c5de8717124e 0x282c03788de80a7 0x178415e860f070a) (w 0x12cc03880210cda 0x10ac00f848b08ae 0xfd403b8247015e 0x1d8c56a8073190a)) (q (w 0x18d43b8876f0eee 0x39c07c801b1516 0x134c26b8c2307f2 0x2ef438b8053124e) (w 0x21ec49b88788043 0x19a42f083691246 0x249c05786710cca 0x1dec3b786e71362))) (q (q (w 0x39c1fc80730c6a 0x1c5c26b84d31492 0x1f22010c02100a6 0x82029c7d30286) (w 0x86011802b177a 0x912037c0e30035 0x2262038c23f01ca 0x89c0e64073833e)) (q (w 0x14e4007854307ee 0x2be00680210a7e 0x14fc29c83f7001d 0x309c00d40cf8042) (w 0x3a071c0db01c6 0x8429f8539052e 0x1dc4349829c8297 0x89431a81550ef6)))) (q (q (q (w 0x340108543044e 0x2244324886e82ab 0x1f2405c822709f2 0x33c0068155112e) (w 0x222067c3e1015e 0x33e06780b98172 0x2c8c3f987ab0201 0x89c1fb80b9015e)) (q (w 0x194c0678b090ff6 0x14fc29c800f0a86 0x2382057c00d0042 0xfba05cc03f0102) (w 0x3a067c6f50ae6 0x2e405741558172 0x8429f8539001e 0x32142688050815f))) (q (q (w 0x2044f3801b1afe 0x48c05e807107e2 0x14fc29c800f0a5e 0x203a028c0af0042) (w 0xdb416287710bb6 0x229c3b6863506ee 0x73462588f10ada 0x239c3d585ad03c6)) (q (w 0x194c1fb8899161e 0x14e400784450a86 0x1db2038c0210a7e 0x52c0bd8d4d0d5e) (w 0xfc4297824701c6 0x14fc29c800f07ee 0x11a400d40af8042 0xfc415b8809031e)))))))) (q (q (q (q (q (q (w 0x223c39f889682cb 0x3c0b28071015e 0x2be010853f0a72 0xfba0bac349148d) (w 0xdb415d877103be 0x229c3b6863506ee 0x14c27c81430fe6 0x2bc30484450a86)) (q (w 0x14e400783f702ea 0x14e03880210a7e 0x462057c40907a1 0x223c3e481e309f2) (w 0x14e400783f700a6 0x14e03880210a7e 0x2a2c52484a3015d 0x14e400783f100a6))) (q (q (w 0x14e02880210a7e 0x4141928d7f00b5 0x18d40bc888303c2 0xeb4028816511e2) (w 0x3c02988e711f2 0x16e010853f0a72 0x138c478817f1105 0x239c02d8609106a)) (q (w 0x14e4007805300a2 0x16e00680210a7e 0x1cd46a684910f61 0x18d40a5877902f6) (w 0x1cfc3e984f901c6 0xfdc1f8852f0a1e 0x14e40078165048e 0x1f4a038c0210a7e)))) (q (q (q (w 0xfdc038835502d6 0x14fc29c800f003e 0xa0400340718042 0x1fcc46f8879015f) (w 0x1dec349839315de 0x38e31a87711236 0x5dc3e986830fa9 0x38c1a983550682)) (q (w 0x138c31a876f1362 0x16c03883f7106a 0x14c0288543098a 0x8429f8539001e) (w 0x20d4524405b801a 0x3c02d85af003e 0x144010853f0a72 0xeaa028c00d00a6))) (q (q (w 0x13440ca8129011e 0x1f425284250816 0x150c1f883f717aa 0x8429f8539001e) (w 0xec01580510326 0x2642010c0210a5e 0xee2e185bf0482 0x2542028c42d1455)) (q (w 0x3843ea40538422 0x1c607087d280b7 0x2812047c1b913ad 0x8c00440e38402) (w 0x26c4494810a8233 0x52e439824a8217 0x596091835f0755 0x125205fc675017d))))) (q (q (q (q (w 0xea409c844d010e 0x24a41c4816102c6 0x1e040e489f70d4e 0x62431b85190f1a) (w 0x140c007408786aa 0x100c0a741398a16 0x133403a83f50876 0x2dfc266801a80eb)) (q (w 0x10aa0a7c10716ae 0x24c401c41618abe 0x58e0068a728073 0x7020bcc00d1025) (w 0x34321417b801a 0x656006897882ff 0xd8a0e0c00d05bd 0x3407d41c9801a))) (q (q (w 0x36006822681f7 0x1aa0b4c40902d1 0x24d425b81cd81b6 0x6640ff41e181fe) (w 0x34c06a869a8333 0x36403541ff85ea 0xb62112c12f0256 0x1fca113c4990806)) (q (w 0x1414007423d8f82 0x8561a382148483 0x2342121c02311b1 0x1b543f3423d847a) (w 0x21ec12788f0848b 0x61606e8184848f 0x19d4255820f0439 0x94e283864e843b)))) (q (q (q (w 0x49a14bc1bb0455 0x84418f412780d6 0x36c03742a5864e 0x6a4083812680df) (w 0x49e070832701fa 0xd244528ccd0775 0xab603781308553 0x2de09680b700dd)) (q (w 0x26604c806f0255 0x2c1a15ac673041d 0x165a15ec0e10102 0x73400e42bf8bfe) (w 0xb1e19381b3194e 0x882166c0f700d5 0x14e19380fd00a6 0x1a2110c6750499))) (q (q (w 0x26d408f4197832e 0xc941ca8707015a 0x71c15a40ad81fa 0x9361b4831c823f) (w 0xb3e1808d2b0609 0x1ee0e2807b0039 0x9960d482650449 0x19c2fd827b073d)) (q (w 0x996070826484f7 0x1a4c04687e10505 0xa0e3b8891b0ef6 0x1262c180490b09) (w 0xb5e339839b1819 0x233a0a9c1530605 0x844424005800a 0x8446242d990ea)))))) (q (w 0x8446642df91e6 0x170426542e1920a 0x175c06542eb8b7a 0x843ff42ed86a6) (w 0x8444542f18fde 0x8446e42fb9136 0x2fd9182 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,51509734987502575441508606129801043986),(1,51509735024642892240254338878251638803),(2,963839597006733376),(3,71946615464799219882285377224136007711),(4,1835104),(6,14429904936),(7,14631420108),(8,1040432129907859521),(9,93696436957029485011869727),(10,77380661380305077260435496),(11,767599599632803315298366562345),(12,9445881516150522233025),(13,9798992004),(14,101167351988360),(15,16107708528),(16,2089175),(17,1843415),(19,1387146622072692741),(20,311992928795602617047980539934),(21,52),(22,123708011634800),(23,17047003262),(25,557140423225622190197937340471),(27,8560081975006121230376),(28,123709488201878),(29,1720444883825246273),(31,16175145000),(33,69521167556555819269013545),(35,886458763716739102561779728391),(36,487302628465918862921508967378575197306920),(37,963876435411075158),(38,14429528199),(39,334275850904669487002749829159),(40,115459168029208073919512627),(41,9408920465209780592680),(42,3210026233041367851037),(43,574473698252265853157117050920),(44,2150192929464553828238399742648326),(45,126453837250588),(46,544741073306250971324034293813),(47,11437373171306787676191),(49,589387670849199347583846101153986721947677),(50,139654150996065),(51,1148550411231813822),(52,38388006850631809420754975),(53,9799016488),(55,1220742),(56,10000039964),(57,864759304685887519),(58,1085485718233456680),(60,126041880452186579355344956),(61,1013411083510226984),(63,1085491220153893021),(64,1122344),(65,9445881516150522241184),(67,11602063195353064818041053460457814066566470541332),(68,16108011625),(69,716158662146629732),(70,1387177408666705940),(71,86321730322577),(72,8782545827966073633790317451190319),(73,14093884491595489222703),(74,64684652621345413556518967),(75,1148524020133584936),(76,477900471655492755365113954334),(77,11363464595622852960301),(78,11363757329598631878676),(79,10920927384338698674214),(80,995348298569588789),(81,1720444883153936415),(82,1396149973036736519),(83,131953677484137),(84,15385147575053326917677),(85,4686036004056255078429),(86,7600927853712470433936),(87,589420237320466813160330646854679151321119),(89,140200686051475),(90,113945944534685604750417968),(91,828762946817556520),(92,16174915624),(93,13208422760010325221414),(94,12953526312),(95,1085491219684401309),(97,933445177628094913627862523957),(98,32040039488516880866050069),(99,15827698258648691277843),(100,767590532135645793129123807285),(101,1711437685778645052),(103,794795288027348263270214967333),(110,15101280465),(111,87971467542661),(113,93696436957034982704324649),(114,119860593139845),(117,1873594756127752224),(118,11437229051169969790983),(120,7121118805176845926430),(121,96719378794475644867059741),(125,8523265057949247143976),(128,37783101295547710678949941),(131,100615985537171),(132,16107044928),(133,4605276767710307142546524546651228236683886636),(134,118210453495943),(135,107599010100150317097590829),(137,106115154313363),(140,1761376),(142,572025879401398332),(143,17114603713),(144,15101100189),(145,118210453102632),(146,557139515682765811276030509101),(147,100615985537064),(154,1144031963700494431),(155,1032478867289171909012273487901),(156,14832746653),(157,1753254225954763819422961832527388271059811970501207703556),(158,70124818809614544049045544),(159,14020520860264572559389),(160,64684652621357510466453590),(161,563005483121025065),(162,37783433336941040000999469),(163,1071984270166253608),(164,106115154305160),(165,70124486687155874228633640),(166,1013431975707672733),(167,118209782210717),(168,8560118009300698333224),(169,114859316620748507757060116),(170,132505782566952),(173,3837341632337058996253),(174,628928551911639402836749172764),(176,9482671412710150275208),(177,1044935728998449284),(178,8302003213204404215848),(179,9445881507354026573984),(180,1044962122244219013),(181,563012082606710825),(183,558499136123879454),(186,864776898751209525),(187,819740898182479925),(188,108314177495172),(189,8301904123566436360336),(190,72846340790327503167225896),(191,968354193227153462),(192,1153054010859167904),(193,1004420928095117408),(194,1148541614668636317),(195,100615448461398),(196,14020097521897922011165),(198,968356941871964223),(199,1080990918592037060),(200,114852565058370488725053469),(202,118210855846020),(203,38388006850631809420746781),(204,38388006895676051561898013),(206,123708011634728),(209,12684927108),(213,66195809783272061550067844),(215,1040449720550473860),(218,9445746398264686805151),(219,6789226065828391346262),(223,132506654728232),(224,1013410531606822940),(228,1013416031312650268),(229,4888635180924712954782132078682152),(230,10000343080),(231,309071608233917839066560810585508399901809738808180740),(232,314474553079777633937241112607),(233,11363685274753373151252),(234,139647976980508),(235,89464310973525958196338696),(236,1044935730005311528),(239,33853944789819433645621292),(240,968380035106070568),(242,1148541612991111208),(243,9445746381770938777640),(245,7932964723096904826934),(246,106115221414023),(247,633902075796031328450883387432),(248,7708078258839841491549495354630173),(249,11806208975237504294929),(250,314468810017930061362114166815),(251,140752589668512),(253,15385147560757058314260),(255,51509329287318229683933761471288352774),(258,9445881516150522372289),(260,8892375605650248097928),(261,4828255632155160073100154185134072239816556584),(262,1148541615004565708),(263,140754602959008),(264,127005875298344),(265,127004801294376),(266,96718751479049957876867101),(267,9445800442560465469600),(268,262462633466165444101101944862),(269,7932969247587387342902),(270,8892375602350974836896),(271,25502941291),(272,132506252222504),(273,105565532897321),(274,828750302903713832),(275,132505581248552),(276,869295893689467013),(277,101165808459912),(278,19647332212729982784610326),(279,421975226310574588566271519529744436707332),(280,20770505944286248660761481791565717532),(281,567642165837541605569224058171043128639508),(282,7708216907519667890909367100678188),(283,123707340333096),(284,557139516642199178836859674678),(285,123160135065756),(286,968374531910271006),(287,106115221397654),(288,123709890969806),(289,131955824656480),(290,450657931555789195922005999669),(291,569507428882044846040993407017),(292,8560118003803140194344),(293,8560118009300832550952),(294,101167351906367),(295,314474553042879622396837797929),(296,307041168638452088749129302044),(297,1148550411231936669),(298,208920095203435),(299,10671546500),(300,34155991763765507312132125),(301,314474552710815711071929016361),(302,53175407640847886449845611897240748063),(303,1148550411634270248),(304,8892199939422297325608),(305,4259615217133407014784872632749628052252082220),(306,101165741350952),(307,1950088878778253332),(310,4685941404821157568541),(312,15385147566805177770004),(313,123705595445384),(315,37781330218940160975093792),(316,38388006954214600514904086),(317,633902378027490735708811419831),(318,1148550411634614431),(319,3837215530447645433885),(320,11363757329598632009769),(321,1697964820047290421),(322,252559717098202302111119622148),(323,93095183987895063867220021),(324,130870831952070099880812585),(326,1013432525396369508),(327,933445177628094913627862581301),(329,1052364497245899770231578312751),(331,106115221397640),(332,8080520668986331078804),(333,126035128867289459990110249),(334,1032535088907419422283899781173),(335,8855301951524280041616),(336,126454441254942),(337,314474552784620701765276704800),(338,127005875159080),(339,881451091072486303439392251945),(340,8194885799283260360115628999442449),(341,508929300297293832),(342,101165808287878),(343,77077876473537962840424607),(345,115464222261430136812830767),(346,140202833617056),(347,15503908999),(350,1013416031379759144),(351,1148545463832141990),(355,123707340349480),(358,100615448502312),(359,6247244621162274594912499157671942),(360,1044961571749560453),(361,1072164286016540534145626316841),(363,1148548761964257439),(364,100064014549046),(365,166648580919173126),(367,126452293746774),(368,8456732758),(369,132504104607784),(370,132503030603816),(372,1085494518219407493),(373,1603340298195738665),(374,14020097521898190446637),(375,1387177408666705956),(376,86869875015710),(377,8855265905683622715524),(379,38388006850631808145678353),(380,139652406165600),(381,105561572687936),(382,123153758814294),(383,7464808181607777688554819541139497),(387,932352885542494341),(394,132506789404712),(395,6715263396914370191391),(396,15638257704),(403,12416639016),(405,127556637982760),(406,58034601211620937035071528),(407,968373985576665118),(408,130870721258093759498174490),(410,5192925804921273141655915116216513),(411,118209782267944),(414,4686036004055584063548),(417,1148544911525994536),(421,11806208965891655467037),(422,15436054633),(427,123705595445257),(428,123709756268701),(429,2535581007851997329148947311476765),(431,1013416031379562536),(450,126035128889807458126962729),(453,58034195288665277151387676),(454,8782545833105299738314094001070109),(455,532352604456918874331065786399),(456,1153054010859307201),(457,126035128849273409461723177),(466,421967749342159459622661977496996930535428),(467,93091014645392451370721300),(481,314474553079777631738687561757),(482,11363757335096324431892),(496,67),(497,13208949690512576405571),(499,93394205601230858849075253),(507,1679517),(511,11437445226701668032534),(515,37782141889190203077427231),(519,123708883902597),(521,127008022642823),(522,1035945575865442438),(523,126035977494082992298827836),(548,113945870734198511432958029),(554,38388006967746293205286972),(559,132506252460225),(562,38385793119740276307656724),(565,131951194325124),(602,13134644792563942072388),(614,13825712261),(648,122408425186410819356295234),(649,1144031963700273247),(674,1148550411634614491),(681,38388006895667805359087654),(708,108202919607636518030991401),(710,4685941404820822024209),(722,124826276857168573564903465),(754,968380035106070664),(755,108203030288100962167349295),(760,140203907621023),(761,13503584177088541343790),(777,4685981958659085950993),(800,11363649242107862032389),(807,1148550411231936732),(810,680123816941158454),(830,421971238626495623837783361260723659489286),(834,1751958533056086060),(835,1823994134176776196),(839,12655038443398636167190),(840,3514653),(841,3547445),(844,1769972931565568044),(846,3219733),(849,59847953106111429574983815),(852,3547423),(861,1711436585125765173),(862,3547433),(864,262472305979671133941301526556),(865,140752589529248),(867,1819512527466643500),(868,1842030525603495980),(869,118208171507857),(874,4686035998006323879967),(878,1085491219013312672),(883,3547447),(884,14942340130748496445506),(885,1878068121400131634),(886,208915598762076),(887,89464347848994209547993124),(892,3547457),(899,869295344135094420),(907,15503966423),(908,572025879132880958),(912,1085495068646211720),(919,963850593599782998),(920,127008022913183),(922,3514721),(926,3416421),(927,4612194980714644938793),(937,210015244607582),(939,119860593524836),(942,945896811412547764048678862926),(945,3481969),(950,468410099401359392),(953,3121256),(954,3137845),(959,126034354072493372836585513),(973,15100780677),(975,132506655137927),(981,85766269542453),(1014,83021986971678),(1024,1148550411231920335),(1028,15503909011),(1032,88517128732700),(1035,11437373174605322534943),(1036,1612345298226036774),(1041,572025879736934462),(1046,1148550411701723343),(1047,3456759802611396243640586916833859183545827332),(1056,4686035992508094652447),(1062,4612194980714175078429),(1069,1148541615004549255),(1087,71946615370702779726509971208621162502),(1092,11437553330685045284895),(1103,468407350286786580),(1106,11806479192865823432736),(1107,468410099535675424),(1108,3837215530447175655441),(1110,101167351988359),(1112,4685941404821627338783),(1142,123709756670111),(1149,9445818464106941382860),(1156,123159665098806),(1157,1720444885033271358),(1158,14093884498192558907423),(1159,1720444882952806462),(1163,3383607),(1164,14093884498192760234015),(1165,3416445),(1168,115463853326531619520241686),(1169,1396149973036736534),(1170,11437373172956055117855),(1172,3383679),(1184,106113677393950),(1188,1148541614803132575),(1194,101709120978984),(1196,725136718973861936),(1198,15503909014),(1201,59380540940356),(1203,88521222651934),(1204,19647258425752038611853334),(1206,833252796777431070),(1208,1153054010859290784),(1216,87421308928054),(1217,1144014365272825887),(1223,3416373),(1224,7181353014),(1225,106115221340305),(1229,963858837386477632),(1231,88521222914112),(1236,3837215534296405893149),(1240,3383655),(1241,1720444883154198590),(1246,1013430876330262687),(1252,314470321470415540720478142508),(1255,37783433305389451108974621),(1257,14020088513049064284205),(1264,1153045214564843713),(1265,38385793119740276106379296),(1273,38388006895662307465281567),(1275,38388006895683748747452445),(1276,1387141674270367780),(1278,1396149973036736550),(1279,13134545706772720951337),(1281,89464680070542517336350758),(1282,11437553318590417379366),(1285,1080963974516547638),(1293,15101173908),(1295,6789122482486601875580),(1296,132506252222621),(1299,140202430685341),(1302,1148548761561579679),(1303,1396146124611698710),(1305,8117414157133750182035),(1310,11437274089915827929119),(1312,14020088513050473570349),(1314,11806353092076122742801),(1316,15435898921),(1318,14093884496542821785631),(1319,11437373174605322559519),(1320,767595366621231942009599991839),(1321,14093884496544566927454),(1340,114859316620751259287593005),(1343,101165808459909),(1349,16106987561),(1351,8855256897381701705751),(1359,1085494518890414216),(1360,1720444885033402430),(1361,1085494518889906311),(1362,14093884498192089227295),(1363,819742001922236439),(1366,139654083887209),(1367,131953610006582),(1368,16107143273),(1369,131951865176092),(1379,1144032512986611838),(1380,11806425149670160670752),(1384,14093884489946423025695),(1387,38388006850631808615440401),(1389,11437373169107428777991),(1396,1657386792460812368),(1403,127557308579973),(1404,1720444884831576111),(1406,342311506240749574),(1410,1711436584052072507),(1411,1013416031379685512),(1413,1148550411231420573),(1420,1720444882952659003),(1427,11806488233050628382752),(1430,11806479192865621934111),(1438,118203875909655),(1439,14093884496543492988990),(1447,140203907670182),(1449,981902380337037398),(1451,14429905031),(1455,9371954918371362455710),(1458,77380661380308928101482700),(1461,3456759802610970310560007358970267057571020804),(1462,1044962121573073032),(1466,1085495069048955046),(1471,14430101663),(1486,14020088513050138124341),(1488,11437445230550093045801),(1491,11437553318590417379350),(1495,1035950524204638342),(1499,1013411083510341768),(1502,14899929271),(1508,101165808386183),(1516,2547816),(1520,16175128783),(1521,716158662347915399),(1523,864791194751910036),(1525,140203303690447),(1528,1013431976714305617),(1529,11806488200064943972400),(1535,3407976),(1536,4612154428526923341853),(1545,14430101654),(1546,87421241950353),(1554,11806353092075787255839),(1555,1761415),(1557,11806208974137992667153),(1560,1044962121035686024),(1561,1387141674270367764),(1562,11363487112521276694548),(1568,13577312602188096593959),(1570,11806208975238309601309),(1572,123705863176220),(1573,15503909047),(1574,8892344050210917433480),(1582,4686036001856560750623),(1583,123709487833235),(1584,127008694296791),(1587,120410952949910),(1588,2576128491667288936085707345477676),(1589,1157565307067269232),(1593,11363649248705133297709),(1594,126456051867702),(1602,1802373),(1604,671093523109830709),(1605,123705862881296),(1606,34155991619643720757125137),(1607,15503908887),(1614,572025879132864572),(1616,468400752277356552),(1624,123709958094993),(1628,8855446083207178076304),(1630,96718677764131257546350633),(1643,864778549764063296),(1649,131956428578912),(1653,63473212966837899587181743815665393708),(1666,139653412798569),(1668,126458870440032),(1673,9408920465212465315952),(1678,11437553313092724973609),(1686,11363649245956488470569),(1693,7084369465202650300469),(1694,107601666449312979251273769),(1703,421967749017621098016838501415330152423445),(1705,14765555869),(1708,7896026205551691227270),(1711,126456722956352),(1712,1080990364875956252),(1713,131954281095232),(1715,15237582609869884022815),(1722,29318849481636657039179805),(1727,12349259909),(1739,968374535534575763),(1743,4685909879623765975069),(1748,572025879535616062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506352 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc16463802111f9 0x54e1a981d302a5 0x227c3bd826f04cd 0x26c5f941d38c6a) (w 0x29416d409b868a 0xdfc177830f04cf 0x99c4fc426f85ea 0xdd45d381f1078a)) (q (w 0x15b40a241f18692 0xa541488da8828b 0x1dec35e8af9013e 0x18dc31a876f1252) (w 0xc042b886ea813f 0x99e3bd86930ee2 0x3184148c0dd16d9 0x23a401088c2852b))) (q (q (w 0x232c0108902861b 0x61651381848623 0xbe2189cd2d11cd 0x2ec32c42f98042) (w 0x6d205dc5ef03fa 0x1f3a0fbc1f70d86 0x3a0fec7dd0042 0x54a18ecbeb144e)) (q (w 0x1dc448d877b0d26 0x246c05489d282a7 0x26f41ac800e8153 0x2aa190c5071436) (w 0x294a191c5cb0b52 0x24a452083e303ea 0x1dbc224891b1362 0x168c41186350ee2)))) (q (q (q (w 0x7d631b86090bc6 0x1f620d6c1ad0641 0x1f743ea87bd04fa 0x1fec0d687d884fb) (w 0x94c400820c8643 0x286c28381ad0ffe 0x3c27f864e84a7 0x1f743de882d0a6e)) (q (w 0x286c190803f04a6 0x90627f824084a7 0x13ec3b7836f0215 0x18d4453814509ee) (w 0x18dc1a4859f193a 0x193c41682408217 0x50c4614145807e 0x1fcc39888788483))) (q (q (w 0x862190c5ad1492 0x78c04f890b05de 0x53c26b87d30a1e 0x24a43bd86930222) (w 0x1ba2088c3210ede 0x1b1c2ea89b3167e 0x27c14d82ef0432 0x4443f9809f83c6)) (q (w 0x1dec34987710c6e 0x446190876f1252 0x18dc088809f10f1 0x24a43bd86930ee2) (w 0x8ca04fc3210ede 0x1dec349877102a6 0x1fcc0d687d28223 0x2a8c1fa801a82a7))))) (q (q (q (q (w 0x86601f806b0e42 0x9c210ec9410439 0xd242e5841701a2 0xffc59e85888467) (w 0x2dd40e542718b4a 0xc7c4658187022e 0xc9c0408c4b003a 0x72e2cd81178422)) (q (w 0xbbe46980231189 0x312c46141cb8396 0x72c2d486090112 0x1a744b480d68397) (w 0x1c940f480e70fda 0x137c18083030252 0xdd415183e70326 0xd240078545119e))) (q (q (w 0x222c1fa84050182 0x2a7c10c82f500de 0x21d43cf82210e42 0x72c2cd80091186) (w 0x321206bc0b90102 0x89c0d7818316be 0x8415b87170412 0x35c46641838102)) (q (w 0x35e2cd80b90306 0x35e06b82431195 0xbba0c1c2e51899 0x1ac09440d781ae) (w 0x72e07f81b318be 0x338c46180810529 0x8262d486090b36 0x89e20284970851)))) (q (q (q (w 0x6a104c20901ad 0x3e4081806b0452 0x16a446f4229844a 0x1fba06bc20901ae) (w 0x2edc3e788cf04da 0x204193823704be 0x552104c2211116 0x18d406188cf0a8a)) (q (w 0x89c445820910ea 0xc541f080810442 0x7ba0aac8cb118a 0x19d41af81e70346) (w 0x79e05e81a385c6 0x35c00481551199 0x9b40ff8c3482ab 0x29417a869307c2))) (q (q (w 0x18d43bd86e706ea 0x29414283b283df 0x72c3ff8983147a 0x27e4068800303d2) (w 0x841f08349078a 0x2562001c2f518e6 0xc6414841cb8562 0x8c0aa41e98102)) (q (w 0x826082824c82ab 0xc9c104828f11e1 0x23c2104c63507c2 0x246c104887b03e2) (w 0x1dec3b886e70d26 0xb7c47580d70c6a 0x5560aa80088413 0x1f3c44580bd0579)))))) (q (q (q (q (q (w 0x18dc2e58323173a 0x18d43b8891b119a 0x2ffa113c8c30012 0x230c46682438466) (w 0x79405e8140849b 0x233c126888b1336 0x55406b8009044e 0x89e10883368283)) (q (w 0x8240f4cc6103d1 0xcc413142098282 0x55c2e8838709ee 0x27405587f30c9a) (w 0x1a4c1f0832306aa 0x29043b789290ef6 0x18d43b8891b0c6e 0x2f4114415785ea))) (q (q (w 0x7a60f481408453 0x3e4081835f0035 0x71c19187d5044a 0x237c44888f1017a) (w 0x5040aa820903d2 0xc1400182e082ab 0x1dec34986e70df2 0xb7c11382d90c6a)) (q (w 0xd7c563812a8007 0x59605e81c702ca 0x554186800305f6 0xe0a0802101ae) (w 0x22064c0ff0191 0x5e415240038006 0x1a40c1831681af 0x35c47687e70162)))) (q (q (q (w 0x1014005800f037e 0x2a7c05c82190e42 0xc54040879f0956 0x2e00180090692) (w 0x35e15280f70431 0x2e004800b1106 0x1edc3fd819b00d1 0xc9c03d82c70692)) (q (w 0x2400588811202 0x35c004400b8006 0x5040d1886e8283 0x5064aa86530012) (w 0x504440819d112d 0x82a005c00b0012 0x15cc5ce878d0122 0xd241f087f30fee))) (q (q (w 0x86407a8be68123 0x34404880f58366 0xf9c31a8c3313f2 0x18dc06183491082) (w 0xc2c001800907c2 0x243a0a0c375075a 0x1a3c26786e70f32 0x3d45538135174e)) (q (w 0x1e7c54f806f07f2 0xc2c32984c50102 0x240a08375075a 0x3d43f441358006) (w 0x5063cf822100de 0x19d436e81b50721 0x21040a04155838e 0x2409a81e71132))))) (q (q (q (q (w 0xc005830b0ca6 0x50633b81f6826b 0x5e60d98653075a 0x240442087fb0212) (w 0x2c0018009026a 0x1fcc1648ad68017 0xc9c03d82c70f62 0x4d63048aaf0b52)) (q (w 0x282c1bd82c70fe5 0x18d408e828f0b96 0x241f08349026a 0x1ff209ac6090006) (w 0x1ec16387b90c26 0x4d45588883064e 0x27e209ac0090c12 0x5e41f386350122))) (q (q (w 0x18dc42080c30692 0xdd4001800907c2 0x143c0d985688123 0x310404987fd0916) (w 0x24a46b38763140a 0x1dbc3bb86e70416 0x239c47c86350ef6 0x4d41ba80911562)) (q (w 0x194c1f083ad0cee 0x24600180090c12 0x24e0ce82c70fd1 0x71c1af89810131) (w 0x2554049886f0fce 0x9d414f831a8133 0x67403d81d90496 0x4d618c80810422)))) (q (q (q (w 0x2c1c03782130279 0xc6409a886f06be 0x182400489550102 0x18243298140827b) (w 0xbcc07841418366 0x50405e835f017a 0x24400486090366 0x20411587bc81e3)) (q (w 0x25b43fe81c70646 0x2407887e90fe6 0x2ac45ec40f18122 0x4f407888411112) (w 0x2c30480030122 0x12ac05c88fa8017 0x35c442866f0bea 0x1ac1244091862a))) (q (q (w 0x97c152802f01ee 0x35e18a83270422 0xafc0ec840f02c5 0x8442cd80a70102) (w 0x229c1b4831a814f 0x1fec3db819b014e 0xc9c108805300f6 0x240c48088810692)) (q (w 0x1bc07a40538122 0x2c40c140918f3e 0x101c0cd81bf0f76 0x3c2a289050ffe) (w 0x1e7c54f80b9080a 0xc2c1d680910102 0xc004800b00a6 0xaa404286868123))))))) (q (q (q (q (q (q (w 0x4cc0d080c702be 0x1a4437a818b0f6e 0x1b644c786610d46 0xf41098147081a) (w 0x344037811b1866 0x24041a488f507c2 0xfd40b040858102 0x21409440b1990a)) (q (w 0x9f40588257025e 0x6cc29b818503ee 0x240c001800902e6 0x344c65840858102) (w 0x66c28383f70f6e 0x1fec4b484071566 0xc2c2cd8085151e 0xd24481805305ea))) (q (q (w 0x2400580911202 0xc6404240c78006 0x1dec3738a510ff6 0xc2c04880c70c6a) (w 0xc004800b00a6 0x21e4557824280a7 0x2ab2042c6091106 0x1eac0e54091814e)) (q (w 0xc6411b801d0496 0x24410883270102 0x1bd407940918c12 0x84c206898f0d46) (w 0x4a4068806f1866 0x7dc55980b104ae 0x16a42cd81b3030a 0x29e30480810692)))) (q (q (q (w 0x1ec46588c310419 0x2acc0cd850707ee 0x29c3f98055080e 0x2ac42d48aad0102) (w 0x24404286090b36 0x1eac644812880ab 0x19dc058818504ae 0xeb4040831903ee)) (q (w 0x1eac44f40a78366 0x29a063c0d101c2 0x24404280550c12 0xc004800b00a6) (w 0x1fcc11987fc814f 0x1dc43738817014e 0xbd402a86350ef6 0x2c0298091010a))) (q (q (w 0x52029c0030012 0x35c43788850ce6 0x544aa8134802b 0x56004800b00a6) (w 0x54437811f1109 0x5602980090016 0x226c2028545001d 0x2041108a9f0172)) (q (w 0x2ab408f8d6280ab 0x2f246ac805c8123 0x7542838265047e 0x71c05e83550fba) (w 0x240c482889b0202 0x24418584c511d2 0x13c08a40a78012 0x24940668a2f0706))))) (q (q (q (q (w 0x9cc3f4816d01ce 0x31240c2850701c2 0x1aec19c835502ea 0x22642e5810114f2) (w 0x24262888f1126 0x1dec34986e70616 0xc31a87711236 0x24084811f0102)) (q (w 0x5402a8091014e 0xc004800b00a6 0x4ac0e6812e8017 0x38404e87c8802b) (w 0x3445f3404f81a2 0x216c20a4053878a 0x19bc0a2842904f6 0x204255803f0172))) (q (q (w 0x224164876c80ab 0x65c479805511de 0x1ecc3fa87d50326 0x1ec1638237003a) (w 0x23c41a48009064e 0x20400184c50016 0x6cc12b80528123 0x21041ba87f507ce)) (q (w 0x14e43d83ad11e2 0x23cc0a2885b175d 0x2e421482d100a6 0x131400584ab007e) (w 0x14e04080030012 0x14c47780890201 0x23c41a4809110f6 0x23ca029c00b11be)))) (q (q (q (w 0x95c3fa8841056a 0xd7c0ce801510f6 0x14c44881c7017a 0xc004800b11e2) (w 0x21d400887ee8017 0x312c197895c80a7 0x8cc075405380a6 0x84408b824b0b52)) (q (w 0x67c18682d9064e 0x2041a480530daa 0xfd40d740538632 0x20420482b70656) (w 0x35e46680918632 0x14e2bf800b00a6 0x3ae0d4898117cd 0x15fc00584dd00a5))) (q (q (w 0x3c626e800a80a7 0x97400540f58afe 0xc0416d8302822f 0x15cc2a8833c8237) (w 0x16a408041338546 0x2fac516800e8203 0x2d3c0fc827706d2 0x17d405c831900a6)) (q (w 0x4d62bf800b034a 0x31144d480cf1ae9 0x13e409a82f106e6 0x233c17a857f0016) (w 0x23341a481010622 0x33e02980911186 0xbc40cf83730461 0x2e406781fd063a)))))) (q (q (q (q (q (w 0x23341a481010622 0x15fc00588cf1186 0xc64048805305ea 0x33e2bf800b09ba) (w 0x1bcc022891703fd 0x85411689e308ca 0xf840d283471b3e 0x18d2022c37505ea)) (q (w 0xa3c1f383010266 0xf8446188cd0692 0x24417a857f0016 0x137402980cf06ea) (w 0x252029c57f0016 0x33e05e81bb0452 0x1417083550201 0x33c0fe8091061a))) (q (q (w 0x542099c05305f6 0x13740994135805e 0x233a099c57f0016 0xb6417d83431896) (w 0x4ce029813301ea 0x222a09ec1ed0559 0x50607a80530122 0x7a0a3c1bb0451)) (q (w 0x273c19181db02fa 0xc6446182970f9e 0x50405e80910102 0x4cc2bf800b0c6e) (w 0x4f2099c2f501ea 0x4cc06b413d8362 0x312c43740d781ea 0x3ec43a41339116)))) (q (q (q (w 0x255409980910102 0x14e02980f501ae 0xd40358be308d5 0x5c451984c31616) (w 0x6cc19c80a10f56 0xfd41418028806b 0x2f9c07382571246 0x1b9c18587e912ce)) (q (w 0xa63bd8693009e 0x17c40ba8101112d 0x226c44987e90052 0x179c44b4029911e) (w 0x226c3f480290be2 0x1cf4087876f1362 0x223c2b686350ee2 0xfb425a88968053))) (q (q (w 0x1f2410781210cde 0xe92048c88f1892 0x24404e864101a6 0x43c014805f01de) (w 0x1dc437386930e7a 0x223c31a856d0ef6 0xf84449889b1abe 0x1e40a9402985ea)) (q (w 0x2c14117409184a6 0x64c0ad8be70152 0x34c48d830b07c2 0x20ba050c349113e) (w 0x2843b688a504d2 0x87c012809101a6 0x1a4c48d8a4f13f2 0x1dec3b886f90dce))))) (q (q (q (q (w 0xf8431a80c7113e 0x3c4014834905ea 0x14a43ab402980a6 0x2240a280b9105a) (w 0xa42cd8d050b3e 0x3c402984dd0012 0x34c41789228053 0x1f6c44f80e70c82)) (q (w 0x6cc0c2803517ce 0x31cc3fe84dd0012 0x1dec3738693149e 0x24144738635018e) (w 0xa41a688f91132 0xc2c02983e101e2 0xad4053402985ea 0xeb400481c70442))) (q (q (w 0x2f9a014c4dd0052 0xecc0c983730fda 0x7e401b82b10776 0x9401f8b6b05a2) (w 0xf144fc831103b6 0xf8414383490466 0x1dc446380810616 0x15b437380470df2)) (q (w 0x222c639876f1362 0x18d43bd869305ea 0xa416f830d0b3e 0x9601488cd00a6) (w 0x1f3c4cd81911199 0x2f40678005012a 0x1dc448d8025075a 0xb7c186859f0c6a)))) (q (q (q (w 0x52012c0530052 0x1e2014c01d059a 0x18d43bd87710d26 0x267c02a8175112e) (w 0x223c00e84dd0012 0x255443788991abe 0x20401280531136 0x216c5d78428806b)) (q (w 0x137400481450956 0x214440803f0172 0x2040128053110a 0x1543ec4037806a) (w 0x8dc64587dd0592 0xfc02a8134808f 0xc6a03cc3270102 0x17cc1fd858703f2))) (q (q (w 0x15b402486c90eb6 0x1edc4728b2d0582 0x3ca024c1930ff6 0x11c03c80490466) (w 0x1be448d89b1043e 0x1dbc1b4828b0562 0x229c3b6877b0ee2 0x64c1a480250c6a)) (q (w 0xc9c03d800b0052 0xd426e8009058e 0x222023c03700a6 0x240238d0500aa) (w 0xde029803709ba 0x2041688163016d 0x32343dc4047864e 0x2411b807b0fb6)))))))) (q (q (q (q (q (q (q (w 0x11c01f890109ba 0x220c19380290326 0x14c01a8037069a 0x47c4844035804a) (w 0x13740044037910a 0xdc02ac19d0093 0x233201ac035004a 0x18d418887710466)) (q (w 0x11c186859b007e 0xd443a80531116 0x32e42124037804a 0xa40e1823b082a) (w 0x182414b83f5190a 0x2cc002872f00d6 0xdc1d6809703ca 0xd44678875064e))) (q (q (w 0x1b02012c053004a 0x114c28f851b02b6 0x327438c88a70b7a 0xdd41a483e1023a) (w 0x19dc01f80b0806b 0x13c5f381f704ae 0x1dec3f486930366 0x2043298635006a)) (q (w 0x2f9a01ac84109ba 0x6cc12b8563097e 0x1c8405c84ab051a 0x224150859f05a2) (w 0x20442080350b36 0x9426e80090016 0x23b411c403580a6 0x24a455287e70366)))) (q (q (q (w 0x2e4255876f09e6 0xd244408635193a 0xd4437808518ea 0x9402984dd0012) (w 0x21040ab87bc806b 0x21e40bb81d0806f 0x22400f80370132 0x137400580090442)) (q (w 0xeb405e813d052e 0x2040128053006a 0x240d98be6806b 0x31c5d384dd01ce) (w 0x1b9c44487fd1132 0xde44186350ef6 0x1ff401b80bd0279 0x18d43bd86e71112))) (q (q (w 0x20401a834d1106 0x76201ac02500a6 0x4b406d832d0296 0x225c01f82d102c6) (w 0x24c447852108aa 0x2c04083270616 0x1374004823702ea 0xde01a8053004a)) (q (w 0x13dc634892919d5 0xb041b7876f0baa 0x18d408e8c9d0572 0x18dc1f0876d114e) (w 0x1ef43ce87f30542 0x5d401b80690fee 0x2411b807b058e 0xa40c984dd0016))))) (q (q (q (q (w 0xd4193802500a6 0x1ff2005c03500aa 0xb1c3ed803784da 0x226426e8009046e) (w 0x2c1a68035004a 0x2e01a805500a6 0x175413384730189 0x47444f87191b52)) (q (w 0xdd4461859f0c6a 0xd2431b88c705ea 0x1fbc09387ce806b 0x64c2cf810b1162) (w 0x21d419380291186 0x941f08349006a 0x14c00588c5118e 0x17540628266806b))) (q (q (w 0x18d462e8523113e 0x167c3f783550156 0xa5c461813d0f9e 0x231446382f50102) (w 0x2f4012863700a6 0x11e00580351116 0x34416881630259 0x13e44658087007e)) (q (w 0x64c3f785130786 0xa5c01481490f9e 0x11c43a804b0102 0xf8401a888b017a) (w 0x231446380250ca6 0x2c46680530016 0x21ec06188908017 0x8cc170402587c2)))) (q (q (q (w 0x13140328311061a 0x131417d82f90042 0xa600586350ee2 0x1f6c01ac1a917cd) (w 0x13140f780c70ffa 0x1dec3738ba701ce 0x11e014800b0c6a 0x1fa44b380ff17cd)) (q (w 0x13c0c489190f92 0x1dc448d877b0d26 0x156437876f1252 0xa400586351132) (w 0x1d407080ea80d3 0x1b5414e87c70fce 0x1a4c37381f10312 0xec3b8891b0ef6))) (q (q (w 0x18d43b7892900d2 0x1ae00584c50052 0x239a023c069008e 0x123c2aa845312c6) (w 0x1a6401386cf0596 0x3a4149813b1392 0xe3c612851915a2 0xcec0238073022e)) (q (w 0x2e9c05289b30236 0xbd41ba81ef0136 0x1b9c37c877707c2 0x1cd43bd86930d52) (w 0x24a4034803b0ef2 0x131401486350ede 0x1ac441806b0016 0xd32013c00b0232)))))) (q (q (q (q (q (w 0xee013802980a6 0x2c01180531a11 0x2a843ba811a808f 0xd24103858104f2) (w 0xd2034c37505ea 0x1fd43ea805b01fe 0x154c36a804500d2 0x9c029800b098a)) (q (w 0x31d401380470076 0x14c6af802700a6 0x14c0138d05004e 0x982013c00b0042) (w 0xe3c4fe810903f2 0x1b9c05e83ad070e 0x20400586350ef6 0x2042f287fd006b))) (q (q (w 0x14c478800b017a 0x51c005403b804e 0xa6014803a808f 0x24640f080470f79) (w 0x1dbc48d89290312 0xee05e800b0ee2 0x27dc12582e31ac1 0xe1c4f9851903f2)) (q (w 0x18d42cd82f5017a 0xa84029803b008e 0x18d405e80810bca 0xa4029800b0076) (w 0x6441884029804e 0x15c18682e1007e 0x11c0fe8123005e 0x9c05e84c50102)))) (q (q (q (w 0x18d43b8891b0052 0x3414029800b0042 0x2c01080530052 0x179401187f08053) (w 0xc05e8081006a 0x3422017c00b098a 0x168c08480530442 0xeb400584c50006)) (q (w 0x59417e4003805e 0x8426280290006 0x86a001c0270016 0xf0c440803f15ee) (w 0x1f9c0cc85190916 0x20402385e50f8e 0x844428027017a 0x220c029887b0016))) (q (q (w 0x3e40bf40298006 0x2f4091835f002a 0xa443b8027038e 0x2c006800b0006) (w 0x223413687d08007 0x1f2407187d48017 0x223a006c0030f8e 0xf841a38d3b00c6)) (q (w 0x5600186350ef6 0x227c18481e310f1 0x384175800d002a 0x1cf43bd86930dce) (w 0x34400186350ee2 0x9640fd8898802b 0x1dc40708015001a 0x34431a877b0dce))))) (q (q (q (q (w 0x560018223025a 0x30d417881a903f9 0xbec17a81d3000e 0x5447988fd05b2) (w 0x18d43bd8693098a 0x4b4068812f0042 0x564ae80030446 0xc44883ff10dd)) (q (w 0x1f9c36a8016804f 0x18d43bd86e7174e 0x3fc07380030042 0x23cc1ff82d88053) (w 0x1b9c26280270052 0xc01086350ef6 0x11dc5af402781ce 0x1c5c1fa8c85084a))) (q (q (w 0x6c01380298812 0x5407c810301fe 0x96c12240158042 0x6a400b802500aa) (w 0x1dec37380210006 0x3e406d8be71012 0xd1c52287a4804b 0x62444c8003042a)) (q (w 0x1b9c37c8025001a 0x20243b8891b0ef6 0x1b400d807d0c6a 0x1eea006c01500ee) (w 0x23cc16c82fb03ae 0x1b400d8809001a 0x54030807d00ee 0x18d43bd86bd098a)))) (q (q (q (w 0x234a006c0030042 0x223407180c912ba 0x1314006887705fa 0xc31a877b0dce) (w 0x32146cb8194801b 0x2ef42a48b5f09de 0x1ec40a187b8802b 0x53c36587ab148a)) (q (w 0xc5ab806f002a 0x41460984d90042 0x41c07281ea804b 0x1be401240278616) (w 0x9600686350ef6 0x53c02882cf0f91 0x2ec00a81f90406 0x224403781e31032))) (q (q (w 0xf844ae8b57111e 0x131418589910042 0x24a44d8877b0d26 0x304c00186350ede) (w 0x13641fc8bbd0a1e 0x96012800d020a 0x7cc3d780e1011d 0x4143f8837b0016)) (q (w 0x18d43bd86f9001a 0x2e012888d0006 0xc11e814302dd 0x2c0b9830b098a) (w 0x2e012888d001a 0x319c0268c13004d 0x9608281a90252 0x41426c8c130029))))))) (q (q (q (q (q (q (w 0x9e07080158042 0x229c3bd837710fd 0xf84037803d0c6a 0x131418589910006) (w 0x9c0fe834701a2 0x1314178819f002a 0xbec012802111ba 0x56006800b098a)) (q (w 0xc3442680650621 0x84262800305c2 0x8446e801503fa 0x21fa00ac00b098a) (w 0x229c3b6877b0516 0xf84037803d0c6a 0x131418589910006 0x7f40d2834701a2))) (q (q (w 0xbec46e801501c2 0x3401084c50016 0x22a4001400b8046 0x18fc19f8136801b) (w 0xc3c02c80e90cfa 0xf8417a838701da 0x18d43bd86e70ee2 0x202402140158006)) (q (w 0x9600180770036 0x169c2d6841311bd 0x23ca013c1030006 0xc2d385af048e) (w 0xbe00580210052 0xc2cd81691491 0x4b407c801b005e 0x2c0018223004e)))) (q (q (q (w 0x6c40488de805f 0xc2d385ad00ee 0xbe0058027005e 0x23cc43d80450fa9) (w 0xd601084c511a6 0xee03b88090035 0x4ac0d981a9006a 0x169c01780ff025a)) (q (w 0x2c0018223004e 0x9e005802700de 0xbe01d8169035d 0xd64ae8a490005) (w 0x223c013800b020a 0x2e001800b0b5a 0x234c43b80130fe1 0xb62009c00305fa))) (q (q (w 0x1fca013c30d05a6 0xc5d082d3070e 0x1dc439e877b0dce 0x63201ec76f1362) (w 0x1264609842500ee 0x5c09c87190806 0x18d43bd86e71aa6 0x1f9c28c80030042)) (q (w 0x1f1c0c48016807f 0x21e44ff83ed007e 0x1cf43bd86e7007a 0x8431a87711236) (w 0x1b9c138403d8006 0x18d43b789b10ef6 0x5a01fc5e30006 0xfc43e87e703ea))))) (q (q (q (q (w 0x1b9c005803d003e 0xc01086350ef6 0x77437789f8807b 0xbc416c80070402) (w 0x1af4262803d11fa 0x8431a877b0d26 0x18465040078006 0x364128812904d6)) (q (w 0x37c33e801b13f2 0x29407380e90376 0xe1c68e89210faa 0x14640518919002a) (w 0x1fd4479887b11d6 0xf840098c27000e 0x1b9c00583ad098a 0x1dbc494877b0d26))) (q (q (w 0x1e00180210c6a 0xadc01d80290035 0x8400380139012 0x25c409f815c800f) (w 0x2fc22f86750a1e 0x8431a87711236 0xa60058007038e 0x143c073814d0071)) (q (w 0xe1c48687d51246 0xfc3fa88eb002a 0x7c0e3876f1252 0x1b9c00b86370052) (w 0xc01086350ef6 0x21ea00ac00b000e 0x5443e87e703ea 0x5c31b8029003e)))) (q (q (q (w 0x8431a877b0dce 0xb6200ac00b0006 0x23f417888f3015e 0x1b9c2628017002a) (w 0x8431a877b0d26 0xba401940158006 0x2024005845f0f3e 0x248a00bcc6101ba)) (q (w 0xa9c3fe4033991e 0xfb401983870fe6 0x1b9c00b801f031e 0x18d43b8873d0ef6) (w 0x318406e800b0006 0x34f2019c007002a 0xa40c788791416 0x1cf401988830c6e))) (q (q (w 0x37400186350ee2 0xa6003801518c2 0x63c18683ed054d 0xb8416c8017003e) (w 0x5463080dd0052 0x18d43b8873d000e 0x1e00584c50006 0x4346bf80250435)) (q (w 0x41400583250616 0xc5248007800e 0xba009c0210026 0x14b410b83350f3e) (w 0x71c22f86750956 0x166c2d7801f0026 0x2c0108003000e 0x3c60a81aa800f)))))) (q (q (q (q (q (w 0x4e1fb84cd01c2 0xc47882d311cd 0x26c43b8873d0ef6 0xb4c3e940158ede) (w 0x4c00a81890faa 0x2dfc07f800b0006 0x246c39e877b000e 0x18d43b789b10ee2)) (q (w 0x624176809e8027 0xf8400988791106 0x1c0b9800b075a 0x1dc439e82eb1236) (w 0x2342009c0030c6a 0x4c43b88d305a6 0x26c43b8873d0ef6 0x4e00186350ede))) (q (q (w 0x1314009802711e5 0x26c43b8873d0ef6 0x8400186350ede 0x8c00380ff12ba) (w 0x1c07f80348027 0xc944c980ac802b 0x6c45bf80150026 0x1e005800701fe)) (q (w 0x2332005c0630f79 0x18d43bd86e7102e 0x2332009c2f5000e 0x29fc50f4015800e) (w 0xc4c06387ab0352 0x1ff43bd86930006 0x18d411188990026 0x2332009c8830006)))) (q (q (q (w 0x6b200bc00709ba 0x239a010c7db01c2 0x22243fe8021071a 0x1c466800911f2) (w 0xc31a877b0dce 0x8408f89048043 0x220c00980170012 0xd2469688c28027)) (q (w 0x1a4c00180071116 0x4c31a84dd0ef6 0x5e003854d1212 0xc00382411115) (w 0xc409087d28043 0x20445e481310036 0x27e400080c101a6 0x31c0a1837106d6))) (q (q (w 0xa2440b8349078a 0x18d43bd86930dce 0x617a80090006 0x4ac098807719ad) (w 0x8e44487e90366 0x223c066805d1a59 0x141c0958bc9022a 0xc11187c91892)) (q (w 0x9602780070012 0x9404e8d4f00b1 0x5cc492805f0706 0xbd456d869307c2) (w 0x84000877b0dce 0x1dc448d8255002e 0x4c00182230c6a 0x225c1c2888e804b))))) (q (q (q (q (w 0x226c01287e90be2 0x84000804f0046 0x88c3bd86930dce 0x18d43b8891b04aa) (w 0x5c00480130006 0x21bc0a188788003 0x600980030002 0xa00bc0071185)) (q (w 0x2464002801702d6 0x18d43b78929000e 0x8e137808c8043 0x14445a984670eb9) (w 0xa6c19c85d50532 0x230c1698d2d02d6 0x26c439e83e107ee 0x18dc143876f1252))) (q (q (w 0x1a643aa86c70f9e 0x1dc448d81890046 0x1c46386e71a3a 0x18d43bd86930502) (w 0x1c01087ef0006 0xc1c288c28047 0x8c0028025800e 0x1c01087ef0362)) (q (w 0x137431a83ad0ee2 0x18c51087ce8043 0xf8401288c31196 0xc31a87710ef6) (w 0x231c0108009075a 0x28840054023800e 0xf8400f81550fe6 0xeb400186350ef6)))) (q (q (q (w 0x1b9c44480210012 0x2e01186350ef6 0x2c3fb815511e9 0x1b9c44480210012) (w 0x2e01186350ef6 0x73a012c07102a5 0x27402c80d301aa 0x2b6c349876f07c2)) (q (w 0x1dec373800305ea 0x1dec3738889004a 0x240018771070a 0x13cc2878bf0804f) (w 0x9c376875315d2 0x24a43b8891b0016 0x18d43bb87630ede 0x8c0108009038e))) (q (q (w 0xe4410288e88017 0x1f72013c01f0cea 0xb7416a817b056a 0x18c19c83d905ce) (w 0x7c01386751a5a 0x1b9c1f0892506d2 0xc31a877b0d26 0x8400481c7075a)) (q (w 0x4c000800b0046 0x660418018803f 0x71c33a81550ffe 0x278423c800e8047) (w 0xb5c339850509fe 0x1fec48189490a6e 0x19cc00c40238046 0x8c00f88fd11ea))))))))) (q (q (q (q (q (q (w 0x2c0108009038e 0x23a200cc0130002 0xe1400581c7056a 0xc31a87710032) (w 0x4c00080210012 0x6600389090017 0x21e451081770725 0xc31a87710032)) (q (w 0x2c44080010026 0x41c288788003 0x18d43b880130016 0x69c3b640018006) (w 0x541a480030586 0xfd418384cc8017 0x1f409481870027 0x2c3d681b901c2))) (q (q (w 0x2e00387cf0002 0x6ec19281b70e0d 0x1f3c445800101c2 0x2e00480070016) (w 0x6646181430005 0x1534025888b002a 0x2e00380010016 0x6600a80070031)) (q (w 0x5400287730311 0x4445804b0016 0x1cfc4614005800e 0x1c0018019000a) (w 0x1600a800b06aa 0x4a407b80130ca9 0x6e4070830b00fa 0x4e02480048017)))) (q (q (q (w 0x1ff4635858d1209 0x240407081ad12e2 0xc1618507037a 0x4009800b0f72) (w 0xd5c15540158fb6 0x239c3cd81e30382 0x663ed80010006 0x4c00c800b0f71)) (q (w 0x2e00087db002a 0x20c0c08167001d 0x30ac01240158cde 0x1dec37c87b10033) (w 0xc0a183490c6a 0x49200fc0130016 0x1fcc22981df0116 0x293464e82b31632))) (q (q (w 0x23a428786370196 0x7c25880150ac6 0x1c447281bd0a0e 0x246c3bd86f90fa6) (w 0x18d43b789290ee2 0x4c0a18349075a 0x160058003000a 0x1be40a183490031)) (q (w 0xc00586350ef6 0x70413940198026 0x1ec400fc79b00fa 0x4c0a180010032) (w 0x141c580030016 0x1600183ad0016 0x7445680770035 0x152a005c3250226))))) (q (q (q (q (w 0x1fc5f0801509de 0x17408488910956 0xe4c0b589ff035a 0x1dc439e8007111e) (w 0x31242a680030c6a 0x4841f6850701c2 0x4c00081c91132 0x2c3e44019800a)) (q (w 0x140098c490032 0x3f401b40058002 0x1f400a8129120a 0x12ac3dc80d1038a) (w 0x239c480800d074e 0x18d43bd86931132 0x401680050006 0x2c9c0ef400d8026))) (q (q (w 0x13ec08881590696 0x1be40558c9d0566 0x18d43b789290ef6 0x3a00ac3550006) (w 0x19a406885291436 0x1d3c11a862d186a 0xddc15d868500ce 0x300413f836d06d2)) (q (w 0x1a4c33785f10fe6 0x23a448d821f0ef6 0xe4c016888f002a 0x1400683550026) (w 0x400186350ee2 0x341aa839311ca 0x1400186350ee2 0x1040698afc801b)))) (q (q (q (w 0xe9c3bf82ff1942 0x1af41a382c51406 0x1dc439e877b0d26 0x78c31a87770ec6) (w 0x71c005400f8006 0x239c00788990017 0x3400980050002 0x2d41b7835a801f)) (q (w 0xf840558c9d0566 0x32f41aa876f1252 0xb1431a877b0df2 0x4415740158006) (w 0x1fcc00a88e90a6e 0xb14564827f0326 0xe4c30486f90002 0xd54006877b0026))) (q (q (w 0x18d43b88005001e 0x2c447400d8006 0x3c1aa8393001a 0xc31a87710002) (w 0x5a000c013000a 0x1600180010b5a 0x19bc5b2400b89ba 0x210410e888e801b)) (q (w 0x286c00688e9049e 0x29243cf84ab00de 0x169c2d7859b1516 0xc00085ad11ce) (w 0x1c0058009000a 0x1ec400f87d2800f 0x3447482f7032e 0x4403787f31436)))))) (q (w 0x2a2c524879f0956 0x21e4016888f0692 0x140058009000e 0x16b42d7859b11ce) (w 0x1580030002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h28 h44 h59 h60 h64 h76 h100 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2506352 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3981,(R u1 Z6 1),(R u1 Z6 1)⟩,Z945,(R Z1787 u36 36),Z2850⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4061,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u85 Z1109 85),(R u101 Z1997 101),Z3321⟩,⟨⟨(R u76 Z546 76),(R Z4163 u126 126),(R u76 Z546 76),(R u76 Z546 76)⟩,(R (R Z1310 u28 28) u58 58),Z2359,Z3637⟩,⟨Z760,Z1569,Z2601,Z3873⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4001 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,Z988,(R u100 Z1860 100),Z2908⟩,⟨⟨Z331,Z4085,Z331,Z331⟩,(R u85 Z1158 85),(R u100 Z2048 100),Z3427⟩,⟨(R u76 Z599 76),(R (R Z1393 u89 89) u123 123),Z2401,Z3724⟩,⟨Z791,Z1596,Z2651,Z3900⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4021,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1034,(R u101 Z1901 101),(R u57 Z3124 57)⟩,⟨⟨Z406,Z4124,Z406,Z406⟩,Z1196,(R u122 (R u106 Z2163 106) 122),Z3519⟩,⟨Z648,Z1507,Z2426,Z3780⟩,⟨Z819,Z1637,(R u37 (R u21 Z2719 21) 37),Z3942⟩⟩,⟨⟨⟨Z141,(R (R Z4042 u90 90) u114 114),Z141,Z141⟩,(R u85 Z1069 85),(R u101 Z1939 101),Z3246⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R Z4142 u114 114),(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,Z1225,Z2276,Z3575⟩,⟨Z694,(R (R Z1548 u90 90) u126 126),(R Z2482 u108 108),Z3828⟩,⟨Z897,(R u37 (R u1 Z1666 1) 37),Z2806,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3985,(R u65 Z19 65),(R u65 Z19 65)⟩,Z957,(R u100 Z1799 100),Z2859⟩,⟨⟨Z262,Z4066,Z262,Z262⟩,(R u21 Z1130 21),Z2009,Z3327⟩,⟨Z551,(R (R Z1314 u28 28) u58 58),Z2370,Z3651⟩,⟨Z772,Z1573,(R Z2619 u59 59),Z3877⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4007,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1013 u28 28),(R (R u100 Z1869 100) u108 108),(R u57 Z2923 57)⟩,⟨⟨Z346,Z4089,Z346,Z346⟩,(R u85 Z1168 85),Z2052,Z3467⟩,⟨(R (R u76 Z613 76) u108 108),(R u76 Z1437 76),Z2411,Z3742⟩,⟨(R u76 Z804 76),Z1603,(R u60 Z2658 60),Z3904⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4027,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1039,(R u37 Z1907 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4128,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1202,(R u44 Z2179 44),Z3525⟩,⟨Z657,Z1513,Z2432,Z3789⟩,⟨Z823,Z1642,Z2753,Z3946⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4046 u90 90),(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1077 21),(R u37 Z1959 37),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z524,(R Z4147 u114 114),Z524,Z524⟩,Z1229,Z2299,Z3591⟩,⟨Z718,Z1553,(R Z2486 u108 108),Z3835⟩,⟨Z903,(R u101 (R u65 Z1692 65) 101),Z2814,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3989,(R u65 Z25 65),(R u65 Z25 65)⟩,Z971,Z1809,(R Z2881 u64 64)⟩,⟨⟨Z287,Z4072,Z287,Z287⟩,(R u21 Z1140 21),Z2031,Z3337⟩,⟨Z557,(R (R Z1365 u28 28) u59 59),Z2385,Z3666⟩,⟨Z776,Z1583,(R (R Z2642 u113 113) u123 123),Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4013 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1018,(R u101 Z1889 101),(R u57 Z2928 57)⟩,⟨⟨(R Z352 u69 69),Z4093,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1182,Z2057,Z3500⟩,⟨(R (R u76 Z617 76) u108 108),Z1470,Z2415,Z3758⟩,⟨(R u76 Z809 76),(R Z1627 u28 28),(R u100 Z2679 100),(R Z3910 u114 114)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4032 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z459,(R Z4133 u114 114),Z459,Z459⟩,Z1215,Z2214,Z3563⟩,⟨(R Z669 u69 69),Z1517,(R u44 Z2442 44),Z3816⟩,⟨(R u21 (R u1 Z842 1) 21),Z1652,Z2767,Z3952⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4051,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1083 21),(R u37 Z1970 37),Z3299⟩,⟨⟨Z532,(R Z4152 u126 126),Z532,Z532⟩,Z1233,(R (R Z2325 u105 105) u125 125),Z3608⟩,⟨Z723,Z1558,Z2548,Z3859⟩,⟨(R (R Z931 u90 90) u114 114),(R u106 (R u100 Z1749 100) 106),Z2829,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3997,(R u65 Z32 65),(R u65 Z32 65)⟩,Z982,(R u100 Z1847 100),Z2903⟩,⟨⟨(R Z297 u69 69),(R Z4077 u126 126),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1144 21),(R u100 Z2043 100),Z3408⟩,⟨(R u76 Z593 76),(R Z1388 u89 89),Z2392,Z3690⟩,⟨Z781,Z1588,(R (R Z2646 u113 113) u123 123),Z3886⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4017 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1026,(R u101 Z1894 101),(R u57 Z3111 57)⟩,⟨⟨Z401,(R Z4099 u126 126),Z401,Z401⟩,Z1190,(R u57 Z2083 57),Z3509⟩,⟨Z622,Z1500,Z2420,Z3773⟩,⟨(R u76 Z814 76),(R (R Z1631 u28 28) u64 64),(R (R Z2695 u114 114) u124 124),(R Z3916 u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4036 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1064 85),(R u101 Z1934 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u76 Z486 76),Z4137,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1221,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3569⟩,⟨Z684,Z1521,Z2469,Z3823⟩,⟨(R u85 (R u65 Z868 65) 85),Z1656,Z2776,Z3957⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4057 u114 114),(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1105 85),(R u101 Z1987 101),(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u76 Z542 76),(R Z4158 u126 126),(R u76 Z542 76),(R u76 Z542 76)⟩,(R u57 Z1245 57),Z2345,Z3619⟩,⟨Z749,Z1562,(R Z2563 u58 58),Z3863⟩,⟨Z936,Z1765,Z2839,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3982,(R u1 Z9 1),(R u1 Z9 1)⟩,Z946,(R u100 Z1796 100),Z2855⟩,⟨⟨Z247,(R Z4063 u126 126),Z247,Z247⟩,(R u85 Z1110 85),(R u101 Z1998 101),Z3322⟩,⟨⟨(R u76 Z547 76),Z4164,(R u76 Z547 76),(R u76 Z547 76)⟩,(R (R Z1311 u28 28) u58 58),(R u106 Z2362 106),Z3639⟩,⟨Z767,Z1570,(R Z2615 u59 59),Z3874⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4002 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,Z989,(R (R u100 Z1865 100) u108 108),Z2909⟩,⟨⟨Z333,Z4086,Z333,Z333⟩,(R u85 Z1159 85),(R u100 Z2049 100),Z3445⟩,⟨(R u76 Z603 76),Z1425,Z2402,Z3725⟩,⟨Z792,Z1597,(R u60 Z2652 60),(R Z3901 u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4024,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1036,(R u101 (R Z1904 u69 69) 101),Z3166⟩,⟨⟨(R u1 Z408 1),(R Z4125 u114 114),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1199,(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3521⟩,⟨Z651,Z1510,Z2427,Z3783⟩,⟨(R u76 Z820 76),Z1639,(R u37 (R u21 Z2720 21) 37),Z3943⟩⟩,⟨⟨⟨Z147,(R Z4043 u90 90),Z147,Z147⟩,(R u85 Z1073 85),(R u101 Z1940 101),Z3247⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R Z4143 u114 114),(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,Z1226,(R u37 Z2278 37),Z3577⟩,⟨Z697,(R (R Z1549 u90 90) u126 126),(R Z2483 u108 108),Z3829⟩,⟨Z898,(R u37 (R u1 Z1672 1) 37),Z2811,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3986,(R u65 Z21 65),(R u65 Z21 65)⟩,Z959,(R u100 Z1800 100),Z2863⟩,⟨⟨Z284,Z4069,Z284,Z284⟩,(R u21 Z1131 21),Z2011,Z3328⟩,⟨Z554,Z1341,(R u106 Z2373 106),Z3661⟩,⟨Z773,Z1574,Z2626,Z3878⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4008,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1014 u28 28),(R (R u100 Z1870 100) u108 108),(R u57 Z2924 57)⟩,⟨⟨(R Z347 u69 69),Z4090,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1169 85),(R u100 Z2054 100),Z3488⟩,⟨(R (R u76 Z614 76) u108 108),(R (R Z1442 u90 90) u124 124),Z2412,Z3746⟩,⟨Z806,Z1605,Z2660,Z3905⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4028,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1040,(R u37 Z1908 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4129,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1205,Z2183,Z3540⟩,⟨(R Z665 u69 69),Z1514,Z2434,Z3791⟩,⟨Z827,Z1646,Z2764,Z3947⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4048 u90 90) u126 126),(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1078 21),(R u37 Z1960 37),(R Z3261 u125 125)⟩,⟨⟨Z528,Z4148,Z528,Z528⟩,Z1230,(R u101 Z2304 101),Z3596⟩,⟨Z719,Z1554,(R Z2487 u108 108),Z3841⟩,⟨Z904,(R u101 (R u65 Z1698 65) 101),Z2815,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3990,(R u65 Z26 65),(R u65 Z26 65)⟩,Z972,Z1811,(R Z2884 u64 64)⟩,⟨⟨Z288,Z4073,Z288,Z288⟩,(R u21 Z1141 21),(R Z2033 u36 36),Z3339⟩,⟨Z558,(R (R Z1366 u28 28) u59 59),Z2388,Z3668⟩,⟨Z777,Z1584,(R Z2643 u113 113),Z3882⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4014 u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1020,(R u101 Z1890 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z353,Z4094,Z353,Z353⟩,Z1187,Z2061,Z3501⟩,⟨Z618,(R u85 Z1475 85),Z2416,Z3759⟩,⟨(R u76 Z810 76),(R (R Z1628 u28 28) u64 64),Z2680,Z3911⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4033,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1060 85),(R u37 Z1913 37),Z3211⟩,⟨⟨Z465,Z4134,Z465,Z465⟩,Z1216,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3564⟩,⟨(R Z670 u69 69),Z1518,(R u44 Z2448 44),Z3817⟩,⟨(R u21 (R u1 Z847 1) 21),Z1653,Z2768,(R Z3953 u114 114)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4052,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1085 21),(R u37 Z1972 37),Z3300⟩,⟨⟨(R Z534 u12 12),Z4153,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1234,Z2329,Z3614⟩,⟨Z724,Z1559,Z2554,Z3860⟩,⟨(R Z932 u114 114),(R u100 Z1751 100),Z2830,(R Z3973 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3998,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z983,(R u100 Z1848 100),Z2904⟩,⟨⟨(R Z298 u69 69),Z4078,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1154,(R u100 Z2044 100),Z3412⟩,⟨(R u76 Z594 76),(R (R Z1389 u89 89) u123 123),Z2394,Z3703⟩,⟨Z785,Z1589,Z2647,Z3896⟩⟩,⟨⟨⟨Z87,Z4018,Z87,Z87⟩,Z1029,(R u101 Z1895 101),(R u57 Z3112 57)⟩,⟨⟨Z403,(R Z4100 u126 126),Z403,Z403⟩,Z1193,(R Z2086 u42 42),Z3512⟩,⟨(R Z643 u5 5),Z1501,Z2421,Z3775⟩,⟨(R u76 Z815 76),(R (R Z1632 u28 28) u64 64),Z2700,Z3917⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4037 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1065 85),(R u101 Z1936 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R Z4139 u126 126),(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,Z1222,(R (R Z2221 u108 108) u123 123),Z3570⟩,⟨Z687,Z1524,Z2470,Z3825⟩,⟨Z883,Z1657,Z2777,(R Z3959 u126 126)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4058,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1106 85),(R u101 Z1988 101),(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u76 Z543 76),(R Z4159 u126 126),(R u76 Z543 76),(R u76 Z543 76)⟩,(R u57 Z1248 57),Z2349,Z3620⟩,⟨Z753,Z1563,(R Z2565 u58 58),Z3864⟩,⟨Z941,Z1782,Z2840,Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3983 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,Z954,(R u100 Z1797 100),Z2856⟩,⟨⟨Z258,Z4064,Z258,Z258⟩,(R u85 Z1111 85),(R u101 Z1999 101),Z3323⟩,⟨⟨(R u76 Z548 76),(R Z4167 u126 126),(R u76 Z548 76),(R u76 Z548 76)⟩,(R (R Z1312 u28 28) u58 58),(R u106 Z2366 106),Z3641⟩,⟨Z768,Z1571,(R Z2616 u59 59),Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4003,(R u1 Z43 1),(R u1 Z43 1)⟩,Z990,(R (R u100 Z1866 100) u108 108),Z2910⟩,⟨⟨Z335,(R Z4087 u114 114),Z335,Z335⟩,(R u85 Z1166 85),(R u100 Z2050 100),Z3456⟩,⟨(R u76 Z608 76),(R u76 Z1426 76),Z2404,Z3726⟩,⟨Z793,Z1598,Z2654,Z3902⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4025,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1037,Z1905,Z3167⟩,⟨⟨(R u1 Z415 1),Z4126,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1200,Z2170,Z3522⟩,⟨Z654,Z1511,Z2428,Z3784⟩,⟨(R u76 Z821 76),Z1640,(R u101 (R u85 Z2736 85) 101),(R Z3944 u90 90)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4044 u90 90),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u85 (R Z1075 u69 69) 85),Z1957,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u106 Z503 106),(R Z4144 u114 114),(R u106 Z503 106),(R u106 Z503 106)⟩,Z1227,(R u37 Z2281 37),Z3578⟩,⟨Z708,(R (R Z1551 u90 90) u126 126),(R Z2484 u108 108),Z3830⟩,⟨Z899,(R u37 (R u1 Z1677 1) 37),Z2812,(R Z3964 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3987,(R u65 Z22 65),(R u65 Z22 65)⟩,Z969,(R u100 Z1801 100),Z2866⟩,⟨⟨Z285,Z4070,Z285,Z285⟩,(R u21 Z1132 21),Z2020,Z3331⟩,⟨Z555,(R (R Z1363 u28 28) u59 59),(R Z2379 u126 126),Z3663⟩,⟨Z774,Z1577,Z2627,Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4009,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1015 u28 28),(R u37 Z1878 37),(R u57 Z2925 57)⟩,⟨⟨(R Z348 u69 69),Z4091,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1170 85),(R u100 Z2055 100),Z3491⟩,⟨(R (R u76 Z615 76) u108 108),(R u21 Z1449 21),Z2413,Z3752⟩,⟨Z807,Z1606,(R u60 Z2662 60),Z3908⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4029,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1041,(R u37 Z1909 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u65 Z443 65),(R Z4131 u126 126),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1206,Z2188,Z3545⟩,⟨(R Z666 u69 69),Z1515,Z2435,Z3792⟩,⟨Z830,Z1650,Z2765,Z3948⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z4049 u90 90),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u21 Z1080 21),(R u37 Z1961 37),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z529,Z4149,Z529,Z529⟩,Z1231,(R u101 Z2311 101),Z3598⟩,⟨Z720,Z1556,(R u57 Z2490 57),Z3854⟩,⟨Z906,Z1712,Z2823,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3991,(R u65 Z27 65),(R u65 Z27 65)⟩,Z979,Z1817,(R Z2885 u64 64)⟩,⟨⟨Z293,Z4074,Z293,Z293⟩,(R u21 Z1142 21),(R Z2034 u36 36),Z3341⟩,⟨Z564,Z1373,Z2389,Z3670⟩,⟨Z779,Z1585,(R (R Z2644 u113 113) u123 123),Z3883⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4015,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1021,(R u101 Z1891 101),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64)⟩,⟨⟨Z385,Z4095,Z385,Z385⟩,Z1188,(R u57 Z2076 57),Z3505⟩,⟨Z619,(R u85 Z1481 85),Z2417,Z3762⟩,⟨Z812,(R (R Z1629 u28 28) u64 64),(R u100 Z2683 100),Z3913⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4034 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1061 85),(R u101 Z1932 101),Z3225⟩,⟨⟨Z476,Z4135,Z476,Z476⟩,Z1217,(R (R Z2218 u105 105) u108 108),Z3566⟩,⟨Z671,Z1519,(R Z2459 u64 64),Z3820⟩,⟨(R u21 (R u1 Z849 1) 21),Z1654,Z2770,Z3954⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4055,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1103 85),(R u101 Z1985 101),Z3310⟩,⟨⟨(R u76 Z539 76),Z4154,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u57 Z1239 57),Z2332,Z3615⟩,⟨Z747,Z1560,Z2560,Z3861⟩,⟨(R (R Z933 u90 90) u114 114),(R u106 (R u100 Z1753 100) 106),Z2837,Z3974⟩⟩⟩,⟨⟨⟨⟨Z35,Z3999,Z35,Z35⟩,Z984,(R u100 Z1854 100),Z2906⟩,⟨⟨Z305,Z4083,Z305,Z305⟩,(R u85 Z1156 85),Z2045,Z3413⟩,⟨(R u76 Z596 76),(R (R Z1390 u89 89) u123 123),Z2398,Z3719⟩,⟨Z786,Z1591,Z2648,Z3897⟩⟩,⟨⟨⟨Z88,Z4019,Z88,Z88⟩,Z1030,(R u101 Z1896 101),(R u57 Z3117 57)⟩,⟨⟨Z404,Z4101,Z404,Z404⟩,Z1194,(R u122 (R u106 Z2160 106) 122),Z3515⟩,⟨Z645,Z1504,Z2424,Z3776⟩,⟨(R u76 Z816 76),Z1634,(R u37 (R u21 Z2710 21) 37),Z3940⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4040 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),(R u101 Z1937 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u106 Z492 106),Z4140,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1223,(R u60 (R u44 Z2229 44) 60),Z3572⟩,⟨Z690,Z1529,Z2471,Z3826⟩,⟨Z894,Z1658,Z2795,Z3960⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4059,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u85 Z1107 85),(R u101 Z1995 101),Z3317⟩,⟨⟨(R u76 Z544 76),Z4160,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u57 Z1251 57),(R Z2351 u42 42),Z3633⟩,⟨Z756,Z1565,(R Z2567 u58 58),Z3866⟩,⟨Z943,Z1784,Z2841,(R Z3979 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3984 u90 90),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z956,(R u100 Z1798 100),Z2858⟩,⟨⟨Z261,Z4065,Z261,Z261⟩,Z1128,(R u101 Z2000 101),Z3325⟩,⟨Z550,(R Z1313 u58 58),(R u106 Z2368 106),Z3642⟩,⟨Z771,Z1572,(R Z2618 u59 59),Z3876⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4004,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1011 u28 28),(R (R u100 Z1868 100) u108 108),Z2911⟩,⟨⟨Z344,(R Z4088 u114 114),Z344,Z344⟩,(R u85 Z1167 85),Z2051,Z3458⟩,⟨(R u76 Z612 76),(R u76 Z1428 76),Z2409,Z3737⟩,⟨Z797,Z1600,(R u60 Z2656 60),Z3903⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4026 u114 114),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1038,(R u37 Z1906 37),Z3178⟩,⟨⟨Z429,Z4127,Z429,Z429⟩,Z1201,(R u44 Z2177 44),Z3524⟩,⟨Z656,Z1512,Z2430,Z3786⟩,⟨(R u76 Z822 76),Z1641,(R u101 (R u85 Z2742 85) 101),Z3945⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4045 u90 90),(R u76 Z172 76),(R u76 Z172 76)⟩,Z1076,Z1958,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z512,(R (R Z4146 u114 114) u126 126),Z512,Z512⟩,Z1228,(R u37 Z2287 37),Z3579⟩,⟨Z712,(R (R Z1552 u90 90) u126 126),Z2485,Z3833⟩,⟨Z901,(R u37 (R u1 Z1678 1) 37),Z2813,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3988,(R u65 Z23 65),(R u65 Z23 65)⟩,Z970,Z1808,(R Z2880 u64 64)⟩,⟨⟨Z286,(R Z4071 u114 114),Z286,Z286⟩,(R u21 Z1133 21),Z2026,Z3333⟩,⟨Z556,(R (R Z1364 u28 28) u59 59),Z2382,Z3665⟩,⟨Z775,Z1580,(R (R Z2641 u113 113) u123 123),Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4010,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1017,(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57)⟩,⟨⟨(R Z349 u69 69),Z4092,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1171 85),(R u100 Z2056 100),Z3495⟩,⟨(R (R u76 Z616 76) u108 108),(R u21 Z1452 21),Z2414,Z3756⟩,⟨(R u76 Z808 76),Z1614,(R u60 Z2665 60),Z3909⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4030,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1044 21),(R u37 Z1910 37),(R Z3183 u58 58)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4132,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1213,(R Z2196 u59 59),Z3546⟩,⟨(R Z668 u69 69),Z1516,Z2437,Z3810⟩,⟨(R u21 (R u1 Z836 1) 21),Z1651,Z2766,Z3951⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4050,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1081 21),(R u37 Z1969 37),Z3298⟩,⟨⟨Z531,Z4150,Z531,Z531⟩,Z1232,(R u101 Z2317 101),Z3602⟩,⟨Z722,Z1557,Z2511,Z3858⟩,⟨Z921,(R (R Z1734 u36 36) u42 42),Z2824,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3992,(R u65 Z31 65),(R u65 Z31 65)⟩,Z980,(R u100 Z1845 100),Z2892⟩,⟨⟨(R Z296 u69 69),Z4075,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1143 21),(R u100 Z2042 100),Z3351⟩,⟨(R u76 Z592 76),Z1375,Z2390,Z3689⟩,⟨Z780,Z1586,(R Z2645 u123 123),Z3885⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4016,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1022,(R u101 Z1892 101),(R u57 Z3106 57)⟩,⟨⟨Z400,Z4096,Z400,Z400⟩,Z1189,(R u57 Z2080 57),Z3508⟩,⟨Z621,(R u85 Z1487 85),Z2418,Z3763⟩,⟨Z813,(R Z1630 u64 64),(R u100 Z2692 100),Z3914⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4035 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1062 85),(R u101 Z1933 101),Z3231⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4136,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,Z1219,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3568⟩,⟨Z678,Z1520,Z2464,Z3821⟩,⟨(R u85 (R u65 Z862 65) 85),Z1655,Z2771,Z3956⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4056,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u85 Z1104 85),(R u101 Z1986 101),(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R u76 Z541 76),Z4155,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u57 Z1242 57),Z2339,Z3616⟩,⟨Z748,Z1561,(R Z2562 u58 58),Z3862⟩,⟨(R (R Z934 u90 90) u114 114),(R u106 Z1756 106),Z2838,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4000,(R u1 Z37 1),(R u1 Z37 1)⟩,Z985,(R u100 Z1857 100),Z2907⟩,⟨⟨Z308,Z4084,Z308,Z308⟩,(R u85 Z1157 85),Z2046,Z3417⟩,⟨(R u76 Z597 76),(R (R Z1391 u89 89) u123 123),Z2399,Z3722⟩,⟨Z787,Z1592,(R u60 Z2649 60),Z3899⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4020,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1033,(R u101 Z1898 101),(R u57 Z3118 57)⟩,⟨⟨Z405,Z4102,Z405,Z405⟩,Z1195,(R u106 Z2161 106),Z3517⟩,⟨Z647,Z1506,Z2425,Z3778⟩,⟨Z818,Z1636,(R u37 (R u21 Z2716 21) 37),Z3941⟩⟩,⟨⟨⟨Z139,(R Z4041 u90 90),Z139,Z139⟩,(R u85 Z1068 85),(R u101 Z1938 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u76 Z496 76),(R Z4141 u114 114),(R u76 Z496 76),(R u76 Z496 76)⟩,Z1224,(R u44 (R (R (R Z2245 u12 12) u36 36) u42 42) 44),Z3574⟩,⟨Z692,Z1540,Z2475,Z3827⟩,⟨Z896,Z1659,(R (R Z2804 u114 114) u126 126),Z3961⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4060,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1108 85),(R u101 Z1996 101),Z3318⟩,⟨⟨(R u76 Z545 76),Z4161,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1305,(R u106 Z2356 106),Z3635⟩,⟨Z757,Z1566,Z2594,Z3868⟩,⟨Z944,Z1785,Z2849,Z3980⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
