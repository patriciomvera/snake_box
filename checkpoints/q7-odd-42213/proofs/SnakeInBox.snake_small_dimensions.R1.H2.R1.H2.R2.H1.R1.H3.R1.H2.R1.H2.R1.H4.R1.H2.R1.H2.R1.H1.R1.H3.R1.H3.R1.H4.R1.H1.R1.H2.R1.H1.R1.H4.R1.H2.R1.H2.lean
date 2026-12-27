import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2728679 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136352864600136) (lf 155653) (lf 155653)) (lf 11611185293) (lf 68725987057741) (lf 3260675)) (node (lf 92919001325701) (lf 103915996946589) (lf 9076870068535266394310) (lf 3424599)) (node (lf 47830836371475) (lf 12101532530700077023240) (lf 68727060930605) (lf 98965710602256)) (node (lf 15100813469) (lf 132505178595529) (lf 1728691) (lf 14362001443))) (node (node (node (lf 4630585349) (lf 131956428636256) (lf 4630585349) (lf 4630585349)) (lf 62125695639569) (lf 1826911) (lf 3408153)) (node (lf 17043571204103) (lf 680003) (lf 66528037642341) (lf 3424613)) (node (lf 2214797333) (lf 1925339) (lf 62129856897103) (lf 13087473688)) (node (lf 125905692598437) (lf 5839151123) (lf 2040055) (lf 125355600674856))) (node (node (node (lf 4764852231) (lf 16107044971) (lf 4764852231) (lf 4764852231)) (lf 4094074931) (lf 123160269373646) (lf 3195179)) (node (lf 10403111059) (lf 15369609413) (lf 132506789404841) (lf 3441009)) (node (lf 1286173) (lf 1695823) (lf 13577312605488510992464) (lf 13087506460)) (node (lf 11342766215) (lf 12618104419007622332438) (lf 2072701) (lf 15772057652))) (node (node (lf 13745036271621) (lf 171531867422760) (lf 107598678058756990325784612) (lf 3227975)) (node (lf 86321931657349) (lf 127007083520135) (lf 9150634525732254580904) (lf 3416479)) (node (lf 10551960966121102983190) (lf 13893165199) (lf 974899) (lf 1597470)) (node (lf 1044931881915957384) (lf 2040009) (lf 1720444884563640414) (lf 1597547)))) (node (node (node (node (lf 286739) (lf 125358687682646) (lf 286739) (lf 286739)) (lf 15906218125) (lf 12839492372788972978204) (lf 3391749)) (node (lf 110512261177481) (lf 1548465) (lf 9076870067985174806694) (lf 3359067)) (node (lf 118207768879251) (lf 13490512009) (lf 110016382146554406048989228) (lf 123154966773776)) (node (lf 1008894837687255184) (lf 132505178595473) (lf 8121131061) (lf 876579))) (node (node (node (lf 4630814725) (lf 126459138850916) (lf 4630814725) (lf 4630814725)) (lf 11879686289) (lf 69825498701911) (lf 3522841)) (node (lf 13825597574) (lf 1728707) (lf 66527500738601) (lf 3424615)) (node (lf 88520954929289) (lf 6241787981) (lf 69826438291535) (lf 125354526933016)) (node (lf 99517413499013) (lf 1728659) (lf 2039929) (lf 131952670539816))) (node (node (node (lf 9597689991) (lf 16913358972) (lf 9597689991) (lf 9597689991)) (lf 103915996881045) (lf 12986944728738600452128) (lf 3326251)) (node (lf 29138736029715) (lf 47834058006599) (lf 136905372803301) (lf 3252619)) (node (lf 85837127537679366701088780) (lf 5436465167) (lf 141303419363505) (lf 125354795368476)) (node (lf 1384489) (lf 9076798001593970114710) (lf 14020088513050675216444) (lf 12080627764))) (node (node (lf 40133852274697) (lf 68723570860061) (lf 1062977070778040516) (lf 3490121)) (node (lf 12147957909) (lf 8486430125394151096454) (lf 893035) (lf 3359103)) (node (lf 18144022470681) (lf 53331750412361) (lf 811091) (lf 15301640222)) (node (lf 1925293) (lf 1794139) (lf 141304224686305) (lf 16644595832)))) (node (node (node (node (lf 1597573) (lf 131955757547606) (lf 1597573) (lf 1597573)) (lf 7449485359) (lf 139103053766813) (lf 3227913)) (node (lf 1155085) (lf 2105521) (lf 57731273498697) (lf 3408225)) (node (lf 14429642899) (lf 1695949) (lf 132507057823917) (lf 136349106503696)) (node (lf 811043) (lf 132506252353737) (lf 2023543) (lf 16912449571))) (node (node (node (lf 11074084997) (lf 138553766936676) (lf 11074084997) (lf 11074084997)) (lf 16174686377) (lf 69825498701855) (lf 3522847)) (node (lf 7674638247921714299016) (lf 42336097181701) (lf 62129453998121) (lf 3260781)) (node (lf 720660063086346376) (lf 7315628109) (lf 132507192058063) (lf 131951596797976)) (node (lf 1026915284316102788) (lf 1810629) (lf 2056315) (lf 12080144436))) (node (node (node (lf 10134610055) (lf 16107159664) (lf 10134610055) (lf 10134610055)) (lf 846776247694688404) (lf 15101305041) (lf 3211577)) (node (lf 29138736029701) (lf 56629748359175) (lf 128108474212521) (lf 3449251)) (node (lf 121506840682645) (lf 7449862223) (lf 9445818464107209818288) (lf 131951865233436)) (node (lf 3288670245) (lf 1761433) (lf 1153060609606910140) (lf 14362894422))) (node (node (lf 79791760605864921497911300) (lf 68723570745373) (lf 1892455) (lf 3260747)) (node (lf 12147925125) (lf 44535120453701) (lf 1958123) (lf 3473791)) (node (lf 53328528793617) (lf 62127843418185) (lf 2023651) (lf 16643981342)) (node (lf 4094042157) (lf 14832853147) (lf 17249018081) (lf 1597566)))) (node (node (node (node (lf 106662426886276) (lf 125359358771296) (lf 106662426886276) (lf 106662426886276)) (lf 62125695688745) (lf 16980353229) (lf 3227925)) (node (lf 112710479126669) (lf 140750106263712) (lf 62129454243881) (lf 3514795)) (node (lf 1677910037) (lf 1695939) (lf 8855504637150434525356) (lf 10200834072)) (node (lf 55528894341157) (lf 8855446076609906966728) (lf 8523800679) (lf 13087604776))) (node (node (node (lf 11074183301) (lf 131956831289446) (lf 11074183301) (lf 11074183301)) (lf 1482931) (lf 69825364418639) (lf 3326247)) (node (lf 1204243) (lf 125907840344261) (lf 128108608659657) (lf 3309935)) (node (lf 50029859676187) (lf 15906480325) (lf 62129856946257) (lf 10469228572)) (node (lf 56628003282983) (lf 1761367) (lf 8523833435) (lf 123157382692916))) (node (node (lf 7305658333200028598407) (lf 3557105689) (lf 1053968771944571074) (lf 3178821)) (node (lf 99516071190675) (lf 98531217785703672605851654) (lf 136904835670185) (lf 3187075)) (node (lf 8117414157133615939732) (lf 14966989007) (lf 958547) (lf 286750)) (node (lf 97318121824421) (lf 16711868569) (lf 14093884496544902529118) (lf 15302418532))) (node (node (lf 92919001325703) (lf 16980091061) (lf 108203214755541699262988326) (lf 3178833)) (node (lf 47830433718291) (lf 44535120437257) (lf 68727060930661) (lf 85771570872336)) (node (lf 53328528744465) (lf 62127843385361) (lf 2056403) (lf 12080021539)) (node (lf 11879686309) (lf 1810525) (lf 3187075) (lf 126457259802696))))) (node (node (node (node (node (lf 286725) (lf 138551887888456) (lf 286725) (lf 286725)) (lf 15906218149) (lf 53332555702301) (lf 3293443)) (node (lf 110512261111941) (lf 139100905971885) (lf 9076870068535266394278) (lf 3473751)) (node (lf 47830836371463) (lf 12101532530700077006856) (lf 62129722466349) (lf 13087408144)) (node (lf 10805780625) (lf 114912858284177) (lf 1126035161941164210) (lf 15033172003))) (node (node (node (lf 4630618117) (lf 136354475212896) (lf 4630618117) (lf 4630618117)) (lf 11215841098488869093392) (lf 53332690034775) (lf 3424537)) (node (lf 25840603766799) (lf 811075) (lf 62129454227529) (lf 3457381)) (node (lf 1677893641) (lf 1053962173398220994) (lf 62129856897071) (lf 109961363914776)) (node (lf 99517145063557) (lf 12470404365078690807826) (lf 16577781975) (lf 126455112319016))) (node (node (node (lf 2617434119) (lf 16108052592) (lf 2617434119) (lf 2617434119)) (lf 4094074917) (lf 123160269340878) (lf 3244331)) (node (lf 7748434236364146507923) (lf 15369543813) (lf 136904835915977) (lf 3457393)) (node (lf 51131384569883) (lf 5436465223) (lf 13577312605488510992432) (lf 109961632350236)) (node (lf 15503532199) (lf 12618104422856248573974) (lf 68726792364093) (lf 131953475846196))) (node (node (lf 40133852209157) (lf 1548349) (lf 107598678076773038304034852) (lf 3375433)) (node (lf 10537345173) (lf 127008023109831) (lf 9150666052579047833768) (lf 3441021)) (node (lf 10551960966121102983182) (lf 16040845519) (lf 1007715) (lf 13422362654)) (node (lf 1044931881915941000) (lf 1646745) (lf 14093884496544902529118) (lf 16107044931)))) (node (node (node (node (lf 9518817198302440767492) (lf 126458199326806) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707709976289488437388) (lf 15101305051) (lf 3416479)) (node (lf 110512261243017) (lf 1548449) (lf 1908841) (lf 3277149)) (node (lf 10268893319) (lf 14027399365) (lf 110016824881924623630434348) (lf 126453501706256)) (node (lf 303139) (lf 132505178579145) (lf 8389566565) (lf 1925155))) (node (node (node (lf 78582687194285503361908741) (lf 15772450916) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 16174686381) (lf 53332690001951) (lf 3391773)) (node (lf 1187857) (lf 1859779) (lf 57731139051561) (lf 3457383)) (node (lf 10805780631) (lf 7315529805) (lf 69826438291503) (lf 126454038577176)) (node (lf 125906229502117) (lf 14430134419) (lf 1693419988264583272) (lf 136350717116456))) (node (node (node (lf 10134560903) (lf 1925246) (lf 10134560903) (lf 10134560903)) (lf 103366241173668) (lf 1585320401457348640) (lf 3178801)) (node (lf 29139004465171) (lf 56630151028807) (lf 132506789388457) (lf 3375481)) (node (lf 85837127663781805736280084) (lf 6375989319) (lf 9445818464107210014928) (lf 126454307012636)) (node (lf 26940786663461) (lf 1843415) (lf 14020088513050138345532) (lf 13422362691))) (node (node (lf 40134926016521) (lf 33538661785629) (lf 1062977070778040484) (lf 3162443)) (node (lf 99516339626117) (lf 8486466154191170060422) (lf 909419) (lf 3383707)) (node (lf 18144022470673) (lf 62127843434569) (lf 679987) (lf 15435874334)) (node (lf 1917100) (lf 6376104027) (lf 17249050865) (lf 16912449603)))) (node (node (node (node (lf 1204359) (lf 136353804124246) (lf 1204359) (lf 1204359)) (lf 7449468967) (lf 16980386013) (lf 3260681)) (node (lf 86321394720901) (lf 2105505) (lf 57731273498665) (lf 3440993)) (node (lf 14429642887) (lf 1679555) (lf 139104396091565) (lf 9664708624)) (node (lf 1351717) (lf 123709085524113) (lf 8523817079) (lf 1032227))) (node (node (node (lf 13221568645) (lf 15301853284) (lf 13221568645) (lf 13221568645)) (lf 132503030800529) (lf 69825364451415) (lf 3211559)) (node (lf 7674638256168252850316) (lf 55530236715013) (lf 66527500509225) (lf 3309933)) (node (lf 1269787) (lf 14027432133) (lf 131957436268750) (lf 136349643374616)) (node (lf 1026919682362613892) (lf 1810581) (lf 8523849851) (lf 13087703092))) (node (node (node (lf 13355835527) (lf 138555109113976) (lf 13355835527) (lf 13355835527)) (lf 103366241058964) (lf 1859683) (lf 3277117)) (node (lf 29139004465157) (lf 56630687948871) (lf 136905372803273) (lf 3473785)) (node (lf 121506840682637) (lf 7449731087) (lf 9445818464106941382832) (lf 136349911810076)) (node (lf 3288670217) (lf 16711950551) (lf 1153060609606779068) (lf 15033172035))) (node (node (lf 84122371432583) (lf 11658900734477227884572) (lf 61029942616135) (lf 3293515)) (node (lf 6641530511650192507012) (lf 40136939708425) (lf 1925347) (lf 3506559)) (node (lf 18143888220177) (lf 62128917192781) (lf 2023635) (lf 16912449566)) (node (lf 7315267629) (lf 14967070875) (lf 17248952545) (lf 117661166649416)))) (node (node (node (node (lf 1089541) (lf 126458870415456) (lf 1089541) (lf 1089541)) (lf 62125695688721) (lf 14832738461) (lf 3277077)) (node (lf 95118293049477) (lf 1597507) (lf 66527500755017) (lf 3539297)) (node (lf 18143619768329) (lf 1794255) (lf 9298240007368015970476) (lf 92369177608216)) (node (lf 55528894275589) (lf 8265082710607389065360) (lf 8523800663) (lf 109962437656616))) (node (node (node (lf 13221798021) (lf 136354877866086) (lf 13221798021) (lf 13221798021)) (lf 12148170899) (lf 69825364418591) (lf 3506473)) (node (lf 1543675923) (lf 15369576645) (lf 128108608659625) (lf 3342703)) (node (lf 120407060603027) (lf 13758931085) (lf 62129722695761) (lf 10469269532)) (node (lf 56627600613383) (lf 12618104422856248672326) (lf 8523833403) (lf 125356405981236))) (node (node (lf 1122313) (lf 8120606761) (lf 1876069) (lf 3227973)) (node (lf 10268876947) (lf 127007486189767) (lf 9150666052579048063176) (lf 3219847)) (node (lf 8117414157133615939724) (lf 16040730831) (lf 1007735) (lf 11274616862)) (node (lf 792726454291169416) (lf 1843401) (lf 1720444884832141422) (lf 15435874371))) (node (node (lf 110512261111943) (lf 12684992669) (lf 108203214782563297027211302) (lf 3277139)) (node (lf 17044108140551) (lf 12101532530700077023300) (lf 62129722662989) (lf 9663922192)) (node (lf 88521223381137) (lf 62128917192721) (lf 2056371) (lf 548899)) (node (lf 11879686285) (lf 68725987057755) (lf 3195139) (lf 13422649416))))) (node (node (node (node (node (lf 155655) (lf 13422805064) (lf 155655) (lf 155655)) (lf 12684992653) (lf 68725987057693) (lf 3326211)) (node (lf 92919001391241) (lf 139100905971869) (lf 9076843046387410583718) (lf 3490135)) (node (lf 10256524826167014998022) (lf 13490512069) (lf 68726792429645) (lf 109960827043856)) (node (lf 15100813465) (lf 132506252353743) (lf 8389599349) (lf 15301640227))) (node (node (node (lf 2483200005) (lf 138553498501216) (lf 2483200005) (lf 2483200005)) (lf 11879686313) (lf 69825498701915) (lf 3473689)) (node (lf 43432789811215) (lf 1614019) (lf 62129454227497) (lf 3506533)) (node (lf 2214797321) (lf 1679437) (lf 69826572574799) (lf 117657945423896)) (node (lf 125906229469349) (lf 1761491) (lf 2023655) (lf 11275165736))) (node (node (node (lf 4764917767) (lf 16643981419) (lf 4764917767) (lf 4764917767)) (lf 4094074901) (lf 1843297) (lf 3260715)) (node (lf 1220629) (lf 8412634141899923931268) (lf 136904835915945) (lf 3482023)) (node (lf 51129505521685) (lf 6376005711) (lf 13577312605488242360368) (lf 117658213859356)) (node (lf 127004935774343) (lf 14967038151) (lf 14020088513050675347548) (lf 136351522422836))) (node (node (lf 40134925950981) (lf 33539064504349) (lf 130307497681093) (lf 3424585)) (node (lf 99516071190661) (lf 127008023044231) (lf 9150666052578913616040) (lf 3473789)) (node (lf 10551960966121102950414) (lf 16040714383) (lf 1007699) (lf 14362001438)) (node (lf 368675) (lf 2039961) (lf 141304224751857) (lf 16107724912)))) (node (node (node (node (lf 1106053) (lf 14362173526) (lf 1106053) (lf 1106053)) (lf 3288719399) (lf 16980353243) (lf 3547567)) (node (lf 7379382255801213173892) (lf 2105533) (lf 62129454243941) (lf 3318163)) (node (lf 118207768879239) (lf 8560226109437932765320) (lf 139104396091621) (lf 15771762704)) (node (lf 319523) (lf 132506252353741) (lf 8389566517) (lf 16107044899))) (node (node (node (lf 9463472261) (lf 131956697071716) (lf 9463472261) (lf 9463472261)) (lf 132503030833297) (lf 69825498701903) (lf 3522845)) (node (lf 6493974569610265067656) (lf 1613893) (lf 66528037642313) (lf 3506535)) (node (lf 10268893321) (lf 6241755205) (lf 110620845065368920025317422) (lf 10201423896)) (node (lf 125906229436549) (lf 14698569875) (lf 17249018089) (lf 138549740404776))) (node (node (node (lf 11208302727) (lf 136355548954736) (lf 11208302727) (lf 11208302727)) (lf 103366241173652) (lf 1585320401457250336) (lf 3391797)) (node (lf 15944596496389) (lf 56630687899719) (lf 136904835899593) (lf 3408249)) (node (lf 85837127663781805736230924) (lf 7449731143) (lf 9445818464107210014896) (lf 10469859356)) (node (lf 2751782949) (lf 1761481) (lf 14020088509751603462204) (lf 13423370312))) (node (node (lf 40134926082057) (lf 68723570810925) (lf 1044961022799544484) (lf 3195211)) (node (lf 10537312389) (lf 8486466157489704943750) (lf 1007723) (lf 3408255)) (node (lf 53328528793629) (lf 62128917192783) (lf 111830139851395718072385586) (lf 1925150)) (node (lf 1417261) (lf 6241869907) (lf 17249050849) (lf 16913031292)))) (node (node (node (node (lf 1597575) (lf 138552827412566) (lf 1597575) (lf 1597575)) (lf 7449468943) (lf 15101304989) (lf 3326217)) (node (lf 95117487743109) (lf 12685025441) (lf 66528037642343) (lf 3473761)) (node (lf 963853893275631750) (lf 1794253) (lf 139104127590573) (lf 85772107743256)) (node (lf 55528894308389) (lf 132505178546321) (lf 8121147495) (lf 98967321215016))) (node (node (node (lf 11074117765) (lf 15435915366) (lf 11074117765) (lf 11074117765)) (lf 16174686353) (lf 52232909938719) (lf 3227943)) (node (lf 7674638256168252850312) (lf 11953832472922519257092) (lf 132506789404901) (lf 3211631)) (node (lf 17044376608787) (lf 14832771277) (lf 131407344877774) (lf 138548666662936)) (node (lf 1026919682631049348) (lf 1613973) (lf 8389615707) (lf 109963242962996))) (node (node (node (lf 13355901063) (lf 16644030584) (lf 13355901063) (lf 13355901063)) (lf 1368215) (lf 6913040483) (lf 3350935)) (node (lf 10182728842672787832836) (lf 56630687883271) (lf 136905372803241) (lf 3506553)) (node (lf 6936696433977169445004) (lf 100949364644900102929432590) (lf 9445818463007429755056) (lf 138548935098396)) (node (lf 7046832169) (lf 15101255833) (lf 1139548160517701820) (lf 15033983072))) (node (node (lf 92918464454791) (lf 12685058221) (lf 108203214782563847118798918) (lf 3342667)) (node (lf 1237015) (lf 57729796874311) (lf 2056427) (lf 3539327)) (node (lf 53328528777241) (lf 62128917192777) (lf 2023603) (lf 1032222)) (node (lf 4094009381) (lf 16846119067) (lf 1157563659344281824) (lf 123158724870216)))) (node (node (node (node (lf 1409359877) (lf 15033262176) (lf 1409359877) (lf 1409359877)) (lf 62125695672361) (lf 16980353181) (lf 3162391)) (node (lf 918828891648401540) (lf 565315) (lf 66527500754985) (lf 3375461)) (node (lf 2214797335) (lf 1925327) (lf 1957999) (lf 98966247473176)) (node (lf 99517413531813) (lf 1728595) (lf 7986798679) (lf 117659019165736))) (node (node (node (lf 1105927) (lf 138553901154406) (lf 1105927) (lf 1105927)) (lf 1466515) (lf 69825364353055) (lf 3522857)) (node (lf 10134659219) (lf 13490495621) (lf 136905372803303) (lf 3375473)) (node (lf 14631010459) (lf 15906611405) (lf 62129722695729) (lf 92369446043676)) (node (lf 10846892702916925472774) (lf 12617996332616565440534) (lf 16980599003) (lf 126455917625396))) (node (node (lf 40133315338247) (lf 8120606745) (lf 107598678076773038304280644) (lf 3342661)) (node (lf 10537312403) (lf 113812943986823) (lf 9150666052579048063144) (lf 3375485)) (node (lf 8117414155484147122316) (lf 14027448463) (lf 974947) (lf 12080021534)) (node (lf 1044931881915957412) (lf 2040033) (lf 1720444884832141406) (lf 15436636262))) (node (node (lf 84122371432581) (lf 16980091053) (lf 128108608413863) (lf 3359063)) (node (lf 47830836387863) (lf 12101424440460528091144) (lf 62129722662957) (lf 9663963152)) (node (lf 10805813401) (lf 101553901283135817486237712) (lf 1859795) (lf 1597475)) (node (lf 15906250925) (lf 53332555816989) (lf 3227907) (lf 15772221512))))) (node (node (node (node (node (lf 286727) (lf 123159664394326) (lf 286727) (lf 286727)) (lf 15906349229) (lf 68725718491165) (lf 3350935)) (node (lf 110511187435657) (lf 139100905906333) (lf 9076870068535266164902) (lf 3539287)) (node (lf 10268893331) (lf 114912455614601) (lf 68726792429613) (lf 117657408552976)) (node (lf 15100813457) (lf 123709085573265) (lf 8121131109) (lf 15435874339))) (node (node (node (lf 4630683653) (lf 15033417824) (lf 4630683653) (lf 4630683653)) (lf 132503030833321) (lf 53332690001999) (lf 3490073)) (node (lf 113809185431687) (lf 1630403) (lf 66527500738633) (lf 3359079)) (node (lf 10330320810210796666888) (lf 5436448837) (lf 69826572574767) (lf 123155503644696)) (node (lf 125905424130181) (lf 1794259) (lf 2023639) (lf 15771959336))) (node (node (node (lf 4765048839) (lf 16644923512) (lf 4765048839) (lf 4765048839)) (lf 93091568025196665124454420) (lf 1585320401457348688) (lf 3309867)) (node (lf 15944596496403) (lf 1630279) (lf 128108608430249) (lf 3391859)) (node (lf 51131384602653) (lf 7449747535) (lf 13577312604388730732592) (lf 123155772080156)) (node (lf 15503515783) (lf 14430036119) (lf 14020088513050675347516) (lf 138550545711156))) (node (node (lf 22541666230281) (lf 68723570860085) (lf 128108474179749) (lf 3457353)) (node (lf 10268876933) (lf 7896134315035445444742) (lf 1925227) (lf 3506557)) (node (lf 1318945) (lf 1712209) (lf 1007667) (lf 15033171998)) (node (lf 10994736881380318609442) (lf 1117015867253129368) (lf 17249050873) (lf 16643981379)))) (node (node (node (node (lf 1204357) (lf 15772336214) (lf 1204357) (lf 1204357)) (lf 3288719375) (lf 14832853149) (lf 3383707)) (node (lf 7379454313395251101828) (lf 1450145) (lf 66527500755045) (lf 3375457)) (node (lf 14429659287) (lf 12175328519692063703106) (lf 132507057823949) (lf 131951059927056)) (node (lf 417827) (lf 123709085556881) (lf 7852564533) (lf 16643981347))) (node (node (node (lf 10000343173) (lf 136354743648356) (lf 10000343173) (lf 10000343173)) (lf 11879653521) (lf 53332689936415) (lf 3440927)) (node (lf 7674566190327676371080) (lf 55530505183301) (lf 66528037642281) (lf 3178861)) (node (lf 10805780629) (lf 7315497029) (lf 110621361578709332567638062) (lf 15771828248)) (node (lf 810742502202318980) (lf 1728661) (lf 140754200477928) (lf 11275321384))) (node (node (node (lf 13355786375) (lf 138554572243056) (lf 13355786375) (lf 13355786375)) (lf 99517749035156) (lf 1585320401323032608) (lf 3522869)) (node (lf 29139004497941) (lf 47833655336967) (lf 136904835899561) (lf 3424633)) (node (lf 121506840682651) (lf 5302181903) (lf 8892402629997261095088) (lf 15771861020)) (node (lf 3288670247) (lf 2040023) (lf 1153060609606910172) (lf 14362001475))) (node (node (lf 79790579942186610048679940) (lf 68723570810909) (lf 1062977070777794724) (lf 3244363)) (node (lf 12147990677) (lf 1646665) (lf 1941739) (lf 3441023)) (node (lf 53328528793625) (lf 53331750395977) (lf 2056439) (lf 16107044894)) (node (lf 3288703013) (lf 104576584825608357357961242) (lf 17249018097) (lf 1032259)))) (node (node (node (node (lf 1597587) (lf 14362329174) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 139103322218653) (lf 3178773)) (node (lf 95118293082253) (lf 17248526497) (lf 62129454243913) (lf 3490145)) (node (lf 1253401) (lf 1925325) (lf 139104127393965) (lf 10200793112)) (node (lf 55528088969221) (lf 132506252353681) (lf 8121147479) (lf 11274838056))) (node (node (node (lf 13221601413) (lf 15772467302) (lf 13221601413) (lf 13221601413)) (lf 3959857203) (lf 69825364451359) (lf 3309863)) (node (lf 7674638256168252833928) (lf 11953940561512599404548) (lf 136904835916005) (lf 3285391)) (node (lf 32437673631771) (lf 15906513101) (lf 1974385) (lf 10201579544)) (node (lf 1368103) (lf 120960373522580) (lf 8389615675) (lf 117659824472116))) (node (node (node (lf 13356032135) (lf 16912466044) (lf 13356032135) (lf 13356032135)) (lf 135251876954262) (lf 15504023779) (lf 3547567)) (node (lf 10182836931262867980292) (lf 98530627489893313900199942) (lf 132506789159081) (lf 3539321)) (node (lf 8117288054694580748428) (lf 14027448519) (lf 1007733) (lf 10470015004)) (node (lf 89464347790445215167578120) (lf 14430052505) (lf 1153060608667254972) (lf 15301640259))) (node (node (lf 110510650499207) (lf 12685058205) (lf 108203214782563847118798886) (lf 3359055)) (node (lf 17044108140563) (lf 44535120453641) (lf 1941613) (lf 83572547584016)) (node (lf 53328528777233) (lf 53331750363153) (lf 2056419) (lf 11274616867)) (node (lf 7315365933) (lf 9224371956933029675162) (lf 3162371) (lf 125357748158536)))) (node (node (node (node (lf 2483101701) (lf 15772418144) (lf 2483101701) (lf 2483101701)) (lf 62125695672337) (lf 9298167940976811278492) (lf 3375385)) (node (lf 1171471) (lf 581699) (lf 57731273269289) (lf 3391845)) (node (lf 1677910025) (lf 1794243) (lf 69826572574823) (lf 10201096216)) (node (lf 95119098552453) (lf 6107619411) (lf 16712130791) (lf 123156577386536))) (node (node (node (lf 1543577607) (lf 15436071014) (lf 1543577607) (lf 1543577607)) (lf 1482805) (lf 123160269373654) (lf 3162411)) (node (lf 10403094675) (lf 125907571875973) (lf 132506789404873) (lf 3408241)) (node (lf 14631002258) (lf 15906480269) (lf 62129722499121) (lf 98966515908636)) (node (lf 10847144907794593103878) (lf 12618104422856248672278) (lf 138555311341786) (lf 12080472116))) (node (node (lf 40133852209159) (lf 8120508441) (lf 107598678076773038304280612) (lf 3162439)) (node (lf 12147925139) (lf 127008023060679) (lf 8855486620552901755048) (lf 3391869)) (node (lf 8117414157133615890572) (lf 16040714439) (lf 974931) (lf 548894)) (node (lf 1044928033423917192) (lf 1843353) (lf 1720444884832075870) (lf 1925187))) (node (node (lf 92918464454789) (lf 16980091037) (lf 127008828350631) (lf 3408215)) (node (lf 47830433718279) (lf 12101532526851584983048) (lf 68727060930637) (lf 92368640737296)) (node (lf 10805813393) (lf 123709085573321) (lf 1859763) (lf 13422362659)) (node (lf 12684992677) (lf 68725718605853) (lf 3252619) (lf 131954818023496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeea42cc2cd0775 0x1a4a42dc2d3084e 0x94a42ec6230da2 0x1772075c0eb0346) (w 0x8040aa485f8b66 0x15942ee486183fe 0x1b8434f48638abe 0xef2432c6bf0d3f)) (q (w 0x10ac1dec3c30abe 0x219e375867c8787 0xbfc1de88698cc6 0x1b7a435c2cd093e) (w 0x21be348886d8dc2 0x21ce22588718b8a 0x120a43ac5050802 0x176a43bc5750afe))) (q (q (w 0x4fc0ab48798a3e 0x15842b583be82af 0x21ee37586e88ad7 0x17242ee887d8dba) (w 0x21fe2d9859b0876 0x171435fc86d0d7d 0x3f41e148818a82 0x1f1c28687ba8787)) (q (w 0x17c441248838f86 0x15bc2e748858bce 0x222622a8474910f 0x1f14445c3e10f69) (w 0xf941f18800911b 0x22461f08722911f 0x18aa449c88f0e66 0x1ed2315c6910dc2)))) (q (q (q (w 0x1bac365489587c6 0x179c42b48978dd2 0x1ac635b86b09133 0x1a3a44dc3df0f3d) (w 0x227e374889d8dd6 0xf8c3fa48a1889a 0x1902452c3df1147 0x226442a46418db6)) (q (w 0x1aac3628682914f 0x227644e867c9153 0x176234bc6990d2d 0x22b61dd88ab8aca) (w 0x6740d2882b03d5 0x22c62478818915f 0x1cfa459c19d03d5 0x8940f548b581d2))) (q (q (w 0x524315844e916f 0x18ae07487948293 0x175a45cc6eb0d79 0x15ec2e848bb8a1a) (w 0x22fe07487c8917b 0x19ca460c68f0899 0x79c18786470d1a 0x23160e082569187)) (q (w 0x231e06f823b0499 0x22b2464c0df0031 0x174a1a7c34f06a6 0x181c324435384f2) (w 0xa142e9464983ce 0x232e28981ea915b 0x22d2466c59b10a9 0x8e412648b581c6))))) (q (q (q (q (w 0x23460fc81ea919f 0x62326c6e10c99 0x166423d48d38fd2 0x1cc4250872888f7) (w 0x235e11e801891ab 0x70c243c5a5090d 0x236e27c872891b3 0x1a9a46ec6d10d9d)) (q (w 0x16e42ee46a78dd6 0x15cc2c0825691bf 0x191e32381e68ae7 0x176c45cc8b90dd1) (w 0x131c0e281e091c3 0x23961af853491c7 0x169417088d704ad 0x4ec1fb48d78386))) (q (q (w 0x6740f143f7875a 0x89c2aa48e7844a 0x218c1df48e98a26 0x1d863b0801891d7) (w 0x4263b2810d0212 0x782086c5a704ad 0x23be26b88ed8462 0x23c60be827f0531)) (q (w 0x2322479c6d10dc5 0x10142e448c981e2 0x23de43e85c691eb 0x23e60b380b50ded) (w 0x1bbc47dc6d10d01 0x1b4433248fd8776 0xc0447fc6930ccb 0x23e2481c44d1203)))) (q (q (q (w 0xc04226805b00d6 0x1bda47cc6630d1e 0x23e4180822900d6 0x1b242fe49058cc6) (w 0x236a483c00b0c86 0x146c156854708d2 0x23e448282fb042e 0x14dc39786630d7a)) (q (w 0x236e258873506ea 0x23e630786e90bb9 0x10a42cd82c711b6 0x146a46dc7350b66) (w 0x2416234846d0406 0x146c0fe820303c5 0x236c0e1871a8a37 0xd5c2d783110bce))) (q (q (w 0x1c8c15382e706c2 0x167c02b847f07c2 0x236e1e7872508fa 0x217a484c28303d5) (w 0x183e347860f0dd2 0x16bc46d85ef0e61 0x111a374c47d0b3e 0x1b7c2e4487190e2)) (q (w 0x21bc2e4460b8c16 0x93a46dc44f0dbf 0xb0c482490b9166 0x243e364866e921b) (w 0x93a488c56308bd 0x1ba439b49138472 0x166c21483ba8dd3 0xa1e14381ea922b)))))) (q (q (q (q (q (w 0x181248bc89f0bb9 0x8ec06146058c0e 0x1a1634c86848c0f 0x113248cc5b10bb9) (w 0x21bc227491b86ea 0x247e1ba844e923b 0x112a36fc6df0895 0x1a643344921913a)) (q (w 0x18a630686288cd3 0x16ba491c37b0899 0x249e23e89258b3e 0x17f62ff85fd0015) (w 0x92a2ffc3670aa5 0xddc38049298472 0x18f6306863c9257 0x79a306c60d0c9d))) (q (q (w 0x6ac494464f920e 0x24b61ba82fa920f 0x1712321c64303cd 0x70c3cd492f8aca) (w 0x24ce255882c9263 0x7aa337c66f061d 0x15ec48542818502 0x1b14361490b89ea)) (q (w 0x93249ac6950d87 0x7fc12649378072 0x199e36286669273 0xdec382493b8c4a) (w 0x1454235493d86ea 0x159e2b385dc927f 0x17de2fc85f70015 0xb9a2fcc1750895)))) (q (q (q (w 0x249a4a0c2a7079e 0x1a3c22549278bce 0x2516161846c9287 0xf84173831d03d5) (w 0x244c12681ff079e 0x15c15388c90472 0xef444e844c9227 0x1d8a4a4c429128f)) (q (w 0x10a43d7494b81fa 0x8f42c1494d8f3a 0x24143dd494f8752 0xbf418082ad0946) (w 0x19f409286eb0cc6 0xc4418e83bd1292 0x4963e183750852 0x49417ec0fd0eb9))) (q (q (w 0x1edc3da85ef0f92 0x1ba423f847d058e 0xb6c1718913124e 0x11fe0e1875a824b) (w 0x5bc23f491381fa 0x70c3d48375089a 0xef433e86eb0d1e 0x25343ce82c71226)) (q (w 0x70c16d893105c6 0x1ba409282590bde 0x250423e859f0b5e 0xe62092c3e100ae) (w 0x5ec05680b50132 0x11fe03e80ae88fb 0x1634137816d0dbd 0x244e27c85c48dd3))))) (q (q (q (q (w 0x249e280826d0b8d 0x11fa498c89d088d 0x15941dd447f8126 0x252613a81ea9283) (w 0xf940924951849a 0x176445c8542824b 0x2556293821912a7 0x150a4abc43b0bb9)) (q (w 0x59c05b48e191c2 0xb3421d83bc92b3 0x25762b4847492b7 0x7e4125495f8782) (w 0x25860fe85d10af6 0x49a4b1c3790601 0x24a24b2c61f018a 0x259e11c8937926e))) (q (q (w 0x2c24b4c51f0bb1 0x27c40087110726 0x59402d806d00ce 0x1b4430f862f024e) (w 0x19e33e86810dd6 0x200204fc3910aa1 0x3f4033895b07b6 0x17cc04f43938876)) (q (w 0x27e28e851f109a 0x19f609b81391185 0xe4a340c8b90a89 0x7ac42a81f90402) (w 0x314494883b108e 0x934077875302d2 0x97c12c87c50472 0x252412f877112d7)))) (q (q (q (w 0xf7412c87c5108e 0x6a4494496d84be 0x444469894903d6 0x169c0d4c2570226) (w 0x1f1411c896d1026 0x97c12c83dd108e 0x169442381a892db 0x1b4437741a98472)) (q (w 0x79c320863292df 0x75c09b8215037e 0x18ec0b281610bc6 0x1a642b2862f0dde) (w 0x188c31383bf0da2 0x21140b4812700ce 0x6fe21d859b0f1e 0x12ac0df80ef0ea5))) (q (q (w 0x454400803d00da 0x31405e83db105e 0x7e4100824d0356 0x6a440989290326) (w 0x25240f5885503da 0x169412b80f50ee2 0x45c42387c50472 0x115c24241a988e2)) (q (w 0x57a0dfc59f096e 0x23cc3504215812e 0x6a2320c5c70c77 0x97c12c896d07ba) (w 0x25b608888d28353 0xf744b8c3cb1025 0x71c464497384be 0x1dc412687e912d6))))))) (q (q (q (q (q (q (w 0x9643e289490472 0x25cc0d4825f108e 0x9e442489488353 0x25ce13d81ea92d7) (w 0x21520d4c3dd0351 0x24ec093497587ba 0x15c12b493b8602 0xd7c299405780aa)) (q (w 0x25e6100815e92ef 0x25ee294852b1185 0x1b024bec56908f1 0x25cc14c46c18da2) (w 0x8ae11581ea92ff 0x158c23a498192fe 0x2616074824e9307 0x1aa2350c6d10d41))) (q (q (w 0x261e2f1896f92de 0x1b14355498988ea 0x284051864e8d57 0x5840b28137026a) (w 0x13e42e340a182d6 0x4de1638488826b 0x3d412b416b8a3a 0x1b14351498b836e)) (q (w 0x1b16074824c8d47 0xa624c6c57b0499 0x23cc367498f8456 0x16cc479c5ab0b92) (w 0x1cbc4a449918b0a 0x264e399825b0e3a 0xef44cac8670d95 0x16aa4cbc2cd0b56)))) (q (q (q (w 0x26541df4999912e 0xf6c391499b8b56 0x17b420985d2933b 0x268636585aa933f) (w 0x175a4d1c9990bb9 0x1cd42f689a58826 0x164c4cc885e934f 0x10ec1e587249353)) (q (w 0x26b639b89ab8e2e 0x161c25489a90e6d 0x7ac49481ab0e52 0x80c4d387330e5e) (w 0x26b439781eb1252 0x1ccc4c9825b0e3a 0x1b120d4c3dd0352 0x12743fc49938472))) (q (q (w 0x14342e849a78966 0x26be2e88848935b 0x26c640882cd0ffd 0x16aa4d9c04f0909) (w 0x1afc2a34995932a 0x15fc12546bf8b8a 0x26de1bc8302936b 0x2a4dcc23b049d)) (q (w 0x16cc35f46058c0a 0x26ee03583028d7f 0x26f625784a91059 0x1dc24dfc1c704ad) (w 0x6b412749c190fe 0x270e22a8476835b 0x1b3a49cc939049d 0x147c2a146c18d82))))) (q (q (q (q (w 0x271622a84788d9f 0x16c42ea49c7859a 0x16744e349c989ee 0x272e10185d6938f) (w 0x9e412581eb0826 0x273e11c89cd8bda 0x273611c872f1399 0x1cd42c289ab1351)) (q (w 0x75412f8737139a 0x25224d5c3df0352 0x26ac1ee89cd908e 0x27c4c389c293a3) (w 0x83c282867c813f 0x1a940b2816108be 0x1a6416485690c5e 0x189c1de83bf0da2))) (q (q (w 0x162c09380670c46 0x20043a9882f02d2 0x31407782010356 0x10ec126824b07b6) (w 0x1ccc07a82390b36 0x214c3c787e7108a 0x7ac0f68217139e 0xf744b88771108e)) (q (w 0x7540e881d313a2 0x25d44d583df0352 0x5a41c941d19356 0x3bc0e387531076) (w 0x92c06282011192 0x1fa411c8217049a 0x25c442381eb0ee2 0x83e399823904ae)))) (q (q (q (w 0x27c400806712b5 0x1d4c42981690b66 0x10ec41780ef133e 0x80410181ab01fa) (w 0x92c41d8813018a 0x16442d285a7049a 0x1dc40f5820f0ade 0x1ccc11c8217139a)) (q (w 0x7441ee8855108e 0xf7c0d481cf03aa 0x1b4435440679356 0x6a613e81ea813f) (w 0x26a20e7c3d50f6d 0x122441d41d18b0a 0x83e22b848083ab 0x217a1c9c6570c61))) (q (q (w 0x97c3e2462391ee 0x96439946278e3a 0x189e313862f84b6 0x19e03383df07ba) (w 0x255a318c5971199 0x243c32d46998b66 0x25244c746a5861e 0xd410081b08d53)) (q (w 0x16fe27a85be8da3 0xbb229ac4f10a69 0xa9c17442ed854e 0x1166155845885d3) (w 0xb12173c2a705cd 0xa9c17542c5854a 0x14ce278853285d7 0x239228cc4ef0a31)))))) (q (q (q (q (q (w 0x16842d747e989e2 0x233627889769193 0x1422285c4e90a15 0x6340de450989d2) (w 0xe8e15083a2837b 0xb5a15bc29d056d 0xa7c16c42d7853e 0x14be275852e85b3)) (q (w 0x14b215ac29d0569 0x1ec471452d89d6 0x11fe0bd847e91c7 0x2162472c491138d) (w 0x167442d48598b3a 0x23de2c985dc90b7 0x1a62487c0fd12b5 0xa0c4b049578b36))) (q (q (w 0x25862c9899092b7 0x21d228dc4ef0a35 0xa9c46b48758b16 0xd3e21c834e91af) (w 0x265a374c4050dd1 0x13ac4bd49718b3a 0x180e301800a92eb 0x2a2fdc5fb0015)) (q (w 0x1824015400b8c02 0x180631f81e68057 0xc3a0f3c64503cd 0x19b418746098cd6) (w 0x1916338830e8c7f 0xc3a335c673061d 0x19dc1aa430f8cea 0xe8e33d83a286ab)))) (q (q (q (w 0x15b21f7c68907dd 0x1bac1aa456d8d8e 0xfbe37583ee86ab 0x15b2015c6e10055) (w 0x195c316456d8dc2 0x187636c861c8c5b 0x180232bc6d90cbd 0x1b6430446018db2)) (q (w 0x17ee36d85fa8c13 0x184231fc6db0c7d 0x1b2430c46118d92 0x18d636486348c33) (w 0x198232dc6c90cb5 0x1adc309465f8d92 0x2e35b800a8c27 0x19120f3c6b703cd))) (q (q (w 0x1a3430146458d6e 0x1986346866a8c07 0x185231cc6550c71 0xc6400c46158caa) (w 0xaa615480188633 0x62152c2a50031 0x1f8400c46558efa 0xa6e14d80188cd7)) (q (w 0x62153c2a70031 0xc4c00c42ab8556 0xc7e18f80188627 0x62336c7990031) (w 0x1f3400c46718fb2 0x19d63f680188ce7 0x6233bc7f10031 0x1f4400c467b8fca))))) (q (q (q (q (w 0x1a363ee80188d13 0x6235bc7210031 0x1ecc00c46c78faa 0x1b6638180188d93) (w 0xc8a00cc7410031 0x441914017802e 0x5600a83228023 0x25c2191c59b069d)) (q (w 0x654231434f8936 0x24e401881b08db7 0x5c46946e1849e 0x1bae4238011002a) (w 0x1c0e08581070549 0x1c86085810711a5 0x121209ac58b0269 0x1df60e187418b4a))) (q (q (w 0x174a3ccc51f0bc1 0x6d23d9c519040e 0x131c47181df03f2 0x6944dc47cd838a) (w 0x1ed416687bc8fa3 0xe8416785fc8fab 0x1ef23ecc3bf077a 0x93a3eec7c30a3e)) (q (w 0x12843dd47e18346 0x129c41947e58f86 0x12b43fb47ed900a 0x128441c47f18942) (w 0x1ecc2e74971891e 0x161c2c487ba8f67 0x1ed425387ba92ef 0x42c083866c92f7)))) (q (q (q (w 0x42c08386c89323 0x16ac3608546932f 0x120a360c4ad06f2 0x8a40f5499f8386) (w 0x6a44d5c2991353 0x271e15683b69373 0x256e14c895b03d5 0x21b422f85630b89)) (q (w 0xc0a4e6c58b0d3e 0x80c28c49cf86ea 0x174c125833d13a3 0x274e2b785750ba2) (w 0x7f62eb81fd03d5 0x6e60dc81bb0c9d 0x6c2327c27912b5 0x92c12680390406))) (q (q (w 0x256e2eb85d30af6 0xc3a4eac42511bd 0xfba4ebc36d06e6 0x13ec2a049d98b72) (w 0x211c4d4871093b7 0x277e44f844a93bb 0x186a4f0c4250895 0xff44f0400b8016)) (q (w 0x27264e485d893c3 0x11d24f1c093016d 0x1e124f2c4550a3e 0x279e0c5819108be) (w 0x27a637a839302c1 0x1fac4f5c4f908b9 0xa8e14e82a30fae 0x275a4f6c5b30269)))))))) (q (q (q (q (q (q (q (w 0x17d414c46498c92 0xcec01b82c493df 0x9a42db85c88677 0x25b6089896c93e3) (w 0x142a4f9c2110bb5 0x142e27486090d5e 0xdf61be86090cf1 0x9c15a86050cb9)) (q (w 0x2c06b465d853a 0x19e602284788017 0x1abe108820d1385 0x11d24fac6a30da5) (w 0x233a1a5c34b06a2 0x10c33c435184f2 0x27de1b4866e8cf3 0x10224fcc2791251))) (q (q (w 0x19142fe868b018e 0x15ec2e940c78cde 0x13ac2ec425184a2 0x17ac42844ed89da) (w 0xb7c24049fb90ae 0x27f622a867885bf 0x27124ffc3a5076d 0x1b418049c58b2a)) (q (w 0x141c0f885c69403 0x2ee05d800a9407 0x244628389111405 0x4400b80150ce1) (w 0x28162ca89c29407 0xeda503c43103a1 0x118a504c3a501de 0x8d44284a0b8326)))) (q (q (q (w 0x1aac3694a0d8e26 0x19843598508941f 0x4400a86888d67 0xc0a508c80f002e) (w 0x284e22688ff91fe 0x177a480c901089d 0x21ec2efc5e10ab6 0x28564b785de8bc3)) (q (w 0xbfa50bc2e30911 0x3bc4674a198566 0x10643754a1b84ee 0x171431d845c943b) (w 0x287e2c58505064e 0x1baa465c8cb0bad 0x217a1c5c3810716 0x259c0d849df93be))) (q (q (w 0x144c2e84a219252 0x1b7a511c1eb1212 0x289e2188a258b66 0x28a621684250cdd) (w 0x24ca2f0c5e10d1d 0xab450949338962 0x28b6202844a9457 0x6247fc8ff088d)) (q (w 0x1712517c0ef01e2 0x37c5174a318b6a 0x11662798458945f 0x112a519c87b0bb5) (w 0x72c2a14a358d2e 0x270e361845f1386 0x28de225889f0bb1 0x176251cc51f0b32))))) (q (q (q (q (w 0x2640af4a3b8b66 0x3bc140824c8133 0x28f61ad85328503 0x162c157850508b9) (w 0x290619c82c4947f 0x11d21a5c34b0899 0xd2c521c3470686 0x291635a852e8697)) (q (w 0xa7c14e82fb0f95 0x10be217844c948f 0x157e2af856511e5 0x1a4c2ad88dd0b55) (w 0x1b52479c44b0dbe 0x10144394a498d2e 0xddc2264a4b82ea 0x16cc4404a4d82f2))) (q (q (w 0x16cc4a948818a3e 0x23824a9c5990a3e 0x16aa470c4f90b66 0x111444d4a4f8936) (w 0x294628685ce9137 0x177a529c1a9131d 0xf743d54a558de6 0x29662d289be94af)) (q (w 0x26ca43fc3f910fd 0x22741df404d809a 0xddc4a3489d8896 0x296e27b845c9367) (w 0x113252ec1a90ba1 0x1ea252fc5ab1492 0x1ba2530c7a10942 0x6ba374c4310b66)))) (q (q (q (w 0x182c3764a6384fa 0x1014137885f0b66 0x299e25685aa94cb 0x297a529c5eb14a5) (w 0x11d2534c4ad06ea 0x177a165c5210596 0x24d42274a6b8a3e 0x156c2d54a6d8a8a)) (q (w 0x1a4c43688dd0b8a 0x126c3d14a6f8d22 0x264c3ca4a718f36 0x1b7c2b2889c94e7) (w 0x247648e85cc94eb 0x93c53bc9390361 0x29ee28a85d494f3 0xd3429385bb1185))) (q (q (w 0x21ec1dd85df0bba 0x5c4534434d90ce 0x1e5404b85890dfe 0x164c07188cf02be) (w 0x1e9c0f5827f02fa 0x29f63d7875b0862 0x1eac2f381fd12fd 0x9fc0be87a714fa)) (q (w 0xf8c20e879b0f3e 0x155c2ee4a7d9136 0x12b42c98a7f8b56 0x21ec46e83e50f56) (w 0x5b4226868f0d26 0xdd43ad87af0862 0x1e5431583509503 0x29f4540873c8c57)))))) (q (q (q (q (q (w 0x226c3cf83e30f36 0x16ac524844694fb 0x19ba540c5970856 0x281c3d74a838fb2) (w 0x1e7c3d584ad0eb6 0x1eb41f1879b1136 0x175a53ec3e514fa 0x11ac1d882c314c6)) (q (w 0x1e8c286845708d2 0x122c253849b0f42 0x113434988dd0b56 0x8fc2c486ff06ee) (w 0x294c31581670306 0x18ae1f287ab0f4e 0x2542531c6e90f5d 0x1d6c53187950472))) (q (q (w 0x1e9c097817d0e7a 0x1eba097c62b0f5a 0x1a4443685c90b66 0x260439e8405088e) (w 0x1e9c097898f04c6 0x1eac31587ad0b0a 0x29943d7412f87ca 0x1aa44c087950e7a)) (q (w 0x4bc1bb86ff0306 0x1e9c31587ad0b0a 0xf943d5879d0b2e 0xf8c3cd8a7d0f52) (w 0x29ca097c89b0f3e 0x1ebc2c2828d14ca 0x26424c7c5eb0f5a 0x253a4c8c12d13c6)))) (q (q (q (w 0x1e843d185bf08ae 0x30c253849b0276 0x19b40e883a9047a 0x2644098807d00e6) (w 0x8d44c7873d01c6 0xd9c1bb86ff0306 0x17ac3d683e50f56 0xfe44bc40738f5e)) (q (w 0x115c288844708d6 0x1bcc3d087a30d2e 0x7ac24584a70936 0x1e9c14681d110be) (w 0x38c3d785eb0f5a 0x1eac2cb807302fa 0x29ca4bcc7a907ca 0x21b42e4826304de))) (q (q (w 0x1cf420284470d22 0x16142d9807312f2 0x4bc2f587ad0f5e 0xf943d5879d0b2e) (w 0xf8c3cd8a7d0f52 0x2162039c89b0f3e 0x126c0e8412f92fa 0x1eb42f5862a92f3)) (q (w 0x16943d787a312f2 0x1eac3ce859700e6 0x1e6c53e87a907ca 0xf4444d879f07c6) (w 0x1cc1e8894c80e7 0x16ba039c89b0f3e 0x120a315c59f097a 0x2952092c481024a))))) (q (q (q (q (w 0x226e42c851f0d0a 0x16ac379855711ed 0x253626485ae91ef 0x25f625b845708d1) (w 0x1bcc4c7c59b10bd 0xf3c3ce49918d0a 0x29560e381be93c7 0x1e52531c5e51299)) (q (w 0x1cc38d825d1436 0x162c2508a6e94e7 0x29cc39e4a6f89f2 0x245c2254a73880a) (w 0x17441fc85b114fb 0x5bc10185d7150b 0x164c3d3875b03d6 0x9743ca89f90f5e))) (q (q (w 0x1922543c0730e36 0x177422685270b76 0x21ec34b85df13aa 0x12842d586cb0daa) (w 0x7b40d587a10b0e 0x1ea43ad81eb02de 0x1e9c4fc8a870bd6 0x164c3d287970eee)) (q (w 0x1c6c12e87950f5e 0x5bc51a464980e6 0x29cc42f875b0de6 0x1ebc2c986490f5a) (w 0x1926039871b0f56 0x161453981750dbd 0x9dc3d6873d0b66 0x1e54324826304f2)))) (q (q (q (w 0x1cc38d87ab04ba 0x115c09246498f5e 0x1e8c539c59f096e 0x277c3d74a878a3e) (w 0x2a242cd89e29513 0x49a544c6490f5e 0x2972545c0fd00d2 0x1ea42868a630ade)) (q (w 0x29762f387a70a3e 0x11d43cd82cd13c5 0x16842d7848b099a 0x166452e85d90ac6) (w 0x12dc2d74a5d8bce 0x29743d18a8d8b3e 0x1e643d44a5d8bce 0x218c42c879b09a6))) (q (q (w 0x1e663d785990c92 0x2a0a547c64913c6 0xacc15782c9073e 0x4641818901113a) (w 0x199434788670246 0x19ba541c44b0d26 0x3fc16485fd13aa 0x18a4093890101f2)) (q (w 0x112c347887b0d36 0xbcc1de4a918b36 0xacc1578a91023e 0x2a0c225868f10ce) (w 0x13ec3374a838b36 0x15642b4839f08ba 0x18c164889d0fb2 0x2a0c47f82fb023e))))))) (q (q (q (q (q (q (w 0xdd41e7879d0b36 0x130c25e879b0f52 0x16bc2458a8f0f46 0x179c52e87a10b42) (w 0x21ec3328a890f5a 0x1a4c34f88670d4e 0x1ddc22586910d1e 0x1cc38d87a50f2e)) (q (w 0x19ba52ec6490f5e 0x15a41f6845d0662 0xefc3ec82c90ab2 0xf3c3244a838b36) (w 0x199417d8a830f3a 0x47c031869f10ce 0x284c348868f0d26 0x1e5c3bb8375089a))) (q (q (w 0x1ebc039871b0f4a 0xa2c4654a8394ba 0x219c43d87989513 0x1e9c5448a528f33) (w 0x1ea42f78a5d07f2 0x2a26324848b1506 0x2932547c27912b5 0x5fc3cc86ff0d1e)) (q (w 0x1cc38d87a71302 0x192425e87a30bde 0x1eb4202873d0dff 0x1ea41e7879d1512) (w 0x122c52e86491506 0x98406781269513 0x18fc3ad865101fa 0x1a3c22682f906d2)))) (q (q (q (w 0x1cf43cc83fd0c3e 0x1e5c23884df0dfe 0x16a4039871b0f4a 0x2974196845b05de) (w 0x2a2432483cf0f3a 0x3e407f860484c3 0xbe6337830f0fb2 0xd52328c59b13a9)) (q (w 0x149416483238646 0xbe21aac87b10ce 0x219c43d83550ca2 0x1ea41ba844d0d1e) (w 0x166c13087a3097a 0x1e5c3bb83cf0f3a 0x1ebc039871b0f4a 0xacc52e832d0c92))) (q (q (w 0x100417c42619512 0x2a0c1fd82b306aa 0x1eb43d483750946 0x16842d785e70bde) (w 0x1e943cb877710ce 0x297432480730e36 0x1bfe3d7859b04c2 0x1e661de88a908e9)) (q (w 0x1ea43d2c5ef1191 0x1bfc347844d06ea 0x19244f182610c92 0x1bfe2cc896884c3) (w 0x21ec2ec851d150d 0x25a61ba844d0d1e 0x17bc3d687a90b66 0x12dc3d149e38bce))))) (q (q (q (q (w 0x1e742cd89689507 0x192413087a1079e 0x132446449698f5e 0x278c2d989690f52) (w 0x1e841e7879d0b36 0x2a1e3d7864904c2 0x221e286888714c5 0x168442c8a830b5d)) (q (w 0x11342b2868f10ce 0x221c3d4837512d2 0x166c4f18a870f5a 0x9843d083cf0f3a) (w 0x29741fc86490f5e 0x25a60bf89aa84c3 0x9843cd83e10c91 0x11542c589ea84c3))) (q (q (w 0xc0408f83bc8c93 0x150208fc6690d0a 0x22e628f86ff1172 0x1c6c130816f0eb5) (w 0x10c43ad426180e6 0x98613089e38f5e 0x1e724f5c7a71291 0x1a44db4a5d8796)) (q (w 0x219c353895e9507 0x2a1e468892892bf 0x2a264f587a70532 0x1552548c6630601) (w 0x1ea43cd8a938722 0x2a5624584a1094e 0x9843cf843b14b9 0x1eb454a81d114bb)))) (q (q (q (w 0x1e841ee87ab134a 0x24a40f581ab0406 0x1ebc4f587a7051e 0x9843cf8a890eb6) (w 0x50e0a18160934b 0x1e84544c4a103a1 0x1d6c0f58a5d0356 0x1eb43d587a91252)) (q (w 0x26942f685f10be6 0x1e7c3d389eb0f5e 0x61c4dc49a584c2 0x1e5412e8a569373) (w 0x1e7c039871b134a 0x123422f407384c2 0xe7c44e426188aa 0x27ae1fd8423134b))) (q (q (w 0x13fc48f886f0b99 0x27d42d54a578802 0xa8e3eb84a10546 0x248a4fac51d14e5) (w 0x12b44964a5d82e2 0x1f2a54ac29d053e 0x120254bc7d70576 0x6941294a9985b6)) (q (w 0xb7e2d182de9537 0x174a54ec27f0bad 0xb0c1db4a9f84fe 0x2a8e20e85d49543) (w 0x1502552c27d0ba1 0x11a2432c45d10ca 0x1e40f04aa78576 0x2aae0bc89229553)))))) (q (q (q (q (q (w 0x12b433486d50b55 0x59c2254aad952a 0x5bc2254aaf87f2 0x2ace11885549563) (w 0xd4a55ac45708d9 0x21a45234ab78bda 0x1f2c1ba8859092e 0x22842ef4a478542)) (q (w 0x1e4040829a9573 0x2af6215844a9577 0x70c0ef88d103c1 0x126c25987db0f2e) (w 0x3643e84abf8fbe 0x2b0611e82568fa3 0x1f6c3cb81c31576 0x1fba55dc49b0966))) (q (q (w 0x16943ed4ac38852 0x2b1e1f187ca958b 0x1fba564c3e50fcd 0x2b2e1ec87cf0b36) (w 0x165c566c3d10f9d 0x1f4a565cacb0fce 0x12bc3cb4acf87be 0x120c2d587e30386)) (q (w 0x1fac28e85570a1a 0x1bcc4c785df0bba 0x10a443386850d96 0x1694150829f122a) (w 0x1fbc5658acd08ae 0x2afa568c3e50fce 0x2b445674abb9576 0x2a5255fc45708d2)))) (q (q (q (w 0x1f4c3e7891510d2 0xa8414f83df07a2 0x12d425c87e30f96 0x1fbc1f287e7157e) (w 0x2a56109852e90d3 0x23da55fcac30775 0x10a443386850d96 0x1f4c3e787ef122a)) (q (w 0xa7c24d83df07a2 0x1f6c5658ac70542 0x2afa434cac910d2 0x16ac36588f790ce) (w 0x165c2c384a1157f 0xa8414f83e50fce 0x23ba563c8690fae 0x1f2c3cb81c30116))) (q (q (w 0x1b2c2d584a70952 0x1f6c56183bb10ce 0x165c3f182a1053e 0xa7c47b4ac38b0e) (w 0x123c4d085970542 0x23de2cb85871586 0x2b22561c5e50b5d 0x21a43eb8ac711ee)) (q (w 0x70c3cb4869959a 0x2b1e24784a90fb6 0x2b3a507ca0f0b55 0x70c12b486990d2) (w 0x110618a84409597 0x1f3c2c285971559 0xf7c1e887e70fa6 0x21a415d87cb07ca))))) (q (q (q (q (w 0x1f3c2cb82a2955b 0x17041f283d10fce 0xa8e55687d70b16 0x1f3a556c57f04ad) (w 0xf7c1e887d311ee 0xa8e15183e50fce 0x2afa47bc8670775 0xf443e987cf0b2e)) (q (w 0x1614150829f07be 0x2aea55fc3e50fce 0x2aee245849b158a 0x1f2c1f287e7157e) (w 0x21a415187d70576 0x2afe07483508547 0xa7c1dd843b0ebd 0x1b2c4338acd0542))) (q (q (w 0x1ec42c485930b56 0x1fbc15187eb157e 0x235c24242a39592 0x95c3ed87970afe) (w 0x1f5c563848f0952 0x2aec3e582bb057a 0x122c43483e50fce 0x123c54b47978546)) (q (w 0x16943f387db1576 0xa8c43487970b42 0x129c4ca83c08547 0xa8414f85970b0e) (w 0x1f5c08787cf01ea 0x1c0c15e87cb0586 0xa8e56488690546 0x30a15ec4bd1585)))) (q (q (q (w 0x6ba09dc3ad0276 0x11a40ff803b8076 0x84c0de43ad88d6 0x1df2381c47508f2) (w 0x46c226479788ae 0x3bc127411b8602 0x16cc51b47d78472 0xb2e24b82ca8fb7)) (q (w 0x1fae13f85eb0bad 0x4400a80170d6d 0x37c30348698e5e 0x12b441c46078752) (w 0x9bc47a49958936 0x5c422648f58b66 0x12ec3cb4a9786ee 0x15dc13f85d08f2f))) (q (q (w 0x2b161ee87829577 0xb3447288a90779 0x2b1e1f0877e9153 0xecc2eb820303d5) (w 0xd442f3827913f2 0x21ec4754ac98f16 0x2b362cd88eb90ce 0x41c32a80e50359)) (q (w 0x22ca0d6c2390216 0xdd44804acf8f16 0x1cec34b8a2c9203 0x5bc4c780ef0de6) (w 0x44c3c08ac50876 0x259c12680bd0caa 0x1e2c3c989490eb2 0x28b656487910472))))))))) (q (q (q (q (q (q (q (q (w 0x112a568c78b1291 0x71c5174ad38862 0x1bfc2e28787080a 0x1a74351887b0dca) (w 0x13e4252843113ce 0x17bc2f8878d0f06 0x93412b8acf0eee 0x162c3c985b30eb2)) (q (w 0x28b40f581ab0f0a 0x2b44125878b0b42 0x1a8e56487910472 0x255c516c3cf0f01) (w 0x1d644f3869d10f6 0x6ac3c2858b0f26 0x2b44125878b03d6 0x122c56487910472))) (q (q (w 0x1132567c6a31192 0x1a5c230847905e2 0x1bbc379869f013e 0x63421885dd0dda) (w 0x2b142cc81910316 0x12f426987870efe 0x1d6456784f90f1a 0x1e142c587930b66)) (q (w 0x8e412581eb0356 0x23242458ac90f22 0x2a1c351829902ce 0x1c62351c78b15a2) (w 0x11e2351c6a307ca 0x6440c6859d059a 0x2b3e27c845e9593 0x13e44f3863b0b89)))) (q (q (q (w 0x147c23b463b8f0a 0x2582568c78d0f0e 0x2b5613183b707f2 0x3a44c2824d08ce) (w 0x1b342b6839d0472 0x6442d9848b0b56 0x1a8c3c785850b26 0x2b541264467831e)) (q (w 0x1e1423082ad01d2 0x1a7c2b6839d08ce 0x62c0c785ab0d9a 0x161424582390322) (w 0x16cc351878f0b26 0x12ec2658ad088cf 0x6440c6825f0eee 0x1b2c35385930916))) (q (q (w 0x18241cf82d695a3 0x1e1c23b84790a52 0x1e3432c84bf0cae 0x118428284f9056a) (w 0x15b4353878513ce 0x1b343658ad10d3e 0x1c001818f031a 0x1e243bd81910316)) (q (w 0x16cc2c985850916 0x161424585ab05de 0x119c38c878f0b26 0x3c43f045058d46) (w 0x1f8606f890a8caf 0x1954462c1131189 0x169c2c186570fc2 0x1e1c22c8ac90f02))))) (q (q (q (q (w 0x13e43bb878d0982 0x1e1412f89e7073a 0x2b4434f856d0d4e 0x1dfc2d586cd0d96) (w 0x16cc23387190a0a 0x8e40c8818f0b26 0x1a8c3c785850916 0x22cc4fc44598f26)) (q (w 0x119e22c87910f16 0x1164282cabf0f21 0x119c3bb825f0e32 0x195222cc6a30f1e) (w 0x2612233c10b020e 0x1f863c588b30472 0x36606c80e50ca9 0x70406f86570ca9))) (q (q (w 0x77a072c23904ae 0x2a1a017c1a3005e 0x12c0ef81e10492 0x1e2c12a802f0caa) (w 0xbe07280bd08b2 0x1e0c21481790899 0xd9c1ca83910dfa 0x147c3c682310a9e)) (q (w 0x11dc27b877f0a3a 0x1a9c34b89e71592 0x1b3436586d50d3e 0x161c0c8818d0b56) (w 0x1e3c0d28785091e 0x1f8438c84590d46 0x169c3c087930b22 0xbe01785a50f0e)))) (q (q (q (w 0x1e2c01789490495 0x8e432b402f8472 0x8e43c5895081cb 0xf8c3bf402f805e) (w 0x95c0e380d88347 0x1c640d68949119e 0x1e1c3c285a504be 0x8e43c5849d0952)) (q (w 0xbc3bb86a30f1e 0x10c40e8850481b3 0x1c643c187930eb2 0x1a8c3c7825f00ce) (w 0xbe06c802f0eee 0x173a06cc8ab077d 0x283c56441ad8826 0x141619782fa88b3))) (q (q (w 0x16462ea83f9088d 0x11da2e7c19d03b9 0x162c31d4657942a 0x27d43c3463b8f0a) (w 0x1762351c5d90dfe 0x22d23f0c5b30852 0x3d41e448b3880a 0x91c137873a9217)) (q (w 0x62c0c780c501c6 0x254601787790b1a 0x1134082817100dd 0x19a434b83bd0602) (w 0x16ac36586d510ce 0x1e00480070006 0x1c25684a70a11 0x184c1b484270592)))))) (q (q (q (q (q (w 0x186c30e86090d62 0x1e0c20280d50c2e 0x171c2e4833107be 0x91c1f2878f04b6) (w 0x7940c580090006 0x21b432687890ef6 0x15b40d18117073e 0x64401787790b1a)) (q (w 0xd7c1734003831e 0x1e409840078906 0x8f432a40098216 0x2409882570102) (w 0x26ca037c5a50386 0x1d6437e81710856 0x1bc07a846708fe 0xbac173836106ae))) (q (q (w 0x2417783b9058e 0x8c426081e081ab 0x129c22f84f90f1a 0x1e1c3cb81c30f0a) (w 0x2043ac842b069e 0x6440c580f508ce 0x41601787790b1a 0x412175c49b08b1)) (q (w 0x1bc1ef878301aa 0x96c3bb82eb0f0e 0x1a7c01787790b1a 0x1be0be864d12a2) (w 0x1cec03783e50f1d 0x1de40d1800304de 0x227c3514003805e 0x1502037c63b088e)))) (q (q (q (w 0x1bc453986c30a3a 0x279c45c86a30f0e 0x1de42c6806f0b86 0x1e3206ac429005e) (w 0x13543c289e709f2 0x1de42c6848b099e 0x28ac1db4105805e 0xfe406281210246)) (q (w 0x62c06a806f048e 0x15b41ce869f0c9a 0x64401787790b1a 0x1be2148375031e) (w 0x1e1c53988cd0f2d 0x1bc25184970f0a 0x16bc3c985ef0f1a 0x1de412c8777020a))) (q (q (w 0x2b142d0869f005e 0xaec1db406f958e 0x1e003877c81ab 0x1de4037825d0f1d) (w 0xe0018719005e 0x1c62037c16f1579 0x16cc3c9410584ba 0x11660cf81e2831f)) (q (w 0xa0d1c2eb0345 0x255c3ac4003831e 0xe00186ed0f26 0x167c25e85ef0b5d) (w 0xbae11781e0831f 0x1ddc3c588b711e1 0x119e017877904b6 0xcfe19f82090a31))))) (q (q (q (q (w 0x1e4423fc5e71191 0x15e41db45098006 0x185e21487748c27 0x1ab4342811f0786) (w 0x1e0c1ba82cd11ca 0x1dfc3c2878d0f0e 0x133c26a84c507ba 0x1c6412c877709b2)) (q (w 0xbc3bc818d07ca 0x102208fc5090916 0x12844f3418d8652 0xbc3bc85890f0a) (w 0x1c642c481a28a13 0x1de408f878f04ba 0x22dc55441a3805e 0x120c1af83e305ce))) (q (q (w 0x1e5c22b81c30976 0x1e1a30dc78b0b4a 0x1ddc1dc861b0346 0x1e3c12e871904b6) (w 0x68e0178779023e 0x6a42d885390b21 0x1e4c21485dd0bbe 0x21ec34b850909ee)) (q (w 0x1b3436586d50d3e 0x68c3c284a10b56 0xf7c3c185890f16 0xbc3bc825d0e32) (w 0x47c3c780030f22 0x4a456086548a13 0x70c0f08aa90102 0x14e611884c10b4a)))) (q (q (q (w 0x112c19783fd0a15 0x1a5c4f384610696 0x1b2c36a869f0d4e 0x1e1c24785ab0d9a) (w 0x1d643c2842b0a72 0x119c0b3873b0346 0x14243c685eb14a6 0x1ddc38c83df0f06)) (q (w 0x1e3c2c4825b04ba 0x1e2c0018791023e 0x1dec0f281910316 0x1e4a001c02f0ef2) (w 0x28b4001c0030b36 0xc1e88780823f 0x62e28985d68007 0x47c3c780030209))) (q (q (w 0x16aa001c02f0ef2 0x25bc37f402f8b12 0x47e151871e820b 0x28120c8c48f1389) (w 0x167c09241a3891e 0x7962f28886824b 0x2792151c5a71189 0x163c36d434b891a)) (q (w 0x14262c688f488cf 0x287a285c00d0f99 0x15642af45398652 0x16462f689b88abf) (w 0x244230dc59d12bd 0x10e41aa41ef83de 0x3662cd80d886ab 0x110a30ec58511e5))))))) (q (q (q (q (q (q (w 0xd2a21fc43f0636 0x166c3f0434b8b32 0x142e03d850a8887 0x29920f7c58b03dd) (w 0xdac1aa463b8b1a 0x1eac044871086ab 0x1eac03d88d28cab 0x1ac60ce89f88d47)) (q (w 0x22b232bc5990cad 0x10740778285131a 0x1bf64d38a708db7 0xad238cc33f02bd) (w 0x155238fc66f0cb6 0x17fa39dc513045a 0x3e41e045ff8a3a 0x1d662ce82cd0742))) (q (q (w 0x24723bbc4d51191 0xaa23bcc37509f2 0x160401886e100f2 0x165c2ce883a8dc3) (w 0x11d616684748ef7 0xe744e3477f88aa 0x1b2c43383bb05f6 0x1ca23c0c6d50cd2)) (q (w 0x280a3c1c25f157e 0xa0c2eb47859056 0x3e41df47878a26 0x17dc211839f0f13) (w 0xc15a86590c12 0x1e40e081de8bef 0x1e3625487ae8f17 0x1e3e2d58a49089d)))) (q (q (q (w 0x156415784fb08b9 0xc141db47918ad2 0x3a453b89848f27 0x1f862028a268f9b) (w 0x2582443c3770f1d 0x13c44a448ad880a 0xa9420f83b6918b 0xeda479c313063e)) (q (w 0x5b453448f5858a 0x10c421588169223 0x254430b876492a3 0x20b425387fe92a3) (w 0x41c47947f18fe2 0x39413b82790216 0x42c154495f81d2 0x257e072895f0752))) (q (q (w 0x1e44b7c28b0261 0x694127858111e6 0x9e407280e90fa2 0x15423e8c95f04ee) (w 0xc5c18e84ef0736 0x78c0e284db1292 0x60c14a829703b6 0x23cc03c8131118a)) (q (w 0x3a412785810476 0x9e41f283e301ca 0x257c4b741c584ee 0xfc447a423b81d2) (w 0xea4303813d062a 0x3a437088f2827b 0x71411d8079027a 0x9e413b895f0fa2))))) (q (q (q (q (w 0x233c1f180e501d2 0x13e444040e581d2 0x1bec0bb8738827b 0x5b40b886f8838b) (w 0xddc3ff41c5838a 0x5c36c423b86f6 0x93e38680150022 0xa5610682130a89)) (q (w 0x177a14bc8a10dfd 0x13f446143f18d02 0xc230845f065e 0x16e421985d889b7) (w 0x3f421d80d88b03 0x3f421a83be8c0f 0x10cc21c88c2886b 0x15f41db46818006))) (q (q (w 0x1134194844a8dc3 0x28600180a08fa3 0x25d233ec0030cf9 0xc0dc48818006) (w 0x17ee00185fa8373 0x17f2302c0030c09 0xc30145fd8006 0x191e00186468c07)) (q (w 0x1802321c0030c85 0xc0f346018006 0x1f6600187d883cf 0x1972450c0031185) (w 0xc063465d8006 0x2e001800a818f 0xd3205dc0030175 0xc17c434d8006)))) (q (q (q (w 0xbe62b085668007 0x158639983d11025 0x159e1e783e50e49 0x7040f045618ac2) (w 0x1172462c0791187 0x1cc2479c8a1055e 0x17943bb48f587ca 0x25be390825692bf)) (q (w 0x634345c6450d15 0x25d63018646831b 0x120a4c2c87704ad 0x263622b81c30976) (w 0x115423082f108f1 0x1bb434f858f0922 0x153a178c6ef013e 0x4fc0ae44798a6a))) (q (q (w 0x3c01c8035134f 0x147c24686569367 0x18d40de465788aa 0xdd42a249b98c86) (w 0x4400a86c6938b 0xc3a4f2c81f002e 0x20c35b49e78c0a 0x238e26388e303c2)) (q (w 0x280e0f0803103b9 0x120a502c62700e5 0x15d62bf8575098e 0x2856104820702bd) (w 0x1f44d480950159 0x17641a28540943f 0x1b0c365887b0a4a 0x8442964a2b8da6)))))) (q (q (q (q (q (w 0x28b62d28aca8a5b 0x7a42628a8d1441 0x167c14885af0512 0x131412c87a694cb) (w 0xc5c1f2892510d2 0x1f041488321063a 0x70c2444a6594ca 0x210c11887a694e3)) (q (w 0x2aa625084a914ef 0x2af627784f50ba1 0x2b1625984ad14ed 0x2a9a563c5a51319) (w 0x2b2627984ef0972 0xee44258951131d 0x165c2d586cb10f6 0x13c1734acb8b12))) (q (q (w 0x764182848695a3 0x13bc278846b08d2 0xc2c23441d989e6 0x1e9c25788430a96) (w 0x20ac56287fd03b2 0x13bc278848b1552 0x96c3d341d989e6 0x207a554c847060b)) (q (w 0x2af44248acb07b6 0x2aa426382df101e 0x76414484f309e2 0x7661488a65108e) (w 0x13cc27885a5133d 0x1b042c9884a85bf 0xb7c25d878509f2 0x29944238589042e)))) (q (q (q (w 0xc8418e822f049e 0x210c0ec87fd062e 0x13bc27a89af0462 0x2af20ecc2910512) (w 0x2792127c2890522 0xc12360c80f1596 0x766532884703b2 0x233c2d283af0b05)) (q (w 0x1f0427984f50472 0xb620ecc28903b2 0x95a16cc66f0cbe 0xa244c94305821e) (w 0xf7c3608848875f 0xc7418b8abd07a2 0x1f0414482910642 0x127453b43af875e))) (q (q (w 0x211c1d786c1892a 0xebe0ec883707ca 0x21a44c9c25f0f4d 0xc5c18e8321075e) (w 0x21e62d98878933f 0x21e44218231133d 0x212c0ec88370b2a 0x26be11c8582933f)) (q (w 0x16542c28999133d 0x93c42481d9106e 0x13cc2778aa6849f 0x238628f88e0933f) (w 0x76441b86c1049d 0x85c470884a849f 0x212a360c1d9106e 0x9643e048e18b32))))) (q (q (q (q (w 0x1e9c22d81e91442 0x217c21b888094cb 0x8c453244378bb6 0xebc43486c11086) (w 0x238418b831d0642 0x2af442481d9106e 0x29da360c2910512 0x20dc360848d0926)) (q (w 0x133c46446c183b2 0x1b04415829114cb 0x207a53bc24f108e 0x243c4e28a1107a6) (w 0x1bbc37888fb0d86 0x147c26685db0ffa 0x212c3b685af0b66 0xc7418b84990b42))) (q (q (w 0x2af442488e10642 0xc2c1ee839a87a7 0x8d4264854b08d2 0x29dc3d383d31086) (w 0x93c42386c11056 0x76441b83af10d2 0x13c410b82910512 0x13bc190831d062e)) (q (w 0x9e42e841d989e6 0x16142c488490f82 0x1ff210bc4ef09ea 0x13bc0d6424f933e) (w 0x25ac55e41ad89ea 0xf7440f430b9092 0xf9412c8868875f 0xc86190831d062e)))) (q (q (q (w 0x1f021e9c3e109bd 0x93c415454b84ba 0x1b0616682fa849f 0x13d41d285a70b05) (w 0x171253bc23909e6 0x2b243fe4aa78b66 0x11ac01d84689553 0x2b1616f88368077)) (q (w 0x1f32564c06700e5 0x22bc23547cd8472 0x2b5627984ef1056 0x13cc27885a514e1) (w 0x7d40fb845e95af 0x123c24d824e83eb 0x2b661f2872e849f 0x203a097c2cd025d))) (q (q (w 0x1a9c0974adb879e 0x148c450412f90ce 0x2b762d985c68a47 0xb3424b811b0779) (w 0xa42fb411b86ea 0x171416a82d30652 0x9841a588b908ba 0x162c27c848d08aa)) (q (w 0x1f7c273899f1056 0x21b434f85990b66 0x46c3fe809f0dda 0x23ec33286f30d2e) (w 0x10a428f84430dde 0x49441b8ad915b6 0x212c40f88431092 0x13c42f885ef0bce)))))))) (q (q (q (q (q (q (q (w 0x11d208dc8c909e6 0xa5c34785630d4e 0x16641ba8497089a 0x18da092c4290a3e) (w 0x1d3a273c7030c06 0x9dc3a744f382fa 0x1a9c35089c28bef 0x115436e86e30dca)) (q (w 0x5d42fb82988c6f 0x11d22fbc1d902ce 0x23ec04f88590ad2 0x166421484430dde) (w 0x10c40b782968fbf 0xc2c19087c09173 0x13144cfc7a70643 0x10143a749c38236))) (q (q (w 0x288413182770ef2 0x1cbc12c87c10bee 0x7a44e1858b07ca 0x1ff425b882b0f4e) (w 0x207c25e88430986 0x12f608d84c51592 0x12f23bcca77101d 0xc8225ec11b0b5a)) (q (w 0x46c26a87a70bde 0x1db43f0874e8643 0x288413182771096 0x1cbc12c87c10bee) (w 0x207c190858b07ca 0x13243d38ac91056 0x7a442184d50bde 0x49442541e98236)))) (q (q (q (w 0x1d3c0ba83cf101e 0x20dc4248abd04fe 0x2b6a190c1e9097a 0xc84425851f0fbe) (w 0x20dc24583e50e5e 0x13643fe81e9097a 0x267c190c3af0236 0x10142798298875f)) (q (w 0x18dc09a85c504c6 0x13660ec858b09f2 0xf643fe87df101d 0x16cc26c882b099a) (w 0x122c42585990a3e 0x7a425e88370236 0xc84564881f0f4e 0x286c3a743d9875e))) (q (q (w 0x16cc2188a37080a 0x2384425876d0a3e 0x1cbc12c87c10bee 0x2b2440f83af07b2) (w 0x12f441b83210f4e 0x16b408d41e983d2 0x10a4223411b83d2 0x2282190c37503d3)) (q (w 0x1bfa1d7c4fd09f6 0x11d21ecc59911fa 0xf643778569013e 0xb3428f85990dfe) (w 0x46c12e8846897b 0x5fc13b8298899b 0x17dc3c784050e9e 0xc7418b881f0736))))) (q (q (q (q (w 0x211c1b3821703b2 0x264a185c30b0236 0x46c423872f0982 0x13bc42184f10a9a) (w 0x135c4c9431783b2 0x13bc278854d063b 0x136608d884703b2 0x136418584cd0f81)) (q (w 0x211c2c9854d0916 0x13c42a8884b0236 0xc2e42181d909de 0x19a418082cd0ef1) (w 0x212c2c985ab0daa 0xd9c2a6848b042e 0x1c34034811b108e 0x15441c887fd072e))) (q (q (w 0x210c0ec84ef09e2 0xc5c41b830b0a96 0x85e08d88470e5e 0x113421483cd101d) (w 0xd9c1ca870d02f2 0x211c16f89928617 0x292418543178236 0x211c2c285930b56)) (q (w 0x2b543d3430b8236 0x211c185849d091e 0x13c40ec854f0236 0xc5c41b854b09de) (w 0x25e2185c11b108e 0x29dc2a544d98852 0x20dc26c880f09e7 0xc5e08d8847062e)))) (q (q (q (w 0x1e9c08d825f108d 0xc2c18b87fc8a97 0x207c2f588491096 0x1de2185c8430be6) (w 0x1f0408d884709b2 0x21242608837099a 0x17cc40f884b0bd6 0x211c421830b1326)) (q (w 0x14a42ec43178236 0xc743fe44cd885a 0x211c10b830b062e 0x85e421872f0236) (w 0x2a8a185c06d0605 0x5d43a7831784fe 0x17f218ec4ef09ea 0xfec4eb45ad8742))) (q (q (w 0x18122fbc44b089a 0x171a07cc0f901fe 0x1cba31bc5b704ce 0x1254562454b8a96) (w 0x17b40d6470d8916 0x211a0d6c849103e 0x152c10b811b0e1a 0x1c362938642842f)) (q (w 0x1bfa3f0c05505cd 0x74442548e18b66 0x46c42381ad042e 0x15140f98540835b) (w 0x1a5c18e844a83e7 0xfe42c385ab0daa 0x212c2ea88af0b26 0x9743e089f912d6)))))) (q (q (q (q (q (w 0x13bc27a8849042e 0x46c42381ad0a96 0x2aa4415431d8e5e 0x152e20285f889eb) (w 0x1b5434b8a1b0e9e 0x211c2c285970b56 0x9743e087790236 0x211c0d6831d042e)) (q (w 0x1cba0d6c72f0236 0x85e08d884709e6 0x85c407843b0ed9 0xf7c0d6c1ad1096) (w 0x17b420b8a9c842f 0x85e10b881e863b 0x154220bc03702bd 0x2afc0d644f3872e))) (q (q (w 0x1cbe2b184768bf3 0x11323a7c51f0dfe 0x131c0f0476d82da 0x135c2f5854c8ef3) (w 0x29ac42c88430ffa 0x24541638ad7106e 0x21223fec8631092 0x46c42381d10bf2)) (q (w 0x17e610b884b0852 0x219c43d8acb0ff9 0x96c2d587a70d96 0x13c42fc87c10b12) (w 0x211c2cb81d909de 0x85c42584290236 0x7641e8880e83b3 0x7dc2a341ad835a)))) (q (q (q (w 0x85e1ba844683b3 0x20dc25484b309e9 0x122c08d8847049e 0xb7c3d344ef835a) (w 0x211c127883709de 0x46e0d6848b0236 0x3e430282d50781 0x6b628385c681f3)) (q (w 0x1d9a127c5411081 0xd4441842df8302 0x9cc0f386528783 0x9ce0e3848483cf) (w 0x7aa277c9190ba5 0x13dc50541eb8236 0x1772128c5d704a2 0x86432144f18b76))) (q (q (w 0xd443e444f5843a 0x27e43dc45bb90ae 0x15dc23445f9904a 0x115c25a84688ca7) (w 0x1ef444187c30f4f 0x46c48647c18f76 0xa1e08d82868ffb 0x2522407c11b1209)) (q (w 0x46c4b9481f8236 0x20de08d897e9057 0x2342354c11b0d51 0x46c0d448438236) (w 0x211e08d89088353 0x193a008c11b0021 0x46c4d5464f8236 0x7f608d81fc9093))))) (q (q (q (q (w 0x52425c11b1351 0x46c00b40158236 0x22be08d88ca802f 0xa02465c11b1445) (w 0x46c11542818236 0x234608d8a528457 0x164247ec11b1301 0x46c54345918236)) (q (w 0x242608d8968920b 0x287a45bc11b116d 0x9dc467411b8236 0x1d1a4a4c757121b) (w 0x44364490d921a 0x11aa4b4c017002a 0x132c4b5c1a10a22 0x684288846e92e7))) (q (q (w 0xcbc2a049798996 0x260645b829892ff 0x69c0ef49938352 0x26a622a845e933f) (w 0x2ad233cc6790e05 0x143423749ab8976 0x115423049c38996 0x287e26b8a929417)) (q (w 0x288e11984d703c1 0x26aa524c4f908c5 0x1e5c3ea49ab834a 0x89c0f54a53858e) (w 0x2a1e0d2892894ef 0x2602381c4550e05 0x62549c18104fe 0x2aa60088017002a)))) (q (q (q (w 0x154a55ac3370619 0x28b255ec39109ae 0x15fc3be4ac5847a 0x2b562638acb945a) (w 0x1d5256bc3511049 0x59c0934ad986a2 0x17b45494adb80b6 0x2b7e0e088ee9527)) (q (w 0x1eec44184cb0a99 0x20433948838f86 0x1e5c466898c95c3 0xc24476498d8b4a) (w 0x23b626b81c315aa 0x150a571c5f311f9 0x130456545438a4e 0x132c28686529597))) (q (q (w 0x235c56a465394a2 0x1132572ca0311af 0xe0429a4ae786ce 0x2bae19482fa95d3) (w 0x5f4576c82b1301 0x2bc6466848295df 0x15d2579c9350a89 0x70c56a8a2d119a)) (q (w 0x2b560b68a268aeb 0x8e457ac93903d5 0x2b4656881e095ef 0xd7c0f5822711da) (w 0x131443b877d119a 0x89e2d082570afe 0x1ef2476c4c51249 0x27d637f85d913ea))))))) (q (q (q (q (q (q (w 0x288a57cc1a1127d 0x2d43884a238112 0x2bf632a880095f7 0x2a461aa82c91521) (w 0x294257fc91f1001 0x147c4c145e98bd2 0x2c0628a81ea9307 0x211c4da893f03d5)) (q (w 0x27cc2a1493f834a 0xdb416989468a87 0x5bc44e49b5884e 0x158c26d4b038856) (w 0x2c1613f873e89b7 0x24fa576c18115d9 0x29dc568493f8996 0x28b4565887706be))) (q (q (w 0xb341a548778386 0x69c15f846e94ef 0x24c442c42bf89a2 0x42c339446f86ea) (w 0x133c2d74931820e 0x2b461c285349597 0x70c3be830903c1 0x2c260c98246960f)) (q (w 0x279e16a82d313cd 0xbfa585ca6b1075 0xa4446242ff803e 0x17b42148822918b) (w 0x1dc2586c5c1114e 0x9fc0fe4b0f82de 0x51c0a148f191e2 0x2c4621d88548287)))) (q (q (q (w 0x7aa589c42b0ee1 0x1af42a04b158a26 0x24d42264b1786aa 0x130c49249358a82) (w 0x29aa261c7230e56 0xddc4dd492590f6 0x4e609c83ee9377 0x11d21f7c25900e5)) (q (w 0x14c424344758b3a 0x154e29885529633 0x1774293852509b5 0x213226dc4f10bbe) (w 0x1ca58dc82f0946 0x26f45304b1d84b6 0x22c0948876937b 0x782094c1c303c2))) (q (q (w 0x1e344194a61916e 0x208425088188f1b 0x2c862548728963f 0x2c8e3dd84a90f29) (w 0x2c963e184af0f29 0x115c57ccaf903d5 0x2ca607a8574964f 0x1d3e353887b0e9d)) (q (w 0x7aa578caf10909 0x5433946b18d62 0x20a2595c0170022 0x2c62596c82d092a) (w 0xe042a942db85b6 0x26162d289848aa7 0x26a254cc5311531 0xeb44d644938926))))) (q (q (q (q (w 0x1794286856f0ae2 0x10442ea43ad8992 0x29cc3dd44118b7a 0x2c042eb49a98a3a) (w 0x5ec0984287850e 0x148e290852294e7 0xb6a1f9c3f3027d 0xcb432e42db897e)) (q (w 0x16062cd85808cbb 0x28ea3c8c4a30f21 0x16145534a3b8b26 0x2a6625f8a98954f) (w 0x10d2144c2891209 0x16743bf4435873e 0x1b3e24a86ce8eff 0x21e2482c58514cd))) (q (q (w 0x165c1dd48798b32 0x1f062e087c094cf 0x1332493c58d124d 0x161c48944cd8b32) (w 0x29262c58a489633 0x244a571c18115c5 0x10c452e49138b16 0x4be2ce812e965f)) (q (w 0x2c1a16cc29f05b1 0x13a41d74b07898e 0x279e14f89e6875f 0x1d3a598c4bb164d) (w 0x13ac291474f8b32 0x1e662ce87988a47 0x12f24cdc5971335 0xdac54844bd892e)))) (q (q (q (w 0x21de260887686d7 0xd3207cc59d01f1 0x80c0f5434d8b36 0x1074126857b0baa) (w 0xa1614280ef04a6 0x46a3bfc4910efd 0x164c017411b8306 0x2a4607e8b02805f)) (q (w 0x2b0a15ec59f0579 0x127c41c44d389a6 0xaf43e14ac38962 0xd7c3f04b038f7a) (w 0x1f86563879710ee 0x1da2584c2f91611 0x1c6a3adc75b0952 0x123c3de4b219642))) (q (q (w 0x22c440d4b338f76 0x121c28e85de9163 0x219c43d8915058e 0x123c3954b358852) (w 0x123c3fc4b378e52 0x126c4144b39894e 0x2cb259dcb390fee 0x15dc2e9497192e2)) (q (w 0x1f0c24a87bc965b 0x2cfe4238a86967b 0x2d063ff84950ff1 0x11325a1c5bd0f65) (w 0x10ac3ae4af395e6 0x2d1e0b7875c968b 0x1a6c31482fd024d 0x2d1c1ba806d089a)))))) (q (q (q (q (q (w 0x9645818b45111a 0xf743dc42fd88e2 0xbf617e83ef111b 0x1ca5a4c5e70b5d) (w 0x10a439b42fd85fa 0x1bdc13f88489697 0x1c5c0b681710e2a 0x107454e4b4d82ce)) (q (w 0xebc1cf89d8953b 0x166c29384f10cfa 0x106443483410e6e 0x1cb408f83f9081a) (w 0x1c5427d84fd10f6 0x52a4ecc4f7153a 0x13c433e83af07fa 0x166c1aa852704c6))) (q (q (w 0x1c544ec87370bae 0x13dc27e84fb153a 0x1cb408f8af30a8e 0x1a3c43d869b0c5a) (w 0x2d2c22686950d86 0x5fc41b414b86ea 0x180c08087d8875f 0x166c27886470c86)) (q (w 0x284c16782b30e6e 0x74c10c821d1206 0x219c43d87170296 0x2d2c5a6844d0d1e) (w 0x12c41ba84b70e52 0x130c2d787310e4e 0x1cb42f382bd07ba 0x167c17e811f0e36)))) (q (q (q (w 0x57a0a5ca0508e2 0xa620e9c09301da 0x16a450241fd83fa 0x89a0a5c14b043b) (w 0x80c0da42278386 0x287217ec1dd1406 0x147406c44c3881a 0x1a3c243886710f6)) (q (w 0x10a44a3844d058e 0x70c2d2800689fb 0x27662f388ec800f 0x8c450ecb150aa9) (w 0x1c4432a82ea95e7 0x21341ba837b1002 0x215427e836715e6 0xbae4ec81c30392))) (q (q (w 0x208a003c457000d 0x2bf2175c9d905d6 0x13f40f0837506f6 0x17ac4538291109a) (w 0x70c0e485c105d6 0xa175c9d91046 0x118427d855d086a 0x8bc0ed819308c6)) (q (w 0x1a403182f30e22 0x1a7c433812700b6 0x1a4434782c90c52 0x163c22689470d36) (w 0x2134400882f06ea 0x122c26084c70976 0x10ac07e816f05d6 0x21140e188230ee2))))) (q (q (q (w 0xbce4ec87c50fce 0x104c231c1a9115d 0x1df22aec5ed09f7 0x16945968483119a) (w 0x104c2ae828b0386 0xa57ec5ed1326 0xefc4db87910566 0x1a7c4338667086a)) (q (w 0xdac310861f0c4a 0x20044178069024e 0x130426384bb109a 0x21543188afd0916) (w 0x1c4407e8b1102d2 0x2a4c2c887530ee2 0x276442287e705e6 0x69c4a242f38296))) (q (q (w 0x218c59a462588ae 0x1df24dbc87b0852 0x191a549c2ab054e 0x19ba132c26504d6) (w 0xefc3ec839f0f22 0x219c214835504d7 0x2cd65a38a688f23 0x1d7438081671515)) (q (w 0x2a2e2f685911326 0x2a2c3dc8b451669 0x18a412e87c30f6a 0x12ec4bb85ab0dae) (w 0x165c24584c1098e 0x1517 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3813588059840100953665745196412329075820142596),(3,70126220964852521780977798),(4,761196308224704647),(5,19949194611137382822494212),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(21,126033025614159698469126149),(23,1693423287000694837),(29,71335183677961894102401192),(38,9076843046387410083975),(43,135253286338695),(51,1843241),(55,12986944727638752878617),(57,1376296),(76,66498484090639526938181777),(79,3449191),(80,47522051017481405818504279895360806916),(93,19949194611138482535448580),(99,168797668150216573936684183442075429158916),(106,1031445275041407124),(108,115465033918161135642271766),(114,123157450399897),(117,846776247090651269),(124,8296352310013454361379438493581316),(130,13245334269153927553118),(132,689133764974657566),(134,118209446723734),(141,779206857906569349),(143,548888),(146,38387564200849228427763744),(148,596757225156450570135946928281),(151,124825428261900238379884582),(154,14020088513050473963580),(155,9076870067985174544455),(156,1022575348155624620312901181469),(157,8080475631340185878675),(158,2576175539736601690325922993635408),(161,86441664509200145917911062),(164,240188175866838092727716053004),(165,76473081297127651217694740),(171,66498963579883003948712076),(181,9076838540034976899143),(197,9445872508950931800237),(198,2515281262251981717995589676318748),(199,16712081639),(200,13208413748962578186278),(209,13208413752811003355174),(212,2072765),(214,114852565098911131977089069),(220,2150190453584585897409895756611588),(222,1324083581899038726),(223,1121523316177813670),(226,85771571437601),(231,1013408882473222196),(232,572025880273813598),(233,8117414157133615865989),(234,614092617205123017508534550630),(236,111225344837124888237309997),(242,1139547611097506012),(243,37480611392548597035008028),(244,12987079838376689066064),(245,172),(247,114861087508177387602190381),(249,13577312605488242360365),(250,107598678058756990325727277),(254,1153060607593250976),(263,9076870068535266418886),(266,66497856833787026402869393),(267,12987016787982040137801),(270,98967322034297),(275,1121523315170943126),(277,1974449),(285,1080973868241920017),(295,111230030337156604477898832),(296,484604630923275869447128457227154668429380),(304,107598678099293235598630948),(306,14905446626656480772125),(309,32522225018673593348898117115159058527139943071748),(313,9076843046387410583687),(320,12148162717),(322,16980025501),(323,1153060608197492893),(324,1482929),(330,13577312602188096593959),(331,314473646385412920766806753312),(333,80273342496835),(337,118209446748295),(338,108311694327940),(339,109411205955716),(340,116008275722372),(341,124804368744580),(346,1459208065542299652),(347,1459221259950268420),(350,139104932995303),(351,1062975419631083653),(354,1026932878649892996),(357,108203214796074095909396553),(363,12027664488512367419398),(364,262474119257666047147497807878),(365,1085494517682479270),(367,88521222914078),(371,963883583378350214),(372,1035941177416278150),(373,5132024103725832018970378049421334),(374,1035945575865442438),(376,7768455063181427584327969562476580),(377,626467481985997643589131378708),(380,210015244501043),(382,71637415128336662732808358),(383,99135754459968184181366789),(386,1108003717779865753),(389,99135754491495030840434713),(391,15053020595190753755202),(393,112709740839044),(395,139105000063133),(396,113809252466820),(398,139104060448925),(399,120406322233476),(400,106390158108042179981795401),(401,68629144009654251201440942259461283910),(413,125357748953229),(415,131957302001805),(421,13208440776058035019846),(422,562167573939998184095022024673987029123116),(423,36574286151890077655572502),(424,16980025492),(425,1153060609606779061),(426,15237582624165011775561),(437,38387564205347329960124424),(446,2271892346101135253292025345753104),(453,9150670547930928717944),(457,3547423),(465,1801489334743490578),(470,76473745681695617137934504),(471,140749300801681),(478,1540282755446259734),(480,1026920230775914596),(481,12618009843414641926169),(489,9187559540726467166376),(492,314473646385412919117069566022),(503,11274723353),(504,38387564232378274579873840),(505,14966546578),(507,9224371956933029240979),(520,1139540462795194525),(523,66498188942734347585355909),(535,12986944721041146249247),(538,12618104421206980812825),(539,519972560685230351204675234093909852651551),(543,15034212566),(544,123160269275341),(545,14093884498193632993367),(556,8560081978854747472005),(561,140754468872412),(563,107598382910851808959569961),(567,279805582297442758076450619465),(570,108202919607636519910301769),(572,72846488539945770031890608),(573,108203546823956623799140390),(574,39881383643390443131807643919503704200),(575,16980582632),(579,1071984270166769830),(585,107598678076772488547999780),(606,38387896287281850478157897),(609,1139547059999326328),(614,14093884496543895789647),(617,1139547611433148617),(620,38388007003775089955758153),(621,34897321296803696484846056200317282822369359446052),(627,487303957653347351237809703411875531767812),(630,1720444884563615838),(631,945863570601529262867783532638),(632,1720444884563509307),(633,77380144857966263972266129),(634,14610330271413866733609),(637,140754468872417),(638,4706091006520444807941596649881622),(642,99135939067026007887781958),(644,14020097521897922011165),(645,8523422693281852891271),(652,1080994217999302828),(653,76171182140357687318487176),(657,279808000370424893023302664236),(662,13503521126143398363185),(663,13503584177088541343790),(665,16108085454),(666,16040902862),(668,37783433336941040001228877),(673,7748791630851748451635522859499567),(677,12987070831177568067609),(681,77380144830941916221218992),(686,16980517089),(687,4612231011163079073852),(688,8053768216),(691,16710811672),(693,1540282755446104086),(694,126035018231867610875183154),(697,14161330326),(698,1080990917652193430),(704,1720444884026613847),(712,16980385937),(726,14647106653327127003140),(733,81372317188148),(735,16913490138),(743,8560104498502420471974),(751,210015244632158),(752,194072326029406),(756,9335178533710396661980),(763,8276094665860639745236720700375072),(764,1008896484806754356),(765,1769950938648330244),(766,1787965337157812228),(767,9445818460804647608401),(768,1751958533056086060),(769,1823994134176776196),(770,1842008532686258180),(771,115465033918161135172050969),(772,14352044320389790793794),(773,15385147574505182036028),(774,3547445),(775,1589840495839723614),(776,3252489),(777,138003474841748),(778,3350793),(779,53332690001950),(780,3252501),(781,124825649627337670324174870),(782,309521583664748079435978604576),(785,314474553411886589506170372156),(786,1044962122512277637),(787,136351522684969),(788,3547417),(789,140754200436967),(790,3547421),(791,136349642825769),(792,16643973207),(794,3252519),(795,14020088509751603191861),(796,3350823),(797,38388006990260992337158173),(798,3547433),(799,14499618272979467206722),(800,13171538285660035973180),(801,1783483730447679532),(802,14794766178158820032578),(803,1819512527466643500),(804,107599010140684363347304516),(806,3416373),(807,140754468380832),(808,1720444883154198615),(809,77380587593330983257538729),(810,9150490359409638965264),(811,4685981958111746572326),(813,3252549),(814,3431418694817707868166),(815,3252551),(816,14942340130748496445506),(818,3449161),(819,3481929),(820,3514697),(821,80273342496875),(822,756685010740740136),(823,14610298737421724516418),(824,1026900988382969956),(825,900800198816596040),(826,1134987379439861884),(827,80273342496894),(828,7261830582517546880698291272876055),(829,1080944183911415920),(830,2150128559605231334346751075393563),(832,2576128491667288936085707345477676),(834,3514711),(836,963850593599782998),(837,12876304794493026664514),(838,1035908187637710950),(843,3514721),(844,14093884498194169782303),(847,3416421),(848,3449189),(849,74960817064825511073480744),(850,11990861078954968186946),(851,3383655),(852,140753663074464),(853,3481959),(855,108203214755541699464142895),(856,16980025513),(857,2271899778577775274351287710793772),(859,684627416702812184),(863,2576175539736601708340870654853168),(864,99135754595085519656919108),(865,3481969),(866,103366241173657),(867,1008886589873487968),(868,810728206269186100),(871,111225861422538290866479152),(872,125355601207437),(876,657604719426961424),(877,140754468380829),(879,309521886338924840862301519904),(880,124809335308436),(884,4686035998005518393373),(885,1117012568181407864),(894,1035937876733272169),(895,14093884496544566927454),(897,7261830582517546880699940540317702),(902,119688342123810798424244268),(908,594282856124500891624589729940),(911,262470492037476336092465086468),(912,1116976830361927800),(919,108203399286036679835312166),(925,77380587593332631719485585),(928,1044962122311188646),(935,124826276857169123925016614),(940,12618036865012607426579),(941,1026913082138239006),(944,80273342496798),(950,12986944728737794744349),(955,140754200436905),(956,8523301082347280318600),(957,136354877857879),(958,1044962122311188649),(959,13208364209366677250121),(960,62644331797942882655582522572473442374),(961,9335079421525996896297),(962,1026940575633997924),(963,9445872508950931742893),(964,103367511432038389123325971),(965,1044928033289609351),(966,1026913082473914473),(967,299617157098853710880593018912),(968,37728980719132320828001134080784482580002718793732),(969,990907380232937620),(971,127008962560169),(972,272378244514564324466885181462),(978,16712081640),(979,1085497268072390852),(985,77380587633869427754893516),(992,76471790025011701868167220),(998,1026920232118329476),(1000,1585320401457225760),(1002,8486403092793753395252),(1003,12148048029),(1004,8052963399303364416785811996065796),(1005,314474553264276597673174990880),(1006,8855473082259450224692),(1007,314474552969101674194794111049),(1008,8892371100950370779305),(1010,8855464075059792781364),(1012,16040902855),(1013,1139543212715376797),(1014,1026930674659958889),(1016,1080989268317249641),(1022,76171182117838041390874757),(1031,76171182117838041390874820),(1039,1548469),(1045,1548445),(1051,140749300826269),(1057,1450149),(1059,16980091061),(1060,140750106132625),(1061,1450129),(1068,12618036868861838114889),(1069,12618036870511105556559),(1070,2892057),(1071,1720444885033467998),(1072,6383316631413488566420),(1073,210015244501075),(1074,2353039321721917269672125079879748),(1075,3383639),(1076,981897982155882520),(1077,255044061059611549399232200712),(1078,3416445),(1079,3121505),(1080,309521886338974382107604516944),(1081,309521886338974382107604516896),(1082,37783433323428041827393568),(1083,8892371092703093792918),(1084,1720444885033427047),(1085,3383679),(1086,3137917),(1087,66797837569716715063312415),(1088,314470321470415540720478142508),(1089,5192886172401683367290121199845428),(1090,141303955292256),(1091,2454463750953809599533817541165073),(1092,108203214782563847118823494),(1093,136901277843508),(1094,136901278040116),(1095,10268639304),(1096,136899398795288),(1097,8053653528),(1098,98966314745908),(1099,3137913),(1100,141303955308668),(1101,38387564200847579160395849),(1102,292183169190877664491052728342),(1103,3137889),(1104,262470492037476332793191841836),(1105,123155570753608),(1106,10268442696),(1107,141295700902008),(1108,31133566520765789206003734),(1109,14093884494345342271571),(1110,38388007003775639711350813),(1111,1153060609002799292),(1112,8486529217774857560160),(1113,5645374791625588056116),(1114,84122639171612),(1115,1450153),(1116,314473646385412920765866827801),(1117,9445872508951536042172),(1118,1153060608666992819),(1119,84122639777844),(1120,1855536379099480096),(1121,1044931881915711623),(1122,1157552658925691015),(1123,12617949331),(1124,17181909224),(1125,1153060609606951093),(1126,16108085447),(1127,12617949332),(1128,16980517024),(1129,1116972980930379896),(1130,8855464059666629992472),(1131,1040442026183803012),(1132,1071984270166769833),(1133,309521886338924839761984585760),(1134,3449209),(1135,1720444884563509339),(1136,14093884498193834369118),(1137,571989053166296435671879008280),(1138,13208332683068834390054),(1139,1044934630963486856),(1140,77380587593332631719485609),(1141,15237582626914260672534),(1142,140754200354985),(1143,1085478022457639048),(1144,1153060607592997017),(1145,266401423530833523479219857332663364526229284976967724),(1146,136905304703000),(1147,15237542081323005001798),(1148,1860056473280626782),(1149,3449175),(1150,140753662902429),(1151,257520848090887012944982867976),(1152,279805884528888644087987830792),(1153,257520848090832965900962103304),(1154,13872514559911377379401),(1155,125906699329709),(1156,140750106108049),(1157,9076798001593970114583),(1158,1008905832266203164),(1159,103367843513964111937658905),(1160,2454463750954141640928243824713757),(1161,14020088513050473963612),(1162,12618144956902162448454),(1163,1589840495638397022),(1164,1720513054888607838),(1165,12987016787982039982112),(1166,309520072655047512638869700640),(1167,12987016787981905764384),(1168,1544788004811014176),(1169,12987016787982039646225),(1170,1860056472676524126),(1171,14020088513050473570349),(1172,12617949348),(1173,6641476438213530296372),(1174,99136086640987943144570948),(1175,14020088509751603462227),(1176,900804048248143944),(1177,1080989261941514281),(1178,279807698323500492044639010848),(1179,103366241173637),(1180,99517749108884),(1181,2109568691251538281200733216997384),(1182,900799097895395409),(1183,1139543212245295273),(1184,12618126954048994861126),(1185,1855536379099578400),(1186,1044961022799282309),(1187,29319919505397767626555414),(1188,99515735457820),(1189,900767759061950487),(1190,1153058410315260133),(1191,137455464104083),(1192,14362091615),(1193,314474553079800153585719427120),(1194,2576168112700828905866535981408297),(1195,1720444885033213983),(1196,7674638247921580048417),(1197,77380587534779238151790760),(1198,108203214782563847118676038),(1199,139104932995241),(1200,4686036011203080978492),(1201,99136086640974748803276808),(1202,15200788170675012681736),(1203,12617949317),(1204,981897982156111924),(1205,8892375604550803234985),(1206,1117010915222388856),(1207,74962477415923277336969336),(1208,1080990369707925609),(1209,1085493419445690537),(1210,262463237744553761983627837444),(1211,125356406153333),(1212,1085493417432424617),(1213,8412616116501197168692),(1214,1121526065091354820),(1215,111225344864159681416372293),(1216,140750106206368),(1217,886403456061535570322036416582),(1218,1071984270166507670),(1219,13245334269154263154782),(1220,2576168112700718207387145727623238),(1221,135251875913751),(1222,131956899356841),(1223,1720444885033271383),(1224,1544804499565822039),(1225,140754468282528),(1226,1080990362527146057),(1227,810732055700734004),(1228,1724945185656176744),(1229,36574286156393677283016726),(1230,123705259261976),(1231,8560320667435773526149),(1232,1855549574849921128),(1233,38387896323318895310864478),(1234,292183169190877666690411528214),(1235,66498963705983793515085964),(1236,75264155477481682472017972),(1237,1040457421158785193),(1238,9445872513900143747260),(1239,1126035161941164213),(1240,8855401035659521876039),(1241,8117549280516136738949),(1242,34155954870289456265691158),(1243,124830151204883445431672919),(1244,32038674249289998237229062),(1245,99135754568056224505733137),(1246,1080989266169765993),(1247,1108012513872756871),(1248,614056647492547894986784038972),(1249,9335137994714465509540),(1250,111225344864159682557190192),(1251,120960373129285),(1252,7748506932752673130965299593322590),(1253,9445872497403912102053),(1254,126035128867289459990429732),(1255,99136086640987943144554504),(1256,1080994217999302821),(1257,77380587620358628872519861),(1258,1720444884563533915),(1259,123314603042287727034376258),(1260,139104932913321),(1261,111225344864159682825683021),(1262,136351321096208),(1263,38388006990260992337477664),(1264,12987079838376621506589),(1265,92365487071272),(1266,1008926177124515936),(1267,262474421489161483201370275844),(1268,14130629316420755996694),(1269,37783285731457754636484630),(1270,14020097521898996146236),(1271,76171477301769266433228960),(1272,14020088509750529450013),(1273,14093884496544902029359),(1274,519992833521680273716852104938723656581172),(1275,980480551227314684194674253890),(1276,16980025508),(1277,141295700902000),(1278,108203214755541699463929863),(1279,120960709066900),(1280,99135754491495030974652441),(1281,1044931881915957381),(1282,136351522816152),(1283,4686036011203081019423),(1284,990910128676315293),(1285,107598678058758090038738980),(1286,97315235692560),(1287,1616858794599284840),(1288,981902380337037398),(1289,257520848090832965900827885576),(1290,8744747577974843482260),(1291,74357719596934553157623974),(1292,99135754586070623149162501),(1293,1482909),(1294,9445872508951737270448),(1295,77380144848953015792959657),(1296,1026924081281597608),(1297,1085478022457639057),(1298,314474553190431072933779046432),(1299,314474553190431071832119705631),(1300,119688342092277903713206338),(1301,933445177517486532621052477519),(1302,127005539770518),(1303,99515802632220),(1304,14020088509751603462235),(1305,1860056473280626798),(1306,1932097572764876832),(1307,314473646569911886701293961248),(1308,314473646385412920766806851616),(1309,14093884498194371297374),(1310,16108085457),(1311,107599010100150317097787465),(1312,1067478469435760772),(1313,108203214755541699263078479),(1314,14462814868921438027822),(1315,60450460408816211336028227),(1316,107599010140684363212816420),(1317,309521886338974382107604000793),(1318,12986944728737324933137),(1319,13872496543863466156105),(1320,9445872513900143747292),(1321,69218382681307851570864180),(1322,1121523316177813639),(1323,309520072839514945129158246432),(1324,127005539614855),(1325,107603142224867673034735684),(1326,12987016787982039638033),(1327,299617157098853710880727236640),(1328,127554691580040),(1329,1139547611433148645),(1330,140754200338601),(1331,12618117933655130783814),(1332,299617157098894243277373513760),(1333,1720444884228038750),(1334,279807698175895011507852148768),(1335,13023964332520402362460),(1336,9076870067985174806697),(1337,5792966772361092276360),(1338,20771581045703950444968154482511970326),(1339,108203546837467422882717769),(1340,8412530547011919970436),(1341,9335178527112722612397),(1342,38387896309796550080167968),(1343,115466288296764196816486494),(1344,299616552193190517850470219807),(1345,99136086640974748669124625),(1346,42540427899121530436320076342999367712),(1347,125906699329705),(1348,4686036011203685032030),(1349,5132026579604287276252991162884116),(1350,140754200355045),(1351,9445872501804106162344),(1352,35666890761360860283920409),(1353,8560329674633686073476),(1354,13503584177088541343783),(1355,12986944728737324982289),(1356,9076883578784056991945),(1357,1031427680908943508),(1358,140754468831389),(1359,1153060609606779037),(1360,1031445275040972933),(1361,1139548160517439645),(1362,1153060609606910125),(1363,14020097521899533074524),(1364,981897982155915292),(1365,12987016787982039588881),(1366,135255165288598),(1367,1585388575674605662),(1368,12986944728738600050713),(1369,9445818463007429755049),(1370,71637415024765417651994760),(1371,1139548159779504309),(1372,4685968444013859700768),(1373,1153060608667312285),(1374,77380144857960215047700649),(1375,16980025497),(1376,135251071516819),(1377,1080990361453142057),(1378,127004935635091),(1379,130857387729065),(1380,1843368),(1381,1153058410315161769),(1382,1860056471401324566),(1383,881451091183207301929778298916),(1384,1085498917272690897),(1385,12987079838376688615455),(1386,314474553190431071832119697437),(1387,1008905832266432608),(1388,815237304394154012),(1389,10330901836135579959316),(1390,14020097521899197530172),(1391,1085478022457393287),(1392,60452526669359389095280712),(1393,16175079581),(1394,70126220838730839413276822),(1395,1585381974309847072),(1396,1085498917272559817),(1397,99135754550044025355288644),(1398,140752589234333),(1399,140748831039641),(1400,9076879075734521135270),(1401,9445872508951737270441),(1402,12148162708),(1403,1482900),(1404,1139538264443338921),(1405,614081130122143145027645145104),(1406,1139538264577548457),(1407,871584748436961944105837625376),(1408,16980484325),(1409,9335173996567811899444),(1410,1139514621653581852),(1411,1040455772226846889),(1412,7748643089532013950764601382969364),(1413,115461566394155387459608670),(1414,9482766000939929952343),(1415,1116958684795379737),(1416,1116958684661604383),(1417,1116958684795887703),(1418,16980517101),(1419,2576145827362085644327847054663753),(1420,114852565098913881561800796),(1421,9150666049822886010953),(1422,11275280437),(1423,8855464099249048592480),(1424,8412471985919958523928),(1425,8412526037911579992116),(1426,8855247895680609230900),(1427,1139538264577581225),(1428,1080990917652193303),(1429,981897982156275784),(1430,1153060608063275196),(1431,12987079847173117173777),(1432,139103724937385),(1433,8486529193585601749044),(1435,8486529178192438960152),(1436,1035937873579024485),(1437,1035953272043544681),(1438,8855473082259047522356),(1439,139103590326441),(1440,8855473093254163800136),(1441,77380587588826833874542796),(1443,810701262730567705),(1444,139104933036264),(1445,684600476050317336),(1446,9445872460014408704024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728679,get4 s2728679 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728679 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ec4688adb11dd 0x3d45724adb8fca 0x1f944bd8adb0462 0x25dc2d54adb8386) (w 0x187c3658b2715b6 0x9743dc87c9136e 0x52c0e18a8b15fa 0x1cc2179c2f30b2e)) (q (w 0x1b2c2d584ad0aba 0x165c38b843b11d6 0x2a2e39b871d0b12 0x129c39887e10e51) (w 0x23ac365802f095a 0xbbc54587271696 0xee439b85970e3a 0x2a2e4c688d48fc3))) (q (q (w 0x2d3427e836715e5 0x1b2c0178a8b0bd6 0x131c1ed8727136e 0x70c38e87e10e46) (w 0x4dc53344fd8e6e 0x21ec2ef88630a3a 0x12b42d586cb10ce 0x238c39188770e62)) (q (w 0x15fc11e843b116e 0x13f407a82570e2e 0xee42cb85890e6e 0xbcc0e185a50e3a) (w 0x276439941378296 0x4de0a582f3026e 0x15dc2bc87930ef9 0x166c47c414b898e)))) (q (q (q (w 0x22ac53342f38b62 0x1e5c56382c70a3a 0x5c15247938b36 0x1f8616182c1002a) (w 0x1304455c1c3136d 0xb1c370877c91f3 0x26de1818301055a 0xfba533ca1503d5)) (q (w 0x299c0c083e70296 0x9fc20e8a9d0ba6 0x3141dc825d0ea6 0xada0a5c137019e) (w 0x246c4004a8b8cb2 0xbac47584c70d1e 0x166c587877101fa 0x2c3442683ef1046))) (q (q (w 0x52c2f685eb04ba 0xbae21d875c8297 0x16ac4db84bb12ed 0x1ed438084ad06f2) (w 0xde620983db0b22 0x1ed411780890ef1 0x113449183750e02 0x1a3c36583790f72)) (q (w 0x46409188eb0cc6 0xbac0e1859b018a 0x1f1409b8a050242 0xc721bcc14b0f86) (w 0xc7620e818114ce 0x23e42aa868f15cd 0x2c9c0b387b905fa 0x8c417589930aba))))) (q (q (q (q (w 0x28142f581c30982 0x27640a5c14b06f2 0x12943fb437987de 0x24522c8c9330ffe) (w 0x273a3bcc29f0542 0x9c00e87bb0946 0x15941d0800b13ea 0x166c4a383bf059e)) (q (w 0x1a3c43d88670f62 0xdd422686930cca 0x12c4185400b8852 0x89c05d8795004e) (w 0x199400580f501fe 0xee41ba844d0d26 0x7f2005c4290f62 0x2c0b385e704fe))) (q (q (w 0x1ee439f841d1116 0x26a406c400b87ba 0x1ec43df859b0f22 0x46443d88670852) (w 0x1134348868f0d3e 0x5d4066842906ea 0x222c1ee87b90016 0x4dc0a584711606)) (q (w 0xfdc00b400b86f2 0x2c12e8854803b 0x3361fc806e8177 0x2ee05d89d907dd) (w 0x1f2208cc41912d1 0x462005c00b0176 0xe7c1df40bb881a 0x1514281870c8233)))) (q (q (q (w 0x19bc27a83710a8e 0x17f408187d88297 0x1e4c17987b2844f 0x19bc0a583250e36) (w 0x219c256872d023e 0x237c398835510f6 0x1c5406980cb044e 0x1b0c27885ed063a)) (q (w 0x1b2c369886710f6 0x4dc06284ad0b56 0x1c742c4859b023e 0x2c398843b0826) (w 0x1c5c2ae800b133a 0x1ccc393800b0e6e 0xbbc1f342f38016 0xc7622283b90617))) (q (q (w 0x1ccc5028b2909f9 0x2c179831d0e46 0x11344f089f685e7 0x235c43b431d8fa2) (w 0x13f411880f51406 0xee450284c10386 0xbce179800b0e66 0xc9620e827f09dd)) (q (w 0xe7c2dc83fd0271 0x32c113814b0273 0xc94278871501a6 0x21ec1aa86c30e2e) (w 0x1134347869510ce 0x1c6c25885e7169a 0x1cb438e811f13b2 0xdd439b84290b36)))))) (q (q (q (q (q (w 0x4dc17983dd0e4e 0xbcc448800b0e62 0x32e17982bd0016 0x2b1209bc16b0775) (w 0x4dc2ef416b820e 0x1d9c21d813790c6 0xbce2d282570afe 0xbca192c3df0195)) (q (w 0x16ac365886710f6 0x209c2ba87f5095a 0x2c7a179c1c31042 0x1b2c2d5848b0c4a) (w 0x1b1c3b3843b11d6 0x5ac17980f50216 0x208c4138589163a 0xbce31880cb064a))) (q (q (w 0xbcc1bcc3df0f71 0x8c409442f38196 0x4a446843f78982 0x208c58e84c10462) (w 0xbcc06583b9064a 0x32c1f280cb06f2 0x13be0d482988253 0x1dfa27ac23f1409)) (q (w 0x200441786ef013e 0x147426b84cb0bc6 0xef227ec55111d2 0x122c433812f1316) (w 0x20042a6868f059a 0xd9c1c0835b0892 0x15ec2d881eb09fa 0x59c1fc84c30ade)))) (q (q (q (w 0x2c544c985d70ba2 0xa6227ec4290462 0x4042fd450387ee 0xacc16786b50142) (w 0x178c4dd83010a5a 0xe4c43d866503ae 0x1a4c0db81950c7a 0x1224417869b0d1e)) (q (w 0x122c25a806b0892 0x1534400836706ae 0xd042988a990aa2 0xfe426185770b62) (w 0x7b428985d70ba2 0x11c40b685a503d6 0x14dc3f388450852 0x135c1c08af28143))) (q (q (w 0x1c2c1bb87f883af 0x7ac145818a859f 0x199c34a844907f2 0x1c441bb806b0602) (w 0x127c46881670306 0x1eac502888f059a 0x13f20c5c429047e 0x2820c5c18b0352)) (q (w 0x60c3a98711051e 0x6a441d88d102fa 0x140a050c7710316 0x6a405087ab0462) (w 0x21540c5883b0772 0x130c45740a18c62 0x13d411881a90aa6 0x20ec05083e7097e))))) (q (q (q (q (w 0x18c422283b90316 0x1e1c0f540a190aa 0x12fe1d884688317 0x200227ec19d0495) (w 0x1382281c71100d2 0x29c50e80b100ee 0x6ac10084c30712 0x234c11a81eb0f0e)) (q (w 0x1aa406f80f10312 0x1b6c238835113f2 0xe2429885508163 0x62c0f584c30a26) (w 0x20ec3548189046a 0x1b6c2228abf0162 0x14b60078a408163 0x15d630f88670785))) (q (q (w 0xe242a8851d1311 0x103420c85b110d2 0x7ac28985d70ba2 0x16e414588d08b73) (w 0x11541668189046a 0x1ca4391848b11a2 0xfbc26985af0e6e 0x11141dc89510b3a)) (q (w 0xaf439544d38b42 0x1faa15ec4d307de 0xaf4269c41d162a 0xaf41d68a62857b) (w 0x107454f42bd87ca 0x143425f81e4875b 0x194c2de87e083cb 0x27442e844bf94a2)))) (q (q (q (w 0x9342bd88ca8b73 0x178e13c895b0766 0x1324531857103c9 0x15ec2dc41e58bc6) (w 0xecc12684c984a6 0x15c613c895b0832 0x1f543bf85ff1401 0x1eec3ca84e10f7a)) (q (w 0x13863da87c51646 0x16e63dc8b1d1045 0x6c22f1c3630aa1 0x9e411c89f9126e) (w 0x189612f87268bff 0x9e44d6857b0d8a 0x9e44e382508c7b 0x1182128c3530af2))) (q (q (w 0x1fd20cbc1970566 0x122c25388b10aa6 0x262c47245539032 0xb3443386a7077a) (w 0xc3c1cf88588ca7 0x40435686050d0a 0x95c0db88a90322 0xacc157805d0256)) (q (w 0x198c16682fb0602 0x261c3bf405d8ca6 0x1741b385510a3a 0x75c3fa843b0b2e) (w 0x206c2b7857b0b62 0xee458a83f70ba2 0x1d9c1a0881d0fa6 0xa640c18709104e))))))) (q (q (q (q (q (q (w 0x154c40c81a90462 0x8c420c840d13ca 0x132c2bb8af880bb 0x1cac3bf87228257) (w 0x194e4ca8b408aa7 0x92a333c6b10f91 0x9e41a981a50af6 0x1ffc24c87f886a7)) (q (w 0x125c3d146b59586 0x1ad635a87a90f36 0x1cda384c18311a1 0x2afc3c38775019a) (w 0x16ac36a86970bfe 0x3362cb878d0f92 0x944386caaf0c9d 0x5d4395425181d2))) (q (q (w 0x138438e471b8e96 0x1c0411a87090196 0x942270c75d152e 0x1c523c8c6970852) (w 0x1e6e225806f02da 0x1b6c128878707f2 0x9463da87630bfe 0x944270879107cd)) (q (w 0x1b3434f85a90772 0x1b5434b86690d4e 0x1cc25485ab0d96 0x2c742c380cd0852) (w 0x59c32742518b2e 0x2afc31244e18896 0x9443cf87b90c4b 0x1e0c3d04251963a)))) (q (q (q (w 0x94658e82510f76 0x3362c38b1d0199 0x2812327c16711a1 0x112c1fc83e3151e) (w 0x1a5c06684290c9e 0x1cc25485ab0daa 0x9442cb85a90b0e 0x2c743c187ba819b)) (q (w 0x1ee2066c0cd0f42 0x97c58e8727157e 0x33606682518f3e 0x161c24981cb0345) (w 0x6ae0d581ea8347 0x6a445d41cb93f2 0x193e0e587c88927 0x10a4468816714f9))) (q (q (w 0x6a44d685b10c9e 0x2c7424983f90b2e 0x18f42dc4493819a 0x124c3cf80cd0b52) (w 0x1b3c28f81a2819b 0x1b2c35386cd0d3e 0x1f220d1c6d30d86 0x1f22249cb1d12b6)) (q (w 0x3a41e045b9963a 0x16ac12f85870e6e 0x1c3421587748c7b 0x16e431e86d50d2e) (w 0x26f42cb85c10926 0x25dc4d1449380e6 0x16c42148597137a 0x6a4249895b0ba6))))) (q (q (q (q (w 0xd343e145b9819a 0x117c22e8195064e 0xd320cac87b10c6 0x7b40ca882d06e6) (w 0x158c2e884f70a32 0x17744ea88630b62 0x21ec27688670ef2 0x1a7c34b84470852)) (q (w 0x16ac36686cb0daa 0x656214859712ee 0x161c1e080e90e51 0x1382193c5ab04be) (w 0x65419386d50d2e 0x17042dc83f90832 0x10a403989bd0b2e 0x65606681a90926))) (q (q (w 0xa7e14f82a10775 0x16ea150c2791609 0x124e39b845d917e 0x1cc2e08b1d04be) (w 0x12f42b2889a89c3 0x146634b8922897b 0x16e63e18abf0e61 0x29a42268557122d)) (q (w 0x10a42cb83750b77 0x2afc12f85b9112a 0x72e0e58a048ba3 0x16a458e80730ba2) (w 0x3362708195019a 0x7f4424841d0389 0x6a4066819582ce 0x3a426486c4819b)))) (q (q (q (w 0x33606682508993 0x15e41db83e30675 0x5f438c815f1546 0x94613f841d01c6) (w 0x89e3ec8101044d 0x1d7219dc68b0811 0x273a204c16d157e 0x2a8a270c0650566)) (q (w 0x9443a445d18e32 0x193e12887568c7b 0x111a2e8c41d0ba1 0x68a345c3730806) (w 0x32c395851f1392 0x1c5420e827f050a 0x68e365887b0b2e 0x21ec433886310b1))) (q (q (w 0xb62386c4290d9f 0x1161dd83bf008a 0x52e27882270295 0xb342b486790779) (w 0xe74550471990b2 0x11142f580cc8ef3 0x1e0e55f87bc819b 0x25dc39f840914d1)) (q (w 0x2c742cb85b904a2 0x1e1e039825f019a 0x2b64204858714d1 0x17043c380e90782) (w 0x1cc12f8b1d0b72 0xf06066859704a2 0x2afc1e08b1d1129 0x1944431834c8783)))))) (q (q (q (q (q (w 0x7b443d86970d16 0x17fc0d186cb0daa 0x1cdc3968731064e 0x17041e08a050e52) (w 0x97c08f85970b52 0x124a0d1c0cd00e6 0x16ea193c5c10852 0xdd412f83270b2e)) (q (w 0x1cc0668b1d0f86 0xf060b6875c869b 0x1d7404981710e01 0x15ec4df4409932e) (w 0x145404b8aa3011e 0x1024098802d03d6 0x1cfc45a841d02be 0xd340b383c10542))) (q (q (w 0xbbc25e87830b4a 0x3343e1825f064e 0x17040398b1d08ba 0x97c19381a3112a) (w 0x72c55f8b1d00e6 0x97c19385a90346 0x16e2016cb1d00e6 0x97c066802d095e)) (q (w 0x1dd2016cb1d00e6 0x275a066c75702da 0x68e226844b07fa 0x13ba0e5c51f0b01) (w 0xd3611783278306 0x1dba1e0c1671325 0x19ba204c75102da 0x15941cf8635099a)))) (q (q (q (w 0x1a9c43388590e32 0x1d8a22ec87b09da 0x214539449387c6 0x9aa257c7050e86) (w 0x17ac559426b8592 0x27ec20e88f08593 0xf02276c5c10ea2 0x3943ae43c18bd6)) (q (w 0x1606016844509df 0xb3422e836f0f01 0x38c3c988390d96 0x1d2a276c4ed083a) (w 0x16e63ab84bd0f26 0x1c2c2ddc09703d5 0x1daa2ffc1710f2e 0x1434164468b8f2e))) (q (q (w 0xf8c3a147198996 0xefa3c3c41d0f07 0x4c407a89310ef2 0x1e460d081ea8ef3) (w 0x36c33981c103b6 0x60c117877901ce 0x1c6411d8705010a 0x124a06dc36707c6)) (q (w 0x24c49840e782da 0xf8c257815f0e0a 0x5c43c180e304fe 0x59c07387870926) (w 0x124e072897681cf 0xfdc389845d059d 0xee42f589930e12 0xbbc08b811f0392))))) (q (q (q (q (w 0xbdc1dd42cf86ee 0x34c04888630056 0x2dc4fd82b30336 0x60c117834d044e) (w 0x2104387866f010a 0x394167882d0f86 0x45c08f84450b82 0xda41b3887b10ce)) (q (w 0x1b2c36683fd06ee 0x111401684930b56 0x9443a8402b8b2e 0x124c2d586cb059e) (w 0x2462cb8445005a 0x24401582cf0edd 0x1a5c226844b0fa2 0x16ac53486cb0daa))) (q (q (w 0xb422285970926 0xac1e0802c8057 0x64c32884da8123 0x12f43a581c303b6) (w 0x1be4042822f0c9e 0x47c128874d0ea2 0x5c40b6887b022e 0xac0b680910c7a)) (q (w 0x16ac36586cd0d3e 0x165c222802d0926 0x70c58481da859f 0x21411784bd0ed6) (w 0x160417bc6fb0eea 0x21ec36b860d0812 0xb424985ab0d96 0x2441678597088a)))) (q (q (q (w 0x51c0a281770282 0x50420482170056 0x16ac36a86970056 0x165c222802d0926) (w 0x94439c402b8122 0xae16780910056 0x10643c7858912d1 0xd6c25f83f9081a)) (q (w 0x8c4164854d06ce 0x24628684cb0bd6 0xac0168597127e 0x1e4c22e8838859f) (w 0x21ec34b87d110a2 0x16ac36586d510ce 0x7242cb87c30b12 0x23da1a6c117023e))) (q (q (w 0x1624226868f14a6 0xd3453483750ab2 0xb4222859701ca 0xb3e167802b05de) (w 0x4fc028831b08f9 0x17ac09880c10d92 0x5640e98085045e 0x1cfc380841d11e2)) (q (w 0x5c445a82a11536 0xa860b3844502da 0xd3622282ef09de 0xfde01683c1059d) (w 0x47c0e484ed0811 0x21ec433816d022e 0xa842c485ab0d96 0xb4177802b059e)))))))) (q (q (q (q (q (q (q (w 0x57a1fbc3f70b2e 0xb1c166827f0bfe 0x16e420e80e30f02 0x219c43d83f706ea) (w 0xa842c485ab0d96 0xbbc016859702da 0xa8601582cf02ce 0xbda1e0c3c10edd)) (q (w 0x21ec0bb8147028a 0x1a2a0a2c375088e 0x38c3c082c7059a 0x111c1fc81450b72) (w 0x21ec34b83c106ea 0x1b2c36a860d10ce 0x165c2c485ab0dae 0xa8401582cf005a))) (q (q (w 0xac167802d069a 0x51607287b48057 0x1ffa150c5eb08c5 0x218c02242cf87c6) (w 0x1d0c1fe8805124a 0x21ec43385970ff6 0x944167836d07c6 0x1f44365802b0542)) (q (w 0x1a5c22583f9089a 0x165c2c485ab0daa 0x113422583f901b6 0x1b2c36a88670d2e) (w 0x512022c5890b56 0xac016844507c6 0xac0168597008a 0xae016802b01ce)))) (q (q (q (w 0x116275877f1069 0x36e27484eb049d 0x239431f82131489 0xada073c0450efe) (w 0x51618082fb0042 0xae015842b0c2d 0x93e06880c90c09 0xa8415bc9250e61)) (q (w 0x1cac34b844b07f2 0xbc06586cb0daa 0xac39b8b4b047e 0xb4358871c859f) (w 0x234415b42f78056 0x32c36581670e56 0xbdc11f802f059e 0xbe0158b4b0e6e))) (q (q (w 0xade26882bb0619 0x16aa167c9251341 0x97401742f78b0e 0xa821e0c7c9069b) (w 0x1b5434b844b07f2 0x165c04889770b56 0xb1c15b4091805a 0x15644bb808907b2)) (q (w 0x16ac1b387010aae 0x1a3c365844d1246 0x1f0c09287b5124a 0x165c1a687c90122) (w 0xd343de4091805a 0xae048802b0196 0x1ac401584290781 0x9743ae402b805a))))) (q (q (q (q (w 0x246017802b02de 0x5bc04882850e71 0xae017802b02ea 0x2012017c0cb0e55) (w 0x97459e4091895a 0xf06566868e869b 0xf6639584950e61 0xf62048c09110a1)) (q (w 0x15321fbc65307c6 0x17ac58a81d70a6a 0xac2458b3b0462 0x10641cd41d7805a) (w 0x1c242a6835b097e 0x143411885eb0592 0x11140eb83e30593 0x1026015848b005a))) (q (q (w 0x7aa22ec5a907cd 0x124e15d847d92f2 0xee420481d708ba 0x280a0ebc02d088a) (w 0x21dc0858a930462 0xf8c0b581c30916 0x102435880ca8813 0xb40eb802b0772)) (q (w 0x20fc24d880483af 0x1ef424d87b48813 0xfdc59f834c88bb 0x75c015802d12e2) (w 0x23540458a60869b 0xfde3f881c30916 0x2e08b86b10015 0xac1a6802d07ee)))) (q (q (q (w 0x75c1a6898d03ae 0x96c3dc402b805a 0x1e7c312802b0f3e 0x75e564802d8056) (w 0x118a1a6c8bf0e6d 0x17601585eb00ba 0x1b2c3538a77104d 0x22c42cb87f50b56)) (q (w 0xac41088190b0e 0xac393805d07c6 0x118e2ae83f783ae 0x154a257c3df07ed) (w 0xf6c2c38597141e 0x1ca439887370a3e 0xfdc2318971095e 0x1ac412e87b887ef))) (q (q (w 0x118e01583f703ae 0x1f0a257c5eb09f6 0x199c35887b514ee 0x16ac36586a704ba) (w 0x1da225fc5970b0e 0x1fdc41984bd0876 0x118a25fc4bf105a 0xfdc0eb84bf07b6)) (q (w 0x28621fbc4af12e2 0xb541de446380c6 0xe843c444af81fe 0xb343ac84e6897f) (w 0x3fc16a861a89b7 0x104c09585e881ff 0x209c1ef87368257 0x132c16444e78056)))))) (q (q (q (q (q (w 0x13ae21d87668593 0x13be41084ed897a 0xf8c01587f50592 0xfdc0eb802b0e4e) (w 0x165c16742c989ce 0x139e1ef82c8859f 0x1c5a27dc5ed06a5 0x1c8c39b84bd0876)) (q (w 0x4ac273873107b6 0xb261fb81d70592 0x9743dc81a50bf1 0x1f22273c02b0b82) (w 0x974273841309f6 0x14360eb83f70592 0x13ec3e182eb0979 0x974273812b0826))) (q (q (w 0x154e1ed87b485d7 0x97428682eb09f6 0xfdc16484e70826 0xf7c40d42c983ae) (w 0xbae164872b0056 0x15ec1fbc4fd03d5 0x9743de8279156e 0xac40d841303ae)) (q (w 0xbca164c2eb0592 0x16a4393805d01ca 0x2c016802b0592 0xef2005c2c9005a) (w 0x2b24005402b84d6 0x2c19282c8805b 0x211c4e581ea8017 0xb4358800a80bb)))) (q (q (q (w 0x2c59881d68017 0xf94400400b8592 0x213458684bc805b 0x170445388011076) (w 0x2820ebc5e70bd6 0x12f442a426b8016 0x1f14589826b109a 0xb41f288231076)) (q (w 0x28d2016c00b03ae 0x10a425e426b87f2 0x16bc15e84de8593 0x75c12c87270b42) (w 0xb450280730016 0x1e6c4f080c6857b 0x1a3c0dd82b3024e 0x219c454886b0c52))) (q (q (w 0x1cfc1e180fd0d0e 0x1c0411a83af0eba 0x240c1b4836f06ee 0x23440b387c90852) (w 0x1b42d085af09be 0x1ec43da87d5093e 0x1eec38e87b90f7e 0x1cc50282bd0f7a)) (q (w 0xb400585c103ae 0x219c35384da805b 0x17c031868f018f 0xb342ce8903089a) (w 0xaf6300864a8377 0xb2175c2c90e61 0x2c058402d9592 0x794005802d1046))))) (q (q (q (q (w 0x10644ad42f3805a 0x240a192c2790992 0x1ccc03681751626 0x21343a98375064a) (w 0xb3400588230f56 0x1ad426f88c90db6 0x2c0eb802d05e6 0x2c0f2883a85e7)) (q (w 0xda626f88c8864b 0x2c41d802d064a 0xbce00581d705e6 0xda400581e51001) (w 0xbcc0058801005a 0xb6564800b03ae 0x2c400580a10f89 0xee41f340a18016))) (q (q (w 0x138409c814a8163 0x21ec1aa86650d86 0x1a3c349869510ce 0x1f9c0ca8771089a) (w 0x2c4c1ba84ab108a 0x215431881a90016 0x20bc05882510ea6 0x208c050884d0f56)) (q (w 0x229a050c00b1002 0xa058c00b0b82 0x1a3c433887b0ca2 0xdac22682af0566) (w 0x1ccc03681751426 0x10a41428753157e 0x21143f380b10b36 0xdd43d5882f0956)))) (q (q (q (w 0x2c60058823109a 0x13844ea814b0ee1 0x21ec1aa86650d86 0x1a3c349869510ce) (w 0x166c25588450fce 0x5b43b841398852 0x10a41ba8139089a 0x213441182510ea6)) (q (w 0x229c005882f0196 0x1eac01685c10162 0x17ac050800b1002 0xf9406540a18142) (w 0x4e62f281e50163 0x4e42f385710161 0xf74016c02d0142 0x4e6564802c8143))) (q (q (w 0x36e420837501b5 0x1b7a0a5c5850b55 0x5d4202819584de 0x79625889c483af) (w 0x290c1a285690775 0xf1c02b82e684a3 0x120c24282570a62 0xa1613e85d680af)) (q (w 0x97440942f38a26 0x1ac409443258e4a 0x157442684bd1076 0x215440084450272) (w 0x20ea094c3dd0016 0xd4c42680cb097a 0x104c00585ed0256 0x200442a81291592))))))) (q (q (q (q (q (q (w 0x2c3b88b1107b6 0xf74192812987ba 0x2b2435881290f6e 0x2340f041298796) (w 0xd7c2a8412b9406 0x11ac100803a864b 0x4a61ef81288077 0xba61ab801505d1)) (q (w 0xd4e2e585570b99 0xd7e21685250bbd 0x2da1b4c4970d81 0x224a116c395045a) (w 0x44406143af8b56 0x62235c3ab047a 0x13261fc84051412 0x1aa21b9c37313b5))) (q (q (w 0x12dc23644db8bde 0x136556804c89cf 0x45227dc3771205 0x28fc4504115817a) (w 0xe7c21988588a1b 0xc4419984788a63 0x1e2c0408a928667 0x11e60b581c303be)) (q (w 0xfde11c881f07ed 0x251a2aec00b0f6d 0x2baa2b8c2cd06ea 0x14fc0a24581865a) (w 0x21ec43c453f89f2 0x88e15e82228b73 0x1ada15ec3fb1461 0x97435b45cb84be)))) (q (q (q (w 0x17962d1868c8b9b 0x29c22f4c4c51525 0x29ac2ef868d0a3a 0x27922f6c2a70556) (w 0xf2408483d50862 0xc4c18c82a7063e 0x1202084c3b90552 0x97446945f98a66)) (q (w 0x17e424589608bff 0x21ec43c868d0b46 0xaac29b85c90dba 0x16142d98319054e) (w 0x2792300c3cf11a6 0x19d430084c90796 0xc64152826304f2 0x1e12300c313063e))) (q (q (w 0x14dc24584a1101e 0x1a342d189ae8c2f 0xaac2ee8a6b0b62 0xf3c46985930552) (w 0x186c21887608c37 0xc4c18c83cb13ca 0x17e4346461b863e 0xaac29b848b092a)) (q (w 0x19b2312c319054e 0xf4435b825f150e 0x169c31282f70f0a 0xf3c46986010b26) (w 0x237418f83190626 0x1892300c61b0dde 0xf3c46984950bca 0x16ac44b85ec8bcb))))) (q (q (q (q (w 0x169c08783c90842 0x162412e8b1d10d2 0x164c2f286010d92 0xa9c18f83cf11a6) (w 0x19dc15483130632 0x17b612c86b68bcb 0xf841f185cd11a5 0xc4c18c831f1656)) (q (w 0xc7c1f08b2a8b9b 0xeda300c3130632 0x186e1fc8405145e 0xd4c0c982631251) (w 0x189633884f9139a 0x1b344368537101e 0xf6c4f282a90c36 0x173436486170b56))) (q (q (w 0x16142cb82ab054a 0x1794508800b0cea 0xc7c595860111a6 0x189231ec3130632) (w 0x21b430d863d09a2 0xf6c2d589e50d9a 0x16142cb8b2b0552 0x234c00586170cea)) (q (w 0x284415582a50c02 0xc7c18983190bca 0x172a2e6c5cd0d92 0xc6418f8b2b07c6) (w 0x172e2e6866d0626 0x2cac2e583e10dd5 0x172e1898319063e 0x173634682c90ced)))) (q (q (q (w 0x179450885cb0bd2 0x17a618f83130632 0xc642f483dd13c9 0x19b22f4c31f0626) (w 0x2aa2300c5e900ce 0x17e2140c2390502 0x185e2cf8139096e 0x18a409380fd0ec1)) (q (w 0xedc48f80c50d36 0x185c33a841f0c36 0x14dc140814102ea 0x1b417782a70556) (w 0xf9435b85e90cda 0x28442e582a50552 0xc6430089e50bca 0x27942e6831f0626))) (q (q (w 0xc642f28a110c02 0xa062e5831f0626 0xa0436483e50bd9 0x11d2140c5e90cda) (w 0xa042ff441f8a3e 0x16e436545cd8d6e 0x19d42e58597120a 0x284414088d30016)) (q (w 0xc7c18983190bca 0x17b62a188a08bd3 0x101c1ff826904e2 0xfe41db8a2f07ff) (w 0x19c458c84f9026a 0xd542f4868d1356 0xa9414d866b0b66 0x1b3443684ad0552)))))) (q (q (q (q (q (w 0x1b4c36186cb10f6 0x165c0058675120a 0xc4c18c85e51422 0x172c14088d3063e) (w 0x19b42e686c90cee 0x1adc14088d304be 0x12040e184e4880f 0xf7c4f244e58912)) (q (w 0xdd421184468b9b 0x1a5c19086768bd3 0x2c33a89050daa 0xc642f28a110b2e) (w 0xa04469831f0626 0x38c1db45cb8b96 0x172c1fc84051552 0x2c33a82a9054a))) (q (q (w 0xc4c18c85e51422 0x101c14088d3063e 0xc7c18983190b9a 0xffc09a4281880e) (w 0x13e42d98aa71456 0x1b2c43d86cd10da 0x1a221ffc6d30d86 0x16aa203c1070216)) (q (w 0xf8442a44a98952 0x215c222802d0016 0x17c2ce80c6805b 0x6740f540c780c6) (w 0x92457b45cb8f92 0x17361ee88268493 0x3d409385750ee9 0x4bc30f81268aeb)))) (q (q (q (w 0x205c3ba895101fa 0x5d42ba8257036e 0x93406280ef0eae 0x127c16685a10472) (w 0xf3c40b83dd104e 0x1ebc1f0880500da 0x1796200844e8aeb 0x3bc4a445ff86de)) (q (w 0x101401646018eae 0x71c34d81bf0892 0x24ec33b8629058e 0x233c06280f1024e) (w 0x3f40b7806d0c02 0xdd43d784b1118e 0x20fc0c7882710a2 0x205c2ba877512a2))) (q (q (w 0xf741e78805104e 0x172c124873707c2 0xb642a87c907ca 0x6fe05b835d0159) (w 0x17bc4a6424982fe 0x1cda2bac5a10893 0x180642a83e507de 0x215230bc42b0ae1)) (q (w 0x26cc0da461b87ca 0x15bc2de82031596 0x229c1d6827f153a 0x8fc42a85c1083a) (w 0x5bc30b456f8c02 0xf7426a882710a2 0x3f41f088050b5e 0x23b440b883f0b42))))) (q (q (q (q (w 0x16f63ba8737079e 0x20cc22984a3159d 0xb1c34f87970efa 0x11344a384c50d22) (w 0x3f42158617107e 0xdd439b816f0b1a 0x185c1e788168c2f 0x21441f088050c2f)) (q (w 0x16f42f885ef104e 0x15bc42b87750326 0x15be30d860110aa 0x22642f7861710a1) (w 0x11541ba81ba8b7b 0x20fc41988510916 0x1ddc464881712a2 0x16f41e788ed14ca))) (q (q (w 0x5a42e683e1100a 0x1cdc3ba856f0eae 0xb430081c90c36 0xb60c987ef10aa) (w 0x1ebc12f83d10e6d 0xfdc3e44169805a 0x5a41e8873704ba 0x254430e4169805a)) (q (w 0x9742e587ae8377 0x115c3a0456f84be 0x2f406081548b7b 0x15be2b7802c817b) (w 0x172e0af820103d5 0x221a0d5c1ab0f19 0x2da2e6c585080a 0xd9c3898167010a)))) (q (q (q (w 0x1a5c2238a970896 0x7e410085ab0daa 0x1e4440281b50fda 0x1c4a300c42b0b2e) (w 0x112c506836712b2 0x1a5c27c8447152e 0x16ac36686d5139a 0xd40d388330fda)) (q (w 0x165c0c986010062 0xd6402842b0b0a 0x2bbc0be828d0b95 0xfe4202875701c6) (w 0x215c07283e3006a 0xf7c3ba88270016 0x1cdc0b48817005a 0x5b40dd40358ade))) (q (q (w 0x6ac4a48263080a 0x215c58e87c9119e 0xd43ba88170016 0x17320b4c169005a) (w 0x5a441341ab82ee 0xb412d834c82d3 0x5a401a87af0ade 0x139a016c0351592)) (q (w 0x8c40ee403588ae 0xd362148a2482d3 0x25a2273c3cf0f6d 0xe1c4b4456f8816) (w 0x19f40b0438f871e 0xb2405887bc82c3 0x1f2453180b18f86 0x2c22e5c7c71116))))))))) (q (q (q (q (q (q (q (q (w 0x16842e580a112be 0x1f1c44582ef0f92 0x23344c240a189ce 0x10c455c40b1878e) (w 0x2c4243851d0eba 0x25a2058c7c90386 0x22321c2c385071a 0x1a438e40a18142)) (q (w 0x1b54334830107be 0x1ed43ea87010b56 0x16641b38391072e 0x15743e385850f7a) (w 0x81c0f5438d8772 0x11741c644878aaa 0x8c414c84870722 0xa6656483dd0f8a))) (q (q (w 0x16641c6c99910f1 0x15743e385850f7a 0x121e3e18b3d0772 0xa661ee87c50532) (w 0x1ef43e18b3d059d 0xee42ae87c70b0a 0x50c2e245cb8876 0x1bb41c9886d0b8e)) (q (w 0x13dc28e8a3b0dea 0x172c1188a1f157a 0x10ec07e834f0f6a 0x60438e873f0eba) (w 0x1ef45648299030a 0x15743e385850b66 0x50e1ee87c50772 0x1f140a185f3090d)))) (q (q (q (w 0x17bc3bb414387ba 0x121e21484e68533 0x172e3e283dd0f72 0x21ec48989f50f75) (w 0xc84348868f10da 0x17362cd80a10b66 0xacc03184a30605 0x19944fa80030f76)) (q (w 0x1a4c433887b06aa 0x16cc3df87b10d1e 0xfec200859b06ea 0x1132001c0a10b9a) (w 0xe38e8003168e 0xdd41e783e50f6e 0x1ee414c87c30b96 0x18e3e487c507ba))) (q (q (w 0x22a4097811d1285 0xc0e037875c823b 0x141c3ac84f10371 0x2734433887b032e) (w 0xc0c348868f0d3e 0x1efc3d8811d039a 0x162c24f859b0852 0x24ac481411d88aa)) (q (w 0x23f40b3817f032f 0x1b408e84050e7e 0x11243dd83e50e3a 0x1f543e484290142) (w 0x127c17783cf0f6e 0xf743dc862b0f7a 0xa08ec5a10f2a 0x4743e1837507ca))))) (q (q (q (q (w 0x1f241e787b70852 0xa08ec3dd0f72 0x4742f787c306ea 0xf941ee87b90f92) (w 0x18c3e4848709ce 0x222c3e283dd0f72 0x98c1a640038f8a 0x476415884880c7)) (q (w 0x6e62c183f50b7d 0x122c0e6c96b03d5 0x12b43e184b30f2a 0x25ec22e84570f6a) (w 0x97c3ca4303879a 0x8761e8821c869b 0x5bc3e183750161 0x1ee410e84bb0eba))) (q (q (w 0xf441e587b50e3a 0x12d40e640b1879a 0x2c61a684570162 0x6bc1fc8039076d) (w 0x1f1c27b8511154e 0x116c3e087a708da 0x12d429b845708e2 0x2c41e8871c8073)) (q (w 0x87603387b8839b 0x1f0a1a6c3650151 0x1eda224c7b5095a 0xf342ae448787a2) (w 0x25ec2d1820e89cf 0x2342107c48b08ba 0x1f741c483d10312 0x25dc20e85d9039a)))) (q (q (q (w 0x21ec46e85ab0aae 0x10c4223868f0d26 0x139c10783f906ce 0xd6c20987b906ae) (w 0x1f22107c7c90aba 0x83e3ae820f0b26 0x2ea209c1a71665 0xdfc22440bb841e)) (q (w 0xcd42058969070a 0x111c455868e841f 0x12cc3ca87c90852 0xfe41b387b508ba) (w 0x1edc10787b90916 0x115c40745838606 0x172e24587e50576 0x122c2e6c8ab0f91))) (q (q (w 0x1c040bb844f0d1e 0x160c19a85cb072a 0xd9c1fc840f0e7e 0x1edc10787b90176) (w 0xe43e446018606 0x21b43008b230576 0x1c040bb844f0d22 0xfe41b385cb072a)) (q (w 0x83c3dc80bb066a 0x103c39f83a70b06 0x127423e87948073 0x1ef45998b3d0576) (w 0x2cf201cc5830072 0xe44b483810b96 0xe605d83350b06 0x5e4107c8950e39)))))) (q (q (q (q (q (w 0xe0c3dc87010f1e 0xfe41b3896906fe 0x2ec3e38585066a 0x1edc2cb82ef0072) (w 0x5d41074179879a 0x103c3dc873f0f1e 0x1edc2cb81790816 0x16141fc8367079a)) (q (w 0xbbc05d87c70072 0x29bc05887ba82f3 0x5bc540844f0f6e 0x16141fc83670f72) (w 0x2ec3e387c30072 0x2c6228875d0e3a 0x143219ac3350add 0x16d42db821b043e))) (q (q (w 0x13e458c85470ac6 0x1b0c366886d0d3e 0x2b1c3dd421f8da6 0xd9c3df87b1043e) (w 0xe1c380835b0682 0x16ac2cb81ce843f 0xfe419a8ac9043e 0x1f1c3e180390b0a)) (q (w 0x2c40bc87b50176 0xd9c540875c82f3 0xe40bc87b907f2 0x121c05d87c70b0a) (w 0x102c1c240b18162 0x1d72058c0b102f3 0x1b5434b84470862 0xfe41b385930b56)))) (q (q (q (w 0x2c43dc80390b0a 0x2c63e480bb0f8e 0x1e3c1e88b470e39 0xfe41b384510f72) (w 0xe405d87c70b0a 0x73e05887bd0b2a 0x13fc2a2821b0d01 0x1f744f887010dfe)) (q (w 0x5e439f838f0f86 0x7a43dc84150816 0x1a5c3618aa703ee 0x1b54369886d10f6) (w 0x25842d586cd0d96 0x73c3db87c90b66 0xe405887bd0b2a 0x1ec405d87c70b0a))) (q (q (w 0xe61fc83670f7e 0x1eda058c5110f4d 0x5bc22640bb8796 0x139c3e241798862) (w 0x1102050c5c10142 0x164c30741cf8622 0x86e03d88ee83ef 0x169c11e811104ad)) (q (w 0x101415087c6843f 0x7443e3433587f2 0xcd439f817f11a2 0x35423087ba866b) (w 0x37432e802506b7 0x6c03086c9024e 0x70c3de84af13ce 0xfe41de87bf0382))))) (q (q (q (q (w 0x9c1ad40258f6a 0x1b2409380dd01ae 0x280c02d807b0326 0x186401288ef03ba) (w 0xfe43da866f09ae 0x112c3e88a970686 0x219c34b83bd089a 0x15a41d086290d3e)) (q (w 0x1b3436586d5073a 0x1ec42d5899b0dae 0xc2cb82310f7e 0x3f457187b90282) (w 0xbf41498554804b 0x1b241d480dd01aa 0xd9c1fc87b500f6 0x59c226844b152e))) (q (q (w 0x7843ae8ae30f72 0x9e24582311406 0x37406a85cd1665 0xc0c3db848b0752) (w 0x77c2e6841281af 0x122c06b86c90106 0x25ea06bc3030f6e 0x122c06b845d000e)) (q (w 0x86c59e40d78606 0x1edc24585cd08ba 0x142c4bd41418606 0x50406b421b9666) (w 0x1ec16e82b681af 0x122c10d85cd08ba 0x1f220a0c3030f6e 0x16f43de84730c0e)))) (q (q (q (w 0x122c3ae83c3058e 0xf8c003845c8437 0x1edc245821b0e3a 0xb6c4bd40078606) (w 0x5040038b330fca 0xe420d840f12d2 0x1a3c433887b01ae 0xe6041899e800f)) (q (w 0xeda003c00700dd 0x35e15d83a901ba 0x87c3db800707f2 0x1e24580390d92) (w 0x1f2421881f7004d 0x6043dc875d0fca 0x1ec14781e0804f 0x6043dc8027000e))) (q (q (w 0x2843e3848b0eba 0x2ccc2498b3c800f 0x1f0a003c0070386 0x16ac01286d50a32) (w 0x3f43e3858513d6 0x1edc2ae85970856 0x8d42f984f2804f 0x21642d6866e8073)) (q (w 0x2442050c4290a52 0x2ac20a0c5930862 0x270c3ee421b8862 0x13043f48550851f) (w 0x1f1c2f58af3162a 0xd9c1ba87c303a2 0x237453f42dd845e 0x5e4347869310f6))))))) (q (q (q (q (q (q (w 0xc0c1e687b505ba 0xf2c3dc84310b26 0x1c741e787c5140a 0x69c14742dd87a2) (w 0x25dc2ec81cd0586 0x21ec46e85ab0aae 0x164c181868f0d26 0x1f0a147c3cf0f8a)) (q (w 0x5e410d8375066a 0x52c3e343358862 0x52e349828f11ba 0x44408986c9066a) (w 0x164c18183cd0f6a 0x1c741e787c5140a 0xf2c3dc843107a2 0xa3c16e83c8851f))) (q (q (w 0xa3e3ae85a7074a 0x18a4163890b024d 0x1a41bb869b1206 0x5bc1478701149a) (w 0x1ed41d2875d0862 0xf2c3dc8303079a 0x1c741e787c50b4e 0x10c40cb406987a2)) (q (w 0xf24163875d051e 0xc0c1e687b5074a 0x1f142d383cb0f72 0x52c5264197879e) (w 0x1d7414784310e02 0x65c08881130d92 0x1c7450281230242 0xc0c1e687b507a2)))) (q (q (q (w 0x1f141e587b90b26 0x220a034c069079e 0x1f7411585370bd6 0x17643e381cd0a3a) (w 0x16142c38977140a 0x21ec46e85ab0aae 0xc0c1e8868f0d26 0x10841e787c50b26)) (q (w 0xcd43ae412180d2 0x1f1438e8a4d0e02 0x52e2c28adc8247 0x1a421081210245) (w 0x1f143da87b90606 0xf441e783cd0796 0x48616189fe80d3 0x652091c0690f91))) (q (q (w 0x6562d984050b1a 0x16aa0cbc34304a1 0x11c407341cd8b2e 0xe7c4fe80a081cf) (w 0x118442c83bd0566 0x1a7c47d809f147e 0x10a42cc86ed0dde 0x1f7c16684550b16)) (q (w 0xacc17f42518922 0x28fc021839f0142 0x239442c877f077a 0x10a416682510922) (w 0x199447d86ed0d3e 0x10e22a86ef013e 0x162c1d7848f1125 0x28637788dd0b36))))) (q (q (q (q (w 0x11c405080450085 0x10e377809f023e 0xaf2022c4a70b55 0x8415a40a18b16) (w 0xeec2b4867884a3 0xa3e3538867077a 0x3de07b80fb0bf9 0x9ca15ac2810cf5)) (q (w 0x1cc2139c5a505ca 0xc6c29942bd84be 0xaf442642dd8b7e 0x7ac40f8906857b) (w 0xc0e0858a5885ff 0x78219ac11314b1 0x131c23c808b1086 0x2c615d80b08687))) (q (q (w 0xa121a1c1c30685 0x2a5444442858a2e 0x14120c8c5950322 0x21b42c08aa70656) (w 0x16ac36a86690d9a 0x101a1adc5850b26 0x9d427e437f821e 0xe062c6863684eb)) (q (w 0x107a17bc4a105ed 0x161c2544383892e 0xe1e25584e0870b 0x65a199c3390665) (w 0x17ac57941978b3a 0x89e14f82268673 0x75a0c6c3290319 0x169427241d78b1a)))) (q (q (q (w 0x4262108108871f 0xffa02bc5a500ad 0x1b4063439d8942 0xe9e29e853e818f) (w 0x2ba015c29f0055 0x126c41e40af8152 0x123c3b4429f9006 0x123c41843af8ed6)) (q (w 0x22dc2e743ff907a 0x1552203c1c303d6 0xe442f9823105fa 0x2b24245897b0fca) (w 0x213c24a883c8723 0x4ee11e813a8817 0x104e3a1849b0e95 0x1ed220fc0110569))) (q (q (w 0xbfc3ca444185fe 0x244a220c4410966 0x25c0ad444f8b66 0xd1c1a28a3a88a3) (w 0xb0c370846c868b 0x25cc0f54347834e 0x10ac52f447d8afe 0x12762cb837b02e2)) (q (w 0x1dca254c2e70bf1 0x20c22c44e181fa 0x70c583805688b3 0x20f4164880280af) (w 0x139e1ef80e489cb 0x13ce39a825f0f59 0xae615c8ab508d1 0x43227ec0e915ed)))))) (q (q (q (q (q (w 0x70c530410d8472 0xc3c4eb85e48a0b 0x142e2fb84270846 0x263a286c42903a1) (w 0x16542d545178852 0x1e0228cc7bd167a 0x1b5434b84471166 0x1ae426c852e8a7b)) (q (w 0x65c1ba836f0cc2 0xe7c23a82130a7a 0x1efc42c812f0ad2 0x1a9c43382cd0f62) (w 0x16142ce8a4f0d96 0x84e03487b6825f 0xa23ac5650c15 0x31c34740038b52))) (q (q (w 0x10417a82d88a5f 0x3f40b283c30692 0x23ec34b844d0eba 0x1bd437786f30726) (w 0xfec20085dd03a2 0x10a42d9859308e2 0x1f1408b80cb0f8e 0x112a020c7bf0006)) (q (w 0x1f1c020816583ee 0xc3e281170196 0x21ec4c740418852 0x1f245a3804083ef) (w 0x5a43c883908083 0x1f142c285930b56 0xb660e184c10006 0x21ec17ac9570eb9)))) (q (q (q (w 0x32c3e382d90d96 0x1ee456487c3022e 0x21ec17a87c885b3 0x1f1c2c989050d96) (w 0x10416c81170196 0x154c00187c50f92 0x1f2410980410f72 0x84e1e8855c8083)) (q (w 0x1f2410e85170f6d 0x1c741e8855d0f8e 0xb6600187c50082 0x1f1459280b10881) (w 0x21ec16c40b18006 0x164c05885ab0d96 0x1f1c2c287c90392 0x10438e83d10aba))) (q (q (w 0x742058c0030f8a 0x7240f580b11646 0x1f1c10e87b70852 0xc3e283d10aba) (w 0x2c6020871d0f92 0x1b2c43d8517090d 0x1c742c985850b56 0xc3e287c90082)) (q (w 0x87410987c6843b 0x10438e80030f8a 0x84e020871d06f2 0x69c3dd84a71129) (w 0x11e400187c5132e 0x10438e82130916 0x25ea10ec0b10f2a 0xd0c516844908fa))))) (q (q (q (q (w 0x2c43ca8213043a 0xc3e280410e3a 0x2c609187b68083 0x48e234833d101d) (w 0x1712109c3df0e39 0x87620084470656 0x4ba107c06f041d 0xfe41f187b508ba)) (q (w 0x15743e380410f7a 0x4be00187c50772 0x1043de84d90f91 0x1f141dc855d0f8e) (w 0x10ac097820f0006 0x7041a080a8825f 0x224511837d016a 0x2ae29b83670156))) (q (q (w 0x1c0401284931665 0x1ec43df82310156 0x1c7407e834f0f6a 0x1f1c2c280410f7a) (w 0xc3e283b90aba 0x98c09a87ba804b 0x22416389ef056e 0x1594436828f045e)) (q (w 0x1b3436586390e02 0x1464285849d1336 0x1efc01287c3167a 0x281431384450f62) (w 0xd9c2ca89eb0fa2 0xd3c3da816f089a 0x10ac02087bd01fa 0x1bc202873f0b0a)))) (q (q (q (w 0x15743e3812f0e3a 0x9600187c50772 0x5fc3808007004d 0x10143da873f004a) (w 0x5bc07e806f069e 0x1ef4097871d140a 0x1f1c2c2842b0082 0xc3e283b90aba)) (q (w 0x11cc22187c8800f 0x1ed41f1871d0786 0x21ec46e8a4f0b56 0x1c347869310ce) (w 0xee42ae87c70b0a 0x1f1402087bd0b2a 0x1e3ae80b10006 0x293c365887b12ad))) (q (q (w 0x1ed43e485850b2a 0x1f1c02087bd09ae 0x1d7400187c50252 0x1f22012c0070f72) (w 0x1ee402080250286 0x1c3dc8ac9000e 0x9600387b90176 0x1f743db86070eb9)) (q (w 0x1b2c43d886700d2 0x16540128b3d0b56 0x1f1c2c280410f7a 0x1f1400387b90252) (w 0x1ee410987c90006 0x1e13c8003800e 0x200a012c4fd09e5 0x2b3430f402787c2)))))))) (q (q (q (q (q (q (w 0xf84401806d024e 0x215c49c8429018a 0x1384412817503d6 0x1eb4012885307ba) (w 0x1d5411c84fd0e6a 0xf3c40a40259436 0x97c4294025804a 0x13f439a87ad004a)) (q (w 0x200400587f2804b 0x1a64c186fe8083 0x1014089895114f9 0x3c43a882b502ea) (w 0x22642885b301de 0xc1f084db0ffd 0x3b406e82b48157 0x2d61f087fe8163))) (q (q (w 0x163405dc5b30c45 0x1d8c3748804825f 0x23f446887431006 0x2ac1f080b50bde) (w 0x50e1e787f28157 0x1532107c5a91125 0x1fd2109c55515a2 0x2ae05583e107ba)) (q (w 0x153213cc29907dd 0x83a16cc55515d2 0x159453e427984f2 0x29f217ac429113a) (w 0x200c195c5b3080a 0x15d43bb87430272 0xf743fa84291436 0x18ac3fc859d02ce)))) (q (q (q (w 0x2ac1f088050bde 0x50a055c2790006 0x2ae05a80ab07c2 0x2a1a05ac2bd0f51) (w 0x2d605a8143903e 0x9e6055825d1099 0x1ffc13c83e30e61 0x26f4203897084f3)) (q (w 0x152c42742bd8916 0x204219ec00b0856 0x1d44398833d079a 0x164c428433d9436) (w 0xcf21a1c84d0b56 0xaf41a186d50d2e 0x213405a882d0b0e 0xc1f187ff0156))) (q (q (w 0x2d641087ff04f2 0x1dba13cc00b109d 0x44415a40b5816a 0x37c15a433d8226) (w 0x1ffc1ed80b48687 0xde61378714816b 0xdf62cb85951015 0x1c8a1c8c6a90005)) (q (w 0xa220c00304ba 0x1c8c564825d07ee 0x7fc0f54185830a 0x13044c081c302d2) (w 0x614354844083ff 0x6161ed80b50be6 0x6160c284451149 0x130428288c515c1))))) (q (q (q (q (w 0x2d458e81ff02d6 0x98c2028ad482d7 0x286c36287430ec6 0x1fd40b580030472) (w 0x23444018585030a 0x1020b5c805016a 0x1ba4401404187a2 0x5f43a187630082)) (q (w 0xa2c36241ff900a 0x7fc00144418472 0x1fd4055816b0882 0x104401416b830a) (w 0x1fd440284310c76 0x16540be87430ec6 0x110400140418ff2 0x98c45640418082))) (q (q (w 0x1b1437e88050e86 0xc11c80e51436 0x39646888030fea 0x5ac0558041163a) (w 0x22820ffc0b5030a 0x28c35984418702 0x58c1a083fb0147 0x5c4099801d0896)) (q (w 0x19cc38280c30762 0xcc1998255012e 0x15f40b4820b03c6 0x6844bc85110aee) (w 0x2ce421f847d12e6 0x16ac1e8848b1676 0x237434b8009043a 0x38c13d839310da)))) (q (q (q (w 0x1bd437686ef0de6 0x10c431d85dd0e86 0x16cc0f581ed0ec6 0x3940ff8231100a) (w 0x10446888030b0a 0x2ac0b587f90b2a 0x1fd43fd87cb016a 0x286c0014009830a)) (q (w 0x10143a1825d003b 0x10c40b785b314fa 0xce40285930ec6 0x9742d888cb0005) (w 0x9f42eb83f914fa 0xcc40185eb0a26 0x20140b784310b26 0x62a019c1eb0ec6))) (q (q (w 0x14b44d340418bd6 0x5742bc83f5076e 0x24019872281cb 0x260c280b50fea) (w 0x592019c59314f9 0x2204519416582ea 0x14e413882690d96 0x1e3c4b085ab08aa)) (q (w 0xebc3af876b0ed2 0x164c26b84070286 0x10c40ba85b30b0a 0x97c4f1416b884a) (w 0x2d40b2816b0317 0xf220b2c0030012 0xeac08888e70612 0x9dc075876103d6)))))) (q (q (w 0x254439c85a70546 0x62c26b84210472 0x3ae00480b50862 0x4462d9816f14f9) (w 0x101c0a183af03a1 0x164c088800309ae 0x74417f875a8287 0x50c2c981110006)) (w 0x2405a816501d6 0xeb8006 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1474612),(3,16980090932),(4,109959283867720),(5,16979533911),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(14,1286196),(18,138550613180540),(19,138555176222792),(21,484618917385840316845448570179328858570756),(22,1351806),(23,9334863232799689334808),(25,38387896323307348962279456),(26,1121523316177797284),(28,1085498367919530129),(29,71335183677961894102368397),(32,139104395952309),(33,948300458099523999769880616984),(34,13872496543863466139721),(38,74357498235972678931521671),(43,72846340961487379691339945),(46,1153060607593193637),(49,467979722856854997704817434656),(51,1843241),(52,7748766872050815147554488925798470),(55,12986944727638752878617),(57,1376296),(68,39880511363588666877438718572499836953),(72,1080973870188404841),(76,66498484090639526938181777),(79,3449191),(80,14020088505353087230043),(81,284361177789628146903222318492939530303885657541582863),(85,16711024712),(87,62871743399174749788635270),(88,131951932645510),(90,16107044936),(93,38388006990271438637482044),(94,6936696433976968110220),(99,8376892688969767052955846304800777),(101,1139537711398584407),(102,85770363478049),(106,1031445275041407124),(107,1031445274437066899),(108,115465033918161135642271766),(109,13577884560991651110985),(114,5091471663012079732910647523049612),(115,487305287043602413890328299680920874065986),(117,2576175541247722039824815390883865),(123,14647012049144898576388),(124,8296352310013454361379438493581316),(127,124825649627337670323806215),(130,13245334269153927553118),(132,609131484736572667345366933599),(134,118209648050326),(138,963853893275656326),(140,12618104422856517148694),(141,779206857906569349),(142,140748227059857),(143,548888),(144,1031445275376517253),(145,76171182117838041391014084),(146,38387564200849228427763744),(148,2072801),(149,574464631013412292564383563910),(151,38388006990267039651168309),(154,14020088513050473963580),(155,63477573991950504935607605855303483479),(156,1139536063473451095),(157,986374640124461203),(158,2576175539736601690325922993635408),(160,314473344264683517546634403869),(162,812186592599971416576866459718),(164,240188175866838092727716053004),(165,14020097521899533074492),(171,66498963579883003948712076),(176,3189150858733464753756797465435141534170456086),(180,1085495064887869604),(188,12987079838375883300889),(194,123703179214920),(198,307041169708493862060008423452),(199,16712081639),(200,60819442221795472521859221434713882694),(202,38388006895683748143300637),(203,108211478896886720404004943),(209,8276094662233603991441753449431069),(212,2072765),(213,309521584181288440345229762577),(214,114852565098911131977089069),(220,9298267022916855414939),(221,529876120210586208349981212704),(222,1324083581899038726),(223,7637744768020833730696),(226,85771571437601),(229,14093884491596093415511),(230,1693419988130267223),(231,15034212557),(232,572025880273813598),(233,8117414157133615865989),(234,614092617205123017508534550630),(235,37783433305411991298613273),(236,111225344837124888237309997),(242,111225344864155832655675433),(243,37480611392548597035008028),(244,12987079838376689066064),(245,172),(247,114861087508177387602190381),(249,13577312605488242360365),(250,107598678058756990325727277),(251,1860056473481756759),(254,1153060607593250976),(263,16710696984),(265,77380144848956866030215344),(266,66497856833787026402869393),(267,12987016787982040137801),(269,12987079838376688607257),(270,940940819941250617650820399181),(271,14429765779),(273,32038674262801896899411984),(275,983027758704023976658424029188),(277,1974449),(278,72845197002109745213046920),(285,1080973868241920017),(292,7637744766371566289032),(295,15089733919008555704326),(296,1459208065542299657),(304,107598678099293235598630948),(306,14905446626656480772125),(309,1932165742687141920),(313,1044962122311327879),(314,99517749108905),(316,1080932088410931287),(320,80273342496881),(322,1153060607593390253),(323,1153060608197492893),(324,1482929),(327,8377363110718388754013192211447848),(330,13577312602188096593959),(331,314473646385412920766806753312),(332,16712081577),(333,80273342496835),(335,9298194951023394496617),(336,16980517084),(337,118209446748295),(338,108311694327940),(339,109411205955716),(340,116008275722372),(341,124804368744580),(346,131951194325124),(347,8449545644995675234440),(348,70126147164360480325681288),(350,1080989267042181225),(351,1062975419631083653),(354,1026932878649892996),(356,4685981958111478079561),(357,108203214796074095909396553),(359,314473344264683521396938883159),(363,12027664488512367419398),(364,77380144848956866030018736),(365,1085494517682479270),(366,138555311390959),(367,88521222914078),(371,963883583378350214),(372,8486484173537817460935),(373,594257162724064806676216750104),(374,1035945575865442438),(376,7768455063181427584327969562476580),(377,1153060609002799277),(378,38387748641265618979651606),(379,1693419988264558693),(380,210015244501043),(382,71637415128336662732808358),(383,1876149),(385,127005539639431),(386,1108003717779865753),(389,1117015867252736073),(391,15053020595190753755202),(393,112709740839044),(395,139105000063133),(396,113809252466820),(398,65803925514002631188525785215066701853),(399,120406322233476),(400,106390158108042179981795401),(401,68629144009654251201440942259461283910),(402,77380144848943670346965168),(403,1153060604640174225),(405,38388006990260992336986141),(410,127008022872199),(412,1139543212446843049),(413,307041169708493860410606764060),(414,131955824976004),(415,131957302001805),(417,1080963426371551364),(418,14093884498194371059791),(419,8560320695473521459333),(421,13208440776058035019846),(422,16040190086),(423,36574286151890077655572502),(424,16980025492),(425,1711436585126035516),(426,15237582624165011775561),(429,38388007003775638369280070),(431,1720444884227989583),(436,99136086636478846428848196),(437,38387564205347329960124424),(441,111225344864159682825822285),(444,5756068766864311230488),(446,126458199482487),(447,84122774044758),(448,1711436585125765173),(449,108203546837467422681391177),(450,1693419988264460329),(451,99136086627477144262221829),(453,9150670547930928717944),(454,314474553374993101359086895207),(455,614090803816416130059610947782),(456,140753662902324),(457,3547423),(462,62642445476905408454064726708182335517),(465,1801489334743490578),(467,6653432572926306143524798847303729),(470,140754468946077),(478,1540282755446259734),(480,1589840493759094806),(481,12618009843414641926169),(489,9187559540726467166376),(492,8855473066865884733464),(503,11274723353),(504,38387564232378274579873840),(505,14966546578),(507,1482921),(511,9298194966416557285481),(515,127558852452521),(516,1035937873914699881),(517,9298240003512342618217),(520,1139540462795194525),(521,8486403079601895841820),(523,66498188942734347585355909),(527,8855419053362740609158),(535,12986944721041146249247),(538,12618104421206980812825),(539,519972560685230351204675234093909852651551),(544,517249969098023311461261407400700556984364),(545,14093884498193632993367),(551,14020097521898996146268),(552,66497856833787026402918545),(556,8560194570494967881861),(561,99135754586070623149301765),(563,107598382910851808959569961),(565,118207835963539),(567,279805582297442758076450619465),(570,15385147571205036466236),(573,108203546823956623799140390),(574,132506520543401),(575,16980582632),(585,132506520723625),(596,4990067043843388858164698697760902),(599,12618036868861837647879),(606,4685981958111276752969),(607,12618104422856248205331),(609,1139547059999326328),(612,4361203391989789400602839052197981),(614,14093884496543895789647),(617,16980517021),(620,38388007003775089955758153),(626,623991300413729154540505931863),(627,12148088985),(629,1008876141962584151),(630,67704531880377345194516553),(631,72543813890236556329541705),(632,1720444884563509307),(634,136350717378613),(637,257520848090801439051752808456),(638,1482905),(641,9150485859658302169097),(642,127558852354184),(644,14020097521897922011165),(646,4686036011203081019479),(651,1720444885033295959),(653,76171182140357687318487176),(657,279808000370424893023302664236),(663,7159948112750666827519011227639817),(664,12618144960200965808201),(665,16108085454),(666,16040902862),(668,37783433336941040001228877),(673,7748791630851748451635522859499567),(677,12987070831177568067609),(687,4612231011163079073852),(688,8053768216),(691,16710811672),(693,1540282755446104086),(694,126035018231867610875183154),(696,279805582297442755326731616278),(697,14161330326),(698,16712081637),(712,1080989268317118505),(732,1860056473481912423),(733,10537279629),(735,16913490138),(744,626473226597592412882832957588),(751,210015244632158),(752,194072326029406),(753,77380144848951916751347888),(756,106389641527147773230243913),(758,2341928568337607267378997527106624151769555512739267821612),(765,1769950938648330244),(766,1787965337157812228),(767,12987070831176427577376),(769,1823994134176776196),(770,1842008532686258180),(772,14352044320389790793794),(774,3547445),(775,1589840495839723614),(776,3252489),(777,138003474841748),(778,3350793),(788,3547417),(790,3547421),(791,136349642825769),(792,16643973207),(794,3252519),(796,3350823),(797,38388006990260992337158173),(800,13171538285660035973180),(801,1783483730447679532),(802,14794766178158820032578),(803,1819512527466643500),(804,107599010140684363347304516),(806,3416373),(809,1080990367828877417),(810,9150490359409638965264),(811,4685981958111746572326),(813,3252549),(815,3252551),(816,14942340130748496445506),(818,3449161),(820,3514697),(821,80273342496875),(823,14610298737421724516418),(824,1026900988382969956),(825,900800198816596040),(826,1134987379439861884),(827,80273342496894),(830,2150128559605231334346751075393563),(834,3514711),(836,963850593599782998),(838,1035908187637710950),(843,3514721),(844,14093884498194169782303),(847,3416421),(848,3449189),(849,74960817064825511073480744),(850,11990861078954968186946),(851,3383655),(853,3481959),(855,108203214755541699464142895),(857,2271899778577775274351287710793772),(859,684627416702812184),(863,2576175539736601708340870654853168),(865,3481969),(867,1008886589873487968),(871,15237582618667923464265),(872,125355601207437),(876,657604719426961424),(884,4686035998005518393373),(885,1117012568181407864),(897,7261830582517546880699940540317702),(900,139104395403409),(902,15237582618668124790857),(909,8486204919017993150497),(911,262470492037476336092465086468),(912,1116976830361927800),(919,108203399286036679835312166),(925,77380587593332631719485585),(928,1044962122311188646),(935,124826276857169123925016614),(940,12618036865012607426579),(944,80273342496798),(950,12986944728737794744349),(957,136354877857879),(958,1044962122311188649),(968,15369314469),(972,272378244514564324466885181462),(978,16712081640),(998,1026920232118329476),(1000,1585320401457225760),(1003,12148048029),(1005,314474553264276597673174990880),(1007,314474552969101674194794111049),(1012,16040902855),(1016,1080989268317249641),(1022,76171182117838041390874757),(1031,76171182117838041390874820),(1039,1548469),(1045,1548445),(1051,140749300826269),(1057,1450149),(1060,140750106132625),(1061,1450129),(1068,12618036868861838114889),(1069,12618036870511105556559),(1070,2892057),(1071,1720444885033467998),(1072,6383316631413488566420),(1074,2353039321721917269672125079879748),(1075,3383639),(1076,981897982155882520),(1078,3416445),(1079,3121505),(1080,309521886338974382107604516944),(1081,309521886338974382107604516896),(1082,37783433323428041827393568),(1085,3383679),(1086,3137917),(1087,66797837569716715063312415),(1088,314470321470415540720478142508),(1090,141303955292256),(1097,8053653528),(1100,141303955308668),(1102,292183169190877664491052728342),(1103,3137889),(1104,262470492037476332793191841836),(1105,123155570753608),(1106,10268442696),(1115,1450153),(1116,314473646385412920765866827801),(1118,1153060608666992819),(1120,1855536379099480096),(1121,1044931881915711623),(1123,12617949331),(1124,17181909224),(1126,16108085447),(1127,12617949332),(1128,16980517024),(1129,1116972980930379896),(1130,8855464059666629992472),(1131,1040442026183803012),(1132,1071984270166769833),(1133,309521886338924839761984585760),(1134,3449209),(1136,14093884498193834369118),(1137,571989053166296435671879008280),(1145,266401423530833523479219857332663364526229284976967724),(1146,136905304703000),(1149,3449175),(1151,257520848090887012944982867976),(1152,279805884528888644087987830792),(1153,257520848090832965900962103304),(1156,140750106108049),(1158,1008905832266203164),(1159,103367843513964111937658905),(1161,14020088513050473963612),(1164,1720513054888607838),(1166,309520072655047512638869700640),(1167,12987016787981905764384),(1168,1544788004811014176),(1170,1860056472676524126),(1171,14020088513050473570349),(1172,12617949348),(1174,99136086640987943144570948),(1175,14020088509751603462227),(1176,900804048248143944),(1178,279807698323500492044639010848),(1179,103366241173637),(1182,900799097895395409),(1184,12618126954048994861126),(1186,1044961022799282309),(1187,29319919505397767626555414),(1189,900767759061950487),(1191,137455464104083),(1192,14362091615),(1193,314474553079800153585719427120),(1194,2576168112700828905866535981408297),(1195,1720444885033213983),(1198,108203214782563847118676038),(1199,139104932995241),(1200,4686036011203080978492),(1201,99136086640974748803276808),(1202,15200788170675012681736),(1203,12617949317),(1206,1117010915222388856),(1207,74962477415923277336969336),(1209,1085493419445690537),(1210,262463237744553761983627837444),(1214,1121526065091354820),(1215,111225344864159681416372293),(1218,1071984270166507670),(1222,131956899356841),(1223,1720444885033271383),(1224,1544804499565822039),(1225,140754468282528),(1234,292183169190877666690411528214),(1238,9445872513900143747260),(1240,8855401035659521876039),(1242,34155954870289456265691158),(1244,32038674249289998237229062),(1248,614056647492547894986784038972),(1257,77380587620358628872519861),(1258,1720444884563533915),(1262,136351321096208),(1263,38388006990260992337477664),(1267,262474421489161483201370275844),(1268,14130629316420755996694),(1269,37783285731457754636484630),(1270,14020097521898996146236),(1271,76171477301769266433228960),(1273,14093884496544902029359),(1276,16980025508),(1279,120960709066900),(1281,1044931881915957381),(1283,4686036011203081019423),(1285,107598678058758090038738980),(1289,257520848090832965900827885576),(1290,8744747577974843482260),(1291,74357719596934553157623974),(1293,1482909),(1296,1026924081281597608),(1299,314474553190431071832119705631),(1300,119688342092277903713206338),(1302,127005539770518),(1303,99515802632220),(1307,314473646569911886701293961248),(1308,314473646385412920766806851616),(1310,16108085457),(1311,107599010100150317097787465),(1312,1067478469435760772),(1315,60450460408816211336028227),(1316,107599010140684363212816420),(1317,309521886338974382107604000793),(1318,12986944728737324933137),(1322,1121523316177813639),(1323,309520072839514945129158246432),(1324,127005539614855),(1325,107603142224867673034735684),(1326,12987016787982039638033),(1330,140754200338601),(1332,299617157098894243277373513760),(1333,1720444884228038750),(1334,279807698175895011507852148768),(1338,20771581045703950444968154482511970326),(1339,108203546837467422882717769),(1340,8412530547011919970436),(1341,9335178527112722612397),(1342,38387896309796550080167968),(1345,99136086640974748669124625),(1346,42540427899121530436320076342999367712),(1348,4686036011203685032030),(1349,1747451636101980164),(1350,140754200355045),(1352,35666890761360860283920409),(1355,12986944728737324982289),(1358,140754468831389),(1361,1139548160517439645),(1362,1153060609606910125),(1365,12987016787982039588881),(1372,4685968444013859700768),(1373,1153060608667312285),(1376,135251071516819),(1379,130857387729065),(1380,1843368),(1381,1153058410315161769),(1382,1860056471401324566),(1385,12987079838376688615455),(1387,1008905832266432608),(1391,1085478022457393287),(1393,16175079581),(1398,140752589234333),(1400,9076879075734521135270),(1402,12148162708),(1403,1482900),(1405,614081130122143145027645145104),(1407,871584748436961944105837625376),(1408,16980484325),(1413,115461566394155387459608670),(1415,1116958684795379737),(1417,1116958684795887703),(1419,2576145827362085644327847054663753),(1421,9150666049822886010953),(1422,11275280437),(1424,8412471985919958523928),(1430,1153060608063275196),(1431,12987079847173117173777),(1435,8486529178192438960152),(1436,1035937873579024485),(1437,1035953272043544681),(1441,77380587588826833874542796),(1444,139104933036264),(1445,684600476050317336),(1446,9445872460014408704024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728679 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101411c8a2f15e9 0x50e03d8ade8223 0x286c088825f0e7a 0x2405a80eb080a) (w 0xfdc01240eb8006 0x3ae00180eb0223 0x2cda0b2c4fd0e69 0x5ae2458b21080e)) (q (w 0xa0c5c4310e2d 0x5ac0e841ff85fe 0xf8c001818b03fe 0xc07581650012) (w 0x50c12f879e81d7 0x24dc40f88c70d8e 0x3ac1f18727103e 0x8e40048185016a))) (q (q (w 0xb449440eb8006 0xc075881f0287 0xd441d9804081d7 0x3ae05a800301d6) (w 0x2aec0c44165963a 0x70c04583070e82 0xce416c83950a0a 0x144c0b284d71326)) (q (w 0x240c281eb0456 0x202a004c0b50bd6 0x2c403408b8016 0x5ae005880882cb) (w 0x15a0c5c5ef0a65 0x12dc532854908fa 0xf9439a405788ae 0x167c16e894e85b3)))) (q (q (q (w 0xfbc00142dd88ae 0x1ff416e8318860f 0x62c466831114aa 0x2a342f384b708ae) (w 0xc4400684a88317 0xd44078203035e 0x12dc22b859f12fa 0xc6c2df894e806b)) (q (w 0xb0c0e382e7056a 0x62c01a84830902 0x12dc22b859f07c2 0x2a342f3857505fe) (w 0xf744124035879e 0x2b1c02b898c8317 0xa444644035806a 0xa4c0594057898a))) (q (q (w 0x2340d7c1eb0402 0x280c0ee81e10096 0x28f446481c300ae 0x15fc516853306ca) (w 0x13141f088cd0efa 0xb0e0968504838f 0x1df42bf8a2d038e 0x4aa0e3c4c5119a)) (q (w 0xb0c02b81dd035e 0xd841ab88c90386 0xf8426283c705ce 0x71c46c898500aa) (w 0xef202ac4c50386 0x255445040579242 0x6be02a8ac88257 0x259c19e8a590685))))) (q (q (q (q (w 0x8e44088af7103e 0xad40448a58838f 0x4e406f80f1109e 0x208405a82ef15ee) (w 0x71c2cd88f50472 0xf8409c408990a2 0x6bc0448306838f 0x22647a803500aa)) (q (w 0xfba161c81f12cd 0xf9439142dd80aa 0x19842928b1685cf 0x21c4323840107f6) (w 0xdd42cd85b312aa 0x15409c82d885ff 0x99c17f42d9806a 0x10a40f5812f03da))) (q (q (w 0x2d2c226412f8b36 0x4bc39b42ff82ce 0xb6427c83e50e5a 0x163c173811f0b22) (w 0x159c01a808905ba 0xf94394412f85ba 0xf8401a82dd025e 0xaa097c05500e6)) (q (w 0x1d243a1874d070e 0x1014331869d11f6 0x217c53e8acd0dde 0x166c2d98a5901ea) (w 0x37c0a182810852 0x286c0128a79103e 0xf8409c82390586 0x14405681c4804b)))) (q (q (q (w 0x1b440fc8a590096 0x37c51089290502 0xb0c50d8a79103e 0x940a1c1670472) (w 0x21740bc402580e6 0x296407a8765024e 0x31406f806d0502 0xb0c3e68a790e4a)) (q (w 0x1fcc40b83750286 0x1cc11c83e1004a 0xd41e7812f0006 0x1fd2012c08900aa) (w 0x37c140412f87c2 0x2924159802a81bf 0x1bb4377869f11f6 0x3d43b389570876))) (q (q (w 0x207440c80df14b2 0x64c57b82c30b36 0x4bc11c881f1252 0x1e7c40c84a5104e) (w 0x71c41240df900e 0x37e1e7880701be 0xc1f283ef0e4d 0x94044805501be)) (q (w 0x145a012c1af006a 0x63c012403590f6 0x1562118118804b 0x1102044c7d70005) (w 0xfcc0ad40df924e 0x4be0fa88f28233 0xa0a1c24d0005 0x5420f40e981d2)))))) (q (q (q (q (q (w 0x149455c418f802e 0x716514866f035f 0xa0e3c23b0e1d 0xff44d240ef81de) (w 0x178422541f58846 0x103420c818e849b 0xb0e3048a8a831f 0xb66470887d13d9)) (q (w 0x2d0a13bc2770005 0x13fc0a242dd862a 0x1234324414589f2 0xc1e49b800285cf) (w 0xbca184c3630a65 0x67400142f38bd6 0x92e1258002833b 0x3ca129c2530005))) (q (q (w 0x3c400140f3847e 0x8e611c800281e3 0x6ca0d2c1a50005 0x8fc0da41b3847e) (w 0xa0e1418002836b 0xa199c9290005 0xd44001433993a6 0xd464fc80028687)) (q (w 0xa1b0c8cf0005 0x2bdc00142898512 0xebe56b80028757 0xa1d8c81f0005) (w 0x9d400143c7921a 0xbf611f82fc84eb 0xa017c23f005d 0x1324001405d80ba)))) (q (q (q (w 0xee11f803a87eb 0xa065c23f0195 0x434001423f918e 0xfde2738002821b) (w 0xa088c1110005 0x10400142bd857a 0x1061ef88068007 0xc5e2bd8b01062d)) (q (w 0x101e1b3837b15f5 0x10da206c55b0e5d 0x161c02244198b66 0x10860b68ad2883f) (w 0x102074c0e906c1 0x12cc4b04425880a 0x15843f988170f3a 0x98c1fb8117084a))) (q (q (w 0x1c40a82770e8a 0x9de08b8560800f 0x1e1f1800701d1 0xc6c18a8399015d) (w 0x34070809302ae 0x159a007c17b001e 0xfc2049c813022e 0x126428f837b0442)) (q (w 0xf8c24984f4815f 0x7dc34740e187c2 0x234c35188c282af 0x7fa110c0d70392) (w 0xf6c41140e181c2 0x219c43d80d8862b 0x1ccc58783148637 0x13d400e43f187c6))))) (q (q (q (q (w 0x98c122814287ef 0x1dec548855914ea 0x3f4215857f08ae 0x203c26883f68287) (w 0x1a6c31481270286 0xf3440980fd00de 0xfc41f187330576 0x38420e885307f2)) (q (w 0x1a8a037c4151046 0x50e06e80ed0c5e 0x234c06b841b00dd 0xf8c27a807b0106) (w 0x50c00e877100b6 0x2aaa037c3e3003a 0x3f4215812710ba 0x33c12c86550ee2))) (q (q (w 0x16c1f883e30e66 0xf34409806f0ea6 0x38442683db1046 0x12e4091406f83fe) (w 0x1f6a091c83b08ae 0x50e2cc84290a3e 0x48c0a183cd1025 0x213415d83f910aa)) (q (w 0x214c18a83f101c2 0x16cc21488728247 0x50e429858d10aa 0xad4076834709e9) (w 0x50c202875301ae 0x11a415c84f705c2 0xaec22b84b9101e 0x214c070806f07e2)))) (q (q (q (w 0x48c1e6881303fe 0xeea0a1c3e3062a 0xb4c43386a712ba 0xada15cc4270a42) (w 0x146c188833705da 0x2a4215bc4d101c2 0xaee20084ff125e 0x49c52e861100e1)) (q (w 0x1004314868f0cde 0x12fc44e868710ce 0x400283a10192 0x607e89eb0856) (w 0x10ac3e8886f0575 0x21ec4708854800b 0x38442688530d1e 0x1dc421581431076))) (q (q (w 0x3261e68813062a 0x1c443a9822f0441 0x6c0648a5d0a96 0x10ac070884d10a6) (w 0xf3440983150ee2 0x7fc27a84d10246 0xad2064c3e30e66 0xadc3a982bf01ae)) (q (w 0x17f402b803d080a 0x13d4215806f13ce 0x19bc17782590002 0x1f9c0ff858d000a) (w 0x27ac41d89b5108a 0x2134429877101fa 0xf8c399831501c2 0xf3440981430ef6))))))) (q (q (q (q (q (q (w 0x606483f10246 0x134445b879103c5 0xf8c0ff806f09ea 0x219c21480d8800b) (w 0x10c4278405790f6 0x26620d809880df 0x107413f817f03a5 0x11e02389b88193)) (q (w 0x103206bc2950819 0x3662cc89f3041a 0x16c42b18a5b0ba9 0x416082834a8247) (w 0x21e04280870271 0xd1429484390645 0x1c8a0a1c87b10ce 0x1ccc06a85890282))) (q (q (w 0x175439885e70af2 0x8360d482a10bae 0x1c94110c3cd0e45 0xade2c4800b0282) (w 0x1cac2b384bd1125 0x10c415b8733004a 0xca15dc1290e4e 0x15d44d687330b62)) (q (w 0xfe415d87310bd6 0x10c40d4816d041a 0x562019c1290e4e 0x1044143813f0526) (w 0x1cdc0198715083a 0x14540ff81a90e2e 0x5c437b415983d6 0x164c2c4809714d2)))) (q (q (q (w 0x1c8c398873302be 0x35415085e70526 0x1c541d4841d153a 0x10c40d4803302b2) (w 0x1c5c39b81290e4e 0xce0f5851503fe 0x56c1e684e30075 0x15dc39282a3066a)) (q (w 0xc5c00586b7027e 0x3b420e80dd1546 0xa4c2f587330822 0x14540ff81a90bce) (w 0x145454e803303d6 0xecc2eb403b83d6 0xadc39840d58a2a 0x3542f385eb0e66))) (q (q (w 0x7fc019803b0e2a 0x6a438b873703d6 0x882019c1290e4e 0x1cc420e87150282) (w 0x48a01dc00b0e4a 0x1774223833b055e 0x21ec34b89d506be 0x1b3436586d50d3e)) (q (w 0x1c8c1ba8141083e 0x2c392803b079a 0x10c42e0872d023e 0xee2c385930e62) (w 0x179c2f5873311aa 0x1cdc09487270352 0x35601987290e2e 0x4e4092895f0e61))))) (q (q (q (q (w 0x1c9c012872b0ace 0xbca091c2ef0252 0x11401d86d504d6 0x1ccc2c98587094e) (w 0x4a439384310246 0x128401d40458e52 0x1c9c39b80090a6e 0x2d3402288930252)) (q (w 0x1ca409487270e6e 0x7ac0d4803301aa 0x8e413a40098e2e 0xcc57683788067) (w 0x107c0c281351592 0x1bb4377886d11ba 0x7ac1e5872512ae 0x164c39485b30e2e))) (q (q (w 0xee00487350e6e 0xd9c0e182fd0aa9 0xbfc24588d5166e 0x217c379869703a2) (w 0x164c31d8715106e 0x1c8c10f88e2808b 0x1ca459b84a70386 0xcc022872503a2)) (q (w 0x1c9c21881eb116e 0x2439a87170076 0xe1403940338e6e 0x217c37788dd0066) (w 0x164c01d87270862 0x1cd438b87370e66 0x1a62019c7290012 0x1c9439385990086)))) (q (q (q (w 0x941e783dd0e56 0x1cd438b87370066 0x1c9a019c7290012 0x17bc395889305d6) (w 0xee01285a90be2 0x5a438a82010179 0x1c9c46b863b11c6 0xf6c22c80eb0386)) (q (w 0x128446a8b21166e 0x107c2d587230916 0x1ca42c5803b0e66 0x255c37788dd0b36) (w 0x10e39a87370876 0x129c50383cb0e4d 0x1ccc11087350e52 0xa4c02187250ace))) (q (q (w 0x7ac019828d0522 0xce00487170e6e 0x1c8c03984b3140d 0x1ccc22b80e112e6) (w 0x263427a4043804a 0x1cdc0128043008b 0x2f64c68ac88087 0x1c9c05e89731591)) (q (w 0x84a021c4570086 0x8ac2888ac90996 0xf641c640d58be6 0xf7439980d50e62) (w 0x10c39585990b1a 0x2439a803303fe 0x35639b81eb0e2e 0x1cd439383d9140d)))))) (q (q (q (q (q (w 0xec2b341238e6e 0x48c39985a11596 0xb242b0403b8e6e 0x1cac4f785a9041e) (w 0x212c0bf87310e4e 0xec03980af0dee 0x10c431d87150e62 0x1cac2cc87350e4e)) (q (w 0x126c503403b8e6e 0x15d407087330e46 0x18ec38a882b0076 0x166406a87270862) (w 0xcc0ff80430e56 0x1cd438b873703d6 0xe0432340098012 0xee0bb891c8067))) (q (q (w 0x16a404983ef0e49 0x10c1d983428087 0x7fa021c95f0542 0x16a4049872507de) (w 0x179c2d085af07a6 0x1fca057c043004a 0x254455c40d587c2 0x2bc4c981670a3e)) (q (w 0x9440585e7102e 0x2044094880706ea 0x1c1a021c0d50086 0x2940b140af82e2) (w 0x27a42ee40a5887a 0x48e0f1807281ab 0x1d5a092c1a500e5 0x56640287130356)))) (q (q (q (w 0x20ba0b4c93d038d 0xec40744177800a 0x1e603c807281d3 0x46c05b835d0151) (w 0x2a603e81830452 0xd4a08dc42904ed 0x1ca0c1c26f080a 0x264162418583be)) (q (w 0x6962898aa48133 0x71e202817511b5 0x20ea0efc0251015 0x1d120f1c497095a) (w 0xecc001420d8016 0x19d415a825d0686 0x15d414c81388007 0xbbc15a83cf0d12))) (q (q (w 0xc7c00186eb0156 0x19d414083130632 0x4e61e886888007 0x21a41f288d30016) (w 0xc4c18f83190006 0x135c03940038cea 0x84e2cb841e841f 0x176a08ec17f0239)) (q (w 0x101421042218b26 0x2a600680a88453 0xe3a115c2a507e9 0x13a4359426b804a) (w 0x9de14e871e84eb 0x362146c59d0571 0x164c1ce40d98422 0x64624781908423))))) (q (q (q (q (w 0x1a214cc59b05e9 0xb4c0a140698b32 0xa7624a82ce8287 0xa3a151c4ff074d) (w 0x1354039428f8b3a 0x8961128072856f 0x1ca0cfc19f00e5 0x8bc039419d833a)) (q (w 0x8c61188072845f 0x1ca15cc4cf00e5 0x12ec03942bb8996 0xb162608072857f) (w 0x1ca167c4c700e5 0x21403942338466 0x2060408072810b 0x1ca03fc07f00e5))) (q (q (w 0x1ec039407580ea 0x70e0e1807280f7 0x1ca0d0c1a100e5 0x20c03941a7834e) (w 0x7060e080728107 0x1ca0eec1dd00e5 0x78403941db83b6 0x6c60e481b080e7)) (q (w 0x137a0d9c1c90365 0x72426e41e18392 0x23e0e4808e85c3 0x11b20e4c5990831) (w 0x8c40394125824a 0xbd60e1848485db 0xbf6140825d01d5 0x88643d852b0441)))) (q (q (q (w 0xb217fc2bb08d9 0x1a2433986c709b2 0xc1e883e307be 0xc440e1868c8623) (w 0xc5e1f288d28623 0x101401d43118622 0x5c43b0403b84de 0xc8e0018585123a)) (q (w 0xc8c131813f02a9 0x38c0be83b707f2 0x1b1c1bb803b0032 0x21436c809d07be) (w 0xaa418f823100e6 0xc440d084f70a1e 0xaec17f867308d2 0xaac15282b501c2))) (q (q (w 0x7a201dc0030b0a 0x168c1db868907f2 0x424344409d854a 0x120428e84430bb2) (w 0xa9c15482ab013a 0x14d204ec0030b66 0x4bc0a541098632 0x153c27b80a10702)) (q (w 0x133411081090462 0x38c04e868d08aa 0x1a7c436887b0d2e 0x1b3436586d50032) (w 0x164c2d9841f0356 0xad4335829b0cee 0x19c425380030b0a 0x1114189839b0076)))))))) (q (q (q (q (q (q (q (w 0x1b641bb82ef0632 0x19dc26c81388143 0x48a084c0030d1a 0xd9c05b8097036a) (w 0x64071817b013a 0x21b443d86970a12 0x107c36686cb0daa 0x19dc11980850b26)) (q (w 0xad408482c50142 0xee001803b0ce2 0x19cc01d83df0d8d 0xee074825b07c6) (w 0xbd204ec2bb0249 0xec18b40a18b4a 0x17bc15b85ae8077 0x49615b87a48213))) (q (q (w 0xad412e825911a6 0x277a09cc03b0d6e 0x101433b859d0852 0xc00e801902ea) (w 0xf7436380250d1a 0x234c01d86b70272 0x641e786888033 0x6740f5401991a6)) (q (w 0x4e409fc2390496 0x98c51386768297 0x1d840b7825f0296 0xc09c822b0b0a) (w 0x1adc00c83cb0d8e 0xa9c050414b8076 0x28615a82c50556 0x6441cf80f90d75)))) (q (q (q (w 0x1d6416686a701ce 0x243c3b040f990ce 0xc04231819701f2 0x1a9c0638669147e) (w 0x1b2c36a869f10ce 0xc140829b0d9a 0xb343388455094e 0xbf412f80a10d1a)) (q (w 0x1a2400c803b0d6e 0x19c417e82130296 0x1a2400c803b0d6e 0x97c04e40038296) (w 0xa9415581390006 0x6401d86b7056a 0xee166828e8007 0xc404ec21f0295))) (q (q (w 0x276040809c818f 0x61407cc19f03d5 0x5562d383048297 0x153a02cc0a700b1) (w 0xf9439540a78576 0x1ab40344191804a 0x140c4b141978de6 0x2ca0d5c8010e22)) (q (w 0x1c8a024c0b70092 0x2c39a41e99296 0x88612e80088427 0x3d412b857f026d) (w 0x219c2d281c3159a 0x734365813790f6 0x67c0ed41cd8b26 0x8ce24d88a28457))))) (q (q (q (q (w 0xafc22b81a71289 0x536011814c8497 0x614112814b0369 0x52e16781c300e6) (w 0x1ca04ec1c30139 0x13ac01d425d9086 0x14c41ad830f0c72 0x219c40e87d3059a)) (q (w 0x165c2d586cb0286 0xee40b288250b0a 0x96c45283e51046 0x8cc1f2882301d2) (w 0xa0a1c3e51046 0x122c0e64233834e 0x8943b380730876 0x206c0e1858503d6))) (q (q (w 0xee40b288250286 0x2b020e6c3e51046 0x1e40408003020e 0x206c2d281c3039a) (w 0x96c0ff41438286 0x1d9a0e6c3851032 0x734365887b12ae 0xee40b288250286)) (q (w 0x50e1f288230b2e 0x1ca0b2c0850261 0x2a20e6c1c3058a 0x50c4134095812a) (w 0xa060e189848153 0x176a12ec25d0309 0xa3e2d985991102 0x1634283819908bd)))) (q (q (q (w 0x163413685070c82 0xa6e21484ae8333 0xf22152c3570649 0xa9615283890bc6) (w 0x1ec10781c105d9 0xffc070829e854f 0x540088002853f 0xec409f4011802e)) (q (w 0x1e40408138802b 0xcca03cc23d002f 0x36c3fd4081833a 0x704089810c81b7) (w 0x20614180808273 0x76209fc0a9100d 0xdb421741d983e2 0x82c19b839883e3))) (q (q (w 0x2de04b80b7037e 0x9720dfc13f0e4d 0x115c13981c3013a 0x3a4394409d857e) (w 0x1d403f82b48507 0xab406e89fe80eb 0xb1c172892d0142 0x2861d2833d0792)) (q (w 0x1222076c0ed0241 0x15cc2bf83c906c6 0x168c08781c302aa 0x87c00b410f85c6) (w 0xaa616281c305da 0x792155c8810bbd 0x6ba0f2c5270432 0x15ec2ea41af885a)))))) (q (q (q (q (q (w 0x12340bb88008433 0x15820bbc83b03c6 0xae42d741e38772 0x1d2c071872a856b) (w 0xafc22b8af0856f 0x57a17ac1c30b4e 0x25c03a815b017e 0x8bc0f581a1016e)) (q (w 0xf3c31740bf82fe 0x20ec19a80b082b7 0x213419f88b901ca 0xa843b8823b050e) (w 0x16c44848711079a 0xfe454e83ad0af6 0x48400140e584fe 0xbd458541218162))) (q (q (w 0x5e4347887b109a 0x8ee1ba87710862 0x17ac42680051002 0x27fa143c82301ca) (w 0xbf60588003082e 0x20ec10481190141 0x29ac0f582930432 0x340e0811304ae)) (q (w 0x169c426827f0026 0x1dc421883cd1002 0x3240bf8098801b 0x27fc1568a130a06) (w 0x21ec332800d0162 0x10c40b7868f0d26 0x1dc41ba8b1b02f2 0x213414383cd1002)))) (q (q (q (w 0xfe413f80e50bd6 0x8ec42640139046 0xfe400288010542 0x70c50b40999046) (w 0xa1441d851d0dd6 0x13dc0f588b90a82 0x174c2eb8b2d0b62 0x1b0c2d3884d05ba)) (q (w 0x20ea050c1790d2a 0x2c60db81c30e9e 0x7b429380f702c1 0x7ac0d78ab9038a) (w 0xe4c21881750036 0x862064c1790d36 0x3cc12b89ff1482 0xf342d380c9067a))) (q (q (w 0x1a3c05881a9043e 0xdd43b8843102f2 0x21341e688011636 0x100c3f3884507f2) (w 0x4c3a9882307fa 0xf3c399815b0132 0xf3c42a83f90542 0x87c04186a28027)) (q (w 0x48204cc1c30296 0x2c615f845704e6 0xb1c229851d04d5 0x2c6c481845f126a) (w 0x27b440085030486 0x2c4417809909f2 0x1a7c43681c3043e 0x2cbc14b86911076))))) (q (q (q (q (w 0x1c44218816f06f6 0x16341fc811d0ee2 0x21342d984050ea6 0x4c2fa862f10a6) (w 0x2c61e788230e66 0xbb2064c4310ee1 0x29a072c1c1009e 0x70c16087e905d2)) (q (w 0x27fc0dc84650276 0x37411e821f08d6 0x8c41d280e50032 0x3ce07682bb0b4e) (w 0x7040ee81a103d5 0xd8c1ac80a681ef 0x27fc0dc86eb08ca 0x37411e846b0276))) (q (q (w 0xf240e780f70032 0xaec076896d01e6 0x8c42d383a5000a 0x1c4428184fa8033) (w 0x20ac0e940a79002 0x66414740ed82fe 0x166422a849109e2 0x772079c87b0b66)) (q (w 0xb140e181cd0062 0x293434780f31076 0x8c43f380ed0e22 0x29c0bf80ac81db) (w 0x76c0f5848b0402 0xb1c029804f01ca 0x25b400183c90382 0x169c1d2880101da)))) (q (q (q (w 0xf34118877102de 0x9ec0bf8450809f 0x147407981d480a7 0xddc5268ab90d1e) (w 0xfcc1e280530e22 0x70412b81eb0afe 0x2004076896d0006 0x1dc40b785a70fce)) (q (w 0x208c1e6882f009e 0xb5c440847a809f 0x66c2b682f1046e 0x19bc30283a30cbe) (w 0x5e41a4830f0c8a 0xe4c04f869702c6 0x1bb437786f301f6 0x115442f80d50dea))) (q (q (w 0x4cc0f6883b0b32 0x11ac0f581b70386 0x13c05c80dd043e 0x1dc40b78019105e) (w 0x16343f388450772 0x32442988230b66 0x1d4c1fd840107f2 0x18bc4118853080a)) (q (w 0xf3c39980130162 0x4e1e583cf10aa 0x6641b822503d5 0x4c027c11703c5) (w 0x15fc184826a8027 0xb1c07a83c904ae 0x213428181ab024e 0x14e4008b1b0b46))))))) (q (q (q (q (q (q (w 0x80c4b6821904ad 0x91c13181eb033e 0x8bc03a81db0326 0x1dc421882f900a6) (w 0x183443d8665074a 0x1a6c34786930c52 0x2642c78801123e 0x4c42a82f5105e)) (q (w 0x33c4118175109a 0x87c2d187330ea6 0x1a5c57f40a78386 0x142417a86e70132) (w 0x215442681750026 0x208c0538853015b 0x1a2053c7330ea6 0x10c4037840d008e))) (q (q (w 0x3640f987711172 0x1a54353887b0d86 0x166428f8a6d0d1e 0x200442a8375123e) (w 0x211400983cd02ee 0x1d4c41d8175109a 0x29c023c8230e66 0x148c06b88a080d3)) (q (w 0x140435386c30596 0x156c2b185b50b6e 0x236c48e868f0d2a 0x20041ba891f14ae) (w 0x5dc1e687e7108a 0x163441d81750026 0x16400140a784de 0x76c0f5819f12da)))) (q (q (q (w 0x1994029822f00ea 0x247c34d86930c52 0xbd410f80991002 0xe940c782e30386) (w 0x33c0ba884d0026 0x1ccc3a98823008e 0x2b4053404780d2 0x1ccc3a9804710a6)) (q (w 0x26e2023c84d1046 0x1bc0f982d1052a 0x166428f81970e9e 0xdd4422883b02ee) (w 0xbf2029c87b0862 0x2c6c050800d0526 0x14c0e182f5043e 0x1a5c43d86650d86))) (q (q (w 0x86c34786930d2a 0xf3440083750ee2 0x208c009841d10aa 0x11c399827f109a) (w 0x16cc2188a38801b 0x5bc41d8855008f 0x14e009884d0ee2 0x10c441784f910e5)) (q (w 0x213442a82f50b66 0x14c0b7858d0026 0x1ccc00688530ee2 0xa94261400d9046) (w 0x8c40f582f30a26 0x14e1d285eb0b4e 0x1fc0f582550455 0x624118805312da))))) (q (q (q (q (w 0x1cec0f5405391a2 0x215202cc20f072a 0x214c034c7710dd2 0x343a9882300a6) (w 0xc0e0825680a7 0x82c235819f12da 0x5440a9814f117a 0x23440f582f30a26)) (q (w 0x8c413f85eb0b4e 0x4203ac053001a 0xa02008c41b081e 0x166428e883b058a) (w 0x49c07a89df1572 0x10c4226869b0c52 0x140c1bb877102de 0x1fe40088550e22))) (q (q (w 0xb140e1896d1309 0x1474105883b033e 0x277c12680970b32 0x1dc4218823103d6) (w 0xe2c2a740a190aa 0x28dc155851d07d2 0x26443a883b0b32 0x99c11887e7105e)) (q (w 0x21cc27b8a2704da 0x10c400985b30b1a 0x21ec03f80e1041e 0x13dc050821b0d1e) (w 0x98c21885b310e6 0x5bc2c68855144e 0x289c12280130ee2 0x1dc40b7858d0026)))) (q (q (q (w 0x14c03a885310aa 0x18bc4118733001a 0xd3401c400d8796 0x81410380490166) (w 0xe5c0c3884903d6 0x13c00640138be6 0xe61188326801b 0x62006c3cf0019)) (q (w 0x123409e40498302 0x14e17780b4809f 0x1d60b7843113bd 0x4dc388868f1555) (w 0x17d42028753023a 0x10a441d80cb10a6 0x215442684450592 0x3440088130c62))) (q (q (w 0x70c578407f8e66 0x26622b82bf0b4a 0x28625e843b0ee1 0x200440980991076) (w 0x29e4268855001a 0x4d41c08543025d 0x1b7434e86bd0de2 0x16e41f584390d56)) (q (w 0x163425e8a7708aa 0x49a056c4f90b66 0x2c6388850302e6 0x292415989910055) (w 0x1b7434e81350486 0x1dc407e843b026e 0x344098631108a 0x2c6c42a85b30e66)))))) (q (q (q (q (q (w 0x214c426882f1002 0x2b441d802b8252 0x214c053882f1636 0x1f9c03f88230252) (w 0x18c442a884d108a 0x1fe00688011026 0x10a41fd84010255 0x18bc03f40a78b66)) (q (w 0xcc4196886480ff 0x216a056c33b031a 0x4140cb85650d0a 0x118205cc42905a6) (w 0xb5412880710336 0x1dc407e8799024e 0x5d406786110cb6 0x21143f380ad0cde))) (q (q (w 0x187c05c84550b1e 0x147c35e83730d3a 0x10a4492868f1556 0x204c42981291046) (w 0x10d43b840ad801a 0x2b40e586ef11f6 0x1441782ef0c62 0x18bc42a800d1026)) (q (w 0x214c065883b02ee 0x2b600688130e66 0x52c3478aab0ca9 0x142148631026e) (w 0x16006881310aa 0x1a9c07f81bd08ed 0x19bc31a80df0dba 0x3262e080008173)))) (q (q (q (w 0x356196832910c9 0x16cc16984390209 0x30443081dc81af 0x95c0f58291022a) (w 0x20c351823d00f6 0x70c02485a50296 0x1260c082cf001a 0x254c377809f0d5d)) (q (w 0x16cc21484430172 0x115424684f90a3e 0x1f9c18a807b81ae 0x204c3998631108a) (w 0x123422a80d5001a 0x163442a851f09f2 0x1bb4120856c8173 0x10cc1f681cb05b2))) (q (q (w 0x32441784550172 0x163400688130c62 0xc5205cc8550b66 0x1ccc05c883b000a) (w 0x18bc426807f015a 0x1a3c10d877080ff 0x4a44118429124a 0x32c41d807f0e66)) (q (w 0x2134006881310a6 0x25fc1b440ad90aa 0x1ab435386690d7a 0x1a144a040b986e2) (w 0x20ba064c197020a 0x2f6411883b017a 0x2f422d80670055 0x1a5c19088231076))))) (q (q (q (q (w 0x16cc2c685c90dce 0x213403f8855015a 0xae00688131002 0x20ec05ec045105d) (w 0xd5436185ec81ab 0x244c36e86e510f6 0x1f9c06a84a309f2 0x1fc4098631108a)) (q (w 0x200442a85b3109a 0xac1368267001a 0x11441d40d5815a 0x2a0c2338222808b) (w 0x2c6c15786bf0a86 0x1a843618045105e 0x1b8c372887b0cca 0x13fc1b885c50dba))) (q (q (w 0x204c318884501aa 0x16cc426858d00fe 0x1ccc006880110aa 0x2b4015826d04ce) (w 0x12400288228057 0x344e08812800b 0x1cca022c8550b1a 0x9bc3a9862f000a)) (q (w 0x1fc2e08001008a 0xac41d80ad109a 0xae0fb86dc800b 0x11600688130866) (w 0x1fc022844f0179 0x215441d80ad109a 0x2844094005800a 0x9da022c801001a)))) (q (q (q (w 0xb9c13085390052 0x20bc27c8455009e 0x1704422800102ee 0x10e417784710b66) (w 0x1b8c43d86a111c2 0x163400688130dba 0x113c000882e8053 0x1142e080290003)) (q (w 0x215403f80ad000a 0x21b40004029909a 0x11401481cb0dda 0x1fc0068813000a) (w 0x213442a80ad0b82 0x3422283e68003 0xa341b688c0800b 0x11616a80708053))) (q (q (w 0x134c46880590311 0xaaa024c8530bd6 0x2154123806f04da 0x279c0cd858d0fce) (w 0x204c422842b0fa2 0x1f444f380d1001a 0xf0c2b58435097e 0x1934433887b0d36)) (q (w 0x2114310861f0c52 0x10ac399816f01fa 0x204c3bd883b0ee2 0x422280050092) (w 0x1d4a027c82f001a 0x1dc4215873303ae 0x3422280491026 0x8b202cc001000a))))))))) (q (q (q (q (q (q (q (q (w 0x1c440da817f0402 0x49c02d80610246 0x21d44f3801b01a2 0x12fc1df856500b2) (w 0x3f442283c3086a 0x1dc4215873302de 0x1dec41d8231041e 0x3422280491026)) (q (w 0x14070804f105e 0x9b40d6401b8002 0x16cc221806f1102 0x27ac3e888550b1a) (w 0x1a14436868f0de6 0x20bc00d867f10ce 0x5bc07e87e701c2 0x20ec3b8842b0e66))) (q (q (w 0x1402488130ef6 0x6e0068001088a 0x7ac060820102b9 0x95c06e80111056) (w 0x1a8c374823d0ea6 0xb6c0ee88550106 0x214c2d281c3039a 0x83c118801b0196)) (q (w 0x1dc400688130002 0x2152002c62f000a 0x2c430f8867121e 0x2b8c0098753019e) (w 0x204c3b880fd1076 0x144118733001a 0x6e00082311002 0xc4046804b0099)))) (q (q (q (w 0x70c0e6801303ba 0x8c400d82c50b4a 0x18bc00288230002 0x6002882307b6) (w 0x2152002c11b10a9 0x14226868f159a 0xdd400688130002 0x4c2009c84d1002)) (q (w 0x16ec0af401b8e42 0x38c13f841d0063 0x5b40b887530e22 0x400981670ee2) (w 0xf8c000401390a6 0x2a5a009c0130093 0x1c243b887110782 0x204c21480011002))) (q (q (w 0x4c42a8049001a 0x21bc10b401390a6 0x2a5a026c4050a12 0x1484352404f913e) (w 0x1662a38545028a 0x10ac030c157152d 0x1c643f815e80df 0x38c0f5827b012e)) (q (w 0x1bc3a9871102fa 0x1634000885500d2 0x1dc400688131002 0x2da009c0130092) (w 0x5c38887530406 0x59c0b8816d0baa 0x1dc42bd823d07f2 0x9f41128217089a))))) (q (q (q (q (w 0x16940f5868f04ae 0xb2441d81370386 0x200407a884d06ea 0x21544298b13088a) (w 0x3440980010c62 0x4dc367883a80d3 0xe43888a970d1e 0x18c403485eb0ee2)) (q (w 0x4c4298b1310aa 0x3440988010002 0x11bc23a86908073 0x2152034c375088e) (w 0x1be00688130592 0x18c441784f90175 0x1bc41d809910aa 0x344098801109a))) (q (q (w 0x1b3c347406f8b1a 0x4c40428711152e 0x1ba43a9817d01c6 0x20ec000842b01ea) (w 0x1fe42a800d1026 0x70c2d28ac1002d 0x1bc118807f039a 0x200401c87710856)) (q (w 0x4c07a800d1026 0x85201cc0490002 0x1c440b6875301c6 0x1a5c3b88a97089a) (w 0x175c48c86f30526 0x9f4002851514f6 0x1d4c0d980b680df 0x59c0b68095010e)))) (q (q (q (w 0x2a5c226871113ba 0xdd440984450002 0x9f40068801109a 0x7944ba407f8ee2) (w 0x199436184f1070e 0x1a3c349869510f6 0x1dc4080810300fe 0x21143f3806f105e)) (q (w 0x18c4000800506ea 0x204c42a81eb03da 0x1be400884d001a 0x194069814d11fd) (w 0x5b427886470c06 0x7943b881010206 0x1a54316887b0d86 0x85c3a9869b0d1e))) (q (q (w 0x7b403783f9083a 0x1f9c42a863103d6 0x12c41ba8813108a 0x340028801109a) (w 0xe400988530002 0x1dc40fd8070800b 0x5f4071827b106e 0x10a4026875303d6)) (q (w 0x111400088550bea 0x2004426800d1026 0x16002858d0b82 0x4e166849f1205) (w 0x21ec48c81a503d5 0x1dc43888a970d1e 0x18c442985eb0e12 0x1c4201cc8550852)))))) (q (q (q (q (q (w 0x25c027c98f009e 0x1dc40f5827b02be 0x10143a9817d01c6 0xe442a842907f2) (w 0x204c0008801000a 0xac2e44071801a 0xe42c685b300e2 0x200400088550852)) (q (w 0x124002800d1026 0xae2e180a6800b 0x113433083550d1d 0x51c132840307fa) (w 0x1742038c3750852 0x57c12580370c26 0xdc2bd896e806f 0x16940e180e30ba2))) (q (q (w 0x662fa8018806f 0x59c0a38753006e 0x1a3c190844d07f2 0xb2441d8099026e) (w 0x2004131884d06ea 0x21542148631088a 0x144c54240379026 0x23440b381eb0542)) (q (w 0x1fe21488530bd6 0x1c4404280950035 0x1bcc34b8a9701c6 0x5f40f5898f0ee2) (w 0xdc03f826f0ea6 0x200400282630002 0x204c42a84290c62 0x149c02b401b801a)))) (q (q (q (w 0x11343a9868f00e2 0x21143f3816702fa 0x204c21480050002 0xde4008375001a) (w 0x1134293831b0d1d 0xdd4214814700e2 0x23c10c830280af 0x4c450a809b012e)) (q (w 0x7aa038c15f03d6 0x57c03887210136 0xdc02b875301c6 0x21143f383f900de) (w 0x6c00282630002 0x215442682c91076 0x3440988531002 0x8c33e8148806f))) (q (q (w 0x19406988ff0562 0x79c3b8816d044e 0x13c40f281d90c86 0x219c43d83550d86) (w 0xdc190868f0d2a 0x18c400288450fce 0x6c25883750852 0x21540068813109a)) (q (w 0xac53e40239002 0x1dc4035817106d6 0x17d43a9811d0e22 0x16cc137826704da) (w 0x213425880230b82 0x200400288450fce 0x21542148631088a 0x8e00d800d1026))))) (q (q (q (q (w 0x13a015c0391001 0x38c0af87710b76 0x5f4214880107f2 0xe60b889de806f) (w 0x38c0af85bb0e22 0xdc0be84290ee2 0x8c015826f0ea6 0x1413188550c62)) (q (w 0x13e00688130002 0x20ea01cc4290071 0x116c25a82750a62 0x13dc105854f0366) (w 0x23ec34b821d0b8a 0x1bb437786f310da 0x7ac03e8365131e 0x16ec1c482490166))) (q (q (w 0xd0401c8711046a 0xdc02787710022 0x9bc136875302fa 0x14dc015858d0b66) (w 0x18c4214801b0046 0x98c00087e710aa 0x344098801000a 0x1e412e40058092)) (q (w 0x169416281c304ae 0x6e08380168023 0x400283df1045 0x20f416488568003) (w 0x9440a884f004e 0x9bc20288da800b 0xb243a140238b1a 0x9e3a8874b0eae)))) (q (q (q (w 0xae39882c90e45 0x205c3a2804d0fe5 0xf040bc40379022 0x1dac1ba803981fa) (w 0x20b2024c0251072 0xad402f86350e06 0x1a3c12c8127063a 0x1a0c43386290d56)) (q (w 0x1dbc1e180fd0d0e 0xb2416687e31082 0x136067859b0092 0x282c3cc801f0089) (w 0x1fdc128858f08aa 0x182430a82b50cb2 0x49c3e881a304b2 0x7d430f868f0d3a))) (q (q (w 0x7a428f89250052 0x1f2c3fd87f90ffe 0x168401280cf009a 0xac395401f8b36) (w 0x15c200fc025003e 0x2012014c77501fa 0x65441f885100d2 0xdc013826f080a)) (q (w 0x16340008025001a 0x1fcc1ba80228057 0x20542d988110e8a 0x13944274023902e) (w 0x401284290056 0x2015c00d0046 0x124017403787ca 0x3402184290592))))))) (q (q (q (q (q (q (w 0x122c026402f8002 0x1cc42f385a10b5e 0x340218429005e 0xbac38d402f8002) (w 0x10c013802f02ea 0xbe0008025001a 0x24943478aab003d 0x10a42f385af0916)) (q (w 0x1ffc2d0872302ea 0x9c01780250ff2 0x4012800d0086 0xa64a88028803f) (w 0x20fc428880502ea 0x94013801f0e6e 0x7e000800d0086 0x9440d84ef0fe9))) (q (q (w 0x40068043104e 0x5d4011401f803e 0x14ba011c7450e4a 0x71c48f89010ac6) (w 0x10141668375092e 0x2144402858d04de 0x1439b883f0fde 0x7c01180270056)) (q (w 0xae0008025001a 0x1c8c017c2c90e6d 0xac0ba871b0e62 0x940068023004e) (w 0x206a00fc01f0002 0x209c403802509da 0x3400f88210fea 0x200fc0370002)))) (q (q (q (w 0xf9439b402387c2 0x7e011801e8057 0x7a011c3dd0001 0x1c9200fc00107ba) (w 0x10c40a40378126 0x10a401c876a8087 0x1fe40c88375107e 0xe602180251036)) (q (w 0x7f425e843b05bd 0x62c442827f083a 0xa5a022c0430592 0x59c0bf85b102d2) (w 0x10742f381fd0ba6 0x1fd4401842904fe 0xa2022c043008a 0x9fc20e81fd02ce))) (q (q (w 0x215c0158899100a 0xe40218045104e 0xf840068001003e 0x3f44a340298002) (w 0x24243b7816702d2 0x10a42f3827f03fa 0xbbc166841d10a2 0x2d441088f5109e)) (q (w 0x7c01280291072 0xa600680010086 0xda41d080210bf5 0xec33288590c66) (w 0xfc347869310ce 0x125c1668903089a 0x8c014402b86ea 0x16cc45c87648053))))) (q (q (q (q (w 0x4012880b0052 0x1fcc40b8375001a 0x3440383e1001a 0x55c0bc40398002) (w 0x1fe41ba876b0852 0xe400080251036 0x16c039403b8052 0x1fdc0db81270572)) (q (w 0xc3c03d8477049e 0x1540b781f10ad2 0x45c0f48763077e 0xa6c04f8a470b36) (w 0x16cc376886d043a 0x23ec37986970852 0x110c37a86290dde 0x163416487fb0a3e))) (q (q (w 0x171c13180be807f 0x12341fc853b0fee 0xfc0b7804702f2 0x2aac382822f0ec6) (w 0x1bb4379886d0d2e 0x163421482c90886 0x1fd201fc51f0b66 0x401d803f09da)) (q (w 0xf840148039003e 0x9441f401f8002 0x10ac00f87748077 0xac2b8403f8072) (w 0xac0b787748057 0x7c01d803f148e 0x7c40280010072 0x7c413800107c2)))) (q (q (q (w 0xae215876e803f 0xef434286f310bd 0x3f43b740398b3a 0x9441c88510072) (w 0x20e401489b10056 0x344088001004a 0x7c029801f1042 0xbc395401f84b2)) (q (w 0x401283e51126 0x3400f81bf006e 0x3447a8000801b 0x40928023003e) (w 0x41f2800904b2 0x108c21380e68003 0x7e1108000801b 0x1d52011c08b1079))) (q (q (w 0xfec2f44029841a 0xa8c0f780328057 0x164161865b0d5e 0xc04010866f0cc2) (w 0xbe09488148043 0x31c139857f0669 0xb1411882ed03ba 0x2092019c8170386)) (q (w 0xcbc1a940378016 0xe61b7840105f6 0x102a01dc02f100d 0xf7c00f403f853e) (w 0x11e020801e808b 0x12602383d5003d 0x12440d82a91041 0xa024c01f008e)))))) (q (q (q (q (q (w 0x9ac0ed82e5033e 0x15fc2998017044a 0x43c0aa821f03d6 0x13600f81c307ae) (w 0x11c022881b0a6e 0x27440d40478092 0x7c0228047027e 0x7c1ef80a8808b)) (q (w 0x5c0c24045808a 0x70c008802d020e 0x48a023c2c5003e 0x62024c085045e) (w 0x11142d4817d008e 0x2c2388045003e 0x3340dd404f8002 0x101413780470122))) (q (q (w 0x1141dc804f0eae 0x7c1f1800108e2 0x11e000800b10ae 0xcc40b82f50099) (w 0x6c0e64033808e 0x4600f82310022 0x26436587f10b55 0x164c2c48011026e)) (q (w 0x11401984290002 0x6e00f83e308e2 0x17d4534811d015d 0x1ba43a280111022) (w 0x16a43f9876512a2 0x11c402284450b12 0x6c00080330b26 0x11e00f83d10b82)))) (q (q (q (w 0x107413f80310e0d 0xa40b3817101c6 0x44408814114d2 0x1fcc40a876512a2) (w 0x164c23880450b12 0x7c00d80010066 0xf8c00f83d1008e 0x5943894011803e)) (q (w 0x25441a78a9701ea 0x42c480e30eea 0x20fc00f83df027e 0x34419401b8022) (w 0xe42af82bb10b2 0x564202826f0092 0x7c08b811f0eae 0x1a9c43386cd10da))) (q (q (w 0x16ac36a86690d96 0xb3429b80010b12 0x36008883f100a 0x2014006817d0035) (w 0x1b5434b813f005a 0x441be85890b56 0x36000801f07be 0x59c0c180190ead)) (q (w 0x24b401085ff09fe 0xb340158375051a 0x36c41f880510a2 0x19a434b86c3001a) (w 0x1b4c34f886d0d4e 0x16ac36686cb0daa 0x45c08f85890b52 0x4fc005801106fa))))) (q (q (q (q (w 0x1024000801f07be 0x2c42b80110002 0x3600f83e30002 0x5ec098800f06fd) (w 0x205a007c0e3083a 0x1434000400d801a 0x214030870a8033 0x6e214801f0022)) (q (w 0x48c083810b0465 0xadc0be801b0262 0x8c43b586e90826 0x642458b3b0ca6) (w 0x7c00881170ff2 0x294051401b8002 0xfec1c9886d02c6 0x7b437a86ed0802))) (q (q (w 0x5c40f5895713be 0x8f406187050266 0x5c042812d0752 0xa743fd8117023e) (w 0x4400c8b390b12 0x1d8c374874301c6 0x400d84d90852 0x69c4984017803e)) (q (w 0x5f400b81310246 0x1d8c374874301c6 0x8c400c848b1676 0x6c26c829d016a) (w 0x400f80110b12 0xf7c09f83e30852 0x34000801106fa 0xf8c4014017803e)))) (q (q (q (w 0x4fc2d586cb0e1a 0x5c011803f07be 0xdf42c4801f0016 0x5e00680010022) (w 0x1fcc24d8a070ec9 0x44405800d0002 0xf8c00b801f0082 0x5043a24019803e)) (q (w 0x1c24042800f1022 0x1d944a88a970e0e 0xec2d586d50d2e 0x16243f9849b005e) (w 0x44405800d06fa 0x400c8017102a 0x3600f83e3003e 0x96c00683d1003d))) (q (q (w 0x3607480018002 0x7fa007c4310ed9 0xb2444940118002 0x1c39240178e56) (w 0x404440078002 0x6e01a86ca8033 0x10a400fc60f0a95 0x8e00082528043)) (q (w 0x3c2014c00101dd 0x411c402b8002 0xc60008332805f 0xce2019c0010721) (w 0x41a140358002 0xee00083508073 0xc1a01fc00106c1 0x414440418002)))))))) (q (q (q (q (q (w 0x11e00083aa808b 0xf1a024c001075d 0x402e404d8002 0x14e000823e809f) (w 0x44202ac0010219 0x415e40578002 0x16e00080ea80b3 0x67200ec0010039)) (q (w 0x4040405d8002 0x56000801480bf 0xec2030c0010271 0x414140658002) (w 0x1a60ef88128003 0x1ae13181930061 0x1be02980410005 0x1ba011c0f90045))) (q (q (w 0x186017806100ca 0x14c001802b0045 0x3412f80088007 0x84417b402380c2) (w 0x129c4a881d08057 0xac008880900b6 0x203440487cf0b26 0x17c0f5402b8022)) (q (w 0x1d14015881500a7 0x201c003825f003a 0x1740f540078046 0x72441d40198032) (w 0x1bc01787e7066a 0x98c138826910f6 0x10141148a270d1e 0x10c443a801d0ea6)))) (q (q (q (w 0x162c3b8802f02de 0x208c41788530b66 0x3400387331026 0xecc15040238022) (w 0x1ba02ec0390057 0x213432b883b066a 0x25b402a81b700ba 0x1dc401784310082)) (q (w 0x208c40980230352 0x1e0088007105e 0x1d43b24023879e 0x1d1420280690b32) (w 0x16a40498725003a 0x1c0118043100e 0x166c00d841e800f 0x8e10987328037))) (q (q (w 0xa62021c2791099 0x59c1fc877101fa 0x15c00588d10542 0x1c00680230086) (w 0x10a42cd801e8087 0x400d805a803f 0x6e008800d0e66 0xa02ac2ef00b5)) (q (w 0xa9c0ba840500c6 0x15441787530b16 0x6c17780b50032 0x341dc83e70022) (w 0x6c12f8043000e 0x1d4a00cc0070086 0x6c00c801d003e 0x2200cc0070086))))) (q (q (q (q (w 0x14c4274009801a 0x3f44b2401b824a 0xa2c3b986cf007e 0x59c0368429107a) (w 0x17bc012803300ba 0x213c0f0847e803f 0xbbc012801b003e 0x6400880090156)) (q (w 0x843a4401b800e 0x7e008859b003a 0xd9c01882030aa1 0x1474022828b03d6) (w 0x12ac21487df0026 0x4e2f7803302ce 0x59c009832b0e95 0x166c2f78033003a))) (q (q (w 0x5400f806d0852 0x4e01280ab0012 0x4c00e80210ea1 0x6400d80090b36) (w 0x5ac4184009800e 0x2a22009c011105e 0xb243fb40198852 0x44012882907c2)) (q (w 0x941f280168037 0x166c06440178b52 0xf840f0401f891a 0xfe02980568043) (w 0xd9c03b83b50619 0x1a3c555844d0e22 0x7c49282e1058e 0x4429b842908e2)))) (q (q (w 0x13c1498406803f 0x1dc434783f9001e 0x12c0288acd0532 0xbc2148a5901ea) (w 0x7c400400f8076 0x7e4007883b0592 0x1bc3a981b102ea 0x2c01d80390082)) (w 0xbc00e80570352 0x1c1dc80230026 0x4401f800d0012 0x17))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15301640216),(1,12617564200),(2,9298280541412586913889),(3,15033426006),(4,123153826054241),(5,1117015861414035553),(6,153),(8,229),(10,40),(11,9187050567988949999640),(12,38388007003780587782414423),(13,9187050567989151408215),(14,157),(16,9187559540726467166249),(18,2040039),(19,72544035579957350767452188),(20,1286293),(21,16980517013),(22,1351806),(24,1540260),(25,17181843616),(26,9445872512250809188540),(27,1008874494372872279),(31,1015848),(35,148),(36,123155235438688),(38,123155235209244),(44,131956697145449),(45,8121090120),(50,189),(51,1843241),(53,499749),(85,16711024712),(92,888875104420059277859792461897),(132,136905708412968),(161,1008890437694128215),(212,2072765),(223,123159664394264),(240,8855486620552901754921),(264,7646782895130054720405976321114141),(304,107598678099293235598630948),(389,1117015867252736073),(391,15053020595190753755202),(449,108203546837467422681391177),(561,99135754586070623149301765),(606,4685981958111276752969),(646,4686036011203081019479),(732,1860056473481912423),(770,1842008532686258180),(820,3514697),(834,3514711),(940,12618036865012607426579),(1075,3383639),(1090,141303955292256),(1159,103367843513964111937658905),(1270,14020097521898996146236),(1317,309521886338974382107604000793),(1444,139104933036264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728679 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x1629b83b90009 0x179c01a80211691 0x2c01280050352 0x2429b8007007e) (w 0x6400040058022 0x6008800d0e66 0x4441780590a19 0x7452587528017)) (q (w 0x2c2c584f90032 0x14dc00384290002 0x600285b30012 0x292c00e83e1004d) (w 0x10a400d858b09f2 0x5c01285b30a6e 0x2400380050002 0x208401580488003))) (q (q (w 0x1812002c001104a 0x1a1418784630eb2 0x1ab405c803d0cd2 0xb3400184390866) (w 0x1fd40f084bd0706 0x6a401a85af07c2 0x14dc28f848d110a 0x9440d8455000a)) (q (w 0x206401b88251046 0x1f4c00383b9037e 0xe0088001103a 0xee4411830b00b5) (w 0x1600080070286 0x6fc433890f0ecd 0x2600383b90002 0xee40df80fd0ecd)))) (q (q (q (w 0x49c06280468017 0x1b4004861f0016 0x1684019810902ce 0x9405585ef1036) (w 0xee40df8821000a 0x132002c001000e 0x16ac10887470052 0x1f4c003859b0942)) (q (w 0xc002858b103a 0x1e00880011032 0x9440d85b90005 0x40038823000a) (w 0x27b403582608013 0x206c00486dd0d3a 0x13e40038823004a 0x2064001858b000a))) (q (w 0x52000c0110002 0xc2000c00100ce 0x802d00ca 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h64 h81 h91 h95 h96 h106 h108 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u91 Z1580 91) 95) 96)
  have u87 := (R u96 (R u95 (R u91 Z1584 91) 95) 96)
  have u79 := (R u96 (R u95 (R u91 Z1585 91) 95) 96)
  have u127 := (R u96 (R u95 (R u91 Z1586 91) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2728679 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4111,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1108 85),Z2343,Z3323⟩,⟨Z181,Z1543,Z2641,Z3719⟩,⟨Z525,(R Z1843 u44 44),Z2768,Z3901⟩,⟨(R u96 Z819 96),Z2043,(R u121 Z2944 121),Z3997⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4137,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1201,Z2382,Z3433⟩,⟨Z305,(R u37 (R u1 Z1677 1) 37),Z2658,Z3778⟩,⟨(R u28 Z577 28),(R u101 Z1901 101),Z2812,Z3927⟩,⟨Z922,(R u57 Z2080 57),(R u121 (R u91 Z3029 91) 121),Z4026⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4154,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u28 Z1289 28),(R (R Z2432 u79 79) u127 127),Z3519⟩,⟨(R u65 Z443 65),(R u106 Z1755 106),Z2680,Z3828⟩,⟨Z671,Z1958,(R Z2880 u64 64),Z3948⟩,⟨(R u91 Z970 91),(R Z2194 u44 44),Z3158,Z4045⟩⟩,⟨⟨Z152,(R (R u28 (R Z1416 u27 27) 28) u32 32),Z2565,Z3645⟩,⟨Z496,Z1801,Z2697,Z3875⟩,⟨(R Z747 u31 31),(R u101 Z1997 101),(R u57 Z2922 57),(R Z3968 u79 79)⟩,⟨(R Z1040 u92 92),(R u108 (R u106 Z2263 106) 108),(R (R Z3236 u31 31) u64 64),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4125,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1112 85),(R Z2354 u42 42),Z3330⟩,⟨Z186,(R u96 (R u95 Z1634 95) 96),Z2646,Z3733⟩,⟨Z542,(R u108 Z1853 108),Z2776,Z3909⟩,⟨(R Z825 u79 79),Z2047,(R u57 Z2950 57),Z4005⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4141,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u96 Z1222 96),Z2388,Z3439⟩,⟨(R (R (R Z352 u69 69) u79 79) u87 87),(R u101 (R u65 Z1703 65) 101),Z2662,Z3787⟩,⟨Z596,(R u37 Z1907 37),Z2823,Z3932⟩,⟨Z926,(R u121 (R u106 Z2100 106) 121),Z3052,Z4030⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4159,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1331,(R Z2457 u44 44),Z3525⟩,⟨Z462,Z1770,Z2684,Z3854⟩,⟨Z693,(R u37 Z1962 37),Z2894,Z3953⟩,⟨Z989,Z2222,(R Z3181 u64 64),(R Z4049 u127 127)⟩⟩,⟨⟨Z159,Z1510,(R Z2588 u122 122),Z3658⟩,⟨(R u106 Z501 106),Z1814,(R u37 (R u21 Z2710 21) 37),Z3880⟩,⟨Z778,Z2016,(R u57 Z2926 57),(R Z3973 u79 79)⟩,⟨(R u85 Z1064 85),Z2276,Z3304,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4129,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1133 21),Z2365,Z3353⟩,⟨Z247,(R u96 (R u95 Z1641 95) 96),Z2650,Z3759⟩,⟨(R u91 Z554 91),(R u101 Z1889 101),Z2792,Z3915⟩,⟨(R u21 (R u1 Z849 1) 21),Z2054,Z2999,Z4013⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4146,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u96 Z1226 96),Z2392,Z3467⟩,⟨Z402,Z1725,Z2666,Z3814⟩,⟨(R Z612 u92 92),(R u37 Z1913 37),Z2838,Z3936⟩,⟨(R Z932 u81 81),(R u108 (R u106 Z2154 106) 108),Z3105,Z4036⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4164 u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1339 u122 122),(R u108 Z2472 108),Z3582⟩,⟨Z473,Z1775,Z2689,Z3861⟩,⟨Z710,(R u37 Z1972 37),Z2909,Z3957⟩,⟨(R u28 Z1000 28),(R u108 (R u106 Z2253 106) 108),(R Z3206 u122 122),Z4084⟩⟩,⟨⟨Z164,Z1520,Z2594,Z3666⟩,⟨(R u106 Z505 106),Z1819,(R u101 (R u85 Z2742 85) 101),Z3884⟩,⟨Z786,Z2023,(R u121 Z2936 121),(R Z3978 u79 79)⟩,⟨(R u21 Z1078 21),(R u101 Z2311 101),(R u96 Z3309 96),(R Z4102 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4133,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1189,(R u106 Z2372 106),Z3415⟩,⟨Z288,(R u96 (R Z1658 u92 92) 96),Z2654,Z3763⟩,⟨(R u28 Z568 28),(R u101 Z1894 101),Z2802,Z3920⟩,⟨Z901,Z2058,(R u57 Z3010 57),Z4021⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4150,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u121 (R u91 Z1265 91) 121),Z2399,Z3506⟩,⟨Z406,Z1750,Z2676,Z3824⟩,⟨Z622,(R u101 Z1937 101),Z2862,(R Z3940 u79 79)⟩,⟨Z943,Z2170,(R u57 Z3117 57),Z4041⟩⟩,⟨⟨Z139,(R u28 Z1408 28),(R Z2537 u81 81),Z3632⟩,⟨Z488,Z1788,Z2693,Z3866⟩,⟨Z720,(R u101 Z1986 101),(R u57 Z2917 57),(R Z3961 u79 79)⟩,⟨Z1016,(R u108 Z2259 108),(R Z3232 u64 64),Z4088⟩⟩,⟨⟨Z175,(R u96 Z1539 96),Z2618,Z3689⟩,⟨Z516,Z1831,Z2764,Z3896⟩,⟨Z795,Z2030,(R u121 Z2940 121),Z3983⟩,⟨(R u85 Z1103 85),Z2329,Z3318,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4112,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1109 85),Z2344,Z3325⟩,⟨Z183,Z1544,Z2642,Z3721⟩,⟨Z530,(R Z1844 u44 44),Z2769,Z3905⟩,⟨(R u96 Z820 96),Z2044,(R (R u121 Z2945 121) u122 122),Z3999⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4138,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1203 u32 32),Z2383,Z3434⟩,⟨Z308,(R u37 (R u1 Z1678 1) 37),Z2659,Z3780⟩,⟨(R u28 Z579 28),(R u101 (R Z1904 u69 69) 101),Z2813,Z3928⟩,⟨Z923,(R Z2086 u42 42),(R u121 Z3039 121),Z4027⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4155,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u28 Z1299 28),(R (R Z2433 u79 79) u127 127),Z3521⟩,⟨Z455,(R u106 Z1758 106),Z2681,Z3829⟩,⟨Z681,(R u37 Z1959 37),(R Z2881 u64 64),Z3949⟩,⟨(R u91 Z971 91),(R Z2195 u44 44),Z3178,Z4046⟩⟩,⟨⟨Z156,Z1500,Z2567,Z3652⟩,⟨(R u106 Z498 106),Z1808,Z2698,Z3876⟩,⟨(R Z748 u31 31),(R u101 Z1998 101),(R u57 Z2923 57),(R Z3969 u79 79)⟩,⟨(R Z1041 u92 92),(R u108 (R u106 Z2264 106) 108),(R Z3237 u31 31),Z4095⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4126,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1128,(R u106 Z2356 106),Z3331⟩,⟨Z187,(R u96 (R u95 Z1635 95) 96),Z2647,Z3746⟩,⟨(R u91 Z546 91),(R u108 Z1855 108),Z2777,Z3911⟩,⟨(R u21 (R u1 Z836 1) 21),Z2049,(R u57 Z2951 57),Z4006⟩⟩,⟨⟨⟨Z61,Z4143,Z61,Z61⟩,(R u96 Z1223 96),Z2389,Z3452⟩,⟨Z353,(R u101 (R u65 Z1704 65) 101),Z2663,Z3789⟩,⟨(R u108 Z598 108),(R u37 Z1908 37),Z2824,Z3933⟩,⟨Z927,(R u121 Z2106 121),(R (R Z3073 u44 44) u64 64),Z4031⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4161 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2458 u44 44) u64 64),Z3545⟩,⟨Z465,Z1771,Z2686,Z3858⟩,⟨Z694,(R u37 Z1969 37),Z2906,Z3954⟩,⟨Z990,(R u108 (R u106 Z2250 106) 108),(R Z3182 u64 64),Z4079⟩⟩,⟨⟨Z160,Z1517,(R Z2589 u122 122),Z3661⟩,⟨Z502,Z1815,(R u37 (R u21 Z2716 21) 37),Z3881⟩,⟨Z779,Z2017,(R u57 Z2928 57),(R Z3974 u79 79)⟩,⟨(R (R (R u85 (R (R Z1075 u69 69) u81 81) 85) u87 87) u93 93),(R u37 Z2278 37),(R u96 Z3305 96),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4130,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1142 21),(R u106 Z2367 106),Z3355⟩,⟨Z284,(R u96 (R u95 Z1642 95) 96),Z2651,Z3760⟩,⟨(R u91 Z558 91),(R u101 Z1890 101),Z2794,(R Z3917 u127 127)⟩,⟨Z883,Z2055,(R u57 Z3000 57),(R Z4015 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4147 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1227,Z2394,Z3500⟩,⟨Z403,Z1728,Z2667,Z3816⟩,⟨Z618,(R u101 Z1932 101),(R (R Z2856 u87 87) u127 127),Z3937⟩,⟨(R Z933 u81 81),(R u108 (R u106 Z2156 106) 108),(R u57 Z3106 57),Z4037⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4165,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1340 u92 92) u122 122),Z2488,Z3602⟩,⟨Z476,Z1782,Z2690,Z3862⟩,⟨Z712,(R u37 Z1974 37),Z2910,Z3958⟩,⟨(R u28 Z1006 28),(R u108 Z2255 108),(R Z3207 u122 122),Z4085⟩⟩,⟨⟨Z172,(R Z1524 u32 32),Z2600,Z3668⟩,⟨Z506,Z1822,(R u101 (R u85 Z2745 85) 101),Z3885⟩,⟨Z788,Z2025,(R u121 Z2937 121),(R Z3979 u79 79)⟩,⟨(R u21 Z1080 21),(R u101 Z2317 101),(R u96 Z3310 96),Z4104⟩⟩⟩,⟨⟨⟨⟨Z35,Z4134,Z35,Z35⟩,Z1192,(R u106 Z2373 106),Z3417⟩,⟨Z290,Z1659,Z2655,Z3764⟩,⟨Z570,(R u101 Z1895 101),Z2803,Z3922⟩,⟨Z903,Z2059,(R u57 Z3011 57),Z4022⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4151,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 Z1271 121),Z2401,Z3514⟩,⟨(R u1 Z408 1),(R u106 Z1752 106),Z2677,Z3825⟩,⟨Z651,(R u101 Z1938 101),Z2871,Z3941⟩,⟨Z946,(R Z2191 u44 44),(R u57 Z3118 57),Z4042⟩⟩,⟨⟨Z141,(R u28 Z1409 28),Z2541,Z3635⟩,⟨(R u106 Z489 106),Z1797,Z2694,Z3868⟩,⟨Z721,(R u101 Z1987 101),(R u57 Z2919 57),(R Z3963 u79 79)⟩,⟨(R Z1036 u92 92),(R u108 (R u106 Z2260 106) 108),(R (R Z3233 u31 31) u64 64),Z4089⟩⟩,⟨⟨Z177,(R u96 Z1540 96),Z2620,Z3703⟩,⟨Z517,(R Z1839 u44 44),Z2765,(R Z3897 u79 79)⟩,⟨Z814,Z2031,(R u121 Z2941 121),Z3989⟩,⟨(R u85 Z1105 85),Z2332,Z3319,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4113 u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1110 85),Z2345,Z3327⟩,⟨Z184,Z1545,Z2644,Z3722⟩,⟨(R Z533 u27 27),(R u108 Z1846 108),Z2770,Z3906⟩,⟨(R u96 Z822 96),Z2045,(R u57 Z2947 57),Z4001⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4139,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u96 Z1219 96),Z2385,Z3436⟩,⟨Z309,(R u101 (R u65 Z1692 65) 101),Z2660,Z3782⟩,⟨(R u28 Z582 28),Z1905,Z2814,Z3930⟩,⟨Z924,(R u121 (R u106 Z2093 106) 121),(R u121 (R u91 Z3040 91) 121),Z4028⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4156,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u28 Z1300 28),Z2435,Z3522⟩,⟨Z459,Z1761,Z2682,Z3830⟩,⟨Z684,(R u37 Z1960 37),(R Z2884 u64 64),Z3951⟩,⟨Z972,(R u108 Z2201 108),(R Z3179 u64 64),Z4047⟩⟩,⟨⟨Z157,Z1506,Z2573,Z3654⟩,⟨Z499,Z1811,Z2699,Z3877⟩,⟨(R Z749 u31 31),(R u101 Z2000 101),(R u57 Z2924 57),(R Z3971 u79 79)⟩,⟨(R u21 Z1045 21),(R u108 (R u106 Z2265 106) 108),Z3301,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4127,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1130 21),(R u106 Z2361 106),Z3339⟩,⟨Z189,(R u96 (R u95 Z1636 95) 96),Z2648,Z3756⟩,⟨Z547,Z1867,Z2790,Z3913⟩,⟨(R u21 (R u1 Z842 1) 21),Z2051,(R u57 Z2953 57),Z4009⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4144,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1224,Z2390,Z3458⟩,⟨Z400,Z1712,Z2664,Z3791⟩,⟨(R u108 Z600 108),(R u37 Z1910 37),Z2829,Z3934⟩,⟨Z929,(R u121 Z2109 121),(R u108 Z3095 108),Z4032⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4162,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2460 u44 44) u64 64),Z3564⟩,⟨Z470,Z1773,Z2687,Z3859⟩,⟨Z697,(R u37 Z1970 37),Z2907,Z3955⟩,⟨(R u28 Z991 28),(R u108 (R u106 Z2251 106) 108),(R Z3184 u64 64),Z4080⟩⟩,⟨⟨Z161,Z1518,(R Z2591 u122 122),Z3663⟩,⟨(R u106 Z503 106),Z1817,(R u37 (R u21 Z2720 21) 37),Z3882⟩,⟨Z781,Z2019,(R u57 Z2929 57),(R Z3976 u79 79)⟩,⟨Z1076,(R u37 Z2281 37),(R u96 Z3306 96),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4131,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1145 21),(R u106 Z2368 106),Z3359⟩,⟨Z285,(R u96 Z1646 96),Z2652,Z3761⟩,⟨(R Z560 u79 79),(R u101 Z1891 101),Z2797,Z3918⟩,⟨Z898,Z2056,(R u57 Z3001 57),Z4017⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4148,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1228 96),Z2395,Z3501⟩,⟨Z404,(R Z1734 u42 42),Z2674,Z3820⟩,⟨Z619,(R u101 Z1933 101),(R (R Z2858 u87 87) u127 127),Z3938⟩,⟨(R Z934 u81 81),(R u108 (R u106 Z2158 106) 108),(R u57 Z3111 57),Z4038⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4166 u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u95 (R u91 Z1384 91) 95),(R u57 Z2490 57),Z3613⟩,⟨(R Z481 u42 42),Z1785,Z2691,Z3863⟩,⟨Z718,Z1983,Z2911,Z3959⟩,⟨(R u28 Z1007 28),(R u108 Z2256 108),(R Z3209 u122 122),Z4086⟩⟩,⟨⟨Z173,(R u96 Z1537 96),Z2615,Z3670⟩,⟨Z512,Z1824,(R u101 (R u85 Z2746 85) 101),Z3886⟩,⟨Z790,Z2028,(R u121 Z2938 121),(R (R Z3980 u79 79) u127 127)⟩,⟨(R u21 Z1081 21),(R u101 Z2322 101),(R Z3311 u127 127),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4135,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1195,(R u106 Z2374 106),Z3422⟩,⟨(R Z296 u69 69),(R u37 (R u1 Z1666 1) 37),Z2656,Z3775⟩,⟨(R u28 Z571 28),(R u101 Z1896 101),Z2806,Z3923⟩,⟨Z920,Z2064,(R u57 Z3013 57),Z4024⟩⟩,⟨⟨⟨Z88,Z4152,Z88,Z88⟩,(R u121 (R u91 Z1277 91) 121),Z2402,Z3515⟩,⟨(R u65 Z434 65),(R u106 Z1753 106),Z2678,Z3826⟩,⟨(R (R (R Z668 u69 69) u79 79) u93 93),(R u101 Z1939 101),Z2872,Z3943⟩,⟨(R Z957 u27 27),(R Z2192 u44 44),(R u121 Z3137 121),Z4043⟩⟩,⟨⟨Z148,(R u28 Z1410 28),Z2562,Z3641⟩,⟨(R u106 Z492 106),Z1798,Z2695,Z3873⟩,⟨Z722,(R u101 Z1988 101),(R u57 Z2920 57),(R Z3964 u79 79)⟩,⟨(R Z1037 u92 92),(R u108 (R u106 Z2261 106) 108),(R (R Z3234 u31 31) u64 64),Z4090⟩⟩,⟨⟨Z178,(R u96 Z1541 96),Z2630,Z3716⟩,⟨Z519,(R Z1840 u44 44),Z2766,Z3898⟩,⟨(R u96 Z815 96),Z2034,(R u121 Z2942 121),Z3990⟩,⟨(R u85 Z1106 85),Z2333,Z3321,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4124,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1111 85),Z2349,Z3328⟩,⟨Z185,Z1546,Z2645,Z3724⟩,⟨(R u91 Z541 91),Z1851,Z2771,Z3908⟩,⟨(R u96 Z823 96),Z2046,(R u57 Z2948 57),Z4003⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4140 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1221,Z2387,Z3437⟩,⟨Z333,(R u101 (R u65 Z1698 65) 101),Z2661,Z3784⟩,⟨(R Z587 u44 44),(R u37 Z1906 37),Z2815,Z3931⟩,⟨Z925,(R u121 (R u106 Z2096 106) 121),(R u121 (R u91 Z3041 91) 121),Z4029⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4157,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1313,(R (R Z2456 u44 44) u64 64),Z3524⟩,⟨Z460,Z1765,Z2683,Z3835⟩,⟨Z687,(R u37 Z1961 37),(R Z2885 u64 64),Z3952⟩,⟨(R u91 Z982 91),(R u108 Z2205 108),(R Z3180 u64 64),Z4048⟩⟩,⟨⟨Z158,Z1507,Z2583,Z3656⟩,⟨(R u106 Z500 106),Z1813,Z2700,Z3878⟩,⟨Z777,Z2011,(R u57 Z2925 57),(R Z3972 u79 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u108 Z2274 108),(R u96 Z3303 96),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4128,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1132 21),(R u106 Z2362 106),Z3341⟩,⟨Z190,(R u96 (R u95 Z1640 95) 96),Z2649,Z3758⟩,⟨(R u91 Z548 91),(R u37 (R Z1888 u5 5) 37),Z2791,Z3914⟩,⟨(R u21 (R u1 Z847 1) 21),Z2052,(R u57 Z2955 57),Z4011⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4145,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u96 Z1225 96),Z2391,Z3463⟩,⟨Z401,Z1724,Z2665,Z3810⟩,⟨(R u108 Z604 108),(R u37 Z1911 37),Z2830,Z3935⟩,⟨(R Z930 u81 81),(R u108 (R u106 Z2147 106) 108),(R (R Z3100 u92 92) u122 122),(R Z4033 u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4163,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2461 u44 44) u64 64),Z3570⟩,⟨Z471,Z1774,Z2688,Z3860⟩,⟨Z701,(R u37 Z1971 37),Z2908,Z3956⟩,⟨(R u28 Z994 28),(R u108 (R u106 Z2252 106) 108),(R Z3205 u122 122),Z4083⟩⟩,⟨⟨Z162,Z1519,(R Z2593 u122 122),Z3665⟩,⟨(R u106 Z504 106),Z1818,(R u101 (R u85 Z2736 85) 101),Z3883⟩,⟨Z784,Z2022,(R u121 Z2935 121),(R Z3977 u79 79)⟩,⟨(R u21 Z1077 21),Z2299,(R u96 Z3308 96),(R Z4101 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4132 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,Z2371,Z3412⟩,⟨Z287,(R u96 Z1648 96),Z2653,Z3762⟩,⟨Z565,(R u101 Z1892 101),Z2799,(R Z3919 u79 79)⟩,⟨Z899,Z2057,(R u57 Z3002 57),Z4020⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4149,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u57 Z1242 57),Z2398,Z3505⟩,⟨Z405,(R Z1737 u42 42),Z2675,Z3823⟩,⟨Z621,(R u101 Z1934 101),Z2859,(R Z3939 u127 127)⟩,⟨Z936,(R (R u106 Z2168 106) u122 122),(R u57 Z3112 57),Z4040⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4167 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R u91 Z1391 91) u92 92),(R u121 Z2516 121),Z3620⟩,⟨(R Z484 u42 42),Z1787,Z2692,Z3864⟩,⟨Z719,(R u101 Z1985 101),(R u57 Z2915 57),(R Z3960 u127 127)⟩,⟨Z1012,(R u108 Z2258 108),(R Z3210 u122 122),Z4087⟩⟩,⟨⟨Z174,(R u96 Z1538 96),Z2616,Z3680⟩,⟨Z513,Z1825,Z2753,Z3895⟩,⟨Z792,Z2029,(R u121 Z2939 121),Z3981⟩,⟨(R u21 Z1085 21),Z2325,Z3317,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4136,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1198,Z2379,Z3432⟩,⟨Z300,(R u37 (R u1 Z1672 1) 37),Z2657,Z3776⟩,⟨(R u28 Z573 28),(R u101 Z1898 101),Z2811,Z3926⟩,⟨Z921,(R u57 Z2076 57),(R u121 Z3027 121),Z4025⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4153 u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1288,(R (R Z2431 u79 79) u127 127),Z3517⟩,⟨(R u65 Z437 65),Z1754,Z2679,Z3827⟩,⟨(R (R (R Z670 u69 69) u79 79) u93 93),(R u101 Z1941 101),Z2875,Z3944⟩,⟨(R Z962 u27 27),(R Z2193 u44 44),(R (R Z3155 u93 93) u127 127),Z4044⟩⟩,⟨⟨Z150,(R u28 Z1414 28),Z2563,Z3642⟩,⟨(R u106 Z495 106),Z1799,Z2696,Z3874⟩,⟨Z723,(R u101 Z1996 101),(R u57 Z2921 57),(R Z3967 u79 79)⟩,⟨(R Z1039 u92 92),(R u108 (R u106 Z2262 106) 108),(R (R Z3235 u31 31) u64 64),Z4092⟩⟩,⟨⟨Z179,(R u96 Z1542 96),Z2636,Z3718⟩,⟨Z521,(R Z1842 u44 44),Z2767,Z3900⟩,⟨(R u96 Z817 96),Z2042,(R u121 Z2943 121),Z3993⟩,⟨(R u85 Z1107 85),Z2339,Z3322,Z4110⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
