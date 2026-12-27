import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2742937 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 131954818023496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 35737416622121) (lf 15101305037) (lf 8121098305)) (node (lf 6493974569610265067656) (lf 12685107379) (lf 108203214782563847118798918) (lf 3293509)) (node (lf 51129237069845) (lf 47833655336967) (lf 139104396091621) (lf 138548129792016)) (node (lf 56627600613383) (lf 53331750395977) (lf 7852564533) (lf 12080119860))) (node (node (node (lf 13221568645) (lf 15772418144) (lf 13221568645) (lf 13221568645)) (lf 1466419) (lf 69825498701855) (lf 3244303)) (node (lf 3557007381) (lf 35738221912093) (lf 57731273498665) (lf 3539287)) (node (lf 2214846493) (lf 12101532526851584983048) (lf 140203907735783) (lf 139648446742556)) (node (lf 26940786663461) (lf 1728595) (lf 17114783927) (lf 109963377180726))) (node (node (node (lf 13355786375) (lf 138553901154406) (lf 13355786375) (lf 13355786375)) (lf 11363716799950764670996) (lf 140202699579551) (lf 3309863)) (node (lf 5838725143) (lf 17114292383) (lf 132506789404901) (lf 3178861)) (node (lf 123705863954577) (lf 1925339) (lf 132507057660081) (lf 138549069316126)) (node (lf 8560118009301034107016) (lf 12618104422856248672326) (lf 2072701) (lf 15435874368))) (node (node (lf 900812294115631238) (lf 1396180759362191382) (lf 1053968771944571074) (lf 3473717)) (node (lf 1261025489326342152) (lf 1630403) (lf 132506789159081) (lf 3539321)) (node (lf 88253503491431971867082756) (lf 5436465223) (lf 2056439) (lf 98967321215016)) (node (lf 12684992677) (lf 136354475983048) (lf 8523849849) (lf 15436636262)))) (node (node (node (node (lf 1204359) (lf 123159664394326) (lf 1204359) (lf 1204359)) (lf 62126769446953) (lf 123709890863261) (lf 3195139)) (node (lf 7674638256168252833928) (lf 1532059) (lf 127008828350631) (lf 3457353)) (node (lf 103914654638229) (lf 127008023109831) (lf 139104396091565) (lf 92369446043676)) (node (lf 88859811084653856798556166) (lf 132505178595529) (lf 8121147447) (lf 117659824472116))) (node (node (node (lf 13221798021) (lf 139653010145376) (lf 13221798021) (lf 13221798021)) (lf 3959873587) (lf 52232641437727) (lf 3408153)) (node (lf 99516339626131) (lf 68723570810909) (lf 66527500754985) (lf 3514795)) (node (lf 4362346527) (lf 14027399367) (lf 140203907735727) (lf 100066161770526)) (node (lf 10920940892388331913224) (lf 1761491) (lf 2039929) (lf 126456051843126))) (node (node (node (lf 1122313) (lf 16644923512) (lf 1122313) (lf 1122313)) (lf 101716973625493) (lf 1843297) (lf 3457321)) (node (lf 30238650327059) (lf 17114194079) (lf 136905372803303) (lf 3285391)) (node (lf 303139) (lf 7315497029) (lf 1085498367650955440) (lf 12214255651)) (node (lf 1925293) (lf 12618104422856248573974) (lf 139104127525053) (lf 16643981376))) (node (node (lf 774704907479523460) (lf 12416639127) (lf 107598678058756990325784612) (lf 3408183)) (node (lf 153933775536136) (lf 55530505183301) (lf 9150634525732254580904) (lf 3383707)) (node (lf 99517145063557) (lf 5302181903) (lf 2056419) (lf 13087604776)) (node (lf 1433647) (lf 14967070931) (lf 8523817057) (lf 16643981379)))) (node (node (node (node (lf 1089541) (lf 15772336214) (lf 1089541) (lf 1089541)) (lf 132503030849705) (lf 16980353181) (lf 3293443)) (node (lf 12013707411) (lf 1548349) (lf 8781695141208057757862) (lf 3195211)) (node (lf 8117414157133615939724) (lf 7896134315035445444742) (lf 130307497500845) (lf 109961632350236)) (node (lf 127005338443943) (lf 132506252353741) (lf 7986798647) (lf 15772057652))) (node (node (node (lf 4764803079) (lf 131956697071716) (lf 4764803079) (lf 4764803079)) (lf 12148170899) (lf 140202833862871) (lf 3522841)) (node (lf 10537312389) (lf 103915996946589) (lf 62129454227497) (lf 3457381)) (node (lf 4362346525) (lf 12175328519692063703106) (lf 8855513644349823500462) (lf 109961766567966)) (node (lf 101716168335497) (lf 1810643) (lf 8255135803) (lf 138550679928886))) (node (node (node (lf 2751537157) (lf 17047576702) (lf 2751537157) (lf 2751537157)) (lf 828761849185206420) (lf 123710025212065) (lf 3244331)) (node (lf 47832446984199) (lf 4362575905) (lf 136904835915945) (lf 3539315)) (node (lf 1351717) (lf 15906513101) (lf 958547) (lf 15033172003)) (node (lf 128655344124076) (lf 1843415) (lf 1139548160517701820) (lf 13423370312))) (node (node (lf 96216999387271) (lf 101717107974313) (lf 130307766132901) (lf 3375425)) (node (lf 50029859676187) (lf 15369576645) (lf 876643) (lf 98965710602256)) (node (lf 810742502202318980) (lf 14966972615) (lf 1859763) (lf 125355600674856)) (node (lf 7449468943) (lf 1810525) (lf 8523620417) (lf 17046683715)))) (node (node (node (node (lf 4630683653) (lf 139652339056726) (lf 4630683653) (lf 4630683653)) (lf 132503030833297) (lf 53332690034775) (lf 3514795)) (node (lf 1946329107) (lf 68723570860085) (lf 1908841) (lf 3359063)) (node (lf 10551960966121102950414) (lf 44535120453641) (lf 1957999) (lf 126454307012636)) (node (lf 127005875364007) (lf 132505178546321) (lf 16712130775) (lf 139650057355316))) (node (node (node (lf 4764917767) (lf 15435915366) (lf 4764917767) (lf 4764917767)) (lf 11363464594523139899412) (lf 140202699612375) (lf 3522847)) (node (lf 1237015) (lf 851282596235411612) (lf 66528037642313) (lf 3408231)) (node (lf 6509830161) (lf 1695939) (lf 7584210993) (lf 10604077086)) (node (lf 8560118009301034123428) (lf 1613973) (lf 17114816731) (lf 13422362688))) (node (node (node (lf 40134926016521) (lf 138555109113976) (lf 40134926016521) (lf 40134926016521)) (lf 1396146124410372118) (lf 1013431976714698912) (lf 3211569)) (node (lf 118209782145159) (lf 581699) (lf 132506789388457) (lf 3424633)) (node (lf 55528894308389) (lf 15906611405) (lf 811091) (lf 16107044899)) (node (lf 7315267629) (lf 1843401) (lf 140204578824415) (lf 15033983072))) (node (node (lf 113811198828687) (lf 101717040857256) (lf 1044961022799544484) (lf 3522881)) (node (lf 837756402579759250) (lf 8412634141899923931268) (lf 2056427) (lf 109960827043856)) (node (lf 30239724216359) (lf 14966972559) (lf 8121131109) (lf 136350717116456)) (node (lf 16040452263) (lf 123709890977949) (lf 8389533793) (lf 125357748158536))))) (node (node (node (node (node (lf 1106053) (lf 136352864600136) (lf 1106053) (lf 1106053)) (lf 35737416605737) (lf 16980386013) (lf 8120967233)) (node (lf 7674638247921714299016) (lf 12685107355) (lf 108203214782563847118798886) (lf 3342661)) (node (lf 103914654638235) (lf 56630687883271) (lf 132507057823949) (lf 139647641436176)) (node (lf 56628540203047) (lf 62128917192777) (lf 2023543) (lf 12080144436))) (node (node (node (lf 11074117765) (lf 131956428636256) (lf 11074117765) (lf 11074117765)) (lf 3691421747) (lf 69825364451415) (lf 3293455)) (node (lf 3556941829) (lf 68723839311901) (lf 66528037642343) (lf 3318163)) (node (lf 35736342749213) (lf 12101532530700077023240) (lf 132507192058063) (lf 10603487262)) (node (lf 10920940892388331929636) (lf 6107619411) (lf 16577781975) (lf 117659958689846))) (node (node (node (lf 11208351879) (lf 139653412798566) (lf 11208351879) (lf 11208351879)) (lf 101716973740181) (lf 140202699514015) (lf 3375401)) (node (lf 3691175943) (lf 12282355871) (lf 136904835916005) (lf 3195245)) (node (lf 123705863938193) (lf 1053962173398220994) (lf 1085498367919587536) (lf 139648580960286)) (node (lf 10994736881380318609442) (lf 12617996332616565440534) (lf 139105067180253) (lf 876608))) (node (node (lf 900812294115631236) (lf 11437512780695877238806) (lf 1876069) (lf 3506485)) (node (lf 153933775552532) (lf 1728707) (lf 136904835670185) (lf 3187075)) (node (lf 88255274378863047984037892) (lf 6376005711) (lf 2023651) (lf 100066832859176)) (node (lf 11611185293) (lf 1794139) (lf 8523849825) (lf 1925187)))) (node (node (node (node (lf 1597575) (lf 125358687682646) (lf 1597575) (lf 1597575)) (lf 91882494582086001678942224) (lf 139103322218653) (lf 3227907)) (node (lf 1543675923) (lf 2056379) (lf 131407143297191) (lf 3490121)) (node (lf 103914386137229) (lf 127007486173319) (lf 132507057627309) (lf 100066027552796)) (node (lf 88859811120685952352403462) (lf 132506252353743) (lf 8523800663) (lf 123157382692916))) (node (node (node (lf 1105927) (lf 126459138850916) (lf 1105927) (lf 1105927)) (lf 3691405331) (lf 69825364418591) (lf 3424537)) (node (lf 10537312403) (lf 103916399665309) (lf 57731273269289) (lf 3539297)) (node (lf 6509830175) (lf 14027399365) (lf 132507191861423) (lf 10603724830)) (node (lf 97318121824421) (lf 1794259) (lf 1693419988264583272) (lf 15772074038))) (node (node (node (lf 22541129293831) (lf 16912449643) (lf 22541129293831) (lf 22541129293831)) (lf 103915996881045) (lf 6510338129) (lf 3506473)) (node (lf 47832446984211) (lf 102266796621982) (lf 132506789404873) (lf 3309935)) (node (lf 319523) (lf 7315628109) (lf 1085497268139327664) (lf 524323)) (node (lf 1532079) (lf 14967038163) (lf 139105000063196) (lf 16912449600))) (node (node (lf 918828892453707908) (lf 12282388647) (lf 107598678076773038304034852) (lf 3473719)) (node (lf 1269787) (lf 55530236715013) (lf 1925227) (lf 3244417)) (node (lf 125906229469349) (lf 14027448519) (lf 2056403) (lf 109962437656616)) (node (lf 3288719399) (lf 14967070875) (lf 8523817025) (lf 16644595832)))) (node (node (node (node (lf 1409359877) (lf 131955757547606) (lf 1409359877) (lf 1409359877)) (lf 132503030849681) (lf 139103053652125) (lf 3326211)) (node (lf 14161191059) (lf 35738222026805) (lf 9076843046387410583718) (lf 3244363)) (node (lf 8117414157133615890572) (lf 8486466154191170060422) (lf 8855504637150434525356) (lf 117658213859356)) (node (lf 100616656707719) (lf 123709085556881) (lf 7986667575) (lf 131953475846196))) (node (node (node (lf 2617368583) (lf 136354743648356) (lf 2617368583) (lf 2617368583)) (lf 12282388627) (lf 140202833862863) (lf 3359007)) (node (lf 12147990677) (lf 139100905971885) (lf 66527500738633) (lf 3506533)) (node (lf 6509830173) (lf 1695949) (lf 9372026984762365821102) (lf 117658348077086)) (node (lf 101716705222821) (lf 14161584277) (lf 17114833147) (lf 139650191573046))) (node (node (node (lf 4899020805) (lf 136355548954736) (lf 4899020805) (lf 4899020805)) (lf 846776247694688404) (lf 15101321425) (lf 3309867)) (node (lf 100615985488019) (lf 4362477601) (lf 128108608430249) (lf 3252619)) (node (lf 29140078370853) (lf 14832738501) (lf 958515) (lf 15301640227)) (node (lf 1417261) (lf 1761481) (lf 139104060407996) (lf 14362001475))) (node (node (lf 113809185431687) (lf 136901614297269) (lf 130307497435301) (lf 3408193)) (node (lf 87421711769747) (lf 125907571875973) (lf 1941739) (lf 100065222246416)) (node (lf 1026915284316102788) (lf 16040714439) (lf 1728691) (lf 126455112319016)) (node (lf 11879702695) (lf 53332555816989) (lf 8389599345) (lf 17047249022)))) (node (node (node (node (lf 4630814725) (lf 125359358771296) (lf 4630814725) (lf 4630814725)) (lf 132503030800529) (lf 53332690001999) (lf 3547567)) (node (lf 3556941843) (lf 35738221977645) (lf 62129454243941) (lf 3408215)) (node (lf 10805829787) (lf 57729259986953) (lf 62129856897071) (lf 131951865233436)) (node (lf 127005875298439) (lf 132506252353681) (lf 16712130743) (lf 12214337590))) (node (node (node (lf 4765048839) (lf 15772467302) (lf 4765048839) (lf 4765048839)) (lf 11363716799950764785700) (lf 140202699612319) (lf 3178789)) (node (lf 3691175955) (lf 1135011022429847708) (lf 66528037642281) (lf 3457383)) (node (lf 6510092321) (lf 1794255) (lf 132507192107217) (lf 15771877406)) (node (lf 8560081976655523119240) (lf 14832672917) (lf 17114816699) (lf 14362001472))) (node (node (node (lf 4899282953) (lf 139654620758136) (lf 4899282953) (lf 4899282953)) (lf 1396180759362289702) (lf 1859683) (lf 3309873)) (node (lf 963857191810515078) (lf 680003) (lf 136904835899561) (lf 3449251)) (node (lf 55528088969221) (lf 15906480269) (lf 811059) (lf 16643981347)) (node (lf 11879686309) (lf 2040033) (lf 17114816751) (lf 15301640259))) (node (node (lf 1187857) (lf 136351858475188) (lf 1062975421309026468) (lf 3547567)) (node (lf 981886983952629915) (lf 1630279) (lf 1941613) (lf 117657408552976)) (node (lf 56628003282983) (lf 8781650092566125265038) (lf 8121131061) (lf 138549740404776)) (node (lf 1433743) (lf 16980353243) (lf 8389533761) (lf 126457259802696))))) (node (node (node (node (node (lf 1204357) (lf 138551887888456) (lf 1204357) (lf 1204357)) (lf 62126769446957) (lf 15101304989) (lf 7584096321)) (node (lf 7674638256168252850316) (lf 16845873339) (lf 108203214755541699262988326) (lf 3375433)) (node (lf 103914386186389) (lf 127007486189767) (lf 132507057823917) (lf 86871887822876)) (node (lf 56628540137479) (lf 53331750363153) (lf 8121147495) (lf 13087703092))) (node (node (node (lf 13221601413) (lf 136354475212896) (lf 13221601413) (lf 13221601413)) (lf 3959857203) (lf 52232909938719) (lf 3277077)) (node (lf 29139004465157) (lf 33538661785629) (lf 62129454243913) (lf 3375457)) (node (lf 53328528793629) (lf 12101532530700077006856) (lf 132507192058031) (lf 92369580261406)) (node (lf 10920940888539839889416) (lf 5839151123) (lf 16577781943) (lf 123157516910646))) (node (node (node (lf 13356032135) (lf 16108052592) (lf 13356032135) (lf 13356032135)) (lf 103916265447589) (lf 8265145767599913156766) (lf 3408169)) (node (lf 5838659591) (lf 17114259631) (lf 128108608659657) (lf 3211631)) (node (lf 88521290514576) (lf 1679437) (lf 1085498367919587504) (lf 11274616867)) (node (lf 1433773) (lf 12618104422856248672278) (lf 139105067180221) (lf 1925184))) (node (node (lf 95118293082253) (lf 12416639155) (lf 107598678076773038304280644) (lf 3522869)) (node (lf 153933104447496) (lf 1859779) (lf 9150666052579048063176) (lf 3219847)) (node (lf 99517413531813) (lf 7449747535) (lf 2023635) (lf 11274813480)) (node (lf 15906218149) (lf 6376087635) (lf 8523849793) (lf 16107044931)))) (node (node (node (node (lf 1597587) (lf 126458199326806) (lf 1597587) (lf 1597587)) (lf 91882494649641645491191824) (lf 16980353229) (lf 3252619)) (node (lf 1812111379) (lf 12550824091) (lf 9076870068535266394310) (lf 3539273)) (node (lf 6936696433977169445004) (lf 127008023044231) (lf 139104127590605) (lf 10469507100)) (node (lf 100617059377319) (lf 123709085573265) (lf 8523800631) (lf 125356405981236))) (node (node (node (lf 1543577607) (lf 15301697636) (lf 1543577607) (lf 1543577607)) (lf 12282405043) (lf 140202833862875) (lf 3473689)) (node (lf 12147925139) (lf 139100906021045) (lf 66528037642341) (lf 3375461)) (node (lf 53330676293663) (lf 15638012101) (lf 140203773452495) (lf 10603749406)) (node (lf 101716705222823) (lf 1728659) (lf 16712130745) (lf 131953610063926))) (node (node (node (lf 2751537159) (lf 16913358972) (lf 2751537159) (lf 2751537159)) (lf 846777897163571364) (lf 12986944728738600452128) (lf 3522857)) (node (lf 47830836371463) (lf 139650460401822) (lf 132506789404841) (lf 3342703)) (node (lf 417827) (lf 14027432133) (lf 974965) (lf 13422362659)) (node (lf 1925295) (lf 14967038151) (lf 139105000063164) (lf 17046683712))) (node (node (lf 1171471) (lf 12282290327) (lf 130307766132963) (lf 3506487)) (node (lf 17044376608787) (lf 11953832472922519257092) (lf 893035) (lf 85771570872336)) (node (lf 125906229502117) (lf 14966989007) (lf 2056371) (lf 117659019165736)) (node (lf 7449485359) (lf 16846119067) (lf 8523751521) (lf 16912449603)))) (node (node (node (node (lf 4630585349) (lf 136353804124246) (lf 4630585349) (lf 4630585349)) (lf 97318390276241) (lf 9298167940976811278492) (lf 3350935)) (node (lf 7748434236364146507923) (lf 35738222026781) (lf 9076870068535266164902) (lf 3293515)) (node (lf 1302559) (lf 1646665) (lf 9298240007368015970476) (lf 123155772080156)) (node (lf 127005875314855) (lf 132505178579089) (lf 17114800375) (lf 136351522422836))) (node (node (node (lf 4764852231) (lf 138553766936676) (lf 4764852231) (lf 4764852231)) (lf 837769598330101906) (lf 123710025097375) (lf 3408159)) (node (lf 12147925125) (lf 139100905971869) (lf 66527500738601) (lf 3539301)) (node (lf 53330676293661) (lf 1679555) (lf 9372022478413690945710) (lf 123155906297886)) (node (lf 128105521160357) (lf 1810629) (lf 16980599003) (lf 548928))) (node (node (node (lf 2751602697) (lf 138554572243056) (lf 2751602697) (lf 2751602697)) (lf 846777897163456660) (lf 15101321377) (lf 3326251)) (node (lf 118209782145171) (lf 1441187618913386528) (lf 136905372803301) (lf 3375481)) (node (lf 55528357437477) (lf 15906480325) (lf 974931) (lf 15435874339)) (node (lf 3288703013) (lf 2040023) (lf 2089087) (lf 14362894422))) (node (node (lf 96217938927759) (lf 136901614297257) (lf 1062977070778040516) (lf 3440961)) (node (lf 120407194837147) (lf 15369609413) (lf 1958123) (lf 9664200720)) (node (lf 1026919682631049348) (lf 13893165199) (lf 1126035161941164210) (lf 15771959336)) (node (lf 1450159) (lf 15101305051) (lf 8389599329) (lf 117661166649416)))) (node (node (node (node (lf 9463472261) (lf 126458870415456) (lf 9463472261) (lf 9463472261)) (lf 797232803100295312) (lf 69825498701911) (lf 3383707)) (node (lf 29139004465171) (lf 35738221977629) (lf 66527500755045) (lf 3473751)) (node (lf 10671579279) (lf 12101532530700077023300) (lf 69826438291535) (lf 136349911810076)) (node (lf 819750800968704134) (lf 8265082710607389065360) (lf 17114783975) (lf 12214362166))) (node (node (node (lf 10134560903) (lf 131956831289446) (lf 10134560903) (lf 10134560903)) (lf 11363716799950764785684) (lf 140202699579599) (lf 3309861)) (node (lf 5838659603) (lf 12550856863) (lf 62129453998121) (lf 3506535)) (node (lf 88521357631633) (lf 1925327) (lf 132507057856721) (lf 131951999451166)) (node (lf 8560118005452542083208) (lf 120960373522580) (lf 16846119099) (lf 15033172032))) (node (node (node (lf 92918464454791) (lf 139654889193596) (lf 92918464454791) (lf 92918464454791)) (lf 1396180759362289686) (lf 6913040483) (lf 3375413)) (node (lf 963870386419851410) (lf 811075) (lf 136905372803273) (lf 3473785)) (node (lf 55528894341157) (lf 8707854109071898083468) (lf 679987) (lf 16912449571)) (node (lf 12685025453) (lf 2040009) (lf 17114816735) (lf 15302418532))) (node (node (lf 26939175854089) (lf 136351858475176) (lf 1062977070777794724) (lf 3178821)) (node (lf 1286173) (lf 47834058006599) (lf 68726792429645) (lf 123154966773776)) (node (lf 30239321546759) (lf 1712209) (lf 8389566565) (lf 139649252048936)) (node (lf 1958063) (lf 14832853149) (lf 8389402689) (lf 13422649416))))) (node (node (node (node (node (lf 1597573) (lf 139651399532616) (lf 1597573) (lf 1597573)) (lf 35737416572945) (lf 139103322218701) (lf 14167666970339759226976)) (node (lf 7674638256168252850312) (lf 1532083) (lf 128108608413863) (lf 3408201)) (node (lf 103914386186381) (lf 127007083520135) (lf 139104396091597) (lf 10469269532)) (node (lf 88858040197222780681601030) (lf 62127843385361) (lf 8121147479) (lf 109963242962996))) (node (node (node (lf 11074183301) (lf 138553498501216) (lf 11074183301) (lf 11074183301)) (lf 3557187603) (lf 69825364418639) (lf 3375385)) (node (lf 10182836931262867980292) (lf 68723570810925) (lf 66527500755017) (lf 3490145)) (node (lf 2214846481) (lf 13490512069) (lf 140203907735759) (lf 98966650126366)) (node (lf 10920940892388331929608) (lf 6107586579) (lf 16577650871) (lf 125356540198966))) (node (node (node (lf 7305658333200028598407) (lf 16643981419) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 103916265447573) (lf 9371950412022486253726) (lf 3424553)) (node (lf 5838921751) (lf 17114259615) (lf 128108608659625) (lf 3244399)) (node (lf 123156108132508) (lf 5436448837) (lf 1085498367919390896) (lf 12080021539)) (node (lf 1532077) (lf 12618104419007622332438) (lf 139105067049149) (lf 16107044928))) (node (node (lf 112710479126669) (lf 12416639143) (lf 107598678076773038304280612) (lf 3359031)) (node (lf 153933775552520) (lf 1613893) (lf 8855486620552901755048) (lf 3416479)) (node (lf 125905692598437) (lf 7449731143) (lf 2023603) (lf 11274838056)) (node (lf 15906349229) (lf 16846135515) (lf 8523817073) (lf 16107724912)))) (node (node (node (node (lf 106662426886276) (lf 14362173526) (lf 106662426886276) (lf 106662426886276)) (lf 97318524493969) (lf 14832738461) (lf 3260675)) (node (lf 10134659219) (lf 16845856923) (lf 9076870068535266394278) (lf 3162443)) (node (lf 8117288054694580748428) (lf 8486466157489772093634) (lf 139104127590573) (lf 13087506460)) (node (lf 96218610196615) (lf 132505178595473) (lf 7986798679) (lf 126455917625396))) (node (node (node (lf 2617319431) (lf 15772450916) (lf 2617319431) (lf 2617319431)) (lf 12550840499) (lf 123710025195679) (lf 3490073)) (node (lf 99516339626117) (lf 139100906021021) (lf 62129454227529) (lf 3391845)) (node (lf 2214830097) (lf 13490495625) (lf 140203773452463) (lf 13087522846)) (node (lf 128104984289447) (lf 14698569875) (lf 136905708339384) (lf 136351656640566))) (node (node (node (lf 4899020807) (lf 17046683755) (lf 4899020807) (lf 4899020807)) (lf 846777897163571348) (lf 15101321437) (lf 3162411)) (node (lf 47832447049751) (lf 4362575921) (lf 136904835915977) (lf 3482023)) (node (lf 811043) (lf 14832771277) (lf 958563) (lf 14362001443)) (node (lf 1925307) (lf 9076798001593970114710) (lf 139104999932092) (lf 13422362691))) (node (node (lf 9961593105863934074886) (lf 9076626847213796245654) (lf 130307766132933) (lf 3522871)) (node (lf 32437673631771) (lf 11953940561512599404548) (lf 909419) (lf 86871082516496)) (node (lf 125906229436549) (lf 16040730831) (lf 1859795) (lf 123156577386536)) (node (lf 7449468967) (lf 9224371956933029675162) (lf 8523751489) (lf 16913031292)))) (node (node (node (node (lf 2483200005) (lf 138552827412566) (lf 2483200005) (lf 2483200005)) (lf 132503030833321) (lf 1826911) (lf 3482023)) (node (lf 1220629) (lf 33539064504349) (lf 9076870067985174806694) (lf 3342667)) (node (lf 10551960966121102983190) (lf 40136939708425) (lf 9298226494919463764140) (lf 125354795368476)) (node (lf 127004935774343) (lf 132506252353737) (lf 16712130791) (lf 138550545711156))) (node (node (node (lf 2617434119) (lf 139653278580836) (lf 2617434119) (lf 2617434119)) (lf 1482805) (lf 140202833862815) (lf 3490079)) (node (lf 810733704834072708) (lf 139100905906333) (lf 57731139051561) (lf 3359079)) (node (lf 4362346513) (lf 1794253) (lf 1974385) (lf 126454441230366)) (node (lf 6789194545579406164104) (lf 1810581) (lf 16980598971) (lf 1597504))) (node (node (node (lf 4899086345) (lf 139654083887216) (lf 4899086345) (lf 4899086345)) (lf 1499191) (lf 123710025113761) (lf 3178801)) (node (lf 100615985488007) (lf 565315) (lf 132506789388489) (lf 3408249)) (node (lf 29139809902597) (lf 13758931085) (lf 974899) (lf 1925155)) (node (lf 4094042157) (lf 16711950551) (lf 8523735135) (lf 15033172035))) (node (node (lf 113810124972175) (lf 136901614280873) (lf 1062977070778040484) (lf 3506497)) (node (lf 120407060603027) (lf 15369543813) (lf 1925347) (lf 9664225296)) (node (lf 1368103) (lf 16040845519) (lf 8389599349) (lf 131952670539816)) (node (lf 1433767) (lf 139103322218715) (lf 8389599297) (lf 123158724870216)))) (node (node (node (node (lf 11074084997) (lf 15033262176) (lf 11074084997) (lf 11074084997)) (lf 1080961229026328744) (lf 53332690001951) (lf 3211535)) (node (lf 1946329093) (lf 68723839311925) (lf 57731273498697) (lf 3490135)) (node (lf 1318945) (lf 12101424440460528091144) (lf 110621361578709332567638062) (lf 138548935098396)) (node (lf 1384489) (lf 8855378520966094717072) (lf 17114783959) (lf 13087719478))) (node (node (node (lf 11208302727) (lf 136354877866086) (lf 11208302727) (lf 11208302727)) (lf 11363716796102272647188) (lf 122609976598687) (lf 3227943)) (node (lf 3691241495) (lf 17114292407) (lf 66527500509225) (lf 3539303)) (node (lf 123705863954589) (lf 1794243) (lf 132507057856689) (lf 136350046027806)) (node (lf 8560118009301034123400) (lf 1761367) (lf 9372081034554964132026) (lf 15301640256))) (node (node (lf 92918464454789) (lf 11437512780695877238806) (lf 15504023779) (lf 3391797)) (node (lf 963870386419851398) (lf 1614019) (lf 136905372803241) (lf 3506553)) (node (lf 55528894275589) (lf 1695823) (lf 111830139851395718072385586) (lf 17046683683)) (node (lf 15906250925) (lf 16711950537) (lf 1148555360443678942) (lf 15435874371))) (node (node (lf 44531361898505) (lf 1548475) (lf 1892455) (lf 3227973)) (node (lf 33537051025429) (lf 56630687899719) (lf 110016824881924623630434348) (lf 136349106503696)) (node (lf 56628540153895) (lf 53331750412361) (lf 8389566517) (lf 100067638165556)) (node (lf 1450033) (lf 139103053766813) (lf 8121098337) (lf 15772221512))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c7242fc2ff0781 0x5a412a48618822 0x1b9c3574863815e 0xf242aa83c28d5f) (w 0x189c30e86990787 0x107c2aac0e70793 0x219e20f83c290cb 0x97a434c6e90d31)) (q (w 0x1aec33684850ab6 0x1a7434f86170c32 0xbfc255817f0786 0x1ba433346178b26) (w 0x974435c6270c33 0x21be11180e310db 0xd0c03580730105 0x15942b585de80e7))) (q (q (w 0x21ce434862690e3 0x15741e24875878a 0x88c12e48778aae 0x172a43dc0cf10f3) (w 0x28411e487d8b66 0x21fe2ae8551053a 0x172a433c0c110cd 0x117424048818ac2)) (q (w 0x1e541ee87869107 0x221e1ee87b8910b 0x16cc2e748898f92 0x2236280887c9117) (w 0x1f34447c7c70f7e 0x1b9434848918f96 0x74230fc3310c3e 0x1b3c34e48938592)))) (q (q (q (w 0x186432e48958d76 0x1a9e35486a6912f 0xb1c3cd48998cee 0x16cc2e6489b8f9a) (w 0x227e24e881a913b 0x21f2450c16503a1 0x199c12d48a38a0e 0x229e111823e914b)) (q (w 0x8e612085530471 0x9062ca85991031 0x1a52454c5010ba5 0x70c19886530d46) (w 0x22ae056800e8d2b 0x22b628085290a89 0x19560e186150ca9 0x22be32f86e70dad))) (q (q (w 0x173a458c55b08d1 0x162c42d48b3856a 0x22de0ed81d0916b 0x3a45cc6e70cbd) (w 0x141c2e947eb8fd6 0x1aa433148bb8826 0x6542d28494917b 0x230615f81d0917f)) (q (w 0x16ba461c5950b5d 0x13ec2e948c584ee 0x1b6636d86d8918f 0x1ab4464c6e90d6d) (w 0x194e32981c29197 0x22ca466c4031115 0xd542a148cf8816 0xebc07b83ee91a3))))) (q (q (q (q (w 0x142410b854a81ef 0x1cbe397800e91a7 0x22aa46ac5a704dd 0x1b9c32248ab816a) (w 0x8ec0d188d78cbe 0x23660ac82090962 0x15d246dc2f108f1 0x16cc2ef45bd8b7a)) (q (w 0x237e0fb819c91bb 0x432886d30c15 0x238e15981d091c3 0x238a323c6db0c8d) (w 0x228412848e3855a 0x2396111823a9143 0xf02473c22d04a1 0x742474c58b083a))) (q (q (w 0x88c12d48eb845e 0xabc15b81d091db 0x184e30a861291df 0x74204ac2310129) (w 0x94412782bd03c2 0x1aa434f4615845a 0x68a478c66d0d3f 0x23d625888f382b2)) (q (w 0x15141b5850b0685 0x150a47bc2e10a92 0x20a47cc54903be 0x23c41e148fb80ca) (w 0x21ee2c9887a91fb 0xb2c47fc2870ae9 0x23e428b490183ee 0xfa448049038a86)))) (q (q (q (w 0xfa62ef8371088a 0x7dc1f485bb0595 0x24062fe87c687d3 0x7442d781ad11ee) (w 0x1140ce84f90b72 0x241e1ee8310920b 0xb0448285df06e2 0x112417081f707d2)) (q (w 0x6721f4c3bf008a 0x16ba482c1f3035a 0x121c2cb83e904ce 0xfa62fc84890916) (w 0x7cc484c5bb03a1 0xdc42a488f90bbe 0x204c1ee831106d6 0x17e41f483d51022))) (q (q (w 0x121c022859705c2 0x23c412f43e98916 0x31c11183c31217 0x243e2c5841d121b) (w 0x1a2a432c0c110c9 0x17f43e6468b8d52 0x186c31849118bc6 0xfa61f489108c63)) (q (w 0x182e306860b0001 0x145a306c61d1149 0x145e2a2854906a2 0x1522452c4b70641) (w 0x16c452491186fa 0x244e116824c914b 0x19ba326c61b0c99 0x8c4007466f8c36)))))) (q (q (q (q (q (w 0x218e1278863122b 0x199248bc19103a1 0x23840e1461b8c36 0x194632881c28ccb) (w 0xcc2470c05b0641 0xaac0e846938d26 0x9dc43182ab8562 0x93c0b4891490c7)) (q (w 0xa14450491584aa 0xfba450c4f90ada 0x16e421d891981ea 0x197c37386289237) (w 0x1a1a373c0e90cbf 0x82447a491d8d5e 0x247e013824e91eb 0x1a22490c1e1049d))) (q (q (w 0x248e31686898d9e 0x11da492c2731225 0x4cc38649278a1e 0x21ac07349298276) (w 0x1926367864890d7 0x242c1e3492b8c5a 0x164c06382231217 0x242627c8908925b)) (q (w 0x2192431c8630339 0x1b6c31548658256 0x25c071462b8cea 0x24be2c982608db7) (w 0x966130855704b1 0x241a130c0c10e51 0x8fa483c3d505c2 0x1f1a498c0e90cbe)))) (q (q (q (w 0x28438d49338bda 0x24de133819c926b 0x121c2cb85af008a 0xdac188493983ee) (w 0x24ee170854907ba 0x243446e841d10ad 0x1e4c188859306e2 0xbec17083dd0f5a)) (q (w 0x1f3249ec3bf1276 0xdc446e85ed0c0a 0xf741df82e10622 0x65413b81ad127a) (w 0x122c02281771272 0x24e624385970b5e 0xf5449ec6050f75 0x24ec409493f9272))) (q (q (w 0x1140d6893f07aa 0x121c2cb85af0916 0x1140fb89371272 0x24de24385970b5e) (w 0x243218fc2e7063d 0x84007490d8b26 0x7042b98231077a 0x24540b281dd04a2)) (q (w 0xeb400740219156 0x22ac128857502d2 0x218c20a802111d6 0xc44199833b067a) (w 0x245445083d507ba 0x165c0ca819104ee 0x1144558489090e 0x157412f402185c2))))) (q (q (q (q (w 0xbdc23c4489878e 0x199c34c848890c7 0x9cc2d746998b26 0x840fb819d1143) (w 0x121c02284490b2e 0x15441e34021926e 0x245605180e891d7 0x24e60ac84b70349)) (q (w 0x187630e866704bd 0x243e40b890f0f61 0x22f631788bd0479 0x16c2aa493b8a9a) (w 0x250649180e6927f 0x2124a1c0c10e61 0x16c49c49458432 0xeb41198574928f))) (q (q (w 0x15c47d87008467 0x4ec43f80e70e3e 0x189c32e81b10f96 0x7dc37481d1033a) (w 0x24b42ef86990b76 0x1ec4482885d018e 0x99c40b8177121e 0xfa42d78797100a)) (q (w 0xdac1ba8309060a 0xbec2cb833d06e2 0x24dc2458487008a 0x8602289070042) (w 0x199c0d8c6e90c85 0xfa62c9890a86eb 0xa36147828d0ae9 0x241a147c1e10575)))) (q (q (q (w 0x11446f466786e2 0x237e2fd87bc8d33 0xf6c41148fb87b6 0x243e1ed88269217) (w 0x23dc49bc90b11f6 0x13e42dc85b31212 0x225e44b823c9293 0x24144a486670bbd)) (q (w 0x8434c8191008a 0x122e2cb84870916 0x122a333c5fb1045 0x121c2cb85af04ce) (w 0x122e1ed8828890f 0x119a243c021090e 0x252611f86998ab6 0x252e2a483510a89))) (q (q (w 0x253625e805b034d 0x253e17f842b0785 0x25461e385590901 0x253c4a9c87301c1) (w 0x255e03a808692ab 0x16ba4acc3d91005 0x25762cb895b8992 0x36e002800301b5)) (q (w 0x24924afc0650225 0x205248fc22d123e 0x1be24b0c3db07a2 0x1caa37cc05b00aa) (w 0x1eba44dc0c11136 0x5cc126496387b6 0x14ca4b2c1c7045e 0x2474190496786e6))))))) (q (q (q (q (q (q (w 0x25a62ac8484923b 0x123a455c2e11155 0x1374422496b88be 0x1aa4359496d8ffe) (w 0x25be34e83c08d67 0x1ada35dc6cf0d75 0xbec24b41b18362 0x1ac636786b08d6f)) (q (w 0x944127827f051d 0x1b3e4b483c6851f 0x25c61e188690da9 0x1fea4b9c4030ba5) (w 0x17324bac4bf0952 0xbfc40049778a02 0x7d445b49799026 0x25ee2b8824c916f))) (q (q (w 0x9424bec57104a1 0x184c000497f8462 0x260602c83248c27 0x260e25d84b51061) (w 0x2302166c27f0599 0x5bc12848c1858a 0x8b40fb826e930b 0x262622e8482930f)) (q (w 0x1f1a166c9870599 0x248412845e78bce 0x19e633d86789243 0xbfc4c5c45d0909) (w 0x261c30a82cc931b 0x2632166c22d049e 0x1dc1bd498d8b1e 0x264616288e2931f)))) (q (q (q (w 0x202359c6b30c5d 0x37201fc03f0086 0x1232004c0df0012 0x19ec31c404388be) (w 0x37e2c388b481bb 0x16ac2fb84bf1009 0x17ac30088568c73 0x17dc30088548cf7)) (q (w 0x12fc25d8800916b 0x224e16088929327 0x172c4cac56908f5 0x266616081d0932f) (w 0x78e01181e302e5 0x14d22dfc4f90b7d 0x13d4298453589ea 0xc3e170830e8a63))) (q (q (w 0xc42230c2e508c1 0xb7c17c431185c2 0xc4e170831285f3 0x144a299c4f50a65) (w 0x13cc28a451389e6 0x22862cd88a08a2b 0x13fa4b3c4f512cd 0x52c0c344ff89da)) (q (w 0x62e0a5818a830f 0xbba0c4c14b0311 0x5240b042ef85ae 0x147e277851e82c3) (w 0x58a176c2d705d9 0x15ec45341638292 0x247e139891e914f 0x217a4c6c49f1319))))) (q (q (q (q (w 0x3044a7485f8b1e 0x24be067892e929f 0x226a47bc1c911ed 0x261c30a489b818e) (w 0x1ce00580728c2b 0x2308c6110001 0x183c00046098c12 0x70e32781c28003)) (q (w 0xcc2307c68f0661 0x1a5c198464f8d22 0x157e368855e8663 0x18ba319c6e90c65) (w 0x1aa431b462f8d52 0x70e37181c28c6f 0x1b0a307c6e30c1d 0x1b94304468f8dca))) (q (q (w 0x193e372864e8c13 0x19fa31fc6d30c7d 0x1b24000467f8da6 0x188e35186228003) (w 0x1842340c6a30d01 0xce400746118d46 0xb8e171800e8673 0x3a16fc2df001d)) (q (w 0xb9400742e185c2 0xcd619a800e85cb 0x3a19fc33f001d 0x1f7400746918ed2) (w 0x1a8e3e8800e8d2f 0x3a354c7b7001d 0x1fcc00746c38fde 0x1b463f3800e8d93)))) (q (q (q (w 0x3a369c7d5001d 0x1f8400746e38f3e 0x1ba63ec800e8dcb 0x3a3b4c785001d) (w 0x341a1400f8e1e 0x1e0038342801b 0x2362005c00b0685 0xc03943438b02)) (q (w 0x1c3e0ac894880e7 0x8ea235c15908d5 0x1c7a3c2c1591162 0x19923cfc29d053e) (w 0x55c3dbc227044a 0x1e123e8c239047a 0x1e162c088b90d5e 0x1c005800d0fd5))) (q (q (w 0x33c12e47d59092 0x1f762d284928fb3 0xe442a147e1832a 0x79c2e747e78a06) (w 0x93a3f9c5130fdf 0x15b42dd89210576 0x22be457823c8577 0x1a5246cc16b12fd)) (q (w 0x11a427681d90692 0xbfc3c7469588ce 0x14842a249498f0e 0x7f4165499b899a) (w 0xc04305499d91ba 0x267e1e283c3074a 0x20da4d0c16904a1 0x1fe24d1c8070966)))))) (q (q (q (q (q (w 0x21724d2c4ad0972 0x172a4d3c5f70bd6 0x15e441a47f38fe6 0x15ec3c649a98aee) (w 0x12cc3c649ab8af2 0x12cc40249ad8f0e 0x225c43d49af906a 0x65424748978446)) (q (w 0x26ce20885d29363 0x9324dac2e70779 0x259411789b7804e 0x26e634c825c92cb) (w 0x144a4ddc3830649 0x173c126835903ca 0x26f62b085670b9a 0x19960bd81810cc9))) (q (q (w 0x93c01381e502e5 0x174c2e7856d049a 0x8bc4b2824e937f 0x2ee05d860a92cb) (w 0x26224e0c09f01d1 0x105c2ef49c382fe 0x8ac12e49c58a32 0x272621c87d4938f)) (q (w 0x173a4e5c55d04b9 0x431249cd8b6e 0xd5e1ab806a8003 0x18961aa802905f1) (w 0x173a4e7c17f0909 0xfec3ea49d186b2 0x16cc44e85cf06b2 0x275604c861093a7)))) (q (q (q (w 0x17fc4ebc6050f91 0x2c00686a893b3 0x2c36449db800e 0x1d4a364c851000e) (w 0x27760a4814f08ce 0x39a05dc0c30175 0x2fc12e49df80b6 0x278e01282f893c3)) (q (w 0x13fa4f2c5091139 0x764276860f0d82 0x8340e186568d83 0x13fe0ec84fe841b) (w 0x195e17686130d05 0x22924f3c2d70032 0x119a4f4c2d905ae 0x405344f189e2))) (q (q (w 0xe601c84848003 0x29e39582c70f99 0x7b60f681eb1311 0x16ac23386b10db9) (w 0x27ae2bc858508ba 0x1b8201cc0370071 0x16ac07389ed8c62 0x27c6290854893df)) (q (w 0x6924f9c45d08c9 0x15b42e749f580b6 0x26442e749f784a6 0xb1c3a049f98b66) (w 0x27f61d483bc93f7 0xc8a4c5c5851315 0x13b427849ff80b6 0x13c61bf832289db))))) (q (q (q (q (w 0x3a2500c02905bd 0x79c4604a0380b6 0x28162d985cb0b9e 0x692503c50902e5) (w 0x2c34b4a09802e 0x6a234bc007001a 0x1b0a505c15b00a2 0x17a43e64a0d816a)) (q (w 0x3a449581a8941f 0x1f2c44587cc9423 0x276a509c5f50bd2 0x10e445189db8f8a) (w 0x167c29488dd087a 0x17a43e587cd11c6 0x1f1c3e28a130bea 0x1f2a451c9d90c06))) (q (q (w 0x2372509c6030bea 0x276c21e8a158a4e 0x285e20683fb0b3e 0x180c50987c70f9a) (w 0x228e45189d90bd2 0x1b762d586bb0db9 0x74250cc2b313c9 0xe3c0424a1b92ca)) (q (w 0x180c3dd4a1d80ee 0x238a451c8a3143f 0x288644588dd0a52 0x288e10082030ca5) (w 0x28962928199091d 0x34003800b0da5 0x17f43e44a279022 0x28644604a299146)))) (q (q (q (w 0x286a515c8591092 0xd3c2e54a1b91c6 0x7d43ea85070a8e 0x14a446e8439087a) (w 0x167c2d98a191436 0x28ac13e88591092 0x286c2f8885a9437 0x20540cf87c91452)) (q (w 0x228e4ec88a310a6 0xc824ecc5911385 0x10343ea4a1b85d6 0x28ae0bf81a49453) (w 0x1f52435c86b04b1 0xd9c2424a2d8b6a 0x164422e84a11386 0x7e40e8436782fe))) (q (q (w 0x15a42db8493091a 0x7e62e985cf0a12 0x228a4e1c5b70b99 0x1acc0744a2f87aa) (w 0x244c48f81728d67 0x149424a491f84e6 0x238c28485cc9463 0x17742ba4a3383a2)) (q (w 0x228426483cb08c2 0x15d22eec22d0b32 0x177427c84f70796 0x28021e5c22d0b32) (w 0x1c17c45998016 0x28d62f887b28bbb 0x177c51bc569091d 0x123251cc4c90a42)))))))) (q (q (q (q (q (q (q (w 0x8451dc5df0ad2 0x28e62648a390a42 0x96c51ec66f0d7d 0x15d428c82211312) (w 0x190a4c4c5910bbe 0x34364460d8c1a 0x2fc43546c990a2 0x29062fe8804947f)) (q (w 0x39a45dc2b51175 0x2002495c1a71256 0x2142521c7b90c0a 0x291627a84f90bbe) (w 0x2114006800b0da1 0x118627b8460948f 0x93a524c5e30f99 0x17f442a49b7936e))) (q (q (w 0x17e43e34a4b8c0a 0x293e52587cb149b 0x2272298c1fd0a61 0x18143d649d193a2) (w 0x187c0374a518f36 0xe141bf838107c6 0xbec1b88323088a 0x148420b84950232)) (q (w 0x18cc344880d1472 0x5dc0bf817902fa 0x39c43586270c5a 0x1f4c2248733017e) (w 0x165402d813b101e 0x864109899887c7 0x2864164821c8c3f 0x252c30f85fd102e)))) (q (q (q (w 0x1484221843b144e 0x1654408819f1472 0x12dc45087a307c6 0x149c4814a538f76) (w 0x295e2fe881694ab 0xec45104a59945e 0x21f24c4c5b31312 0x289c510c507081a)) (q (w 0x2624221843b14b7 0x2034230817f14b2 0x22843d183e314a6 0x1fd425b87bb1022) (w 0x28bc45185951016 0x2626302881287c7 0xf8e51787bb07c6 0x294e10980750109))) (q (q (w 0x28bc52bca570f75 0x247e4c8891e94b3 0x1ccc16482c11465 0x247c3d1817f147e) (w 0x203452c85b31432 0x4ec408819f0992 0x1eec3fa83e300b6 0x1eec4c488a3145e)) (q (w 0xaac12743e3945e 0x17c440c4a598166 0x28bc3dd83e314bb 0x17340f2892487c7) (w 0x247e2d98991123e 0x94a30fc61f0a91 0xf7445143bb8776 0x2fc39943e387c6))))) (q (q (q (q (w 0x26dc503824c9147 0x281e2b085670b9a 0x11921bac3750349 0x13f62be82e909fa) (w 0x1202517c35505f1 0x2fc08c4a5f8a3e 0x298e0c2825e94c3 0xd961b283610901)) (q (w 0x299602e805f0d51 0x962533c6c50a3d 0x121c2474a69817e 0x16542ea848d14d7) (w 0x29be23983bc94db 0x214043801d00d5 0x1ae28085ca803b 0x1dda042c4fb08c9))) (q (q (w 0x1dca256c771095a 0x26f2538c76b094e 0xeac1de49bd940e 0x25a64b4885e940f) (w 0x29ce282816d08ed 0x16ba53ac4b90eed 0x842474a778b2e 0x117c23b4021891a)) (q (w 0x29ee2fe877a94f3 0x11d253ec4d50b5d 0x151a53fc4c308be 0xbfc1e14a8186fa) (w 0x130c22f80209507 0x130c2d74a858b2e 0x3143094a878b2e 0x1a4c198899f017a)))) (q (q (q (w 0xf0c44a84809513 0x14044408a7c9517 0x2a3644a84849103 0x1de2547c5191501) (w 0x8c0404a9187aa 0x21a446489508047 0x1a16342832292a3 0x126e22e849b08cd)) (q (w 0x2a4e0a5814d04b5 0x1b5254ac0c7078d 0x8c45004a978c32 0x38a54cc255049e) (w 0x4ec0714a9b8142 0x2a6654c83bc953b 0x9dc073805b0ecd 0x2a861ed87d6953f))) (q (q (w 0x137c3ef89cf0ecd 0xc741c187e50992 0xb7416b82d90932 0x16aa551c6bb0d12) (w 0x2a9e4348aa58daa 0x1232554c39b08b1 0x16742968aab860a 0x167429085de955b)) (q (w 0x2ac6280889c955f 0x273a559c52d092d 0x2a524e7c2dd05b2 0x1b5c2d54ab5954e) (w 0x2ae620885d0956f 0x1f3c3e984b31569 0xb6c16c83d907a2 0x16cc4674ab58b12)))))) (q (q (q (q (q (w 0x172c28087e4919f 0x100c55a86010fb6 0x2aee1ea87d2956b 0x1e0a55ec66f10f5) (w 0x12ac4e74abf90f2 0x4ec3da49cf8b22 0x45c31b866c9583 0x11da561c0bf13c2)) (q (w 0x18143da4ac58a02 0x1f3c551896e958f 0x164c16d82d9099e 0x2afc5608a9e899f) (w 0x1a842d7866f0c62 0x107447480c7099e 0xb643e783db0fae 0x1f4c2cb859305b6))) (q (q (w 0x23a61228476899f 0x177a4b7c05701cd 0x2a52298c5950a62 0x2a7e2c982db05b2) (w 0x1bdc3f2821b0a91 0xdf41c283830a32 0xb5c16c831d0902 0x15fc11e42dd85ba)) (q (w 0x88c11e431d8446 0x2b0620284588def 0x19bc063855304b9 0xb6416d8a950d42) (w 0x16cc55a42db8b12 0x17dc2f587ed0fe2 0x1e741e887d305b6 0x12d42d542db8f6a)))) (q (q (q (w 0x270e28089c2956b 0x151a55ac5891569 0x16e41f74ac983ea 0x2b361d58acb885a) (w 0x1fa2567c1e70a29 0x1f5a16dc2db07b6 0x93a563c2db158e 0x942568c5670b5a)) (q (w 0x5ac569c4790772 0x1f7c16e849f0fb6 0x9dc2b185670b2e 0x19c04442dd918a) (w 0xb7455f4ad5872a 0x1a24350866f018e 0x2a7c34e8aa30d76 0x1f5c1ee87cf0b26))) (q (q (w 0x1fc216ec79d05b6 0x1f6c5428521099e 0x1d9c4e789e90fbe 0x1a7434486bb05ba) (w 0x1f943ce83bf153e 0x1f5c1ee87cf158e 0x148454242dd85b6 0xb7616e8aba899f)) (q (w 0x1d9e2a5836f0a89 0xb6c3eb86030f69 0x151216dc2dd0fd2 0x149c2a442dd8a56) (w 0x1f3e0f7851e8f3b 0x9ba3edc40310f9 0x10cc50a47df832a 0x18fe31f818a939f))))) (q (q (q (q (w 0x11e24f4c271049d 0x17ec42c4a158772 0x1e6a54fc8530f92 0xe2c52a4aa3818e) (w 0x21dc12f4a558666 0x149410885449577 0x6fa55fc5d311de 0x1232563c1910422)) (q (w 0x167424a4ad78b3a 0xa40b84ad98a42 0x2b7623a81e115b7 0x172c2b48adf88ee) (w 0x25ba570c5011152 0x2b8e09c879b018e 0x120424281ef030d 0x2b9e18a888895cb))) (q (q (w 0x2ba62a9854d04b9 0x2561d680ad0129 0x2bae25384b91079 0x972576c57b0b55) (w 0x31c2c98aef90ee 0x742578c8690c32 0x173c2e581e704fe 0x23bc49a879295e7)) (q (w 0x1c6a49ac84511c6 0x291a57ac0a10822 0x8d2523c845000e 0x2a6a121c0910486) (w 0x1edc11e4af78242 0x2be62f8875e8f6f 0xf6c3a84afb8b2a 0x27b42d54afb95f6)))) (q (q (q (w 0x22541e149ed81c6 0x1d3244ac2ff131a 0xf543a74afd87ba 0xf6c2f8875095ff) (w 0xb14580c74b0ebe 0x23040b2891e9607 0x1d5c58188e3049a 0x2c065808273045a)) (q (w 0x23043af85ef0e95 0x2c0453e816d0eb2 0x1d5c58188e3049a 0x2c06139859b045a) (w 0x2c0e1ed85fd0ea1 0x2192580cb010eba 0x1d2a582c05b05fe 0xbfc2424b019602))) (q (q (w 0x2c1e0a7814b0b1e 0x27d60a4814b13e9 0x1d2a4d0c0b51341 0x2c26580875b0bee) (w 0x1d6c585c6030e95 0x1d7a587cb01161b 0x1d5c20185eb13f2 0x2c243ae8b010eb6)) (q (w 0x2772580cb0f0ea2 0x1d6a584c6af09f6 0x8b44d04b0f8bd6 0x105c1e24b1184e2) (w 0x25ae0cc896a9627 0x15e43ae85010ea5 0x2c043a54b158aee 0x5ac2808a789603))))))) (q (q (q (q (q (q (w 0x12cc25387530eaa 0x16245494b178932 0x2c6624187549527 0x97a58dc4030b95) (w 0x2c5c3ac4a97952e 0x12fc3a24b178972 0x2c5e1ec874d162e 0x1d7c3ac8b1510f9)) (q (w 0x2c5c2d585eb0c02 0x2a4c30c86d50806 0x1d2c58087490b12 0x2a4c1ed875a9527) (w 0x2c56063825e9527 0x1d7c3aa841d1129 0x2c5e0a585950b2e 0x263435f866f04c5))) (q (q (w 0x16bc268875504c7 0x2c5e0a6814b162e 0x16bc2b1856715a5 0x2c5c3a984db02d6) (w 0x9dc5808749018e 0x2bf457f8a930ea2 0x16bc268875495a7 0x1d2456985830b22)) (q (w 0xf0a569c2771602 0x5b44934b17818e 0x39c02d8afc963b 0x31c12f866d0c5e) (w 0x1d2c09d8aff0b26 0x2c043a4814d0296 0x2b4c3a28a930ea2 0x2a4c585875095a7)))) (q (q (q (w 0x2c62549cad30eb6 0x53c0a585190a5e 0x2bf600182f895a7 0x16ba580c5fd0e95) (w 0x52c58a4b0b89be 0x2c043a84b15829a 0x2c06549875d07b6 0x1d7458085f70eb5)) (q (w 0x28c2549c74b1526 0x18645524a318322 0x2c062c485aa954b 0x1d6258cc2f10779) (w 0x12f43a98755099e 0x2c0c3ad44cf8956 0x29b2581c74b0bee 0xa444634b1f8a42))) (q (q (w 0x2c862088706918f 0xbfc4864b238b9e 0x1d543a6841d164b 0x165c1ee87490ebe) (w 0x52c2d7859b0b2a 0xf6c3a88a930e8e 0xa4414e8b22964f 0x2bee57d874a9647)) (q (w 0xc6c20b8ad30bbd 0x8ec2a8892d078a 0x16cc2e7829111de 0x1c1c20885f10ebe) (w 0x1a7c54e80e70142 0x19b445c86bb0c5e 0x2c5406386690cd6 0x5243ab814d0296))))) (q (q (q (q (w 0x2c0c3ae8a930e8e 0xb1c391492d8276 0x16c31780e70182 0x27d449c84ce95a7) (w 0x1d1c0a58ad30c96 0x29fa267c05b1526 0x133c57c464b876a 0x24b43a482750e8a)) (q (w 0x2bec1ee813b0e9a 0x1d2c1ed8751164e 0x24b62b583bc899f 0xb9c38384111572) (w 0x25c050829109f6 0x8fc11d89dd08d2 0x1afc35c861b0d5e 0x1d4c3aa8581131a))) (q (q (w 0x138c26d84d10e9a 0x53c0a4814d0296 0x2c0c3ae8a930e8e 0x174a271c4cf0932) (w 0x13ec05082911642 0x1604233823f0476 0x2c1c3aa84c30ea6 0x190c45c86af1192)) (q (w 0xf743a689f50c8a 0x5240a684e30e8a 0x1d745498747029e 0x53e26784991606) (w 0x133e11d88b9156d 0x138e5498b230e8d 0x1c1e20187571409 0x27763a5814f161d)))) (q (q (q (w 0x1d224b5c5a512d5 0x197430c8b150e0e 0x100c44582910476 0x2c0c3ae8149029a) (w 0x1d1c0a7875b0af6 0x1c1e4ee875f1526 0x1c1c3a8814f1619 0x1914584889c829f)) (q (w 0x17ec47a82910eba 0x13443a987450686 0x5340a584990986 0x1d2c2a68a930e8e) (w 0x161c3ad895b0eb2 0x163c3aa858b0ebe 0x160c2d7814f0b06 0xd0e0a785870eb6))) (q (q (w 0x1d42383c5fb0e95 0x25343a683df0c0a 0x52c11d86610c92 0x2a4c3a38149029a) (w 0x9d43a282090a9a 0x1d2c2c987490686 0x138c0a785870eb6 0x1d7c383875d0b66)) (q (w 0x5260a7874b0b16 0xca42aa805b0e99 0x23e4060812905f6 0x230420b872315b2) (w 0x15a42ef82c704ce 0x1d64264852114da 0x1d542c187570292 0x1d2c2c5875f0b1e)))))) (q (q (q (q (q (w 0x1d6c1a182750e8a 0x53c2c987490b0e 0x52e2648b1e8293 0x14d20a6c14915fd) (w 0x53e2a2854b06de 0x152a0a6c14d1619 0x1d421a1c5070722 0xf443a7414d829a)) (q (w 0x256a0a4c14d0292 0x12744c5414d8b3a 0x15362ce8a3889c7 0x2ad2010c5970041) (w 0x133456345838af2 0x1c8e2668a308e0f 0x11aa3a2c5930fb1 0x16cc15d446b8b02))) (q (q (w 0x1d1e24e89ea8577 0x27423a4c12914c1 0x164c54a474b8b66 0x1d3e19e8a548e9b) (w 0x2b0a3a8c58f12a1 0x160438747538252 0x1d562c98aba8e1f 0x18a3abc4cd157d)) (q (w 0x1252030c0610006 0x29f2031c4910ac6 0x12844ec44918b2a 0x1d6626a8ae0892b) (w 0x1d6e25484b51055 0x11740ac858108d1 0x52404f89d48ebb 0x27dc2b58a6e8ebf)))) (q (q (q (w 0xad420885cf0ba6 0x342cc47d98166 0x6cc19585490a56 0x5cc28982f9036a) (w 0x93c0e8802906aa 0x16dc2da81e5077a 0x174c27c856b0ada 0x2cc15a88b313ee)) (q (w 0x25d453845998822 0x15ec4578aec91eb 0x164433788ec915f 0x18340d1494d82fe) (w 0x5fc2c884a103da 0xe4045861083db 0x8fc234825f0032 0x190c45c86af0c32))) (q (q (w 0xb6c11185810c8a 0x5642c8845d04ae 0x660a4817f0942 0x5418b834905d9) (w 0x253435a846908ce 0x194c3408019034a 0x5fc25084850b02 0x88c0f6845d0b22)) (q (w 0x52424a84ef02b2 0x16c41d3855e802b 0x1a4c33f82ec8117 0x22c32b42ed8692) (w 0xd240ec801505da 0x1ad42348467062e 0x95c16d8581129a 0x68c24a84ef06ce))))) (q (q (q (q (w 0x128424281a50062 0x52422e859102fe 0x22e0af823e802b 0x68e2cd82750b5d) (w 0x1f343958a191125 0xbb63e2841d083e 0xe9e15a88a90b31 0xe9a2afc4610ae9)) (q (w 0xd542e943a78822 0x18361ea87ba8b63 0x261c47183b7137d 0x1e6c139859b0c2a) (w 0x155439580b9018e 0x1ef449482ed10ca 0xbfc1d387c507b6 0x13243e084d50c1a))) (q (q (w 0x1d9426e87b900b6 0xfec4ed465789be 0x148c47181f9081a 0x1d540bb80630a4a) (w 0x189c2cb861910d2 0x155407387c105f6 0x24a43e2805b0c2e 0xf6c3de82ed074e)) (q (w 0x1e6c1ea87bb018e 0x1d521d3c6571142 0x222233fc61910d2 0xe9e2d48765074e) (w 0x5dc0b5898d0f7d 0x24420e0c1bf0382 0x127c54583230a32 0x2b446c87bf08ba)))) (q (q (q (w 0x86c0e0804914ca 0x1a2435d8ae30dea 0xf0c350869d0c62 0x165c3dc87c105fe) (w 0xe9c13b88c507ba 0x1eec1768593018e 0x1e6c1ed83d50f7a 0x1d320e0c6571142)) (q (w 0x2f41e342ed90e6 0xe9e2c782ff074a 0x20fa32bc4df0345 0x1202340c5870b1e) (w 0x1a4e22e848185fe 0x1a5a3aac0c701c9 0x16842ba4697905e 0xacc2e948738b66))) (q (q (w 0x101c34b48d98a12 0x14a4579491187ee 0x141c34b842d11ba 0x20bc4e789110b96) (w 0x12d43be49118b66 0x163c17f83c692a3 0x98e2c9826292b7 0xc9e45583270779)) (q (w 0x25d6065822b04bd 0x20624c5c2f90779 0x1d0a210c421083e 0x10862108733083a) (w 0x269441884b31001 0x161c2c487a2934b 0x1ebc2c988148b13 0x102422c45898b12))))))))) (q (q (q (q (q (q (q (q (w 0x1abc38749d18722 0x276611689e893ab 0x277606084250789 0x27a63f9850f0b95) (w 0x39a4f5c56f0779 0x1f424fac0c10252 0x52433247d18292 0x1a560a486948ccb)) (q (w 0x184a304c1490c11 0x52430546138292 0x18460a486108c17 0x1952329c1490ca5) (w 0x52432846558292 0x70e0a481c28ca3 0x288a4cfc149133d 0x52410649f78292))) (q (q (w 0x279e0a489e6841b 0x2ea000c1490001 0x52454440bb8292 0x5260a487b6940b) (w 0x62630886410311 0x194a3dbc4cd117d 0x19040c348bf8c22 0x5643b64a238c22)) (q (w 0x184431e4a319016 0x16543d9416382c6 0x237251cc1a30b5e 0x165c4214a558b2a) (w 0x181442b4a618b2a 0x17c44114a659052 0x1ba2532ca650bde 0x208400680070016)))) (q (q (q (w 0x29c6309833094df 0x8fa1a9c3530b61 0x7c0dc45b182b2 0x245c0314a89837e) (w 0x247648e84649527 0x8ec11e801702c5 0x7140e582b8802f 0x2a56138891282c7)) (q (w 0x2ad630085f30f95 0xef23efc5a50fbd 0x5dc35b4ab7816a 0x164c063825c8d6f) (w 0x16745224ab98446 0x1041884abb90a2 0x26c62d289b0957f 0x23b2561c4c1091d))) (q (q (w 0x156c2404ac782fe 0x13e42798b1a95a7 0x24fe17f893e95c3 0x2bda571c3db1041) (w 0xf742734af98c5e 0x6a446b823a95f7 0x235e2c081590446 0x172a57fc2fb00c5)) (q (w 0x11d2581c4f309f2 0x11ea583c47715b6 0x32c1e24b0985ee 0x132c269821e961b) (w 0x2142269c1cd0392 0x17dc4264b0f8bd6 0x2c6e1cd8542962b 0x13cc27a80211042))))) (q (q (q (q (w 0xe842ba402189ee 0x2c6a58fc4f709f2 0x87c58dc4f309ea 0x2c860e681c9043a) (w 0x212459086031041 0x87c10e87c50042 0x1f12010c1cd0392 0x10c45874b218c06)) (q (w 0x17ac5224b0f8f8a 0x1f145908821161e 0x87c01084c91092 0x29162d281cd0392) (w 0x214421180bd14e1 0xf041e3836305d2 0x27fc452802b058e 0xbec188822d163e))) (q (q (w 0x5dc0ac84970f22 0x27d40d381a90e76 0xcf427a805b1416 0x7fc3f184f709d6) (w 0x169426987ff0eea 0x21a4370864d0c62 0x16ac36f868b0daa 0x126452288110b0e)) (q (w 0x1f14260882f0af2 0x87c01084c91092 0x2082015c1cd0392 0x13ae30182cb086e) (w 0x17ac428859d0bbe 0x1f140e784f509f2 0x8426488490056 0x860e681c9043e)))) (q (q (q (w 0x2122015c5f110a1 0x13d44d8473b8c06 0x272c3a647e389ee 0x1b8433780c70fff) (w 0x2aea4d8c6d510d2 0x29da4e5c7c50bd6 0x165c268848f035a 0x13dc27a89cb1092)) (q (w 0x180442249cb8042 0x1f1426884cd1092 0x17ac4244a0b8042 0x1674522c59710a2) (w 0x1145058abb891e 0x2c3e3e284f709ea 0x2c3c18883cd1395 0x282c03143cd867a))) (q (q (w 0x2b5c5224a0b89ea 0x13d450581af091a 0x6be01087c509ee 0x282e2f58a771091) (w 0x214424384eb1091 0x73c0e681ad1416 0x134c3f189cb0f8a 0x2aec01081af079a)) (q (w 0x13d40d783cd09a6 0x94a010c7c509ee 0x2b8441041af8366 0x1f142fb8603109a) (w 0x231420882b8879b 0x13e40e4889d0b96 0x121e2ca84f3039e 0x121c42685fd0f89)))))) (q (q (q (q (q (w 0x212457183cd1092 0xf6c4244487879a 0x2082275c3cd09a7 0x13ae27584f78be2) (w 0x121e24388510f8a 0x13d42a1839b09ed 0x72410f821d09e6 0x199227bc7c5039a)) (q (w 0x13da3f1c225044e 0xbfc4b444f7890e 0xc0c06886ce92d3 0x2c6c590882081a3) (w 0x724243821d043e 0x25a440846cf839a 0xb2c0bf85910882 0x105c0e781cd0f56))) (q (q (w 0x21a4010883b0956 0x226422640219192 0x2c0c14883f105aa 0x1f140ff84f3113a) (w 0x13e42ca85df082e 0x17f442641cf89ea 0x150c1be813b039e 0x2c6c41086cf1092)) (q (w 0x87410f84f710a2 0x73427a81c9090e 0x1e420e7c7c509e6 0x6a422281590796) (w 0x19d40108647058e 0x7fc1a0833d0ce2 0x7240cf821f0892 0x8602d882f039a)))) (q (q (q (w 0xa442fe889d1099 0x13cc09d802105aa 0x13542ef87c503fe 0x126427a84f90b2a) (w 0x7240cf821f039e 0x863e2873b039a 0x14dc010896d0e75 0x7340e4819f043e)) (q (w 0x2112010c1cf0f8a 0x2c8442484df0c0a 0x73c3e280210eea 0x13cc3ed8b148043) (w 0x134c01088210f8a 0x2142010c0211042 0x863e2802109d6 0x1f120e4c6550d99))) (q (q (w 0x113c41081cd8c0a 0x1514422859511ba 0x13cc2e584f50042 0x17bc3e241cf89f2) (w 0x211442681cf10a2 0x13cc27a80210a8a 0x8762fd87c4839f 0x842a28845039e)) (q (w 0x256a010c4f309ea 0x184432041cf90d2 0x8e21e5cae5043f 0x1814410448782a2) (w 0x1f1419e8531089e 0x8426f884509a2 0x113e27c84f30b96 0x1f1422785ef10a1))))) (q (q (q (q (w 0x113e01084df108a 0x2114227821d1099 0x8763ba802109be 0x1a7c12d855d10bd) (w 0x263435f86bd0cde 0x111416387ab02fe 0x13e42ca85df082e 0x8741a0833d09ea)) (q (w 0x163c26a882f12da 0x2114264883b1022 0x1f1401584490042 0x2b8c0e683d515c6) (w 0x5642c0823a8043 0x73601381708057 0x8ea10ec41d162d 0x80c0d4433d844a))) (q (q (w 0xc0c271434182aa 0xf34424444f8302 0x16c19240218042 0x19440be860a879b) (w 0x2f4062861282fb 0xc4017848889a7 0x21dc3a2402f818e 0x342244c41f019e)) (q (w 0x5d40dd40d1830a 0x13406280e489d7 0x4a406089ec89e7 0xc0c1e344f58b0e) (w 0x1c1227bc4d30c26 0x233c45a44f9858e 0x191e411871b0cf6 0x20d441b85a11221)))) (q (q (q (w 0x191a32ac7a71036 0x10dc55446478c02 0x6a40f5818a8d9f 0xec0d2418b834a) (w 0x16942d088428077 0x57411c473b84de 0xb1c39a47758536 0x18fe31f86508f23)) (q (w 0x28223d5c19b0925 0x132c56c47c58026 0x54c0eb82389023 0x17ac2f087ca9043) (w 0x148422f8ad6905f 0x84460483b8982 0xcf614c833c908b 0xb52424c5c908f5))) (q (q (w 0x223c3e540ff81fe 0x1eb428788c0909b 0x842d9806b0b96 0xa44243899690a3) (w 0x1b22243c5011152 0xc401d488f8b6a 0xdc01681a48063 0x1caa016c031078e)) (q (w 0x8e2018c79b058e 0x2b0a01bc153054a 0xee2ce845f0a42 0x237244cc56908e9) (w 0x238c460c59d0a5e 0x25b62608474919f 0x1f02065c0cb138d 0x233e010888b119e))))))) (q (q (q (q (q (q (w 0x7424b6c45f12d9 0x8403941d18042 0x1856010861480e7 0x23ba28bc0210a2d) (w 0x8415548ef8042 0x240e01089028557 0x22da449c0211125 0x8447148b78042)) (q (w 0x2666010899891c7 0x2642166c0210599 0x8400349918042 0x2e010800a800f) (w 0x7e2006c0210019 0x8451941f98042 0x177601085dc938f 0x187a4e5c02114b1))) (q (q (w 0x8448f461f8042 0x27e601089f8923f 0x1d5a504c02115e5 0x8454947578042) (w 0x8601089169417 0x1b8a3b4c0070ed1 0x1eb248bc007001a 0x1b0a379c6f31552)) (q (w 0x15a42ef4a33801a 0x340058768948b 0x296655e86e08ed3 0x1a46003800d0d21) (w 0x224a549c2c911c5 0x11742334abb9432 0x27664c889d8957b 0x2b0e2b3822f1339)))) (q (q (q (w 0x28ca570c5211205 0x194a519c0070016 0x11f2571c2930536 0x222a579c4d90a02) (w 0x23bc4454b039526 0x84410b81d0961f 0x2c5e0608af6962b 0x27b258dc13f0e55)) (q (w 0x161c58fc0c10242 0x2a560b58a949643 0x2c8e16182bd03a1 0x2c9e21d844313b5) (w 0x1c006800b001d 0x10ec2218a6e801f 0xe5c27085489653 0xa6c0ae823a9657))) (q (q (w 0x2cb61648b0e82bb 0x23045874b2f8816 0x1c945978708961f 0x85c2a24b2f8ef6) (w 0x2c3a598c4cd0a42 0x2c348440b8816 0x245e00589168d23 0x1f7e3ef85710fc1)) (q (w 0x2c8a3f0c4fb08cd 0x1240db42b38566 0x34c06b86e8961f 0x238c0fa81b681a7) (w 0x2cce29d806281af 0x1f7a59ac38b08b1 0x140444c47df899a 0x2cde03584d91133))))) (q (q (q (q (w 0x1f7e3e387df0f81 0x35a59cc6870641 0x134453b40d78496 0x249e0b3892694ef) (w 0x1f5259dc525091d 0x23e448443f987f2 0x2a36546874c967b 0x2cfe108818f037d)) (q (w 0x11625a0c4350fa9 0x10dc3f985cb06a2 0x6ac1264b438b66 0x8442958546968b) (w 0x1f525a3c8e30b92 0x136423b443b8876 0x63c06b4b498a02 0x74206bc88b11c6))) (q (q (w 0x2a4c12a4b4b8a1e 0x2d362978a6c9527 0x9541568a931339 0x2272549c2510ace) (w 0x23125a7c74b0a26 0x5940e84b518b2a 0x2d4e1278255045e 0x120a5aac2fb0e99)) (q (w 0x5d2241c51b0306 0x19bc574451b8006 0x1a241914b578d42 0x304159873e96b3) (w 0x14b42ce88dc96b7 0xfe620483f896bb 0x102621684330fa9 0x2c2a21dc4430875)))) (q (q (q (w 0x15c1914b5f8b2a 0x1164554837d0de2 0x1aec569825c96c3 0x256c350869d0cde) (w 0x165446e85190b26 0x2d8e02480e495a7 0x11e25b2c30114e1 0x197c0714b678ac6)) (q (w 0x2dae3378ab896d3 0x68a5b6c12901c5 0x164c3d44b6f89b6 0x136c2d74b718b1e) (w 0x1ea40a687b296e7 0x2dde03b808696eb 0x85610a820f03a1 0x22725bcc60510a5))) (q (q (w 0x2c5416e4b7b8a1e 0x1d9a5bec2af11de 0x14045be89c3162a 0x23bc0fc476789b2) (w 0x195c3f249c38e46 0x3045b647e585b6 0x2df647785ce96db 0x1d9c1ff84130d91)) (q (w 0x232400a43ff80d6 0x2074543881a8827 0x26061c28980950f 0x2dfe26484d51055) (w 0x1ad4356864d0825 0x88c22e815908ce 0x2e0614882388827 0x1c3a01bc0370fa1)))))) (q (q (q (q (q (w 0x2662387c239118e 0x1f4616488e316f6 0x18a240c58f0901 0x148c2a448c78a46) (w 0xbcc0b784789707 0x1dbc25a881a85e7 0x12b64c184ac970b 0x20da4c1c9930ed5)) (q (w 0x14bc247495192a2 0x1e3425a8760970f 0x1dc4456877c8f1b 0x2e26060873e915b) (w 0x34003800b0d45 0x2e2e32f82388d47 0x15142da852313b5 0x7840ed835312ee))) (q (q (w 0x117c23b8b0708ea 0x1efc3e387c10a02 0x67c25a84bb0952 0xc1446343538932) (w 0x231e591872a8977 0x14245984b078182 0x7440108b869663 0xe245c140218b3a)) (q (w 0x2e1e283854a9707 0x170c3ea830503f1 0x1b220fcc5610b6a 0x742182c5210a46) (w 0x28942e98b8d8a12 0x2e3e2e785690b6e 0x23e413383291021 0x14240ee85448653)))) (q (q (q (w 0x2aae2918aaa9023 0x2af25c8c2b71089 0x9e44614abd8942 0x21125c9c78709ba) (w 0x2e5e44e8b958a12 0x15842b18adf12ed 0x1c5256fc4d50a02 0x28940e84b998262)) (q (w 0x2c8a5cdc5690b6e 0xbec2aa4b9d856e 0x29e62608a78973f 0x2d2a5d0c26700c5) (w 0x23c41e24b4b8b6e 0x2e8e02680e691e3 0x174a1a8c3510fe5 0x2d2e47785cf1696))) (q (q (w 0x18ae074862b05a9 0x27a45d2c27f0571 0x172a4f4c5b31116 0x2bc4313435186a2) (w 0x54e0a9823a974f 0x12ea012c02506ad 0x12843ae43578996 0x1d762c989748977)) (q (w 0x191a4bac57b1601 0x50436746478c06 0x32e2c980ca8d9f 0x1bda2c6c58d10f1) (w 0x169451246f78af6 0x28962658aaa90f3 0x22a4eec3a313b9 0x163c349408b8b02))))) (q (q (q (q (w 0x2aae2c88ac68d27 0x120a0aec58102b9 0x164c4d844838b22 0x3462c980d09363) (w 0x226a561c22d1585 0x163c545489b8baa 0x25a62c789689517 0x2c82017c593005d)) (q (w 0x12842094ac78142 0x560ac80148827 0x270a27bc58f09ed 0x2cfc28949c3899a) (w 0xd5417c832f065a 0x7940b9822f03a2 0xef42398a990006 0x93c2b685d10ae6))) (q (q (w 0xad405982550822 0xcbe3ec8598856b 0x104a239c49f0d25 0x230450444138b02) (w 0x174602d87548b33 0x2abc349c41715e1 0x2dec42247558b66 0x2a6648f89910fb3)) (q (w 0x2e3251cc4df1471 0x23bc2e785d30b6e 0xe2429585489603 0x2cfe0b58b489643) (w 0x4dc5bdc05701d1 0x1e3c4ae8792971b 0x232432480148f1f 0x2d062178b409753)))) (q (q (q (w 0x1212501ca030ef1 0x28644224a3d947a 0x2eb609880e29757 0x67230ec61d0c4d) (w 0x132c1ab8b8303e6 0xfa2265c003000e 0x31c2c98a8d0ab6 0x2c4cc872e951b)) (q (w 0x149c2948007001a 0x107c5d7c59511ba 0x224c3984bb1882e 0xab44b24bb39432) (w 0x2ed655e883e92cb 0x29b25dbc1f70075 0x29b622f84c30a5a 0x29521bac37504b1))) (q (q (w 0x7d42a44bb9882e 0x9fc1654bbb9412 0x23044714bbd82c6 0x19c407f8116977f) (w 0x48c33686190c6e 0x4fc5a0845881ff 0x2f0e318896e9783 0x1dca5e2c8e316a5)) (q (w 0x1d6e3ad8771093a 0x2f1e3b784a91039 0x2f2625184a90eed 0x260e4c98a751305) (w 0x211428488110b99 0x2142408c5b30a42 0x29e24c9ca4707ee 0x211253ac45f15ba)))))))) (q (q (q (q (q (q (q (w 0x23dc0104add9662 0xb440714b31962a 0x227e44f881c85a3 0x29e401d81ab1335) (w 0x2aec39441ab8a02 0x238c4e681d09797 0x12cc24e87fa939b 0x1fe4253882a979b)) (q (w 0x2afc5054bcd979a 0x1c1e0e585250e0e 0x2c006800705c9 0x2f462b485ce979f) (w 0x2f4e30086031045 0x2f5640084a30ff5 0x2f5e5b680c110e9 0x20a45ecc3db10b5))) (q (q (w 0x2f761ed87f697b7 0x89431f4bdf9006 0x192411f8939005a 0x80410188b910d2) (w 0x284431486270c5a 0x16c25b815901d2 0xb63b7881b103e 0x2e3c0ac88b91701)) (q (w 0x100c3bc88330c52 0x80e2d283db1406 0x80c40d85810059 0x20445ed858b08fe) (w 0x1e541ed878a805b 0x2e745c7402d805a 0x10441618b009703 0x2f6e39a8715173b)))) (q (q (q (w 0x100c39f8b810e39 0x4a40988bdb07b6 0x5644984b818b4a 0x1dbc40d878b00b6) (w 0xf6c10187949263 0xb42ae85511262 0x1c3a016cbdf1702 0x80e0ac88b90d5e)) (q (w 0x8fa387c87501c5 0x89e11380bd16d2 0x8fe1d280bd0e1d 0x5221e4c3c901c5) (w 0x16043ba823902be 0x1dd645c89d48293 0x21d6280864b0eb1 0x13042808a751151))) (q (q (w 0xfec20686909263 0x24a45ce872a93ab 0x2da609587c70f36 0x62c05e82eb043d) (w 0x1a1c27980e51376 0x2f602d86290c8a 0x1e920c5c3db0f79 0x188c320421f87b6)) (q (w 0x26ee292854889e7 0x21f25c0ca0312b1 0x7423f7c5b30fde 0xf644034bdf8332) (w 0x2f8e25a877497c3 0x236e22f84c511b5 0x2f9628682f508f5 0x5d20d1c4d10345))))) (q (q (q (q (w 0x2a260dc8a8903ca 0x742514c3fb1451 0xe2c5164be783ea 0x85c46985cb0686) (w 0x16945c78b2303ce 0x2d643164a2d8346 0x2e3402b838716b3 0xfec206800e97d3)) (q (w 0x26ea5f6c41117d7 0x26ee580821b0736 0xa5614a82a10ca5 0x2fbe14b82a50ca5) (w 0x57c04582eb1161 0x16cc21b859882bf 0x104459648b18806 0x1c5439a882917e3))) (q (q (w 0x31c5b68bad153a 0x16c62c085b097e7 0x189c5fac6191571 0x2fe61ee87f697ef) (w 0x18a5bec41116f9 0x150429d81bb157e 0x15062668459166a 0xc4258dcb1b0e19)) (q (w 0x2ccc59a85410a36 0x2aa228dc4cd08b2 0x81c0d44b338286 0x2c00682de97f7) (w 0xef25fec2f705ea 0x1c2ee800d05c6 0x66458045dd8016 0xc8c1748b6497ff)))) (q (q (q (w 0xc042aa4b65864a 0xd1c1904c01809e 0x2e8e0628ba29807 0x2462602c0c51801) (w 0x246620885b50756 0xdac17c8003120d 0x141c280854913d6 0x1522483c2111676)) (q (w 0x149457f4c078426 0x270c0c8890695ff 0xf7426485970eae 0x1d5e2088b010a4a) (w 0x257438a890784f2 0x4dc4b74c0987b6 0x1c0c26689ba9817 0x26ee02d80570efa))) (q (q (w 0x2572130c0c704c1 0x2fc438a4907920e 0x303e2218a54981b 0xcdc2224c118a5a) (w 0x14bc5be4c138666 0x267a60ac5b3150a 0x2c32066c60b019a 0x304c4ce43a5874a)) (q (w 0x305e0388080961b 0x30663bc802b1065 0x56434cc6990055 0x1e1404b89b49837) (w 0x56423347858406 0x26d627d85011036 0x2fbc04e80a50c21 0x307e111802a983b)))))) (q (q (q (q (q (w 0xa4414e88610b9d 0x308630287b890c3 0x1e4a611c17304a5 0x17c43cc4c258c0a) (w 0x296052808a984f 0x25d25bcc60316f1 0x2fdc071497192e2 0x30a605080c717ef)) (q (w 0x38a33fc17f0cfd 0x31c111817f0c3a 0x2bcc17888029857 0x16040a8895b1066) (w 0x21a411e823910fe 0x18a431387791172 0x31c0508bad1856 0x22e443f4c2b8446))) (q (q (w 0x28458b8bd70c52 0x30b61b6854697af 0x774514852711ba 0x16cc4228a090a12) (w 0x30be1628b970b42 0x197c37b4c318f5e 0x4cc6144c3381c6 0x5fc54b8aec9853)) (q (w 0x1132254c2230952 0x2a061f885c91502 0x23742e481dd1859 0x276c2938a09108a) (w 0x8f254bc5a10b66 0x21a41e288770aa2 0x30b631486271172 0x30d606080a115ee)))) (q (q (q (w 0x217a616cc2d01c5 0x22e443480370aa2 0x16c07486290c4e 0x29d201bc1330142) (w 0x2d9253ac5010982 0x113417582fd07e6 0x1641c289810646 0x28461643f3896e)) (q (w 0x29644ba49818182 0x29662bd8ac692eb 0x1f2233fc0cf0cfd 0x283a5b2c85b0be2) (w 0x2d965b28a0f8c06 0x33c55c8af90cd9 0x25c6067897095f3 0x21ea254c0c70951))) (q (q (w 0x1efa61bc0cf11fa 0x25c01584111632 0x38c43b870d0742 0x3040958981078a) (w 0x18c430d886907c2 0xd4c2d586e10daa 0x8dc22483bf0eca 0x1cac20f857b0b0e)) (q (w 0xa044394b198522 0x22343f784610572 0x58c54b83fb0756 0x129c4b8879b1722) (w 0x288411b87c105fe 0x12cc4ba49718e56 0x6ac56e87bf0f36 0x281a0d5c72b12e2))))) (q (q (q (q (w 0x2c842a489db0656 0x104458082110a52 0x2604616870d012e 0x1ee427080c10256) (w 0x161c1488b190356 0x1cac20f87c71442 0x211457c879a8357 0x173c28484110e1a)) (q (w 0x16cc39581ab113a 0x30a438641ab8f8e 0x45401882c916fa 0x16cc30185ff0356) (w 0x22e460c403196ca 0xbec3348bb70e46 0x88c61b887b0596 0x30c42ce873f04ae))) (q (q (w 0x16cc3e4886104fe 0x1d2403e820a822b 0xb544fa815d0cb2 0x189c32e86090c6e) (w 0x2bc4181866d0ce2 0x88c61b887b0826 0x1ebc0f4883309f6 0x2e44580888d10fa)) (q (w 0x26c051871d0822 0x1a040608c2d17ae 0x21843f48115107e 0x1f639f85b30f92) (w 0x16242088bd70e39 0x4b403e8b970b9e 0x1f241df873f083e 0x16cc504407d8b66)))) (q (q (q (w 0xefc2c48c2a822b 0x4d443082c70f5e 0x20fc1648b7d0e3a 0x16cc510843b155e) (w 0x1f243028b7900fa 0x1522018cb650062 0x21a4577407d8656 0x57637086d50cde)) (q (w 0x16aa0d5c5870b06 0x12740aec58702ba 0x33c20f85790877 0x2a0c3dc45898e56) (w 0x151435284d710d2 0x213428081f51502 0x107c2e085890f7e 0x33c197870d024a))) (q (q (w 0x1e0447185290e56 0x40407144d78f8e 0x3743528117089a 0xf0c35088690c62) (w 0x282c2a482fb06fa 0x1efc0d58765099a 0x135c3e08bb703ea 0x286415688e30a52)) (q (w 0x1c34092841f0f8e 0x1cac0678781065e 0x15e4067843a8203 0x10ee2d989770f7e) (w 0x15242b881ad1689 0x133426bcad700c6 0xdc41b681ab0eca 0x149c21d87c1155e))))))) (q (q (q (q (q (q (w 0x25dc1fd87bf13b6 0x16cc06781011116 0x1e0420f87c71442 0x21143cd41018e56) (w 0x1f1c50c81010877 0x180c018878116ca 0xeec23d41018bfe 0x2d9455d87c68777)) (q (w 0x180c2ff81010f02 0x188c4fb41018062 0x3bc1b4803500de 0x81c08b81190786) (w 0x19b416a86370d3e 0x5fc33f892f0ce2 0x21a42444035819e 0xe6440143698c32))) (q (q (w 0x51c073801d00b6 0x7ec16a82070dfe 0x112414888e303ea 0x2884197871d024a) (w 0x189c33880cf1432 0x1ebc3e4877906d2 0x7221ccc73f1756 0x7c401a851f0542)) (q (w 0x125408b811901de 0x19ac33686bb0c6e 0xd6067817f125e 0x8bc24b81f70595) (w 0x241456c41c98ae2 0xe1437f80830a7e 0xc265801f1006 0x94c12781e302e6)))) (q (q (q (w 0x25c5f9401f86fa 0xde41b881c9003e 0xd441f859d155e 0x149c1f88833089a) (w 0x222c4bb833b06be 0x1a941cc89d3113a 0x11243bc83690c4e 0x1cfc092841f108e)) (q (w 0x16cc2ea832f0e3a 0x1ebc50c8a210a6e 0x7e3e487951756 0xef41f084e100f9) (w 0x21a45418802806b 0x2a045a386a50712 0x1c74092841f1452 0x1f61568b15065e))) (q (q (w 0x20e37f80571005 0xdb42a4801d09c2 0xd41d588710faa 0x189c5b680e7012e) (w 0xefc03e814715e2 0x2884197871d024a 0x2eac3d780cf1432 0x7ec29482ad162a)) (q (w 0x1cfc20f87c9003e 0x1f63ca88e30892 0x5ce12582470371 0x842e4856f006a) (w 0x1f441f84cd1336 0x238c58a852903ee 0x286422483bf055a 0x147a03ec01f0f2a))))) (q (q (q (q (w 0x2a2c0c1875f0d96 0x200c17f88951802 0x14dc3f4849909c2 0x8bc0d741c988ba) (w 0x15241088b1516a6 0x113404b837d0392 0x2bc431386a516da 0xcbc38e8125083e)) (q (w 0x2eac3d780cf0baa 0xfc44e9852706be 0x25dc41987951116 0xdb426b41af8b66) (w 0x20fc55784cd06e2 0x1f44e98527035e 0x1e5439f87c9003e 0x7e2d981010062))) (q (q (w 0x7c03ecb790f91 0x104039401f8202 0x7e00f8b6480e7 0x4043ca8abb00f9) (w 0x7e5b2801f0062 0x23fa018c3ab0ae9 0x1c005899d05c6 0x1f62d98445001a)) (q (w 0x1c943b582ff186d 0x6be32e802a8203 0x2ac0e4ca2f0779 0xa0411a82b9000a) (w 0xeac3f7887d0aea 0x1244230807d07f6 0x16cc13c895d07ba 0x30b203eca210b2a)))) (q (q (q (w 0x284060858f083e 0x4d42a686e50e5e 0x111400680070016 0x28241fd8beb13b6) (w 0xefc03e8b9102c6 0xa442d98a210892 0xef40028a2e80fb 0x2020f1c243046a)) (q (w 0x241c55f810b0212 0x78c2ba84611416 0x11140fd839d0756 0x14a4108899d0a92) (w 0xadc157888d10fa 0xf745de84111602 0x1f426f865716be 0x16545108449077e))) (q (q (w 0x2be4371407d8b66 0x1c0058845175e 0xfec5f58445001a 0x22742e785090822) (w 0x16cc22483bf00fa 0x7742a3407d9442 0x25a43fc40818a12 0x22e435d869f0056)) (q (w 0x2aac334866b0cda 0x42e111810102fe 0x1dcc5bf8369035d 0x1264111810b0e6e) (w 0x42e26e84c909be 0x1e8409d80c1127d 0x2dd43cd87290ec6 0x137c26e82790216)))))) (q (q (q (q (q (w 0x42e16581f50a92 0xae4208888d1722 0x1754148827f0102 0x149c52a836d082e) (w 0xb3c3dc41af80fa 0x1aec34f81a712d2 0x1be4335866d0c92 0x406080817f1556)) (q (w 0x69e3cd829d0e15 0x4043e0829d0e31 0x74143810b034e 0xec424c853f0aea) (w 0x25741ee85af08c2 0x165451085d504f2 0x29541b68379082e 0x14244bb807d0a4e))) (q (q (w 0x173c2088147113a 0x112400f85b3035e 0x6bc44e8509108a 0xa1c2af4101803e) (w 0x8440d682cb15b2 0x195c5af85490762 0x173c4bb810109be 0x29541b8836d035e)) (q (w 0x16542d9807d0a4e 0xdb4040407d803e 0x1da42938a550203 0x58c15c8a0907f6) (w 0x42e13f8a210b66 0x2e4c3bf86170f1d 0x69e3b0853704f2 0x14245be810b1139)))) (q (q (q (w 0x42e2d98845058a 0x236115808d0ea5 0x11343b4837d0f39 0x2ef42e783f107f6) (w 0x86c046800101fa 0x4c02780570de2 0x1a945b689f5110a 0x164c1b484df0c4e)) (q (w 0x304085877f034e 0x1c9c3c0841f025a 0x16a4510807d0f06 0x8d203ec01f0b66) (w 0xef45de82810156 0x230c236846f0aea 0x173c43e859504f2 0x30844bc410b8b66))) (q (q (w 0x18143e041a785fe 0x181439e41af907a 0x71c16541e38e56 0x21144ce41f1838a) (w 0x9fc2ca84491826 0x164c4788ab88457 0x107c0858a510742 0x8ac3f981e30182)) (q (w 0xefc00f87ef0b9e 0x1fbc42285b300fa 0x90e5d28b4e8217 0x284143c6050e19) (w 0x24ea165c9350543 0xb3e61680e30aae 0x21ca165c2910596 0x99646182650762))))) (q (q (q (q (w 0x1b41be80870dd9 0x464226804900fe 0x37435280e715ee 0x4ac35088690c62) (w 0x118457d826480ff 0x18144ed4265803e 0xa741674379948e 0xe163e3871b15ea)) (q (w 0x12c40ac87750179 0x11fc1ee87b90f7e 0x1fc1e182d904ca 0xb2c44e84fb03be) (w 0x90c0e281f104ae 0x1d94224814707e2 0xe14302870d0142 0x78c20f80c10256))) (q (q (w 0x1f400f810b0822 0xa443ec879a80ff 0x284167807f15f2 0x10441c286050e1a) (w 0x4ac060841f0216 0xf0a03fc07d03c6 0x6bc336869f034e 0xf745288c151572)) (q (w 0x2e9411587f316de 0x16cc1df87ef0b9e 0x7c0f180c1083e 0xb2a05ec07f00fa) (w 0x71409580c1083e 0x181417f88888217 0x30420f838510ca 0x77c0db80490256)))) (q (q (q (w 0x9ac085889d03ca 0xec40d7846110e6 0x90c0f881a304ea 0x1f400f81e30b52) (w 0x42e05e841100fe 0x29441c28af9050d 0x2f4208810b16de 0x107c060812b00fe)) (q (w 0x1fe03e801f03c6 0x1fc05ecc250f01 0xb2408a407d80fa 0x42e2938c0e80ff) (w 0x15d416082c70469 0x2c172859505c6 0x42c00685b3000e 0x7c510807f07f6))) (q (q (w 0x24411a414780fa 0x1dda048c575077a 0x1f20d3c7650c0a 0xa8457a41df80fe) (w 0x31c336862f01c6 0xb1c52889291572 0x51c05e81df0822 0x1f142d8407d80fa)) (q (w 0x2af435a864d0c36 0x160425081590826 0xb3a05ec17f0446 0x197c2d841478142) (w 0x21da0efc0a115ee 0x30431381df10d2 0x77e3908743162e 0x1fe2115c05b10c9)))))))))) (q (q (w 0x2c143d0424387ba 0x2d6407442658e52 0x8940f5820c84d7 0x16c441081a507e6) (w 0x22e432486890d56 0x896314862d0c62 0xa1e3be85f10ec9 0xa8641b85f10f7d)) (w 0xb2e3e085f11085 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19949194611137382822494212),(3,119860593524869),(4,117659959279767),(5,119860593524871),(6,119860593524883),(7,981897982155915292),(10,7261835529744121302002566739337220),(11,419247151880939454853230208444748456411142),(12,1002839641639843438053548269609),(14,515044718053547161499015979150),(15,139104864706647),(16,77077581330138582339649705),(17,53198824209243672341971077),(18,108313439338637),(21,11363649245956354228265),(22,1551065846160662847170805825398437108393856468346374373396),(23,12618969110134265028615),(24,1126035161941237938),(26,41210956519374038775860898455010746516),(27,9683596967740134719216192404453247862166903824390),(28,108203214755541699262603271),(29,1148550411634647206),(31,6494006103054195196039),(33,9076870068535266418886),(48,109962438246537),(49,1071984270166769830),(53,1139548160853319900),(57,4422080338314966267830386014953607),(62,1148557005280780375),(63,140204712886431),(64,9335137999663073304749),(65,1117002668415320073),(66,107603142224867673034735684),(69,11363649242107861958661),(70,35666779959281632478928915),(72,5071211535724672334564730135298228),(74,99516138307731),(82,11363649242107862032389),(83,100613770182686),(93,1787965339640979460),(94,3984960646211910934569),(101,170430141227027),(102,65969876167093161302309371872375095300),(104,108211478896886720403791879),(105,8264965591174996852832),(107,5172640913088763656393829045567623),(109,117658348609669),(110,3547423),(111,139654620700759),(123,9224371956933029240979),(127,770027116590560394181592924181),(128,76473450493248144057802925),(133,9408979025202968649887),(138,140204712886446),(163,28412966764657727915663382),(164,51177428023221085793878941840464576518),(165,1148554810352263394),(166,1148554810352263352),(167,76775681939149551442460846),(169,93091568025196665124528169),(174,36574286156393677282795542),(175,7221300425026880611669835067326469),(176,10773132750418941878276),(177,103915929854108),(185,70124671222156655263531157),(190,17613609726801645310645872814238875652),(195,10846928735012546469894),(196,252559716987521837668862312452),(197,16710893632),(209,136904701305001),(211,131952670416936),(213,36573732709031619284246550),(215,131956831207521),(216,2941225),(224,1139547611097112640),(225,1751958533056086060),(228,71637267518371770322288772),(230,810742502202318997),(231,15237474523479968129046),(232,12483674284),(239,5152123275532694467241827820281897),(241,131951999328286),(246,886396201694677381888801579044),(248,12215230622),(252,344407464882991817202412419959542854942840),(257,1032518465439133596883513319444),(262,277330607695589446404865884176),(266,102266461036689),(270,12618144956902162350135),(271,136901412257846),(274,63553047565574371269758024723174125124530487095396198416412470910659711877128),(275,35062058741003645136044051),(277,3579060203604106616863),(281,1126035161940942995),(284,1387141674136010772),(287,4353854987591330463763),(288,136905774579798),(289,136904499298376),(300,170427993604118),(304,100066162040855),(305,255046176679795867854066466838),(306,495231027668579626973089153065),(309,31435023117833409923285000),(323,139649251811368),(326,1108009767241474203),(327,9297987774998799155348),(330,14905446628856040898589),(336,139653278367841),(341,103915996954781),(345,1139514621855965343),(346,139100570427549),(349,9408969982265559056532),(357,139653412601953),(358,76775866172376166591283348),(359,28412966764657727915606036),(360,1261043633885462548),(365,1491011),(366,8892393620597305114799),(367,108311694327940),(368,109411205955716),(369,116008275722372),(370,124804368744580),(374,1265559329550417975),(375,1459221259950268420),(377,8560320698774204096645),(380,1026932878649892996),(386,8892407130847169839230),(391,1035945575865450695),(392,963883583378350214),(393,1035945575462789254),(398,11363757332347545362452),(399,12101951365465422479368),(403,8117513258868225253510),(404,5172611207969758108161714840592557),(407,16980025501),(408,15053020595190753755202),(410,112709740839044),(412,113809252466820),(414,11363757363134139375652),(415,120406322233476),(416,89464348029149190027550728),(417,9335137996365679403184),(424,9335178533160573698257),(425,9334863215757460242473),(427,1085494517682479270),(434,108203214755541699263078479),(435,13208332683068297371689),(436,1860039978256883743),(442,31434100636496944452255752),(444,1080983771162443873),(466,12618104422856248451091),(467,1540287703248609299),(477,584376917884796147473245946020),(481,1540282755446259734),(484,3468379737510031573012),(485,3991994021096221501340137090413146846458331140),(486,12101532530700077006889),(497,1026920227353051177),(500,26297162157928486757777430),(508,9150598491985956544632),(511,628950013739521335214451433598),(516,9408956494009484279928),(517,9408979015306290380957),(528,1144031963700273247),(541,140199275790390),(551,108203325431501441642864647),(560,15436906723),(565,107598382910851808959569961),(569,13208364209366677250121),(576,108202919607636519910301769),(577,108203030288100962167349295),(579,762647537650246963435265237012),(581,139654687866976),(584,1148554810352246968),(586,13208364209366676987945),(589,107598678099293235598630948),(596,36574359938862522055434281),(598,1080989266169765993),(605,13134545706772720951337),(615,299617157098853690537010413604),(617,1842020080779714564),(625,13208413748962578186278),(629,4706083583113257583045430704406660),(630,13134604256868827963428),(632,99135754568059523376398344),(633,2416911),(634,36574286156389827515506708),(635,1012738319093439253098075930628),(636,1148518520762646556),(638,107599010100150317097787465),(639,13429788193594314162225),(649,1080994217999302828),(650,1135039063399170220),(651,76171219038349435975631020),(653,180359261102584182220424460827238055115242471114981536),(655,13503584177088541343790),(664,77078245493997728710770894),(665,1144046262788145326),(666,1144045712428351662),(672,2687562422492803608380561045819712927725551776),(678,9408961006405741690977),(682,3468379737510031573000),(687,9224480048822248685746),(705,1693419987123232809),(710,1396185707164639254),(716,9408979025752053498076),(728,11363649242107862130708),(734,9076816018191502762162),(735,1144052860663316666),(744,10330568534580795875348),(750,68916889267324277317238932),(755,131949919150144),(772,1769950938648330244),(773,1787965337157812228),(774,16710811712),(775,14352044320389790793794),(776,1823994134176776196),(777,1842008532686258180),(778,74355727132377067642077332),(779,31133308234815862091358230),(780,3383607),(781,3547445),(782,10367601624420723245078),(783,77077913403060406514344081),(786,1067478469435760805),(789,2398346971950310653960),(791,3514649),(792,3547417),(793,3383583),(795,3514655),(796,931007079248484318279851581481),(799,262474118076966323544475885574),(803,1080963424491937820),(804,3481897),(805,1121526065091354845),(806,3547433),(807,14499618272979467206722),(808,1783483730447679532),(809,1819512527466643500),(810,72846192914600748812861494),(811,136905372393641),(815,2531609),(818,2150190453584585897409895756611588),(819,1080987064260624449),(823,3547447),(828,3547457),(829,139654083846209),(832,136354877857879),(834,15200585535083281694728),(836,3481929),(837,3514697),(839,3219821),(840,981897982156013608),(841,227064117125175),(842,3969690553638714945877731433676775144420655140),(843,1026940575633997924),(844,59156893081821415007425472583042408484),(847,3514711),(849,981897982156275784),(851,3514721),(852,80273342496832),(855,3416421),(856,3481957),(857,196264973205512),(859,9076870067985173766183),(861,3481959),(864,307042983687519092713074475057),(865,1134987379439861884),(868,1144034165945630846),(871,9408924968811890991249),(872,1080944183911415920),(873,963850593599782998),(876,3449209),(877,153941627371542),(878,1616858794599284840),(883,169876694138888),(884,1008886589873487968),(889,557140121178796871156633092112),(891,11363739317949035880468),(899,40047699464041621140919992578110488745),(903,35666780058375667755171860),(913,9076883578782177681577),(919,711649014467035166),(925,55617340012335922936791142),(930,1396163716932059167),(931,544994935452770340),(932,10551960984264655495182),(933,140204712763580),(934,1540278906820018231),(935,77078319244940828349309135),(936,124825649627337670324174870),(937,35666779959281633754079258),(938,124830999854231266538479671),(939,76473745654668517788852372),(940,76473745654667421699965096),(941,1035953269896061033),(942,1396163716931960851),(943,1823994134915096582),(947,9335137994715203707037),(948,981897982156111924),(962,8458391268881293148950555974344745),(966,8412526037911579992116),(968,1148541062563495966),(974,9408924972659376775344),(975,1134992872366907445),(981,74357498236005667501957255),(987,8892402627246200119465),(999,13503584177088541343783),(1000,1148557008569802911),(1002,1117012568181407864),(1005,140204713017569),(1006,8560329705973257527462),(1007,490279872896982383587700293696),(1008,107603142224867673034735652),(1009,2150190453584401461496005454520324),(1010,136900539973699),(1011,8892402627798036652237),(1013,1116972980930379896),(1015,140204712886445),(1017,9335178533160573698252),(1023,103374595089849083842977814),(1032,9408979020804318355639),(1047,16912474233),(1053,1148550411634647238),(1058,17114259628),(1060,76473007717346079250292900),(1064,9408979014206442307638),(1071,12618036868861838114889),(1072,76473782579620832724099125),(1073,1044961022799282309),(1074,436896997308620808),(1075,1540284404713701407),(1076,3383639),(1077,247718872373968904),(1078,1265576370168545302),(1079,4353679328514165358612),(1080,140203706269907),(1081,9408979012556504359090),(1082,76473745654668521815572648),(1083,1540282755446104086),(1084,8892375605650314944687),(1085,1396163716932083743),(1086,140204713017564),(1087,1387154319325175837),(1088,9335174030110769250488),(1089,108203214782563847118823494),(1091,16710697024),(1092,8053653568),(1093,140204712886460),(1094,1148557009375502556),(1095,9372085538152712339582),(1096,8117134914162489327680),(1097,17114169503),(1098,31133566520765789206003734),(1099,35062058772539289297477652),(1100,9335183037310225391812),(1101,140193571536919),(1102,140204713017532),(1103,8486529217774857560160),(1104,136904768413877),(1105,963857187447693335),(1106,12101519016052702871593),(1107,11363739315200122454036),(1108,1139543212245614780),(1109,109413554888838),(1110,5132046386946999750335896071471144),(1111,36574359943351278141587476),(1112,1148557008704381087),(1113,1139548159443640477),(1114,138554572218433),(1115,12483698853),(1116,3416373),(1117,1139543210634682525),(1118,10367592619970448998420),(1119,262463237744553761983627837444),(1120,1148557008704356527),(1121,140204444549304),(1122,1121531562716209321),(1123,100616857190430),(1124,3383655),(1125,2941285),(1126,140204712927420),(1127,77078356052853982623481920),(1128,8892402627796627202245),(1129,9335137996364538290345),(1130,7932928714643804045462),(1131,257522055762161382530610438152),(1132,1139543211641315501),(1133,127008962584740),(1134,1148557009711120606),(1135,123153691844704),(1136,12101532526851584983081),(1137,139100905971886),(1138,11363716799950899028004),(1139,828762948898160788),(1140,71335183677961894706487477),(1141,12618104435500632293398),(1142,1396180759362314278),(1143,139100905914525),(1145,89464348029142593159110694),(1146,1035937876733272169),(1147,72846562326915467196104877),(1148,1085498367650955437),(1149,136897587191904),(1150,1400671166997774358),(1152,131949784858721),(1153,76171219038349435975893196),(1156,140204578291884),(1157,136905304703072),(1158,3468379737511575330854),(1159,138555176222816),(1160,77078356160951921707589732),(1161,846777897297813668),(1162,1261037034869424133),(1163,981897982156128310),(1164,1139532766213562525),(1165,9408830389920510238877),(1166,2353026940507877404993407586697224),(1167,77078356174455570743861416),(1168,828761849185280148),(1169,2695449),(1170,1121499673590669476),(1171,9335097462319832473769),(1172,10469777441),(1173,31433842382079912250097672),(1174,138003474841748),(1175,1396163716931960863),(1176,76473450461726246073434280),(1177,131949918953536),(1179,138555177173088),(1180,89464237222577360865640456),(1182,117655328268374),(1184,180871810433032),(1185,900806792731754519),(1186,72845455256526777146785932),(1187,10920927395334150496294),(1188,8486403092793753395252),(1189,1085498367650930864),(1190,1950115267191676969),(1191,12618144960200697258015),(1192,9371972902526926135401),(1193,1544752265850683400),(1194,2576121061608684877563108259954696),(1195,62870636662092569238446216),(1196,136354542321736),(1197,12618036865013211799574),(1198,136905372786872),(1199,66497856833787026402869393),(1200,15100477526),(1201,123707272921142),(1202,9335079424828760301736),(1203,1144046262788087982),(1205,8781695141208258961583),(1206,1085497268072390852),(1207,1261048029985816593),(1209,139104060448956),(1210,4464580488031405252639),(1211,1139548160853319868),(1212,8855401035659521876039),(1213,1022420481855627428),(1214,1022418282630906004),(1215,828761848245551251),(1217,1080973873006977129),(1218,8449437547608159715461),(1219,9076626847213997645974),(1220,1080981564823355457),(1221,68916889231294380517785732),(1222,13208332683068834390054),(1223,71939277558301698171330705),(1224,1148557005885464757),(1225,5172640919135053159612337038950454),(1226,1130533264211607716),(1227,9335115476717939490980),(1228,140199410892959),(1230,77078356160941473528201374),(1231,8052963399303364416785811996065796),(1232,828761849185247365),(1233,9371972920119112179817),(1234,1080989268317249641),(1235,139654889152577),(1236,138553766912117),(1237,125356406153333),(1238,8412616116501197168692),(1239,9298185943824139755625),(1240,207263780880439),(1241,139104060145821),(1242,484604132219430635699125877775287202521129),(1243,846777897163571333),(1244,59156933651594800467134556764171960342),(1245,42208120912557725540974881562132291593),(1246,76473671809121789301661864),(1247,76472970796818191319736488),(1248,1261025489796005893),(1249,626472017708679814794695745693),(1250,1148555360442638431),(1251,9335178533707510620334),(1252,77078171589914098054824056),(1253,828761849185288349),(1254,1139531664151920812),(1255,9408979023553701355727),(1256,8892344075503711551645),(1258,1139532215585407016),(1259,136347495833697),(1260,9408978988915058090132),(1261,119860593524800),(1262,1540295949854367775),(1263,1261048030589878294),(1264,1396180759362289695),(1265,1026932878649893005),(1266,1148557009375166637),(1267,2804229396311583113222),(1268,77078356133918777460293788),(1269,124809335308436),(1270,36574359997418661516328980),(1271,36574359997418661516328968),(1272,9408924972660920287408),(1273,107598678076773038438522948),(1274,1261055728781877256),(1275,14905446628855839596585),(1276,1148557007965839541),(1277,1148556455726514206),(1278,120960709066900),(1279,12101532530700077023273),(1280,108312969494662),(1281,84633957714755315162152980),(1282,465525886210949823445525536671426889138180),(1284,139104999932078),(1285,71939646596761015184359593),(1286,9297974246605583335548),(1287,17046642785),(1288,31433842382078812738453512),(1289,16912425057),(1290,1044961022799282325),(1291,9408979020803580026944),(1292,1148557009375109293),(1293,99135754586070623149162501),(1294,72845418376549429549342860),(1295,117655865139286),(1296,140204713058509),(1297,163424407381515613988601249796),(1298,9076883578784056991945),(1299,981902380337037398),(1300,1139547059999326328),(1301,89464348038150891455676424),(1302,42041724001886446529679987660935127160),(1303,1067478469435760772),(1304,8412679160296561352741),(1305,1135026966690889852),(1306,1144014367420325942),(1307,9261373541367982907558),(1308,9187564017383965179958),(1309,77078097870501145153880262),(1310,93998336375069806460190758),(1311,247718872374042632),(1312,1135017063770292289),(1313,131954817900616),(1314,1148553160883462366),(1315,1080983771162443888),(1316,139646366130240),(1317,138554572021825),(1318,131949784735808),(1319,16913399905),(1320,131953609941046),(1321,72845455265533977341075596),(1322,1148557009912447198),(1323,138552827191382),(1324,4464580488031270854685),(1325,77078356138421278247338070),(1326,1144031959606542401),(1327,498232870680941083258835029709877464842286),(1328,136905774579814),(1329,93696104915636158038458375),(1330,139654084689985),(1331,14462814868921438027822),(1332,170427993604127),(1333,616568497283720817802066059390),(1334,1148554809681158351),(1335,1008926177124515936),(1336,262470492037476332790507159556),(1337,8892375604550803300525),(1338,76473450461726243993059496),(1339,136904701313193),(1340,1085497268072390820),(1341,1134999471584190504),(1342,1121531563320582328),(1343,1121526065091354820),(1346,1121527164602982497),(1347,9187487456185803374688),(1348,586853704731351957705168593062),(1349,272378244514564324466885181462),(1350,31435871731117794966036518),(1351,1085497264380436561),(1352,118208775258152),(1353,631425892784817696620036784276),(1354,1031427681043259561),(1356,9408979025199076122792),(1357,1261037034869596182),(1358,1261061226339942420),(1359,138555110064248),(1360,16710893635),(1361,100061397123095),(1362,1400686012485501032),(1363,1544801200561356904),(1364,8892344075504718184593),(1366,9408884439714182586569),(1367,1148555360108077278),(1368,1148557009375502524),(1369,77078097838972647616594086),(1370,16912425073),(1371,990907379897245829),(1372,170430141227061),(1373,1148557009375109279),(1374,107598678076772488547999780),(1375,963883583378350217),(1376,1013431975908999325),(1377,9408979010355534913694),(1378,9335137996365948010660),(1379,36574286156389826710200349),(1380,1085498367919390895),(1381,9408852908469007302810),(1382,1148541614803345562),(1383,1135039063399170237),(1384,1121532109519233172),(1385,347130056145593598819703058001400890318870),(1386,72845344589573134576918664),(1387,9408911461862038323398),(1388,9408924972660920205478),(1389,887308094182588581),(1391,76473745681695617137934504),(1392,631425591254555267487009210572),(1393,14905446628856040955950),(1394,59488916131983744046680402108340305926),(1395,13489864768),(1396,170432154492950),(1397,1080990362527146057),(1398,1693419988264484917),(1400,227055460081719),(1401,9335137994714465509540),(1406,1026932878649892999),(1407,8892375605646892253255),(1408,1139543211641258141),(1409,1148557007965823135),(1410,3800466176181677662239),(1411,824253295647784983),(1412,1062975421308764293),(1413,1121531563320213673),(1414,5172640920948257372053396841218206),(1415,6789194545579406163977),(1416,100617462030469),(1417,12618577314011262107670),(1418,132503634845865),(1419,1261055727976570909),(1421,1013398431139610652),(1422,9335097462319832539309),(1423,299617157098853705378940821524),(1425,12282331295),(1426,31133308234815862091456550),(1427,1148540514217484352),(1428,9408848406517640323168),(1429,8892402623947866505385),(1430,1148557007965642909),(1431,77077322791938688989511708),(1432,42374031015688258422173376107834196137),(1433,8892344075504718160017),(1434,8892344075504718569632),(1435,9335137994716076343465),(1436,15348159483824466067464),(1437,74357830281905344559308966),(1438,77078282351455979733385390),(1439,9335137994716478873769),(1440,9150598493085333971064),(1441,631425893449098665299302154399),(1444,9335137994716478775460),(1445,1139536614571491485),(1446,9408961001457939398831),(1448,1148554809747873961),(1450,1540340479806816311),(1451,188574096351254),(1453,626472620252912044215664042007),(1454,1148557008704356559),(1455,1148554810351878313),(1456,446490512957736157351248893672617520185396),(1457,153940821983252),(1458,17047683169),(1459,1112516666678870180),(1460,9334556957785907970081),(1461,238050106335285),(1462,1261055728781877268),(1463,136904567087273),(1464,126456051982423),(1465,1121531562514907305),(1467,62871780364728738858016904),(1468,136355548766273),(1469,1261048029985800209),(1470,139104999555229),(1472,84633957971486885355454484),(1473,8892375605649040023728),(1474,8412724196295184293984),(1475,9335137996364538552496),(1476,1116979577060253719),(1477,1265544484197007380),(1478,1261048032200392721),(1479,626472017708684324443113619639),(1480,1148557005885464733),(1482,1148557009375568055),(1484,1008892084880941089),(1485,626473529050466816413817823404),(1486,1139543209158107293),(1487,7342227527532277841928),(1488,8781695141206178603191),(1489,1261055727171272711),(1490,103915929829532),(1491,154487692648503),(1492,8621046651157975999391358970568708),(1494,1261043631737978900),(1496,42374274431840902709876512034409668695),(1497,77078356138411380426997790),(1498,7221151906677142588437376442638372),(1499,1148550411634647215),(1500,1148557009912447071),(1501,76473782548160517727027408),(1502,851280397212041372),(1503,9408979015306088784053),(1504,614086269680406192556596240504),(1505,1950098772973502481),(1506,9334881263145949929620),(1507,8486511172590022500448),(1508,1080956277666685031),(1509,77078356138401484822200350),(1510,1035953272043544681),(1511,124809201172684),(1512,139103456428220),(1513,131956428709953),(1514,8855473093254163800136),(1515,35666780058366323315695645),(1516,139653077254264),(1517,76473450430175751591673884),(1518,136902620217416),(1519,1040433780786299047),(1520,139653077254216),(1521,126034981293335217824931860),(1522,1139536614974398628),(1523,12483698860),(1524,34155991655681865839443985),(1526,139103053660188),(1527,14905446626656480772125),(1528,140204712386717),(1530,227054990057525),(1531,3209981195944173158420),(1532,136904230830152),(1533,89464347867006408698503176),(1534,125908712800453),(1535,76473450461721295787974813),(1536,3468379739159299014663),(1537,99135754496000829826842632),(1538,423386198627844103),(1539,8892402627796626956433),(1540,5132066196709740583933114088947740),(1541,1261048032200409105),(1542,9408979011453569466396),(1544,9408979025202297561247),(1545,1008928926440464542),(1547,53199193144125146398785671),(1549,7221300425027028199148617258672169),(1550,262463237855265752723526688774),(1551,11363649245956488470569),(1553,564557484106178382911016960132),(1555,1144013267908698164),(1559,9408979024653212639352),(1561,36572219900358496392232980),(1562,35666780058363574536626205),(1563,3468379737511575330847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742937,get4 s2742937 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742937 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ca16cca350f35 0x1b2c347801909fe 0x7b41a4851f0d8a 0x1afc25d849506ce) (w 0x5fc111894d0d6a 0x6605e84a102b2 0x17c420e8b250f71 0xa8456f8a7c83db)) (q (w 0xb2c0bf81ed0032 0x95c13c895d07ba 0xa1c29b801f0b82 0x2c14403401980fa) (w 0x2c143dc41ed8e86 0xd260f685f10e56 0x28401b82011421 0x3142508159053a))) (q (q (w 0x16c09d82ff0aaa 0x26340d88938818b 0x8065ce87208363 0x3163f8884f018a) (w 0x12ec55e82e90d81 0x1a1c32686af0352 0x106c20c89ff0d1a 0xbfc02d80c50896)) (q (w 0x17043e687f1100e 0x12840ac85810a6e 0x31600f83dd0692 0x184445c86af02bd) (w 0x8fc0748bef0c52 0x1c3449480a1006e 0x1f0c25085810b1e 0x6c40bd81810f6a)))) (q (q (q (w 0x10743dc8b9d00b6 0xf741a480c50be2 0x7845d24037803e 0x11d423e856912ee) (w 0x140426a8411076a 0xa1c01b82a10eb2 0x7c03e801905b2 0x2c045ff8afe806f)) (q (w 0x1d0c0ef88650822 0x3a2062c3bf0842 0xa74050815f9716 0x16c062820103bf) (w 0x5643e688070276 0x28441138224818b 0x5642c080a101d2 0x18a100c05b096e))) (q (q (w 0x7142928b07173e 0x1c342088b0117fe 0x1ee45b4805b0402 0x17c420e87c30f6a) (w 0x132443a82a1018a 0xb641ee80370596 0xa1c29b801f0032 0x309c3c0401980fa)) (q (w 0x6603e8019006f 0x201c11180c704c5 0xed423a40c58f66 0x1a82100c5011102) (w 0x31c1e1822596d6 0x197c54e423f85fe 0x52614e80a10292 0x8a131c9410645))))) (q (q (q (q (w 0x1c0c0ba813d00ea 0x98c02480570376 0x104458081c50422 0x112c21081490e42) (w 0x5dc0c28183047e 0x201c062849f05fe 0x14dc3f284df077e 0x1f3409d884f0542)) (q (w 0x6432b82d9018e 0x2a72011c07d003e 0x88c14e80a1117a 0x7c1ee8022818b) (w 0xbfc112821c8047 0x16a401185f11112 0x6403e865705b2 0x223c1ff4023803e))) (q (q (w 0x152c390839506de 0x2a7410d80a10a8a 0x1a8402b86310e06 0x4ec28083c30aaa) (w 0x15441764149818e 0x31c05080c5153a 0x24645fe8b36844b 0x89439084110ece)) (q (w 0xbfc0a484170842 0x5263e68807077e 0x89638689291535 0x1ac59b85b517f9) (w 0x8942088767047f 0xbfc10e86a10c62 0x5242f887b9018e 0xb6426f802307ba)))) (q (q (q (w 0x7c00c807d0cae 0x5d402081ba8047 0x714108819105c2 0x2c044e180b10156) (w 0x1c84055c4110eae 0x137c1508581018a 0x1f342cb865705b2 0x2ff42da806a8163)) (q (w 0x2a1453f8523076a 0x31c05841498a02 0xb2c0a4865705b2 0x7c03e80190046) (w 0x10745d382248163 0x2c42f88aa30156 0x8c16585970292 0x1f432b82d909be))) (q (q (w 0x1f401b801f0032 0x97c2ac8a3c8033 0xf74403402387d2 0x2ae53287cc806f) (w 0x24cc224807d0032 0x112403e801914ca 0x14c04d8a228033 0x1f660085550792)) (q (w 0x8c20b855d15a5 0x164c0bf86170956 0xc61140b185fe 0x238c4e6819d076e) (w 0xc4348419183ee 0x147c12e835f0442 0x7bc3af866f0d96 0x2a2c1e488950d42)))))) (q (q (q (q (q (w 0x164c2d98c010786 0xbfc12b82db018e 0x117424f847f08c2 0x224c39240318ee2) (w 0x7d4456421d883e 0x118c26a897711c6 0x2c4384821d0062 0x28842ca85b30a6e)) (q (w 0x31c19789291432 0x45c07789f68063 0x2a7431b875f01fe 0x21ac313866d009a) (w 0x2ecc20f836914d2 0x1dac3fe871102fe 0xcbc49483dd0062 0x95c16d80c70382))) (q (q (w 0xef40018a2e8063 0xdc44ea831110fa 0x64454e8ad9012e 0x1d542b8856f0c4e) (w 0x1dcc2a684c90296 0x7041ee8a19077e 0x157a026c0c704ae 0x2ec4110854d0756)) (q (w 0x1864578825d082e 0x13402d80e70c4e 0x286451085950b66 0x31c2c9832f1252) (w 0x3fe1da847c809b 0x140426a8977048a 0x262a10ec5b3111a 0xc44351800307f6)))) (q (q (q (w 0x2a74031809706e2 0x15c42b786270322 0x13240a5852106d2 0x1343fd8bb30a9a) (w 0xf7450c8a21077e 0x13612b80c70382 0x13210ec21d0921 0x992018c21d0062)) (q (w 0x286454c87631126 0xbec0c88ad8809b 0x52c5e588650ae2 0x1ea43d0805b0992) (w 0xc4026891f0ec6 0xc650c83dd043a 0x185c026c44b04c5 0x64606382ff00b6))) (q (q (w 0x8e546855d0045 0xda0c8c191006d 0x4cc00f81910956 0xde00c832f0e42) (w 0x2f441fd840d0d91 0x124c291852511c6 0x1341e1419180c6 0x5dc434819105f6)) (q (w 0x12dc073886b0c4e 0x524403883700b6 0x210c53084c907ba 0x4cc00f80c7006e) (w 0xde00c832f0e42 0x2c8a026c04d0aa9 0x2e430a83b711b2 0x1c8409981ed009a))))) (q (q (q (q (w 0xbfc24c8273065e 0x6445084c91086 0x166c1ee880700b6 0x1df400f80370f66) (w 0xc600f80190062 0x31c05883dd1485 0x78a01bc1a7003e 0xde20c8cc1106d2)) (q (w 0x1fca0f6c3fb081a 0x14bc4ce8a851826 0x173c4e682ad0592 0x189c0c881ed0fde) (w 0xf74521805b01ce 0x31c01b81a7035e 0x16cc22483bf04ae 0xcbc00f89290b2a))) (q (q (w 0x2a6452840378032 0x2ac00c801f006e 0x1f1a018c4490062 0xc42f885ed0382) (w 0x8a018c019003e 0x1c0c10d81bf02ee 0x127c026804900ae 0x20dc06382ff0266)) (q (w 0x28e442188070e42 0x17c40e0403789be 0x2dc42b18201006e 0x137c32b8b5f1616) (w 0x9dc1ee8a77065e 0xde00f80310032 0xcdc298807f0889 0xefc3f98333009b)))) (q (q (q (w 0x27820c8c5b30892 0x78c43386a10cde 0x15d41648a510442 0xedc1d889d9178a) (w 0x163c2d985950322 0x29dc0d7846105fe 0xc413b83dd1486 0x2dcc00c8037003e)) (q (w 0x9dc22480ab0b2a 0xdc00c801f0062 0x642f889328033 0xb9c2354019806e) (w 0x7e2b584fb077a 0x15ac2ad87e10b95 0x1abc20187850056 0x7c2e7403182b2))) (q (q (w 0x25c018829112e6 0x7e35784030406 0x7a018c42b1869 0x16ac37086d70c36) (w 0x121a055c4b5006f 0x151a0c8c3bd012e 0x69e1c58b3506ee 0x6be23d81cd0779)) (q (w 0x1fc0dfc7450e69 0x88c11d865d0c32 0x5643f788450f4a 0x40446e41cd8f16) (w 0x40629385a1108a 0x4043d28223099d 0xa440e683fb14de 0x20a4510857b0b0e))))))) (q (q (q (q (q (q (w 0x1e2c0ac87bd0bd6 0x110c0df41e38032 0x207432e8aaf0c32 0xa7411180bd0476) (w 0x211438a8a6f0f4a 0x13ec284841107f6 0x5640f1889d0b9e 0x15ec3b7881b170a)) (q (w 0x20a451085b30f16 0x6fe00c87bd0bd6 0x1e940bf8aa511d9 0x29bc40e8bc70202) (w 0x22344bb83fb14ea 0x20a42d98a21037e 0x1ef42c3857b0bd6 0x643c588250ede))) (q (q (w 0x2cbc4ba8762837f 0xa0c15c80fd1722 0x100c2e0877d1596 0x12a441541e38756) (w 0x24442d0859d0f4e 0x161c0f18037106e 0x10b455741e39356 0x78c4a8875b03db)) (q (w 0x1a420f1c5090b8a 0x2eea055c6970156 0x149c1ec859d09d2 0x8061c58403139e) (w 0x25443be8587006d 0x78c0558201106e 0x26ac2c385c50a0e 0x20dc4a880368157)))) (q (q (q (w 0x100c43e81e38efa 0x2ae05589ab0b0e 0x1d943df8353006d 0x6fc05585eb006f) (w 0x1dfa055c9ab0b0e 0xae45c885ab1362 0x2abc1ec82831292 0x1da41d5842d1596)) (q (w 0x16cc51087ef0402 0x1e343c085eb0f32 0x100c2c389ab0156 0x2e443d740ab837e) (w 0x45441f8163017a 0x13ec3ea842d155e 0x16cc51087db0402 0x20cc3ca87790806))) (q (q (w 0x24640ef871c843b 0x6a439f82d31682 0x1914401805b13ea 0x100c3c283d90c52) (w 0x2562112c3ab02b2 0x6fc1128265896e 0x1e543e487790522 0x22e400f42258a0e)) (q (w 0x1244fa401f8b02 0x1b437f8143010e 0xb5408c81ff040e 0x1cfc21581290182) (w 0x18a431a8ba51782 0xa44201801f0ce6 0xe2c3e487950ef2 0x142411287d504ca))))) (q (q (q (q (w 0x8963bc81bf0a0e 0x151c2a5852509d1 0x200c02d81a903fe 0xa861ec82878ef2) (w 0x172c2da87d50722 0xe2c15042cb8806 0x16dc0ac81d10596 0x7c32284030b96)) (q (w 0xa863bc87951066 0x2e02165ca031005 0xadc38e80a10262 0x1de400f86290542) (w 0x9943e488330f2a 0x20cc10e885b044a 0x2ae0df80ab0ef2 0x78e4d581e30f31))) (q (q (w 0x78c2f580370f01 0x1ac45da40379356 0x8e41658661144a 0x160414e80a10262) (w 0x27d20f1c77902b2 0x896401821d80b6 0x1c745e0873f07b2 0x1de4201862903c6)) (q (w 0x7e440141e38716 0x2af424c84b7107e 0x5640f186af003e 0x20cc3e487d50b02) (w 0x16d401b87790f2a 0x37c27d85070ac2 0x222c4b985cf17a2 0x7e0df84030156)))) (q (q (q (w 0x1a2c0c882e711c1 0x16ac37086df0c36 0x201c01bc57b05fe 0x22343cc877d1086) (w 0x15ac1ec893111ea 0x1ee2055c40300d6 0x1e043b287c1006e 0x24c447a80ab0bd6)) (q (w 0x100c035856b07b2 0x14ac1c58ac8806f 0x6bc0e880ab97fa 0xc8449182ca8323) (w 0x69c08f805b0142 0x2f944cb87d505ce 0xadc0f081dd0e3a 0x200c25582ff0322))) (q (q (w 0xdc3bc8795107e 0x15ac2db85b507b2 0x22a449880df0ad2 0x7c280888d00d6) (w 0x1bf200fc1bf0806 0xcac02a832d180e 0x18c41de80e707c2 0x16ac4f686e1012e)) (q (w 0x1c541df8131018e 0x20942bc8587065e 0x286429488450f4a 0x156067815c806f) (w 0x21c416484170e6a 0x1e944128579006e 0x28644718529108a 0x5760bf898c806f)))))) (q (q (q (q (q (w 0x1cd420b80cf0355 0x57440e8abb155e 0x161c2d586d51192 0x2b22067c5b30af2) (w 0x29bc06787f70712 0x1e9401b83fb0b92 0x28844718529108a 0x1b5201bc8251432)) (q (w 0x26f42d588dd0d26 0x149c42287a504fa 0xdc44583fb14de 0x1dbc5108a190f7a) (w 0x206c2bc8b850b0e 0x10ac02a4037904a 0x20a42f587bc80ab 0x64412801f006e))) (q (q (w 0x151c1c786fc806f 0x19c416a81ff040e 0x1cd4091892f0c32 0x20743d2817f0592) (w 0x29bc2948bb70202 0x22741fd829111c6 0x17ac4148a21111a 0x1c5401b85010f7a)) (q (w 0xcbc00c88250ede 0x4843874037803e 0x2b40e440cf8856 0x2b2c1ec80f9000a) (w 0x2c0c10086910756 0x1df42d98a210fb6 0x2a4a091c403065e 0xeac21683bd0c4a)))) (q (q (q (w 0x100c10083d90bba 0x6463ed8a210b66 0x4c42bc84b513d9 0x2b344ed800f0d2e) (w 0xcbc581820101f2 0x2b451085b30806 0x9f44b28191012e 0x39c02d8be0801f)) (q (w 0x4c42c186e10c62 0x3c3e688370e42 0x31c13e89650246 0x69e2c3832f04ae) (w 0x21120c8c27d0321 0x9820d7c40311b2 0x48c0d7800f1606 0x161c201888b055a))) (q (q (w 0x27d41618742801f 0x18c41ec880700b6 0x1ecc4e685ab0dc2 0x3c3e6877d12a2) (w 0x17040d386550af2 0x3e2c3840311b2 0x47c0978a530de9 0x16c1e680e706fa)) (q (w 0xef43dc82e7004a 0x18c4386840307b2 0x16ac36f868b0dc2 0x13ec0a889b8804b) (w 0x15ac2b985cb04a2 0x23644e6832f004a 0x1abc370866f0806 0x31c2c385ab0dae))))) (q (q (q (q (w 0x15e425a80550e56 0xf643dc40258bd6 0x9404b85d10247 0x18c400f879b04fa) (w 0x1d9425a85ab0dc2 0x15e42c380370bd6 0x116c04285ca804b 0x14942d284970ad2)) (q (w 0xbfc17d87c10332 0xf6417387b9114a 0x1caa042c403077a 0x10ac17d837b00f2) (w 0x2c1c1e283c7082e 0x141c4ed838b0a56 0x15ac1d083ab0b96 0x2c7c46340798806))) (q (q (w 0x9403c8085012e 0x1b7c35788690d16 0x15e42d586d70daa 0x1efc38684b5139a) (w 0x161c00785eb0eca 0x100c46c832f0032 0x2b2a007c01f006e 0x1f5405683ab01f2)) (q (w 0x2aec0d782010322 0x72c19785b31442 0x9620188d9139a 0x156c11481a10d29) (w 0x2ba4213842305aa 0x1864578867704ba 0x18a4313862f0d5e 0x12dc02d80e710d6)))) (q (q (q (w 0x31c3f483d91006 0x9f43d789bf0522 0x27340f488330ef2 0x1c74098840311b2) (w 0x9442d80df065e 0x3bc32840798f92 0x192408b899f0682 0x189c316863310d2)) (q (w 0x1fa421580c1044a 0x16c25b8131108e 0x81c16a40859006 0xb0c39f40ef8dfe) (w 0x7a417c8011010a 0x463bc88330f92 0x18b40ad8649050d 0x12dc0f48225010a))) (q (q (w 0x64641987791006 0xe440c88b230e7d 0xef41ec80110a0e 0x23644e6832f0e3a) (w 0x9442d80df0806 0xdc00780790f92 0xf640424011803e 0x1cfc06080cf013e)) (q (w 0x1de4591871d0f92 0x216c06f81e91066 0xcbc1d08079004a 0x236400789cd0022) (w 0x4600f80370806 0x12dc0ad82eb08d1 0x156440180850323 0x1abc06080cf0aa2)))))))) (q (q (q (q (q (q (q (w 0x4c43bc82cb0c52 0x25c591873f07b2 0x37c42d80790022 0x1c744e681e9004a) (w 0xcbc00788330f92 0x7c01b840311b2 0x15ac05583bc801f 0x92c1dc89968023)) (q (w 0x140446c89cd0022 0x3c03588a90b6a 0x3e01b8403003e 0x1fda008c5870061) (w 0x1264259889f1706 0x2dac370401f9036 0x2792018caed004b 0x1cd201bc8450202))) (q (q (w 0x1c544f08b010592 0x22bc37080a10cde 0x209440d85790b56 0x88c2d985cf0522) (w 0x7dc54440798f16 0x1e424c8a0903ea 0x16cc42287a504f6 0x21c203cc87d0fde)) (q (w 0x21a401a83a11626 0x16ac4f686d5012e 0xc9a01ac587077e 0x1fdc01083070ade) (w 0x1264259889f1416 0x21143d280c7006a 0x1c5410885290262 0x1e419789cd055a)))) (q (q (q (w 0x15e42c387ef0b9e 0x20943de85b31036 0x1e940638c32806b 0x1e2c01b829d0142) (w 0x194a01bc7bd0262 0x156c114869503aa 0x1cd44f089dd05aa 0x1f5c0f482c9052a)) (q (w 0x1e61af8131103e 0x152440e836d155d 0x5440da81b30e8e 0x227411784fb04a6) (w 0x1e44718bc5138e 0x21a4073802f0ebe 0x19e433786310d5e 0x1b8436b86d5012e))) (q (q (w 0x161c3eb85ab13da 0x31c09885b30af2 0x149c50c88450f4a 0x2544db86e880f3) (w 0x15c44718197035a 0x2c541ab80090512 0x1fdc55d8aad0422 0x1264259889f003e)) (q (w 0xdc50c884500f2 0x10441fd871514de 0x17ac4148a21006a 0x3c1df881b0f7a) (w 0x29ba00fc019104a 0x8fc01ac3fb081a 0x2c5416e81d0806f 0x14042b485b7124e))))) (q (q (q (q (w 0x9fc58a407989b2 0x17ac41485270a8a 0xdc03c89770f7a 0x209400f850109b2) (w 0x16aa00fc00f0032 0x1b742394085804a 0x33e097896e8157 0xc4455f800309d5)) (q (w 0x65e3f788448007 0x10b45578bcd0109 0x12cc45741a18b0e 0x177434b86a3012e) (w 0xa442c382230342 0xae40818b608343 0x2abc141868b1292 0xeac2168acb0dbe))) (q (q (w 0x26b43c387690b56 0x288444587ef0342 0x26ac2c384030b66 0x1e644d180848343) (w 0xf644d585870342 0x68602b89f4810b 0x1e6c3d086f30c62 0x2e4408186e10e52)) (q (w 0x74415c85ab0592 0x2b2c5578283179a 0x161c29b83ab085a 0x1fbc44585b31356) (w 0x2e4405b41a78806 0x245c00385dd001a 0x100c510888b034e 0x26ec17f8842816f)))) (q (q (q (w 0x69e4fa87210786 0x10bc3a18ac70182 0x21a43708631082e 0x6ce2c385ab0daa) (w 0x2ccc3a181a10e05 0xfbc14182b901ea 0x172c2e785090366 0x1f3420185b50756)) (q (w 0x16ac37086310f32 0x11cc42141a18b0e 0xd0c2a384cd0a32 0x172c2db8b150367) (w 0x68436485070722 0x268c2d586d51192 0x100c05b8837100e 0x2141ec89ab0b0e))) (q (q (w 0x14056898a810b 0xeac56580b781f2 0x25c27a872e8343 0x2c00685790966) (w 0x1a5c35180070bba 0x288458181a113b6 0x23644e681cb065e 0x62412f41b58806)) (q (w 0xb9c232855b08ba 0x27c04c802f077a 0x31c4f680e7012e 0x1abc37086310cde) (w 0x16ac36a88690dae 0x3a2017c5790b0e 0xef404b824b161e 0x2c44138818d05f2)))))) (q (q (q (q (q (w 0x173c27d802f0f66 0xcdc2da83ab0b96 0x8440f48403033e 0x18c419787210fe2) (w 0x161c4d185ab0dc2 0x6ca04cc8370af2 0x26436485070722 0x4c42d586d51192)) (q (w 0x201c4d187210af2 0x161c0da88370f9a 0x23644e68211065e 0x21604283d90806) (w 0x28421789190e19 0x186c02a86f70e56 0x2662c38aed0dc2 0x2c0404fc5a50e45))) (q (q (w 0xf0c38687c105f6 0x304008894f0313 0xa4420b842f0e56 0x1f02008c5b50b9e) (w 0x40c28d872b129e 0x74415c818d01ea 0x1e6c00883ef0506 0x173c28482910132)) (q (w 0xefc2da83ab0b96 0x1b5443485790806 0x1ee4259878115da 0x1f02008c5870f7e) (w 0x151c266851908e6 0x172c2db8b150686 0x444ed85070722 0x12cc57686d51192)))) (q (q (q (w 0x1efc2c384030f72 0x1f7a008c3d90f02 0x104024803d12aa 0x2b412586a9036e) (w 0x63417c83bd012e 0x1543cd8b1104e2 0x12cc2bc80c10242 0x1bd2020c7bf0f72)) (q (w 0x26608f812f1552 0x2640178b230f35 0x13ec020872b085e 0x16d41d585cb0b9e) (w 0x1ed40cf8537066e 0x8440f4832f0e1a 0x12cc20188d9139a 0x1f02020c7bf0f72))) (q (q (w 0x151c26685190156 0x276c28383910686 0x161c3dc84b30082 0x273410887bf0af2) (w 0xf64201801111b2 0x26c2008c0850bd6 0x2bb43e0804185fe 0x404259859d0f36)) (q (w 0x1ee43c0888b139e 0x14dc2e088910f9a 0x2bf41de40858b0e 0x2e941bd81090626) (w 0x167459a8a0903f6 0x149c3f784330aca 0x100c2d9888b139e 0x69a04cc38b0666))))) (q (q (q (q (w 0x10d43a180c117ae 0x2ccc38140ab882e 0x2b1c4fa872100ae 0x161c2d586e10c62) (w 0x1c0c0508b8c81eb 0x1d0c09f81410e42 0x21a40558b3501ea 0x16ac37086d50c62)) (q (w 0x26440389a30f32 0x161c20183bf010a 0x1cc18940859356 0x514039c1fb06f6) (w 0xccc2198b03166a 0x2734295838b0676 0xf944cf40ab91b2 0x1b1c32784d309ee))) (q (q (w 0xba428f86c50d9a 0x11941d3888305d6 0x1b5435788691192 0x117417f85ab0dae) (w 0x1fc440388430af2 0x13340558837109e 0x151c2a484fb0932 0x27340f482110a56)) (q (w 0xd7c2c38537077e 0xdea07ac8d90716 0xcbc07a41018626 0x2161ec8403010a) (w 0x253c3cd87b70f81 0xddc1b8872b00aa 0x2bb436a8869086a 0x6243cd40f58b0e)))) (q (q (q (w 0x1544a78ac70182 0x2bb436a88690856 0x2dec37a40558b0e 0x1cac58d81410142) (w 0x3d459a811f00aa 0x1e0457686e10c62 0x15e404285870806 0x1563df87b90966)) (q (w 0xcc07880ed14e1 0x46408b82eb05d2 0x225406e86af08ca 0x30409086a10d36) (w 0x3b622e842b129e 0x2c8c3cd89b10b55 0x1f0417f80ed0e56 0x151c2a484fb099a))) (q (q (w 0x273438682110a56 0x12cc02a832f11b2 0xd7c2c384030f72 0x15e43da87c30716) (w 0x4404285eb0f7e 0x14f422c401187b2 0xae413d81031512 0xcbc0d040558506)) (q (w 0xb2442281f700aa 0x2b2c08a82830422 0x1fbc3ea83ab085a 0x100c51087db1116) (w 0xef44f1810e80ab 0x218422a82cf012e 0x16d41d583eb0e3a 0x4a40608bd7066e))))))) (q (q (q (q (q (q (w 0x37c201873f088e 0x14d2042c417077e 0x151c2a584cd03fa 0xe442e585b7162a) (w 0x100c0428b410a0e 0x20fc04f87ae810b 0x189c17d82ff15e2 0x1bfc02b89f50aaa)) (q (w 0x2f5c38e8b011666 0x27e094842b0182 0x173c14185090571 0x16d41d583ef0b96) (w 0x133429a40f18806 0x16dc0e888d30102 0xe444b985cb02c6 0x100c07887d50a0e))) (q (q (w 0x4fc4e887d48103 0x27c39f80811232 0x1f242018795010a 0x15442d80df1006) (w 0x15c3af80e08103 0x740c386ff0c82 0x154c036803313c2 0x18c406e80ed0232)) (q (w 0x2a2c350851d0cde 0x117417f894f112a 0x67c24c84cd107e 0x1c7409888470fd2) (w 0xbfc545401d8182 0x20fc22e849f010b 0x742a485190a4a 0x172c22a845309f6)))) (q (q (q (w 0x111c06083370b6a 0x200c3e488330e7e 0xefc02a885b01be 0x273410881e9065e) (w 0x100c008808111b2 0x38620b800f003e 0x2a2c0638b5b0f5d 0x146441f845d05fe)) (q (w 0x25cc2a38499099a 0x2d0428383910686 0x200c419841701c2 0x20446c89cd0422) (w 0x3c00f84030022 0xeac05b83ee81c3 0x21205bc7d50b6a 0x133428c883f08ba))) (q (q (w 0xe441a185470932 0x10ac06080b70a0e 0xcbc40188330e7e 0x23644e682110396) (w 0x31c13140858806 0x1bfc15980570f5e 0x20fa05bc37d0736 0x3c617d82ff1416)) (q (w 0x20fc38382450a81 0x2dc435849f02ee 0x15c3d780f1018e 0x2aa429e86ff0566) (w 0x200c1df811b08b2 0x2de46c89cd0396 0x1bfc0638bc30d7d 0x1ebc22e849f0902))))) (q (q (q (q (w 0x1164159883f0282 0x2dc28c853b0a4a 0xeac1f785cb0b9e 0x23644e688030b6a) (w 0xcbc38e81310806 0xd7455b8068816f 0x1af4345832105ce 0x117417f848100ae)) (q (w 0x14640a0883f0dfe 0x116424c84cd0ad6 0xe441a185cb0a8e 0x21405b87d50a0e) (w 0x23644e6821101c2 0x15442d8081065e 0x1f2441984031006 0xf64007801f0022))) (q (q (w 0x30dc03e4055803e 0x133441f82ff112a 0x2c040f482110a92 0x3040948bd70e3a) (w 0x105c21a83770e7e 0x20cc3f48403033e 0x1e54401838b0f92 0x1a61df809901be)) (q (w 0xbfc42f85d71105 0x1334516407d893e 0x88c3d7807d107e 0x21a4464887f047a) (w 0x2e3431486271172 0x1c7437f829d0142 0x27c39f813f0282 0x37c42d8069166a)))) (q (q (q (w 0xefc3ca80990b02 0x1543e488330806 0x3c00f80111006 0x1bc2798ae480d3) (w 0x1ec4f081190066 0x51433780dd0d76 0x22542a986a10d3a 0x304076894f003a)) (q (w 0x67c20b84350e7e 0xd7c19988470fd2 0x1f2438e81310716 0xbfc22e86810932) (w 0x1ca00ec4cd107e 0x1d42019c33b0666 0x39c2aa86270bae 0x2c8c3d780c700e7))) (q (q (w 0xcc37f814500ae 0xbfc42d801d166a 0x133427d883f0156 0x4c42a485470932) (w 0x1c740f482110a56 0x1a419788d9139a 0x20cc20183bf1006 0xe2c00780110f92)) (q (w 0x7c1ec801f00aa 0x1ac03c823e8023 0x7c2018011003b 0x8a445f400f801e) (w 0x97c3ae80d10906 0x56c33788691192 0x16ac3a386e10daa 0x5fc22e85790b0e)))))) (q (q (q (q (q (w 0x7e06380228023 0x2094011cbd30f79 0x42019c00f0032 0x306c4184011818e) (w 0x306c3df40558eee 0x1abc02a86010eca 0x16ac37086d70c36 0x279a02ac4ad0af6)) (q (w 0x5fc0ae89ed0eba 0x113c370866f018e 0x15e42d586d51192 0x21143d640698b0e) (w 0x1174232806900f3 0x15e42d586d70d5e 0x6ac3d640698b0e 0x1cf442284170182))) (q (q (w 0x1a441e88b11182 0x20c44e686470262 0x1fbc3c987770f8e 0x16cc3f98345095a) (w 0x100c445829100aa 0x161c01987db09f6 0x4421d4069801e 0x1ed43e1849b02aa)) (q (w 0x15e42d586d70d5e 0x6ac3cd40118b0e 0x105c39588450182 0x443e088cf1162) (w 0x18043b287bf0f02 0x1fbc2c3805500d2 0x222c14887db09f6 0x3c01984ad0806)))) (q (q (q (w 0x1560bf801e8023 0x1a6523860113b5 0x1ee0bf82ff003d 0x20040e888c1107a) (w 0x1e6a040c7771326 0x1f0417f884500aa 0x1d943dc81d11182 0x10b42c380810c02)) (q (w 0xf64141898300d2 0x143403483ab1596 0x1f6c44587ef0022 0x2060198403001e) (w 0x21633d85e70f99 0x212040c00f0102 0x25e2008c00f0022 0x2f240bf801f07b2))) (q (q (w 0xefc3bb8851107a 0x100c2198b5d0b0e 0x7c17f81228133 0x1d943cd84a302fe) (w 0x26430088450f82 0x3c3f7843316ba 0x20401985870806 0x4600780850022)) (q (w 0x2692040caeb17a9 0x18043c9409987b2 0x26ac2d580250f02 0x20f2012c00f0b0e) (w 0xf644bc84171182 0xe84434874d078a 0x4c42d5802f0daa 0x1f1c418871b0af2))))) (q (q (q (q (w 0x13ec2c38403077e 0x95c16d80c70fb6 0x105c467402f83d2 0xe843dc83c512b6) (w 0x1fcc1aa83bd07b2 0x27e3ed85b30806 0x2c7c08f8b430e55 0x21a404f809713da)) (q (w 0x1c342bc85ab0daa 0xcbc2c384030f7e 0x180401788e2813f 0x31c012832f013e) (w 0x214201888b033e 0x9600780330022 0x9420187ef00f1 0xbe0078033010a))) (q (q (w 0xba03cc7ef0875 0x21420180790c02 0x96012800f0066 0xbe3cd86010f59) (w 0x63c02e8071008d 0xe7c18781d1067e 0xef422c859d05ee 0x4140818009133a)) (q (w 0x14342d9891901ee 0xf643f7842d0fb6 0x222c1d58acb0506 0x2d5c3a640098806) (w 0x26c4038c5ab0aa2 0xefc41e897900f3 0x1e204fc0c70b0e 0x161c46787b905fe)))) (q (q (q (w 0x2efc04f4079818e 0x2415c80790c02 0x10b400883bf04ae 0xf644458acb0506) (w 0x9428680690756 0x21420187ef0fb6 0xba004c033001e 0x1fbc0048025908a)) (q (w 0xcc00780850806 0x161c01887928013 0x18040188780805f 0xbe0078587005e) (w 0xbc04f860100f1 0x21421983d916ba 0xcc2018009001e 0x3c04287ef004a))) (q (q (w 0x1a2004c0330806 0x960428433085a 0xbe5ae83d90101 0x20422f82830041) (w 0x1a41d58acb07b2 0x2642868025005e 0x222c3f780090932 0x3c00880850fb6)) (q (w 0x43a004c0330806 0x284075871d08aa 0x1cfc44b8753012e 0x222c1488417086e) (w 0x16cc20187f306b6 0x20cc2c085930fb6 0x15941de40118446 0x4fc1578109133a))))))))) (q (q (q (q (q (q (q (w 0x11645d284031116 0x222c3f787950022 0xd5400483510f92 0x16cc201800f0fe6) (w 0x4612b80330fb6 0x1bfc02484550111 0xb5406780e703fe 0x200c57886710c4e)) (q (w 0xd44148841707b2 0x1f6c2d987f306b6 0x1c7409884031116 0x9606387c9065e) (w 0xef2017c24b0371 0x5142b2820f02e6 0x1fc156832f133a 0x15400f877902ee))) (q (q (w 0x20fc272880305fe 0x9422c88c107b2 0x95c2c9801111c6 0xd541a880091116) (w 0x16cc201800f0fe6 0x1eba008c0330fb6 0x240088025908a 0x4601984030fde)) (q (w 0x1f6c286840313d1 0x117c26380208063 0x5c2a78481107e 0x2db4073809b009e) (w 0x8243bc83d91006 0x19c416a8539040a 0x186445c86bb0c5e 0x1d14334866b0cda)))) (q (q (q (w 0x2cb4157873f0252 0x1fa43ca82230062 0xa443f7800f10a6 0x1f2423184031116) (w 0x240198011018e 0x164c03d88028043 0x39c49183208063 0x11bc0fa81bb0092)) (q (w 0x35a02ac2ff05ce 0x2fa43f586ff00ba 0x2adc04b80ad048e 0x1a6201888b077a) (w 0x1a42b287d11339 0x7c0b5817700aa 0x20fc01882ff0ef2 0x238c38e81311182))) (q (q (w 0x31c010832f055a 0x3c42982570b26 0xf6440187c91116 0x4428684030812) (w 0x9400480330fb6 0xcc20187ef0012 0x20cc25789588023 0x166441f402190a6)) (q (w 0x10241ec8803094a 0x1f6c00880210a1a 0x214c01984030b66 0x1f22008c00f0012) (w 0x44429885b0bde 0x3022004c009001e 0x732007c0970142 0x173c148878b0b02))))) (q (q (q (q (w 0x189c4fa40118b66 0x16c20b802195e2 0x1cd400882ad133a 0x16cc2ca85cf00fe) (w 0x1ef43b782571036 0xc60bf881c804b 0x9e40ac895d06ea 0xce3b782570f16)) (q (w 0x974031855d16a9 0x21a4264852500ab 0x5fc313881d0c32 0x4c443580e702ee) (w 0xcbc46c89cd0e2a 0x2994063805b0066 0x206c004876f004a 0x962c980190f7a))) (q (q (w 0x28c34f84170199 0x225c336899d0136 0xa4443d82af0b02 0x173c39a8bbd0f16) (w 0x165403f8b510dd6 0x170441486070b66 0x164c12b87d70b52 0x2426f85370032)) (q (w 0x11cc2eb83c28067 0x1a7c33586bb05fe 0xb4411e40698cda 0x18bc034881d001e) (w 0x2ae4334866d1172 0x243c585810446 0x3e00c80c704ae 0xbe40bb802f0779)))) (q (q (q (w 0x173c4d082ff003e 0x15942b38211103a 0x23144e6895d0ac2 0xcc007827711b2) (w 0x1ef42c9881b09be 0x643fb8009004a 0x1fcc2d98a64804b 0x1dbc4fc8010805f)) (q (w 0x157403e40118cae 0x186c43488c90056 0x26d414886b50d5a 0x162c00c85cb0b9e) (w 0x2a3a034c45d0b02 0x6a44ff847303fe 0x1e1432286870d72 0x56402d82910b8a))) (q (q (w 0x16c203cc56b05fe 0xef403e80970aba 0xb9c30d88691192 0x26d448e86b50d5a) (w 0x15ac03c85d309f6 0x6422e82ff00d2 0x1a62c0858b00b6 0xbec3c282e71671)) (q (w 0x21e4031856f13d6 0x1c545808bff0a4a 0x2e3c04b80a10522 0x1a440e84c9005a) (w 0x16c2cd85a90f16 0x20a432b876f0fee 0xbc01287a50022 0x64004881b0f7a)))))) (q (q (q (q (q (w 0x2e417f807280f3 0x13244c38131103a 0x228413989cd0e2a 0x1e4039c32f11b2) (w 0x1dbc02d80111052 0x943d286570b36 0x206c3fb8009005e 0x2cea008c0190f7a)) (q (w 0x5dc0bf881d0992 0x273438a813110d6 0x3c063832f11b2 0x9600c805b0012) (w 0xb44fa80a117b5 0x1e1440e86290992 0x242d4878b00d2 0x16c2e982910ad6))) (q (q (w 0x15a43b780250f4a 0x20a428385cb0ac2 0x206c3de80111442 0x1e9403980190fee) (w 0x243b7805b004a 0x15842b48a211052 0x1ef400885070b96 0x9600c87f71036)) (q (w 0x137c3d288c5001d 0x20a42b080250cae 0x242838a210b96 0x643de881b0fee) (w 0x304c52a40258022 0x1e2c4e6852f0592 0x31c058881d11ae 0x1fbc40d83bf00b6)))) (q (q (q (w 0x1dbc104874b0522 0x1abc34c402d9046 0x5640d486451172 0x27e43c5805b0b02) (w 0x1dbc104802d0f4a 0x21f427d88231036 0x132016c74b0522 0x16cc19983bf08fe)) (q (w 0x4c40508bf6805f 0xabc586404d818e 0x1e2a034c715181a 0x1a413b8073809a) (w 0x95c017881d14ee 0x1d2c2ca87bd077e 0xbc42287a4805f 0x9453287ef005a))) (q (q (w 0x1fdc00487bd0022 0x643de40118032 0xb617d87fe804b 0x21a4264852300a9) (w 0x5fc313881d0c32 0x16c43580e702ee 0x6406385930012 0x15600c8072805f)) (q (w 0x2f142e4821105b9 0x9dc46283b715a2 0xbc3b784df00aa 0x1c5401a80090262) (w 0x77a017c0190822 0x15d2034c13102b2 0xec4230824f0b8e 0x9cc11684c9076e))))) (q (q (q (q (w 0x16c034878b1142 0x1e9432b859b0ede 0x206c0048025005e 0xbe00c84110e2a) (w 0x189c2968bb915e1 0x31c05880e7103a 0x1a43c5891f0f4a 0x4c440d876f00b6)) (q (w 0x97420b88fc80e7 0x15d416482211586 0x20742308bc505fe 0x9dc53b83b70762) (w 0x164c063804d0f16 0x1ef42ca80730b66 0x1e601a84110e2a 0xa7405088bd162d))) (q (q (w 0x21cc3c582210b02 0xedc1d8846113b2 0x1e9416381a30e6a 0x1ef4532807300f2) (w 0x104401a8715005e 0x1fdc004881b0022 0x15a447440118032 0x1ac44088a90eb2)) (q (w 0x77a017c4d50a02 0x4c402d847d02a2 0x1354280878b076a 0x104438a876f0f7a) (w 0x192c40e4073805e 0x16c063886b02fe 0x1cc45087a50262 0x1dbc01784110e2a)))) (q (q (q (w 0x1ef426a85010fee 0x1ce00c80090022 0x1e2c59f85631189 0x1e943b38715009a) (w 0x1ef40398657006e 0x4400c800909aa 0x9e40588a8680e7 0x1e63b78257018e)) (q (w 0x28414e81310c55 0x1e940cb84110e2a 0x118c3c5805b00f2 0x1e6411876f0412) (w 0x2c7401a852f1399 0x130c22f8a6d091e 0x21ac0588177103a 0x1e94098805b018e))) (q (q (w 0x1e41978a990e2a 0x4400c87f70ede 0x1cc0128a650b2a 0x188403740798012) (w 0x27d43a4899f00ae 0x18dc34f82fd0146 0x30dc60082cf0c5e 0x4a44f084170cda)) (q (w 0xa4403f8735133a 0x2d2c2e781cb03d2 0x88c02687150822 0x1e943c58593018e) (w 0x1e426d8b6f16a2 0x9453285b30b2a 0x243fb801100e6 0x241ee80190fae))))))) (q (q (q (q (q (q (w 0xcc20887148023 0x1e943de800f00aa 0x1dbc32b895d04ee 0x127c25b8823103a) (w 0x440048019095e 0x1404325802e801f 0x12f440e8823004b 0xda019c76f0956)) (q (w 0x117c5a640378ece 0x208c53284a5103a 0x12642088b4b006e 0x158c5a440378066) (w 0x2d440b588c514ca 0xdc38a804d0f16 0xcc5b787a50f7a 0x2400c800f1036))) (q (q (w 0x645fc80110932 0x2600483db0012 0x256a007c43316b9 0x164c03d40118aba) (w 0x1864434802c8033 0x39c0bb862700c6 0xb6063859310d6 0x62019c8d91399)) (q (w 0x1645fd40198956 0x742026c151006f 0xb9442440558426 0x2c0038bfd001a) (w 0x134a02cc40d07f6 0x1444e0406f80a2 0x1e6028891480e7 0x1ee27784731071)))) (q (q (q (w 0x263432781ef14cd 0x184a03dc07b08e6 0x238203ec0a30136 0x134c341407f85fe) (w 0x4c403980e705de 0x206063858c80e7 0x286a042c3ab1235 0xe9c1e5408980a6)) (q (w 0x484073409985fe 0x114188409f8182 0xca055c48d091e 0x5bc58440b18396) (w 0x21a44648098816f 0x2e605a89848133 0x11c40f28b950a25 0x2644492889d0e96))) (q (q (w 0x148c02140cd9142 0x220c46584ec8087 0x13bc2c084a102b2 0x3460bc817c819f) (w 0xd941b185590781 0x37600487ba81af 0x1bec10a8c17067d 0x12402b876d05ee)) (q (w 0x27cc19283cd1016 0x1b5c36f86af0d16 0x2034253858515da 0xb9c2f588190816) (w 0x13ec22c83bd06fa 0xa0c0818105020e 0xfbc06e8b7d0af6 0x1fd43c485cf0b96))))) (q (q (q (q (w 0x241ec83ab07a2 0xfdc2da80f71166 0xa0c0f382b881bf 0xeac2e785cb07de) (w 0x38606f83f70b6a 0x2062075c6011025 0x173c47185eb0592 0x3aa076c5b507ee)) (q (w 0x2b41de8a2f00d6 0xfbc07680f9000a 0xab400483d90756 0x38406e85cf0b96) (w 0xf4406f83f70b6a 0x4dc09486ee81bf 0x24e40f581a881c3 0x125a076c15900b6))) (q (q (w 0x2372078c45f17be 0xff404240f58b3e 0x14b41848ad6810b 0x39c00980e281ef) (w 0x614181801e8027 0x130c24640f98b26 0xea081c59708be 0x54a022c83b008a)) (q (w 0x27141e14105854e 0x1ea083c8690ea2 0x232427e895b07ca 0x189c1b186af10d2) (w 0x155407382630c52 0xbfc24f845d08fe 0x21a443f895a8213 0x2eb431486271172)))) (q (q (q (w 0x243c441158142 0x19745d48660822f 0xde4537411b8446 0xcfc19a833907a2) (w 0x29ba097c5370247 0x17cc3ea85f907b6 0x4bc51380090d86 0x4be19f83350672)) (q (w 0x2b5a086c0650219 0x15a42dc85bb1662 0x5165578521099a 0xc242ba83ed0019) (w 0xeb4146415388be 0x2442c4155812a 0x5760048a9e82b7 0x20b9c09b0c11))) (q (q (w 0x95c16d80cb1572 0x5f6004885c8197 0x14c027858f0131 0x242fe885c8133) (w 0xf6c41487cd030f 0x39a0c4c3d51032 0xc24021418d90da 0x76c0f2814e8087)) (q (w 0x62442d414f838a 0x68609881de832f 0x5f40d3c5fd1051 0x6a6281847482fb) (w 0x13c0c2861d01cd 0xf445b28828830b 0x28aa0d5c1970b52 0x283c0cb41b380b6)))))) (q (q (q (q (q (w 0x269c3e641b59052 0x6ac40c8009037f 0xd1c1774197832e 0x298453581028357) (w 0x291424b410388be 0x1e5c1ea81168393 0x76e1ca8b86839b 0x25b2021c5a30085)) (q (w 0x1e2a0efcbfd0a06 0x13c30541e387a2 0x114188404f80a6 0xe453141eb9076) (w 0x149c21e80f48073 0x10e260804281eb 0x25ba0fcc5fd0f15 0xbdc4fe41fb8272))) (q (q (w 0x81602d89ee8403 0x2372103c6030f29 0x8262d98a0903fa 0x14ca109c5f70f2d) (w 0x28c0b9421583fa 0x35e1b080d682e7 0x88613f81dd17cd 0x1ea112c0a10e25)) (q (w 0x2445a407b88fe 0x169418387aa847f 0xf9c5128a32848b 0x5b41de83590a2a) (w 0xeb4056823308ea 0x1b0c2d282f111b6 0x131422f824505e6 0x92e1d785bc848f)))) (q (q (q (w 0x15d20fec1fd12d5 0x117c11683ad0516 0x2b412942618b4a 0x7440b6847703ce) (w 0x984116845f0332 0x11dc28282148333 0x15d40e882490bb6 0x23c04981fd04de)) (q (w 0x1f741b98261045a 0x169422f8199091e 0x11dc0f38252811f 0x7f40e8409382da) (w 0x117c130808f0126 0x6a4005408f845a 0xa2c2ba83ab17fa 0x29cc0e8822d0622))) (q (q (w 0x148c2d2845f10f2 0x6a62f087ea8333 0x66c0b781970d86 0x11e443182de8493) (w 0x1404450824884c3 0x124c0cd82610a42 0x169422f808f0332 0x66c1308a0108ea)) (q (w 0x23c22f81990926 0x5bc13041998b4a 0x123c246819b05c2 0x9262d2808f08be) (w 0x5bc097c12f0da1 0xecc23c426584c2 0x21142ba816d0126 0x1f740fe89670bb6))))) (q (q (q (q (w 0x8b422f82650336 0x24e12485a5011e 0x91c1ec85e30dd1 0xbc40cb84750a02) (w 0x664290824505e6 0x23c22f82490126 0x1b0c45081a88127 0xcfc5cd848d060a)) (q (w 0x5bc0b682e1066a 0x15d4047826104ca 0x117c11680930752 0xc343d5408f8b4a) (w 0x117c049808f0b4a 0x143442285be811f 0x24e19b828b0a22 0x20540ccc6010f75))) (q (q (w 0x7f60b68b228353 0x1304261823f10a5 0x130440987c7011e 0x18040ae423f811e) (w 0x8fc04784c10986 0x8fc04784c30352 0x1f2406e8ab48353 0x23c261823f0352)) (q (w 0xf9c1ac80068353 0x3ea11fc201016e 0xef423d840f03fa 0x54c1f682f50126) (w 0xb8406a809502aa 0xea44558575047e 0x16940d4830d0612 0x3ea049c22d08be)))) (q (q (q (w 0x103420785bf0882 0xfb41d482f5077a 0xadc28789b282a7 0x10fc07885bf01f6) (w 0x54c0068377087a 0x2540aa83cf07da 0xea42ba809301aa 0x2562d2845f045a)) (q (w 0x94c2e18359159d 0x2de100816f016e 0x125c1bb85d90429 0x169406c819b079e) (w 0x2de05a80b681e3 0x2dc09180ad0129 0x16941d4857501e2 0x23c260822d08be))) (q (q (w 0x57440a40938126 0x2de0a18ac0812b 0x1f1a078c1290e09 0x25407dcab5116a) (w 0x2407580dc8247 0x130404980950246 0x204a047c08f0986 0x37640a80938332)) (w 0xb32075c0fb153d 0x3ee1168921108a 0x2aca091cbfd08e9 0x54e0cd85a50616))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,19949194611137382822494212),(1,315819923841456511127666037213365735334054),(3,119860593524869),(4,2072663),(5,119860593524871),(6,119860593524883),(7,1148557008704381135),(8,12618036865012607639574),(9,153933775552517),(10,7261835529744121302002566739337220),(11,419247151880939454853230208444748456411142),(12,463918595274367017),(14,1139543212245614761),(15,35667149065317487313608742),(16,3468379734762796081160),(17,131956428709984),(18,9335174030110903541928),(21,11363649245956354228265),(22,71939646596699983496609800),(23,9335174030110769250472),(24,8486511133003174191143),(25,1139543211641315502),(26,1139533865859792992),(27,89464347903048400192700433),(28,7261870196598804012867087038300167),(29,1148550411634647206),(31,6494006103054195196039),(32,1697913690206576695),(33,1085494519158989007),(34,1148550411634647175),(38,89466598545441380863647761),(39,1787969188669833225),(42,1085469776657350801),(44,9335083947121561804964),(48,109962438246537),(49,1071984270166769830),(52,3726535066004918345736),(53,1139548160853319900),(55,15089828501748629823497),(56,930967483902549332846830870550),(57,46525008308856959690852443105911873544),(60,1261037035473600517),(61,487305287043602413890328299680920874065986),(62,1842008535035191302),(63,99135754595085519187116073),(64,1396185709312139317),(65,1117002668415320073),(66,140202430685341),(68,12101532542244949114885),(69,11363649242107861958661),(70,35666779959281632478928915),(71,127008962437301),(72,5071211535724672334564730135298228),(73,131955757621334),(74,136355549724792),(76,68623504908040331697814292930874376201),(79,1261055726500159496),(82,11363649242107862032389),(83,100613770182686),(85,609138438975003871660595593416),(88,1139543211641364661),(91,1013431975908974737),(92,1031425481885761669),(93,1787965339640979460),(94,3984960646211910934569),(98,35062427729938761625346070),(101,93694961001315960579211268),(102,1148557009911996597),(103,35667259745789626152296489),(104,2150098843603716459575852614696964),(105,8264965591174996852832),(107,886468435639809360009599000655),(109,117658348609669),(110,136355549724758),(111,1139534415682822265),(112,86871082803233),(117,16913465584),(118,89464348029153588610981929),(119,792356583856662243866061381664),(120,711654507393851420),(122,1148557009375387855),(123,9408884439714182652111),(124,468430991934283783),(125,9076626847213997441172),(127,1062977070777999524),(128,4827783005190447967763901656973446),(129,75264413966151874383954022),(130,93091900318791571029205033),(131,8377266591295115421459993787416598),(132,171523084387472046681721807486920375320584),(133,9408979025202968649887),(134,56825896815999337094086801),(138,31133049917344037193621526),(139,139102583685172),(141,93393320049403090404974596),(145,8707908163813708087502),(151,131951194325124),(162,1148550411634589865),(163,28412966764657727915663382),(164,9335174030110903541857),(165,1148554810352263394),(166,1148554810352263352),(167,9372031484513433788581),(169,9408879933364500881543),(173,136347764326487),(174,136355548954711),(175,2213847999418753777672),(176,10773132750418941878276),(177,103915929854108),(185,1769950940997263366),(190,1144037459110846529),(194,292184981804677181808480272391),(195,1143983581094928449),(196,17047691390),(197,16710893632),(198,4353679326864897916936),(200,107598678045244540498288645),(203,2080894),(208,292763115253374984),(209,136904701305001),(211,1144037459111157825),(213,1459221260285812740),(215,9408979020803848200373),(216,255046176679795866753950859272),(217,89464348038160787999891492),(218,17047486590),(223,139654889193593),(224,1139547611097112640),(225,1751958533056086060),(228,77078097870500594793889958),(230,136901278269492),(231,15237474523479968129046),(232,12483674284),(237,9335137996364336988305),(239,8892371100950639263949),(241,118209580367924),(245,77077913371533560258347208),(246,9408965510005369086171),(248,12215230622),(252,1008905280966631476),(253,1261061226876813329),(257,1032518465439133596883513319444),(258,299617157098853697683030540310),(259,1116991670144475188),(260,1148557009710989532),(262,277330607695589446404865884176),(265,1135006070264569908),(270,10330568534581466963999),(271,136901412257846),(272,1548465),(274,963856087936049173),(275,35062058741003645136044051),(277,3579060203604106616863),(281,1126035161940942995),(284,1387141674136010772),(288,136905774579798),(289,136904499298376),(293,9076816018189959184531),(300,170427993604118),(305,31435023117833409923301384),(309,31435023117833409923285000),(327,9297987774998799155348),(341,103915996954781),(346,139100570427549),(349,9408969982265559056532),(358,76775866172376166591283348),(359,28412966764657727915606036),(365,1491011),(369,116008275722372),(392,963883583378350214),(393,1035945575462789254),(398,11363757332347545362452),(399,12101951365465422479368),(404,5172611207969758108161714840592557),(407,16980025501),(408,15053020595190753755202),(414,11363757363134139375652),(416,89464348029149190027550728),(466,12618104422856248451091),(467,1540287703248609299),(477,584376917884796147473245946020),(481,1540282755446259734),(484,3468379737510031573012),(497,1026920227353051177),(508,9150598491985956544632),(516,9408956494009484279928),(560,15436906723),(565,107598382910851808959569961),(581,139654687866976),(584,1148554810352246968),(605,13134545706772720951337),(625,13208413748962578186278),(632,99135754568059523376398344),(634,36574286156389827515506708),(635,1012738319093439253098075930628),(636,1148518520762646556),(638,107599010100150317097787465),(651,76171219038349435975631020),(655,13503584177088541343790),(678,9408961006405741690977),(682,3468379737510031573000),(728,11363649242107862130708),(744,10330568534580795875348),(774,16710811712),(775,14352044320389790793794),(776,1823994134176776196),(777,1842008532686258180),(780,3383607),(781,3547445),(783,77077913403060406514344081),(791,3514649),(792,3547417),(793,3383583),(796,931007079248484318279851581481),(799,262474118076966323544475885574),(804,3481897),(806,3547433),(807,14499618272979467206722),(808,1783483730447679532),(811,136905372393641),(815,2531609),(818,2150190453584585897409895756611588),(819,1080987064260624449),(823,3547447),(832,136354877857879),(834,15200585535083281694728),(836,3481929),(837,3514697),(840,981897982156013608),(847,3514711),(851,3514721),(852,80273342496832),(855,3416421),(856,3481957),(857,196264973205512),(859,9076870067985173766183),(861,3481959),(865,1134987379439861884),(871,9408924968811890991249),(873,963850593599782998),(876,3449209),(877,153941627371542),(883,169876694138888),(884,1008886589873487968),(925,55617340012335922936791142),(933,140204712763580),(935,77078319244940828349309135),(936,124825649627337670324174870),(940,76473745654667421699965096),(943,1823994134915096582),(968,1148541062563495966),(974,9408924972659376775344),(975,1134992872366907445),(999,13503584177088541343783),(1002,1117012568181407864),(1005,140204713017569),(1008,107603142224867673034735652),(1009,2150190453584401461496005454520324),(1011,8892402627798036652237),(1013,1116972980930379896),(1015,140204712886445),(1017,9335178533160573698252),(1023,103374595089849083842977814),(1032,9408979020804318355639),(1047,16912474233),(1053,1148550411634647238),(1058,17114259628),(1074,436896997308620808),(1075,1540284404713701407),(1076,3383639),(1077,247718872373968904),(1079,4353679328514165358612),(1080,140203706269907),(1083,1540282755446104086),(1085,1396163716932083743),(1086,140204713017564),(1089,108203214782563847118823494),(1091,16710697024),(1092,8053653568),(1093,140204712886460),(1094,1148557009375502556),(1097,17114169503),(1100,9335183037310225391812),(1101,140193571536919),(1104,136904768413877),(1105,963857187447693335),(1107,11363739315200122454036),(1108,1139543212245614780),(1115,12483698853),(1116,3416373),(1117,1139543210634682525),(1118,10367592619970448998420),(1121,140204444549304),(1122,1121531562716209321),(1124,3383655),(1126,140204712927420),(1128,8892402627796627202245),(1130,7932928714643804045462),(1135,123153691844704),(1137,139100905971886),(1138,11363716799950899028004),(1139,828762948898160788),(1141,12618104435500632293398),(1143,139100905914525),(1145,89464348029142593159110694),(1147,72846562326915467196104877),(1148,1085498367650955437),(1149,136897587191904),(1152,131949784858721),(1153,76171219038349435975893196),(1156,140204578291884),(1157,136905304703072),(1158,3468379737511575330854),(1159,138555176222816),(1161,846777897297813668),(1162,1261037034869424133),(1164,1139532766213562525),(1168,828761849185280148),(1170,1121499673590669476),(1172,10469777441),(1173,31433842382079912250097672),(1174,138003474841748),(1179,138555177173088),(1180,89464237222577360865640456),(1182,117655328268374),(1185,900806792731754519),(1186,72845455256526777146785932),(1187,10920927395334150496294),(1189,1085498367650930864),(1191,12618144960200697258015),(1193,1544752265850683400),(1195,62870636662092569238446216),(1197,12618036865013211799574),(1198,136905372786872),(1199,66497856833787026402869393),(1200,15100477526),(1201,123707272921142),(1211,1139548160853319868),(1213,1022420481855627428),(1214,1022418282630906004),(1215,828761848245551251),(1219,9076626847213997645974),(1220,1080981564823355457),(1222,13208332683068834390054),(1223,71939277558301698171330705),(1226,1130533264211607716),(1228,140199410892959),(1232,828761849185247365),(1235,139654889152577),(1236,138553766912117),(1239,9298185943824139755625),(1241,139104060145821),(1252,77078171589914098054824056),(1253,828761849185288349),(1256,8892344075503711551645),(1259,136347495833697),(1261,119860593524800),(1262,1540295949854367775),(1263,1261048030589878294),(1264,1396180759362289695),(1269,124809335308436),(1271,36574359997418661516328968),(1272,9408924972660920287408),(1274,1261055728781877256),(1277,1148556455726514206),(1279,12101532530700077023273),(1282,465525886210949823445525536671426889138180),(1284,139104999932078),(1286,9297974246605583335548),(1288,31433842382078812738453512),(1289,16912425057),(1290,1044961022799282325),(1291,9408979020803580026944),(1292,1148557009375109293),(1294,72845418376549429549342860),(1295,117655865139286),(1296,140204713058509),(1299,981902380337037398),(1300,1139547059999326328),(1303,1067478469435760772),(1304,8412679160296561352741),(1305,1135026966690889852),(1307,9261373541367982907558),(1309,77078097870501145153880262),(1311,247718872374042632),(1312,1135017063770292289),(1316,139646366130240),(1317,138554572021825),(1318,131949784735808),(1319,16913399905),(1322,1148557009912447198),(1323,138552827191382),(1324,4464580488031270854685),(1325,77078356138421278247338070),(1326,1144031959606542401),(1327,498232870680941083258835029709877464842286),(1332,170427993604127),(1334,1148554809681158351),(1335,1008926177124515936),(1340,1085497268072390820),(1341,1134999471584190504),(1342,1121531563320582328),(1352,118208775258152),(1354,1031427681043259561),(1358,1261061226339942420),(1360,16710893635),(1362,1400686012485501032),(1363,1544801200561356904),(1364,8892344075504718184593),(1367,1148555360108077278),(1368,1148557009375502524),(1370,16912425073),(1372,170430141227061),(1373,1148557009375109279),(1376,1013431975908999325),(1378,9335137996365948010660),(1380,1085498367919390895),(1381,9408852908469007302810),(1383,1135039063399170237),(1386,72845344589573134576918664),(1388,9408924972660920205478),(1389,887308094182588581),(1392,631425591254555267487009210572),(1393,14905446628856040955950),(1395,13489864768),(1398,1693419988264484917),(1400,227055460081719),(1401,9335137994714465509540),(1408,1139543211641258141),(1410,3800466176181677662239),(1418,132503634845865),(1425,12282331295),(1427,1148540514217484352),(1428,9408848406517640323168),(1429,8892402623947866505385),(1433,8892344075504718160017),(1434,8892344075504718569632),(1438,77078282351455979733385390),(1448,1148554809747873961),(1457,153940821983252),(1458,17047683169),(1459,1112516666678870180),(1462,1261055728781877268),(1464,126456051982423),(1467,62871780364728738858016904),(1468,136355548766273),(1470,139104999555229),(1476,1116979577060253719),(1480,1148557005885464733),(1484,1008892084880941089),(1488,8781695141206178603191),(1489,1261055727171272711),(1511,124809201172684),(1516,139653077254264),(1518,136902620217416),(1521,126034981293335217824931860),(1526,139103053660188),(1528,140204712386717),(1530,227054990057525),(1532,136904230830152),(1537,99135754496000829826842632),(1538,423386198627844103),(1541,1261048032200409105),(1545,1008928926440464542),(1550,262463237855265752723526688774),(1551,11363649245956488470569),(1559,9408979024653212639352),(1563,3468379737511575330847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742937 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40a0aac5fb10a5 0x5143b241038986 0x1f3c44141458f8e 0x1f520b7c58509c6) (w 0xd20ccc3f50802 0x10dc59440358806 0x40e23f81028337 0xe920c3c5f1030d)) (q (w 0x15fc08241a98b26 0x1fe255807e820b 0x35a00ac2230029 0x12ac0d940d78b1e) (w 0x7f604d82268367 0xe200fc58f003d 0x30c0c240398b22 0x26602d80988187))) (q (q (w 0x2102039c2d700e5 0x7b20c2c805094e 0x234448141ed8b72 0x24240f9848e8403) (w 0x119a0f9c59d0ad2 0x2438f421583aa 0x8fe004877a844f 0x91619181ab0641)) (q (w 0x82123c0570e01 0x28c00a402180b6 0x192433488b90b62 0x5612f866b0d76) (w 0x92629083291089 0x15ec4728c1d114d 0x98611688d484bf 0x1be071806f01d1)))) (q (q (q (w 0x193c0278c030645 0x99628f86c50d8e 0x64208bc1170425 0x13c20c8ca050ab2) (w 0x21a43ff421385fa 0x98a13dc5930c32 0xb9c03f427f870e 0x15610c8054850f)) (q (w 0x1e040e683db03f1 0x7e653681ea839b 0x2512144c4bf13fd 0x734103428b80ca) (w 0x7343ca811703c6 0x3041e141178f02 0x15c09389ee839b 0x78e2f18808824f))) (q (q (w 0x5e60bc866f04b5 0x21f440584fb0179 0x149c51340bd911a 0xe5c1fb84070a86) (w 0x202c3fa806b0a02 0x16cc24c849d094e 0x96e2198b34840f 0x96c52d842d01bd)) (q (w 0x8842a340df8806 0x289c293838b051b 0x14044bb83f7080e 0x174a14ac5b300d6) (w 0x24a146c507051a 0x17dc3dd409381be 0x2022049c093102e 0x1eea049c093143e))))) (q (q (q (q (w 0x24e04988190bd6 0x16143fa84a7024d 0x114414640bf817e 0x3c5578a2708ae) (w 0x3e2d981ed0a42 0x17ac40c82211199 0x17dc40b86031012 0x1b642d540df8f76)) (q (w 0x233414882d50cea 0x81c2c28579023e 0x202c049800f101a 0x20242f58819052a) (w 0x1eec2fb88170c06 0x1842146c5a901ba 0x8a412e80390192 0x58431d863d0386))) (q (q (w 0x119c23281d50036 0x1b5433786af1192 0x16ac22e86e10dae 0x1f6c01984fb03d2) (w 0x1f4c407819f0806 0x161414a880b0af2 0x24c007880d040e 0x180c4048abb0e66)) (q (w 0x17ac40c85f7102e 0xa343dd85a901ba 0x2a94534401b822e 0x15e400d876d02fe) (w 0x81c2c282951016 0x1ccc049800f101a 0x180c40481171576 0x17ac40c85f7102e)))) (q (q (q (w 0x6e2d480dd0f76 0x286400d88450f45 0x20642d480dd022e 0x1eec2fb88170bd6) (w 0x20242018a088037 0x17ac40c85b30c06 0xe63dd85f7102e 0x2cac39980bf0df5)) (q (w 0x58c3b6813f0286 0x1e8c20188cd017a 0xe40e28529108a 0x203406f801b046e) (w 0xa544058579001e 0x180c40c88171012 0x1eec06e85eb0bee 0x2832007c5a90126))) (q (q (w 0xf74402401b815a 0x25ec50a82548073 0x2f614281d08127 0x272205fc0090fe9) (w 0x77c4ed40c9887a 0x37e15d811681bb 0x199200ac17f0029 0x243d841618136)) (q (w 0x70e1ea87f482c7 0x70a081c5210205 0x2f720e2c8050012 0xf740e141df87ba) (w 0x88c2c880148387 0x242fa8854802b 0x161c2c2880c840f 0x95600488088453)))))) (q (q (q (q (q (w 0x1e8a12ec5fd0f35 0x1ec2142c3d50012 0xa1610f828504ba 0x1f32146c3d50f45) (w 0x17042f18a4f0296 0x1f2c004860c852b 0xa5622f82950543 0x1814156c3d51025)) (q (w 0x2172157c1490012 0x17c41578a4b0296 0xa5622f82950bfa 0x1ef2125c24b0019) (w 0x24da157c90f0cce 0xf6c40442b3852a 0xf5415980090573 0x179441442b3852a))) (q (q (w 0x117c0a583db0f7a 0xa541598025121e 0x2312012c2850346 0x1f1a142c4d10b2e) (w 0x241ed88231496 0x245274295855a 0xace37385b0855b 0x1eea15dc3e3022d)) (q (w 0xa541ea8605055a 0xb4600488268597 0xb2c1ed88df0529 0xb4e1ea8808852b) (w 0xb2c14a88270012 0x4a4131429587b6 0x16c17d837d0182 0x2b6447c8735096e)))) (q (q (q (w 0x99c42282c70fee 0x20a4290814d0492 0x1324004890f0bca 0x1e9414a87bd05a6) (w 0x1dba012c0251036 0x963d280250346 0x44a133c8a1022d 0xf6c01241138556)) (q (w 0x58e0b1825d004b 0x18e03181ad1295 0x68c0b1c1630519 0x2fe05f88048347) (w 0x206412ec5f10f75 0x132401280091022 0x1f2a146c163052a 0xf5414682cb8be2))) (q (q (w 0x21943a042d7804a 0x14845d082c705f6 0x205c02d82d710ba 0xf5405f828d0ef6) (w 0x25740d184c9004a 0x2fe1ee8163052a 0x2fc01285fd0f75 0x178c05f428d87aa)) (q (w 0x29c0b142d7804a 0x2fc01282d70bfa 0x942fe80be85af 0xbec11587b885b3) (w 0x1d942908ba10492 0x9426482d90f9a 0x58c14a895d0346 0x2fc2f182d7051a))))) (q (q (q (q (w 0x252c5934025804a 0x1344290854d0436 0x2fe0c486f5055a 0x145a0b1cb51022d) (w 0x7e4290821b03e2 0x1bd405f8009149e 0xefc268802504ae 0x2ae408b40bf8312)) (q (w 0x13440128597118a 0x8ae31386190347 0x31c3dc80bf03f6 0x2fe2d48ae7004a) (w 0x1132124c66d1571 0xc6419884650696 0xe8c17e831b062e 0xf141e1802d0c26))) (q (q (w 0x1a7c3538c050b02 0x20d422d84170d5e 0x1534334866d100a 0xf740fc814b0a42) (w 0x17f44258a4b0346 0x95c16d809b0146 0x31c2c983bf09a2 0x2fc09d8189004a)) (q (w 0x8ac54e41a38012 0x2fc01280c70346 0x2fe0c484d102c6 0x1f2a0b1c5f10311) (w 0x104438941a38bc6 0x2664155810c8457 0x43605480f30592 0xb8a146c0c71145)))) (q (q (q (w 0xf8c3b64295800e 0xb662f2890e85af 0x187a16ec2d71011 0x1bf40cd82df872a) (w 0x2abc09481370e6a 0x14842648569005a 0x16c0c488230296 0x243c3b785e50bf6)) (q (w 0x1fdc08b8009050a 0x1ef41ea880907ba 0x293a170c02507b6 0xb8e08b82e1065e) (w 0x45a142c285022d 0x231408b42e5865e 0xbb6059811685d3 0x2bc417d84170391))) (q (q (w 0x21ac313817704f6 0x72602d80c713be 0x4336869f0351 0x189c02980e30196) (w 0x31c578802d180a 0x29ea065c25705b6 0x10e421e86911176 0x1d9409d80cb05ba)) (q (w 0xa1407e8449022e 0x175408184c9004a 0xb842a684170a42 0xb7c37a40cb85c6) (w 0x4ac09c872b164e 0x32c1f181c90276 0x17542a681030a42 0x9417081170b2e))))))) (q (q (q (q (q (q (w 0x68a065c2e30992 0xb8408b813b0382 0x2c14a41038312 0x18320e0c24b0353) (w 0x32c0c482e10be2 0x189c4ef877a8393 0x10742f18af1065e 0x62408181c9018e)) (q (w 0x9414282e30196 0x622065c2e1022e 0xb45788521083a 0x16c26482e1004a) (w 0x32c49489df0c4e 0xab401280c705c2 0x17f411f40cb85c2 0x32e17080cb0eca))) (q (q (w 0x181440981f902c5 0x45c06582d70f76 0xa141ea831505c2 0x40e1ee81c48197) (w 0xb842d488890bfa 0x240e140cb8196 0xae4004825c82c7 0x42c40941c58012)) (q (w 0xfec2068605144e 0x31414682c91412 0x202c2c080250e26 0x20240e281890b66) (w 0x32c00487bb07b6 0x9e41b88002818b 0x7dc264895d15b2 0x1fbc60987f303ea)))) (q (q (q (w 0x2fc42088b7d0412 0x95c2cb83db018a 0x8dc0b18315004a 0x7140c485b30196) (w 0x204c004893c8007 0xc1ed88090292 0x197c04540038012 0xaca029c053122a)) (q (w 0xf54001408b80b6 0x14e05180528007 0x3162f285e30f79 0xf6c404800314ad) (w 0x197c18e414987aa 0x17e447d416381c6 0x243c30287ca838b 0x9e20e2c003038a))) (q (q (w 0x95c2ea814d017e 0x52401280cb046e 0xc0e28855121e 0x72416581888393) (w 0x3120e4c003121e 0x6260c481c907b6 0x13241ed89011045 0x7220fac1c9038a)) (q (w 0x5320e4c1c51202 0x95c05f81c904f2 0x175401280cb046e 0x7c205fc1490312) (w 0x6b403185170336 0x7e405f800304ae 0x14840a683dd077e 0x1a7c1e182fb15b2))))) (q (q (q (q (w 0x105c0658ab90cda 0x31c0a58569155e 0x6240fa8149004a 0x8dc12b814d04f2) (w 0x242c0c480250196 0x45a001c1c5017e 0x2b44bf402584ee 0x17dc3b2406384ee)) (q (w 0x241e8876c817f 0xf6c3bc80bf0ef6 0x1dbc3018764817f 0x14a456440cb817e) (w 0x1db40658a908293 0x1dbc3b28a7b0012 0x8c408b40bf817e 0x2ce05981128197))) (q (q (w 0x45a089c2b1022d 0x8dc11a414b82ca 0x5961268116829b 0x45a0c4c251022d) (w 0x9cc08b419b849e 0x7161298116835b 0x45a057c0af022d 0x2b408b40a98152)) (q (w 0x2d605a8116815b 0x45a0b4c169022d 0x8b408b41c984e2 0x7d6117811683e3) (w 0x45a0b5c16b022d 0x8dc13c416d82da 0x5c611b817083f3 0x45a0bac23702e9)))) (q (q (q (w 0x249408b422d9226 0x8c61558116845f 0x45a11ac921022d 0x238c08b423f851e) (w 0x9364c381168497 0x45a127c97d022d 0x272c08b42519432 0x9764d0811684a7)) (q (w 0x45a138c2370eb1 0x8dc56d427391ce 0x9e6166811684ef 0x45a142ca95022d) (w 0x6bc08b428d856a 0x24611b8090835f 0x45a11bc3bb022d 0xcc08b40b18162))) (q (q (w 0x33606681168067 0x45a047c08f022d 0x2e408b40fb81f6 0x98613081168173) (w 0x45a049c093022d 0x43408b401b8036 0x18e0318116821b 0x25da059c0b3022d)) (q (w 0x70a08bc4d51132 0xd3423e428f80b6 0x266214ac5030a96 0x11e2155c23112be) (w 0x2db43e442ad849e 0xace2fe88588563 0x179442d42b58012 0xb5e09f89d0859b)))))) (q (q (q (q (q (w 0x177a0ecc1d90429 0x8562cf85b90872 0x12e43df80dd0f8d 0x37600187c90966) (w 0xb7620083f513b5 0x38a16fc5670311 0xc540e142e1917a 0xa74115881685c7)) (q (w 0x17f4404422b853e 0xbc6004800e85df 0xbc4179c0091029 0xbe611587ba85ef) (w 0xa7c3cf8405104d 0xc162fb87bc8607 0x10545e785010245 0x6fe41781be8247))) (q (q (w 0xbc61e982f11425 0x48e20883fb0245 0x6a61d683ab0351 0xf4c12a8305104d) (w 0x58a178c3d905e2 0x17f44444163818e 0xf741788825062a 0x2840b1430587b2)) (q (w 0x56a183c1330552 0xf741788815060a 0x2e8c03e430587a6 0x1654104406f80de) (w 0xc261ed880280fb 0xf2217bc3db05ed 0xa1405f430b818e 0x11dc2b485cc850b)))) (q (q (q (w 0x2972186c50109aa 0x1a4389830f9722 0x13743fa805b1016 0xf6c40484d50576) (w 0x160408d88e4862f 0xc664458a5c8237 0x1a43898411062e 0x57c051811b0f46)) (q (w 0x13743fa805b0276 0x202415d819f1462 0x203426a880b07b6 0x58449c43178006) (w 0x1934074807902c3 0x13ec23386b50c62 0xa44149829b0ba6 0x1a43898411062e))) (q (q (w 0x1174518858100b6 0x137440582bb0fea 0x1f4c407849909aa 0x202409d8003101a) (w 0x3a218bc19f07b6 0x1ad4318864d02c2 0x16c4d984fb08ce 0x128422e87d3101e)) (q (w 0x5642c08003101a 0xf6c404813b0386 0x1c4c14d82930522 0x53c13b4161853a) (w 0xc558830d022e 0x18a417c8202822f 0x12840b080a300f2 0x203414881171016))))) (q (q (q (q (w 0xf6c404813b0006 0x57a0b0c19f062e 0x57a028c0a300a2 0xf6c404813b051e) (w 0x45c51881c382c2 0x89208bc19f062e 0x202418c81170822 0xc3c3d1411787b6)) (q (w 0x9c44058a310236 0x203405182250822 0x67c1ed88090006 0x45e0e1811702c2) (w 0x3fe28080ff005d 0x67c08b81511462 0x3fc15d4117862e 0x45c0cf83db1012))) (q (q (w 0x42c52e40ff862e 0x1ccc20681230237 0x6cc321861914d2 0x3fc0a883050fea) (w 0x99c01787a302fe 0x67c18b81170576 0xf6c4048003101a 0x3fe2f88240805f)) (q (w 0x137c1ed880905d2 0x24b208bc02f017e 0x53c0ba80270052 0xbe445485cf1116) (w 0x2fc26f80030522 0x2022091c117005e 0x1f820a7c3db0632 0x24b433085cb0d62)))) (q (q (q (w 0x9c014823b093e 0x5d422e85810fea 0xc406880b05c6 0x2fc32b87a30446) (w 0x48c0a781e1005e 0x2fc00e8151022e 0x46c3994027805e 0x46e32e861913c2)) (q (w 0xfec1128a270472 0x48c0138411081a 0x20240a881170446 0xc406859107b6) (w 0xbc05f86570f46 0xf6c08d8808804f 0x1e8c001880d0b22 0x45e01780bf0cae))) (q (q (w 0x8f208dc3b515e5 0x8ac1128581022e 0x104432b87a30446 0x202c1fd840d144e) (w 0xbc05f80270236 0x9416f82e88237 0x2fc26f83b70236 0x1b4a08dc027005e)) (q (w 0x2c5412e81b9031e 0x18c05880330ace 0xce26f802505d2 0xf6c40480ff0b5d) (w 0x16b401780bf09be 0xdb403e8a5c80c7 0x1f60d4852b0a92 0x11840e582110122)))))))) (q (q (q (q (q (q (q (w 0xcc32b84df0006 0x141c1ed8809004e 0x2fc03183dd145e 0x24608d85cb005e) (w 0x15d408b83ab0381 0x7441128281047a 0x195c3d1822311de 0x1604001846100c6)) (q (w 0x2fc01380331016 0x142428385cf005e 0x15d2058c11b0b96 0x244002814d00fa) (w 0x141c05881cb0422 0x18c00184610b96 0x46c019865709be 0x202401780bf004e))) (q (q (w 0x16cc52e400587b6 0x161ed8809000a 0x184405d809b10dd 0x2c040f48ae30ca2) (w 0xa74149829b0e26 0x74405800500a6 0x88c1ee87f50186 0x203c013811b0066)) (q (w 0xf6c404813b0fa6 0x1e8c001880d0b22 0x1eec01780bf0cae 0x1615c87bb1312) (w 0x66a00ec16b017d 0x14142a340278ada 0xce0de80be805f 0x14e098812909f1)))) (q (q (q (w 0xb1403284050165 0x47c16380e1108a 0x4a409d879100a6 0x18e09880f080a7) (w 0x1f609d81290e69 0x24609a812d0e09 0x9e2058c13b1731 0x17ac3a140b38b36)) (q (w 0x269a05dc12900a6 0x1bf2070c053051a 0x17ac41440f18276 0x8bc45b803e81ff) (w 0x2a411880650dd2 0x93459182bd015e 0x20942cd80b304de 0x14c08f813b03e2))) (q (q (w 0x4dc078807d01c2 0x2bc11a8b22807f 0x1f401f813b01a6 0x7c4129403f83e2) (w 0x4a439f40a98586 0xfc05483db015f 0x4c438e403f81c2 0x4c42f587208153)) (q (w 0x34e01f80b380a6 0x2c406983db0151 0x2cc054403f807e 0xb94059c03f035a) (w 0x4741fc811081a7 0x19410c828b143a 0xe6c1618b230462 0x14c08f89a70dfe))))) (q (q (q (q (w 0x4dc059803f035a 0x6b406980eb01a6 0x14c07f4065807e 0xfc0d68065104a) (w 0x2ec05740538276 0xfe01f81ad00a6 0x14e1eb86010e7d 0x14e02986050e69)) (q (w 0x1d0402980090e65 0x1ccc1eb873480a7 0x29f405f80090576 0x1962cd81ad0cae) (w 0x1ccc30183d10e69 0x1cf4032873f0012 0x1faa029c74100a6 0x2436140658c06))) (q (q (w 0x1ba41ea80648167 0x2cc36986a907a2 0x2ce004800480cb 0xcf205dc13701e1) (w 0x12dc07640d38afe 0x30e2c880c281c3 0xaaa076c49d02dd 0x2f401340f1827a)) (q (w 0x2fa013c56d046a 0x85c05f40bd89be 0x4460a580be81ff 0x2fa08bc4db017d) (w 0x133405f411b89b2 0x48e13a80be823b 0x2fa096c21b017d 0x83c05f41318422)))) (q (q (q (w 0x17e02f80be826b 0x2fa02ec05d017d 0x72405f414b82d2 0x53e0ca80be829b) (w 0x2fa0b0c167017d 0x9405f41678326 0x5a60dc80be804b 0x2fa0b5c1b7017d)) (q (w 0x67c0ce40bf8376 0x5c60cf817082df 0x9f2030c19f00c1 0x67c2734175833e) (w 0x63e0cf81f882ff 0x1920c9c4ef04c9 0x7dc0b741958bee 0x1fac0ca86a882df))) (q (q (w 0x17f4354419587b6 0x1960ca86e900ca 0x3b41d184f70d99 0xe9c17f88c900f6) (w 0x141453c407b90d2 0x65616381be81db 0x4c607f813103a1 0x11f20cdc29f0639)) (q (w 0x15520cec50305ea 0x67e20b84371712 0x151a00ac0c70029 0x54405f41b38a16) (w 0x6de00e8272817f 0x230a0dcc0ad00c9 0x8840b441bb817a 0x6f621c8a6e82d3)))))) (q (q (q (q (q (w 0x23cc0d2804b0419 0xa5c12f809d01a2 0x5642d88179054a 0x186c052864d183e) (w 0xd3c0a4404b8446 0x141c3a585cb0496 0x6f4104409d8b66 0x167c07a8a21006a)) (q (w 0x17ac414882704aa 0x8e01187bd0bee 0x28844ed84390411 0x3c07a859f142e) (w 0xd601186030012 0x2963a082c70f61 0xd601180351425 0x17a401a86030f99))) (q (q (w 0x180c2ff87c70046 0xa40b840238046 0x241e8800e8053 0x3fc2a540358046) (w 0x8a068c11b0a0a 0x1a0c0d5414987a2 0xa2403f806f00f2 0x8c22c80d1023e)) (q (w 0xc8a037c46305fe 0x1e61be839b048e 0x10141a38073044d 0x1bc02d828900fe) (w 0x1ec4422807901a2 0x1b7c02086310d16 0x3ac0118aed0dc2 0x1fb411481bf0b52)))) (q (q (q (w 0x21040a4800f05fe 0x1be23180350bee 0x189c4f7886911d5 0x652039c9f50182) (w 0xe6c3804079806a 0x1cc02d805701a2 0x211403c803f0e82 0x6fc2d480eb0046)) (q (w 0x52400782ff0452 0x1bc01a85f71082 0x31c020807080df 0x52400782ff0452) (w 0x1c601a85f71082 0x18c404c89f513f5 0x16ac22e86e10daa 0x6fc03789a9106a))) (q (q (w 0x1fb40a48229001e 0xd403887b11082 0x6dc4d4406f8bee 0x1b5457685ab029a) (w 0xf24434805b012e 0x4a406081cd00e6 0x1bc20b84370e82 0x61417f80710f62)) (q (w 0x8c2fb8841100a 0x3c1148035037e 0x1042d5406f8292 0x812020c4a70f36) (w 0x8c22c80d1023e 0x1c601a85a901d6 0x16e402b81070d09 0xe441cd89db0dea))))) (q (q (q (q (w 0x304038837d0716 0xbfc01180790e56 0x10442285a1094e 0x1ee43e087cb0aee) (w 0x1bc0a4800f0452 0xd42d480eb037e 0x15b452c823680e3 0x1cac45b81dd0ad2)) (q (w 0x1c34163802f0bbe 0xb74202838b0a4e 0x129c011850500e2 0x10442281c70b42) (w 0x1ee43e087cb0aee 0x1bc0a4800f0452 0xd42d480eb037e 0xc8c06b807a805f))) (q (q (w 0x26434584fd0112 0x1b7c35788691192 0x129c17f86d70daa 0xbc3df85ab08ba) (w 0x129c3da882f156a 0x1f2c2bb804104ae 0x8a403787b90f82 0xbe01a8149001e)) (q (w 0x10dc3958aa70399 0x15dc253802f082e 0x1ee43e587c105fe 0xd40df802300de) (w 0xbc40a48229001e 0x10c3f38a32805f 0x7dc59e40418982 0xec020831106d6)))) (q (q (q (w 0x7b426080451076 0x292020c521155e 0x16c4f780c70182 0x3c0558587023a) (w 0xe4422c83d1023e 0x14840f68a330802 0x2abc2b488050b3a 0xbc2fb80411352)) (q (w 0x8c2d480eb037e 0xc0c0154043806a 0xb9c04b855b077a 0x13ec2358be308ce) (w 0xdc38080550a8e 0x1484438844902b2 0xe2c41a8aaf0b76 0x1abc370861b0c9a))) (q (q (w 0x4742c385ab0dae 0x3ac02089a90e9e 0x10c1e8800f0b52 0x201401181bf005e) (w 0x8d201bc5f7006a 0x1ec40ba85d1012e 0x27d43a082c71126 0x1b84318803700b6)) (q (w 0xf4400785870b56 0x2014021874f023a 0x1044d48aaf0ada 0x3ac0df802f0bee) (w 0x26bc01a80230b52 0x16a407580230082 0x17dc0178035037e 0x27ac04b84f4806f))))))) (q (q (q (q (q (q (w 0x167429080ab0402 0x26a421b8741001e 0x100421881eb135e 0xdc2198a330722) (w 0x6fc01781ed0bee 0xd42d480eb0046 0x1b84318821c8083 0x26a4020811d0c72)) (q (w 0x3c3a081eb0b0e 0xdc21884370866 0x8c0df802f100a 0x17dc01a85a901d6) (w 0x1f9a01bc02307b2 0x226c4f740418982 0x3c02d85870087 0xe4422c83d1023e))) (q (q (w 0x3ac0f682dd13b6 0x12fc3e585770b52 0x6fc55a802f028a 0xdc3dc8023006a) (w 0x47c02d804280df 0x10e2c384bf04b6 0x14844f888f903e5 0x174404b802680e3)) (q (w 0xb243cd81750096 0x16c04f872b058e 0x1c3403884c10f7e 0x1b843188043080a) (w 0xf4400785870b56 0x51425f806f0716 0x16a40758023155e 0x1ed401781bf156a)))) (q (q (q (w 0xd43e585770f86 0x49a013c0370f72 0x211437a879b018e 0x4744a588f9025a) (w 0x1cac3e585770a42 0x161c3dc80dd086e 0x276c1c88431001e 0x7b401b80270866)) (q (w 0x3ac01181bf005e 0x642021c0350b52 0x27740e683c505fa 0x1b5435788690182) (w 0xd1402185ab0dae 0x3744ed85870f7e 0x10cc00781eb0e56 0x9c20b8431086e))) (q (q (w 0x6fc01781ed0f72 0x1ed42d480eb0046 0xdc3e585770f86 0x3e01183d9006a) (w 0x8e42080190f61 0x34005800700c9 0x6ca005c38b000f 0x364130400d8722)) (q (w 0x1a013c14d02ce 0xe2c3ce402f80ee 0x46c00e8295000e 0x9b4110816a806b) (w 0x3dc1c88006806f 0x10c4557856900e2 0x854003404383da 0x28ea025c0f5013a))))) (q (q (q (q (w 0x4c447b406f8b3a 0x10dc160889300de 0x1be0f6811d0a42 0xee01d804502dd) (w 0x2ac402585290495 0x7b40208006808b 0x17c09740418a42 0xfec003407380ba)) (q (w 0x43c079806480ef 0x103c033805d00be 0x10a02fc12d15aa 0x4943954043823a) (w 0x2b62033c0910e1a 0xbc0434079829e 0x1a017c13d15aa 0x4b456a802f071e))) (q (q (w 0x1ee024802f827a 0x167c1048a210191 0x21e08b85ae80ff 0x15a4562802908e9) (w 0xa626a850100d6 0x1ae1c68393000d 0x1a044c3d11049 0x24609f825b05ae)) (q (w 0x26625d805b0d65 0x27614c82a70ca1 0x1fe07a8a2900fd 0x2de42fe8b6510b2) (w 0xf541e888250f92 0x1f8c3248946813f 0x22c17581d70c5a 0x2640af8a1101d2)))) (q (q (q (w 0x2102045c05b02b2 0x56c40a40998bfa 0x252064c09f0157 0xa740a340d7813e) (w 0x15740e740d98276 0x15fc15882e10c4e 0x27c40a80c1053e 0x3ae04f82f281bb)) (q (w 0xf82079c27b0c4d 0x41431f40f58892 0x21dc49c80e10602 0x21a432480d30786) (w 0x18a4313862d1172 0xb3a069c15900b6 0x30405081210552 0x3ae07582b281c3))) (q (q (w 0x17f405540f78f92 0x41604f87c9104a 0x216a087cb911115 0x4863d785e5058e) (w 0x205438e80a102c6 0x32414f809f0152 0x53c51b41258f92 0x14842ce8aaf023a)) (q (w 0x179406e885b107e 0x58c3d781250e7e 0x205438e80a90142 0xa7c04f880301ae) (w 0x37620b87c90192 0x24620280850121 0x41406b85e510b6 0x322093c7c90192)))))) (q (q (q (q (q (w 0x49a097c7c90bca 0x8f2098c0dd082e 0x189c45c88690022 0xc7a008c0e50c52) (w 0x14140b0847d06fa 0x424419811b01a2 0x4f629b87e905fe 0x14840f688f715b1)) (q (w 0x4f441f811d029e 0x21ec3d7884501fe 0x189c31686190d12 0x216c060880313ea) (w 0x27c40a87c90bca 0x3fe08280d70192 0x3fc041839b016d 0x374098873f015e))) (q (q (w 0x105c3e4810501ae 0x3761438994816f 0x3fe20b81270249 0x20cc0a880ed107d) (w 0x16c03481a1022a 0x2fd43d788450182 0x200c05b821d0c4e 0x1cfc2f2885b01ae)) (q (w 0x27c40a87c901fe 0x2ccc07740ed8192 0x19dc076871d080a 0x1cfc057821d0c5e) (w 0x205420b80b701fe 0x41404f880301ae 0x2de3e480c9053e 0x3840b181210e7d)))) (q (q (q (w 0x205438e80a90142 0x1f24064829f013e 0x10dc09340e1816e 0x384082812f10b6) (w 0x47403c87ae81db 0xbfc30c883f10f6 0x155442d862705f6 0x2bc06085e513ea)) (q (w 0x35c40a80ed0e7e 0x1f24064809f1006 0x20ec4194079816e 0xbec17f883f01a6) (w 0x30410e80210aaa 0x216c076873f015e 0x20544238079025e 0x27c40187c901ae))) (q (q (w 0x2b0203cc0b70192 0x3840a18ad50812 0xe6c096812f10b6 0x1e4024808300b6) (w 0xf6406b8803020a 0x43a03cc0f7104a 0x27c05940b78822 0x4543e540c980f2)) (q (w 0x293a069c307018e 0x32415740d78192 0x14206bc0d700f2 0xf6c03c405182ae) (w 0x205a06bc0d701c3 0x2cc4204005800a 0x3b603c809f0006 0x1f2a077c17f0b5d))))) (q (q (q (q (w 0x27c3dd40f78192 0x3fc1ed82ee81ff 0x3fe03c809f000a 0x1e404f80b30f61) (w 0x166c09185ae820b 0x48606280f6821f 0x7ec072807b0de9 0x1f3404282490c5e)) (q (w 0x4ac185407b818e 0x1ee03d872b083e 0x12402b802f0de9 0x149c1c7898e81cb) (w 0x17459380070626 0x4e437a802f00be 0x1e4001809f023e 0x3940c6808501ae))) (q (q (w 0x88c3e68315010a 0x1c3403d8097018e 0x1f0417f85c101a6 0x35c07f80790006) (w 0x239409680be81cb 0x60c30d86f5013a 0x12402b804f02ee 0x219c432890d0d42)) (q (w 0x26c072872b083e 0xbfc069870d00f6 0x1ef43e087c30f36 0xc08782db16e2) (w 0x1e406b80bd01fe 0x48407b857f0b82 0x1e41ed8079110e 0x14ac1c78100809f)))) (q (q (q (w 0xbc003807500ba 0x4b40ed89191602 0x1bf420b890f0822 0xf0c2f287150e6a) (w 0xbfc08a894f1816 0x35c05e809f062a 0xc40e862f018e 0x204336869f0be2)) (q (w 0x2fe403c804f01fe 0x17602780790be2 0x1e404f80b310b9 0x15c017870080eb) (w 0x3cc073407b8092 0xbfc063808500f6 0x1d0420f8c3680f7 0x243c38f813b00f6))) (q (q (w 0xbfc06b80750192 0x1e402e80ed022a 0x1d602780ff018e 0x2c0203dc10300f1) (w 0x1ea040c2c90822 0x2d8c017407580ea 0x1f405d862f010a 0x66c0b186630162)) (q (w 0x13a017c29f018e 0x60c105407b8bfa 0xb546058017131a 0x19c4313865d0d76) (w 0x31c55c827b0cd6 0x5e11180c305fe 0x19c411d81d505a9 0x278433486191172))))))))) (q (q (q (q (q (q (q (w 0x5c0e988930e6a 0x14dc06181730cb2 0x152200bc09b0446 0x17c0038527071e) (w 0x1f405d8085025a 0x207438a8017023e 0xbc04b80a100f6 0xb6c06b80bd02fa)) (q (w 0x1e400180ff16e2 0x5e027829f0afe 0x5c1ee85fd0fed 0x17403a804f00f2) (w 0x8242938076802f 0xbe510859514aa 0x1e942fe80170209 0x5e070804f002e))) (q (q (w 0x5a027c0c905b1 0x1e406b80bd021e 0x1760598022802f 0x5c03c8003013e) (w 0x1ee202fc5e301fe 0x87a02fc05f060a 0xf6c40e40758032 0x1e4001805f00ef)) (q (w 0x3fc03a801680f7 0x1ee02f807b00f2 0x1ec3dc83df0f79 0x1da02fc07900be) (w 0x1e4001805f0be2 0x5c02f85f100ea 0x17a03dc07901fe 0x1e403d81df0be2)))) (q (q (q (w 0x1e400187c080bf 0x1ec00c879a80f7 0x3b204ec01701fe 0x8a04fc09d0bfa) (w 0x1c2c04080b18bfa 0x1ca424887a700d2 0x27c00c8b050f66 0x17c03c800301ae)) (q (w 0x2740c7805b01fe 0xc03b4081802e 0x20403a807780f2 0x1d600b80ff00f2) (w 0x1d400183dd0ff5 0xc14403408180f2 0x2742488242813b 0x1e8426e88c2813b))) (q (q (w 0x3fc04e80150f66 0x35c03a818f00be 0x56040801700f2 0x10444d982b70051) (w 0xa606b850100f2 0x1e40c580c90345 0x17c4027807880bf 0x2a8403c404f80be)) (q (w 0x183c1d184f680bf 0xe9c122867d0d06 0xe041bf88690d12 0x3a413586270c5a) (w 0x284099808b00a2 0x14617f84ab00b6 0x2c1402780a70029 0x62c03d80ff002e))))) (q (q (q (q (w 0x1d603c888700f2 0x13c42182c70029 0x26203dc0790006 0x107c06c87190052) (w 0x20ac03d87370182 0xc03a801701fe 0x2dc04c407b80f2 0x210c03d80690e32)) (q (w 0x13c00a80790006 0x1a603a801700b6 0x1d2028c29d00a1 0x16203dc0ff030e) (w 0x20b4186888d0216 0x14442581510e72 0x1d406b85fd0342 0x5c0348b0500b6))) (q (q (w 0x14603d807901fe 0x1c7c446810b17d9 0xa405240598e0a 0x5c00a825700b2) (w 0x1c5a014c07901ae 0x540148835016e 0x1a42fe8b0500a2 0x1ec07f801700ea)) (q (w 0xd043f1802a8053 0x297a015c64d0c36 0xac34686bf0426 0x184c30886cd15c6) (w 0x7f40bd81810146 0x11740d880cf0116 0x14dc014858102b2 0x4ec02d804f01ae)))) (q (q (q (w 0x5c255858f00ea 0xa607f806905fe 0xa43f882c70e59 0x5c07f8069160a) (w 0x1dc014c04f002a 0x3041ed87348057 0xb1c20b80630aaa 0x1e42017c0b7005e)) (q (w 0x54027848b07b6 0x1212028c0790052 0x256c0c9855903de 0x21a446487510d12) (w 0x18b421484250136 0x8742aa80110c4e 0xa7c02880c10252 0x14dc017890f0afe))) (q (q (w 0x12ac2c7805b00ea 0x3fc01582ff002e 0x5402780290916 0xa402f807901ae) (w 0x149c47c88448023 0x54163807a802f 0x1c4405b8a408053 0x1cc44a1841f01b2)) (q (w 0x5400883dd0052 0x1e403d807501fe 0x1e400881de802b 0xe440054011802a) (w 0xe2c00b803a8017 0x255a00ac1eb0982 0x3c0084017826a 0xa621b80908023)))))) (q (q (q (q (q (w 0xe2c2198071155d 0x2e40dc402b8082 0x7c40a68027036e 0x17c4487402f8022) (w 0x3c1ea88588077 0x214c0228b648083 0x1044eb801107aa 0xf540078089001e)) (q (w 0x10400780aa8083 0x5a40b3801a808b 0x9400e8285036e 0xca00dc011022e) (w 0x7c13181770092 0xe41c184a505fe 0x17c442e849110aa 0x243c00188410276))) (q (q (w 0x31c08b8025003a 0x6c3d887cb0022 0x6e0228041000a 0xce022803b0f95) (w 0x27ea01cc0390089 0x1401c8023160a 0xc420890f0082 0x217200dc01b008a)) (q (w 0x21a00dc01b0066 0x6a011c011004a 0x6e02080450166 0x6a019c3d50165) (w 0x1adc12c40398bca 0x1cc00b403b84f6 0xbb4202810d01e2 0x62200bc0110282)))) (q (q (q (w 0x5a020c0cb015a 0x17f400d401780d6 0x3c41287c9008b 0x3c40a83d1009f) (w 0x106008804080a3 0xa0c08f86db0389 0x6a45548acb03ea 0x102401a81d10332)) (q (w 0x152442d85290a4e 0x4b41cd85e501a2 0x9ec3138c0b0dfe 0x31c401801b05fe) (w 0x740ce830500a2 0x44007804f0236 0x20fc01582cc806b 0x3c00d811b006a))) (q (q (w 0x1441df8095009e 0xae00787c9001e 0xc1402883bf01e9 0x5401c885a806b) (w 0x20fc01a8825077e 0x200c01580510032 0x3c3e4800f060a 0x540aa87c8802b)) (q (w 0x5a200ac00f0036 0xae0088167029a 0x1fac015811b0129 0xbc14280410172) (w 0x1ebc0f8801d029a 0xae008800f002a 0x18b4083868901b9 0x12ac060821d0c4e))))) (q (q (q (q (w 0xb1c39f402f85fe 0x5b4282802f006b 0xe442d85a1108a 0xc1440180510056) (w 0x543d7808f107e 0xefc04a8011001e 0x3c3e4800f00a2 0xae2fe87a4802b)) (q (w 0x11da017c3d50029 0xab412782f5159e 0xe6008801b0b82 0x541ed80451011) (w 0xbc3dd404f805e 0x6ec0d3402f809e 0x5401283db0036 0x2d9c011404f8022))) (q (q (w 0x179402780390772 0x45c00e80930036 0x760088015004a 0x6c00c85fd03bd) (w 0x7600a802f003a 0xf6c00e85fd1039 0x7600a80030036 0x7400d83db0055)) (q (w 0x6ec524401d802a 0x5400e801b004a 0x643e040238022 0xc1401187b90057) (w 0xbc00e80150006 0xbe526801a8047 0x52011c023003a 0x1e6c00e80230316)))) (q (q (q (w 0x6b453e401d803a 0x4400e80150b36 0x20f4582873c803b 0x74022802e8047) (w 0xe62fd890a805f 0x6c00a802f003a 0x5600a802f0316 0x59200dc0110225)) (q (w 0x440c4401d8022 0x11600881c4805f 0x2b2027c01105d9 0x4405a40518022) (w 0x17e00881f080b3 0x8fa031c0110459 0x4406f40698022 0x1c6008825080d7))) (q (q (w 0xaea000c0110001 0x4412940738022 0x1de00881ae80eb 0x3ea03cc0110199) (w 0x440d6407b8022 0x9600880248103 0x52a029c01100a5 0x4401f40878022)) (q (w 0x226008814c807f 0x9a045c0110221 0x4402540278022 0x1cd403e8a3e8023) (w 0x1f648788588097 0x2d92047c00f1049 0x192048c08f0baa 0xba049c05100b2))))))) (q (q (q (q (q (q (w 0x1ea017c059010e 0xbc032805101aa 0x169c02f8089004e 0x1460ec820a804f) (w 0x1202cc3d50121 0x16048805903c6 0x1662f182cb0012 0x1203dc09712a5)) (q (w 0x16062805905a2 0x1f2202cc00f1065 0x3c097408787aa 0x214a002c00507b6) (w 0x5402c4091801e 0x1c6038889280b3 0x214c04ac605011d 0x216403f809787a2))) (q (q (w 0x14007885b102a 0x1fe00788590012 0xf4404740998bfa 0x26e00788150132) (w 0x26604c83d9011d 0x459984170119 0x142000c0fd080a 0xa8c3af82d50cb6)) (q (w 0x5742fd80010e3a 0x4c60580e30dfe 0x209433886270d5a 0xb6c09485fd04f6) (w 0x1a0403f857d08ba 0x60c06380f908fe 0x127c04d82ff003e 0x1ebc02c80991006)))) (q (q (q (w 0x9fc0844001801e 0xbfc24f813700ae 0xa400b4013800a 0x4ec0548825010a) (w 0x2dda00bc00510b6 0x4240a081990092 0x20941cd812d0d9e 0x5c15a815d0bf6)) (q (w 0x439f80130dfe 0x1ebc06380991006 0x1fc04d800f10b6 0x600282db00b2) (w 0x24c032806b0465 0xdc03140138b42 0x9bc01e88450116 0xbc03a801302ce))) (q (q (w 0xb142d0808900be 0x1184000800f10b6 0x600a800508fe 0x7b4005894b15c1) (w 0x4e00a811d0a42 0x23c29080110565 0x20fc42d88150086 0x25c0028001001e)) (q (w 0xad4008c00f102a 0x20c0164017801e 0x1484037812d015e 0x5741ec8013023a) (w 0x20fc3d7885b0012 0x5c41280110002 0xda008c005001e 0x10400e8065007a))))) (q (q (q (q (w 0x9c06d808900be 0x1cec42282c70116 0x3c42d883f029e 0x4008805f0112) (w 0x140cb4001800a 0x181401988548023 0x401280110376 0x4c019890e8027)) (q (w 0xe42fe80138002 0x401280110376 0x3c3e440018026 0xa84009c0010023) (w 0x6ec3e385f90002 0x1ef400980250f9a 0x4c1ed80050002 0x400a80728003))) (q (q (w 0x4c1ee82b48027 0x293a00bc3dd0f92 0x3c00b401d8166 0x5c1ee8824802f) (w 0x240394017801e 0x290400fc0150002 0x5e00b87f70f72 0x20402f82c500e9)) (q (w 0x9e1ec8016804b 0x9c00b800f0611 0x9e00281b4802f 0x1cc07580030161) (w 0x400a8017005b 0x12c0018030805f 0xbc018c7a5104a 0xbe000801700b6)))) (q (q (q (w 0xc40e801905a5 0xc2019c7a5104a 0x3c02d802f003e 0xb200fc001002e) (w 0x1c40198001002a 0x9c00b800f003e 0x2c14420401f8002 0x3ac00185fd00a6)) (q (w 0xb600a800100e6 0x422017c079185d 0x20741ea88090182 0x209439a890f0006) (w 0x16c016881b0fae 0x54002802f007e 0x7c00782c70002 0xf8200fc027002e))) (q (q (w 0x1e6a016c013077e 0xb400180010056 0x5c3de83150026 0x21c1f04013803e) (w 0x1a403d88668057 0x1cac3e0806705fe 0x204001805b00be 0xb1c3de889b0002)) (q (w 0x21c3dd802b004a 0x7c009800f005e 0x4e00b8315004e 0x54000801900e5) (w 0xc1038852803f 0x5c039801f107a 0x5400080131046 0xc1638022803f)))))) (q (q (q (q (q (w 0x215c039800f10a6 0x4c411801f0f5a 0x540008005002e 0x2abc2b4803a8027) (w 0x2f6200fc5210b3a 0x8e0098005001e 0x189c20b8619003d 0x2bc39f80e70042)) (q (w 0x64063805b107e 0xea00fc3db0002 0x39c2b486270c32 0x2a42ce8521155e) (w 0xf6c21b80c7107e 0x16c00c801f0052 0x3c4b089630002 0x660098023002e))) (q (q (w 0x20fc08480c10069 0x112403b807d00b6 0x41ed88330fd2 0x1bfa002c005002a) (w 0x6c5998045009a 0x20cc25b804f080a 0x11200dc0150002 0x7940f381530126)) (q (w 0x7fc0068547000e 0x6c38e82a305aa 0xfc02f8aaf0ad2 0x112403b807d07b6) (w 0x1e0f6800b0a42 0x5dc13480470125 0x24ac0308063008a 0x7fc02a88b70442)))) (q (q (q (w 0x46400682fb00da 0x1c20b8409033e 0x192433b82bf108a 0x189c316862f0c66) (w 0xb1c39f80c113ea 0xf4440a80050a42 0xf6c0078833096e 0x8c00b805b062a)) (q (w 0x6401f805f0026 0x42002c0150002 0x16009800507b6 0x4c00283db0121) (w 0x1fdc1e98808800b 0x1e000801500e6 0x3c42c801d104d 0x1429b8007077e))) (q (q (w 0x142fd80070012 0x20141e882f6800f 0x142fd800707b2 0x5403982d2800f) (w 0xefc02e40098002 0x1404a80030012 0x23a004c001000e 0x2e000801500e6)) (q (w 0x209a006c6050009 0x2c1df800d04aa 0x166c04080ee8017 0x14dc004800b0006) (w 0x540038315000a 0x600285fb0002 0x26c29b800f02b9 0xf6c0004003800a))))) (q (w 0xe00880018006 0x1e00180010c19 0x1429b801d0f79 0x40018007077e) (w 0x41ed80028003 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h64 h81 h95 h96 h106 h108 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742937 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4110,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1187,(R u106 Z2366 106),(R u64 Z3282 64)⟩,⟨Z400,(R u85 Z1478 85),Z2615,Z3639⟩,⟨Z678,Z1774,Z2790,Z3916⟩,⟨Z946,Z2022,(R u57 Z2955 57),(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4136,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1235,Z2392,Z3385⟩,⟨(R u12 Z471 12),Z1514,Z2651,Z3724⟩,⟨(R u12 Z778 12),(R Z1842 u44 44),Z2837,Z3960⟩,⟨Z990,Z2064,(R u121 Z3038 121),Z4053⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4152,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1314 u28 28),Z2427,Z3505⟩,⟨(R u12 Z519 12),(R u95 Z1595 95),Z2674,Z3810⟩,⟨Z812,(R u101 Z1901 101),Z2901,Z3979⟩,⟨Z1041,(R Z2191 u44 44),Z3158,(R Z4072 u96 96)⟩⟩,⟨⟨(R Z192 u76 76),(R (R Z1366 u28 28) u31 31),(R Z2537 u81 81),Z3568⟩,⟨(R (R u12 Z587 12) u44 44),(R u101 (R u65 Z1698 65) 101),Z2692,Z3864⟩,⟨Z904,(R u37 Z1959 37),(R u121 Z2935 121),Z4017⟩,⟨(R u85 Z1107 85),(R u108 (R Z2274 u76 76) 108),(R u64 Z3265 64),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4124,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1200,Z2370,Z3319⟩,⟨Z405,(R u95 (R u85 Z1487 85) 95),Z2636,Z3656⟩,⟨Z709,Z1808,Z2794,Z3943⟩,⟨Z959,Z2043,(R u57 Z3003 57),Z4040⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4140,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1248 57),Z2400,Z3433⟩,⟨Z491,Z1519,Z2656,Z3763⟩,⟨(R u12 Z783 12),(R u108 Z1849 108),Z2841,Z3965⟩,⟨(R Z1015 u28 28),(R u121 (R u106 Z2093 106) 121),Z3052,Z4058⟩⟩,⟨⟨⟨Z141,Z4157,Z141,Z141⟩,Z1328,Z2435,Z3512⟩,⟨Z524,(R u95 Z1599 95),Z2678,Z3823⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1911 37),(R Z2910 u128 128),Z3985⟩,⟨(R u85 Z1064 85),(R Z2195 u44 44),Z3204,(R Z4076 u96 96)⟩⟩,⟨⟨(R Z294 u69 69),(R u95 Z1373 95),Z2565,Z3574⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z1724,Z2697,Z3881⟩,⟨Z923,(R u37 Z1971 37),(R u121 Z2939 121),Z4021⟩,⟨Z1129,(R u101 Z2313 101),(R u64 Z3270 64),Z4097⟩⟩⟩,⟨⟨⟨⟨Z35,Z4128,Z35,Z35⟩,Z1215,(R u106 Z2374 106),Z3325⟩,⟨(R u65 Z440 65),Z1500,Z2643,Z3663⟩,⟨Z721,Z1813,Z2798,Z3949⟩,⟨Z969,Z2051,(R u57 Z3014 57),Z4045⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4144,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 Z1271 121),Z2414,Z3439⟩,⟨(R u106 Z503 106),Z1543,Z2660,Z3780⟩,⟨(R u12 Z789 12),(R u37 (R Z1888 u5 5) 37),Z2855,Z3969⟩,⟨Z1023,(R u108 (R u106 Z2144 106) 108),(R u57 Z3124 57),Z4063⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4161,(R u12 Z155 12),(R u12 Z155 12)⟩,(R Z1338 u122 122),Z2465,Z3521⟩,⟨Z532,(R u64 Z1622 64),Z2682,Z3841⟩,⟨Z883,(R u101 Z1934 101),(R u57 Z2917 57),Z3999⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u108 (R u106 Z2250 106) 108),(R Z3209 u122 122),Z4080⟩⟩,⟨⟨Z332,Z1422,Z2580,Z3614⟩,⟨Z622,(R u106 Z1752 106),(R u37 (R u21 Z2719 21) 37),Z3901⟩,⟨(R Z930 u81 81),(R u101 Z1995 101),(R u121 Z2943 121),Z4026⟩,⟨(R u21 Z1145 21),Z2329,(R u64 Z3274 64),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4132,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1224,Z2383,Z3337⟩,⟨(R u12 Z460 12),Z1507,Z2647,Z3716⟩,⟨(R Z749 u31 31),Z1825,Z2806,Z3954⟩,⟨Z980,Z2056,(R u121 Z3028 121),Z4049⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4148,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1309 u28 28),Z2420,Z3467⟩,⟨Z512,(R Z1547 u96 96),Z2664,Z3786⟩,⟨(R u12 Z795 12),(R u101 Z1894 101),(R u64 Z2868 64),Z3975⟩,⟨Z1037,(R u108 (R u106 Z2158 106) 108),(R u121 Z3143 121),(R Z4067 u96 96)⟩⟩,⟨⟨⟨Z160,Z4165,Z160,Z160⟩,(R (R Z1362 u28 28) u31 31),(R Z2485 u128 128),Z3546⟩,⟨Z558,(R u37 (R u1 Z1672 1) 37),Z2686,Z3860⟩,⟨Z898,(R u101 Z1939 101),(R u57 Z2926 57),Z4009⟩,⟨(R u21 Z1080 21),(R u108 (R u106 Z2260 106) 108),Z3251,Z4086⟩⟩,⟨⟨Z346,(R (R Z1441 u76 76) u96 96),(R Z2591 u122 122),Z3619⟩,⟨(R Z665 u69 69),Z1761,(R u101 (R u85 Z2746 85) 101),Z3906⟩,⟨Z941,(R u101 Z1999 101),(R u57 Z2948 57),Z4031⟩,⟨(R u85 Z1168 85),Z2359,(R u64 Z3278 64),Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4111,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1193,(R u106 Z2367 106),(R u64 Z3283 64)⟩,⟨Z402,(R u85 Z1481 85),Z2616,Z3641⟩,⟨Z700,Z1785,Z2791,Z3917⟩,⟨Z954,Z2028,Z2999,Z4036⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4137,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u57 Z1239 57),Z2394,Z3388⟩,⟨(R u12 Z473 12),Z1516,Z2652,Z3756⟩,⟨Z780,(R Z1843 u44 44),Z2838,Z3961⟩,⟨(R Z1011 u28 28),(R u57 Z2076 57),(R u121 Z3039 121),Z4055⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4153,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1317,Z2428,Z3508⟩,⟨(R u12 Z520 12),(R u95 Z1596 95),Z2675,Z3811⟩,⟨Z818,(R u101 (R Z1904 u69 69) 101),(R Z2906 u128 128),Z3980⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2192 u44 44),Z3192,(R Z4073 u96 96)⟩⟩,⟨⟨(R Z193 u76 76),(R Z1367 u31 31),Z2541,Z3569⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),(R u101 (R u65 Z1703 65) 101),Z2693,Z3866⟩,⟨Z906,(R u37 Z1960 37),(R u121 Z2936 121),Z4018⟩,⟨(R u85 Z1108 85),Z2276,(R u64 Z3267 64),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4125,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1205,Z2371,Z3321⟩,⟨(R u1 Z408 1),(R u95 (R u85 Z1488 85) 95),Z2639,Z3658⟩,⟨Z714,Z1810,Z2795,Z3945⟩,⟨Z962,Z2045,(R u57 Z3011 57),Z4041⟩⟩,⟨⟨⟨Z88,Z4141,Z88,Z88⟩,(R u57 Z1251 57),Z2401,Z3434⟩,⟨(R u106 Z492 106),Z1532,Z2657,Z3764⟩,⟨(R u12 Z784 12),(R u108 Z1855 108),Z2842,(R Z3966 u96 96)⟩,⟨Z1016,(R u121 (R u106 Z2096 106) 121),(R (R Z3076 u28 28) u44 44),Z4060⟩⟩,⟨⟨⟨Z147,Z4158,Z147,Z147⟩,Z1331,(R u64 Z2443 64),Z3514⟩,⟨Z528,(R (R u95 Z1600 95) u96 96),Z2679,Z3824⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1913 37),(R Z2911 u128 128),(R Z3987 u96 96)⟩,⟨(R u85 Z1066 85),(R u108 Z2197 108),(R (R Z3205 u122 122) u128 128),(R Z4077 u96 96)⟩⟩,⟨⟨(R Z298 u69 69),(R u95 Z1378 95),Z2567,Z3577⟩,⟨Z618,Z1728,Z2700,Z3889⟩,⟨Z924,(R u101 Z1985 101),(R u121 Z2940 121),Z4022⟩,⟨(R u21 Z1130 21),(R u101 Z2317 101),(R u64 Z3271 64),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4129,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1218,Z2375,Z3327⟩,⟨(R u65 Z441 65),Z1501,Z2644,Z3665⟩,⟨Z723,Z1815,Z2802,Z3951⟩,⟨Z970,Z2052,(R u57 Z3015 57),Z4046⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4145,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u121 Z1277 121),Z2416,Z3460⟩,⟨(R u106 Z504 106),Z1544,Z2661,Z3782⟩,⟨(R u12 Z790 12),(R u101 Z1889 101),Z2856,Z3971⟩,⟨Z1026,(R u106 Z2152 106),(R u121 Z3132 121),Z4064⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4162,(R u12 Z156 12),(R u12 Z156 12)⟩,(R Z1339 u122 122),(R u108 Z2466 108),Z3524⟩,⟨Z550,(R u64 Z1626 64),Z2683,Z3854⟩,⟨Z894,(R u101 Z1936 101),(R u57 Z2918 57),Z4001⟩,⟨Z1076,(R u108 (R u106 Z2251 106) 108),(R (R Z3210 u122 122) u128 128),Z4083⟩⟩,⟨⟨Z333,Z1424,Z2586,Z3615⟩,⟨Z645,Z1754,(R u101 (R u85 Z2736 85) 101),Z3902⟩,⟨(R Z932 u81 81),(R u101 Z1996 101),(R u121 Z2944 121),Z4027⟩,⟨(R u85 Z1156 85),Z2333,(R u64 Z3275 64),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4133,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1227,Z2387,Z3339⟩,⟨(R u12 Z462 12),Z1511,Z2648,Z3718⟩,⟨(R u95 Z753 95),Z1828,Z2813,Z3957⟩,⟨Z982,Z2057,(R u121 Z3029 121),(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4149,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1310 u28 28),Z2424,Z3488⟩,⟨(R u12 Z515 12),(R Z1550 u96 96),Z2665,Z3789⟩,⟨(R u12 Z796 12),(R u101 Z1895 101),Z2888,Z3976⟩,⟨Z1038,(R u106 Z2161 106),(R u121 Z3144 121),(R Z4069 u96 96)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4166,(R u12 Z161 12),(R u12 Z161 12)⟩,(R (R Z1363 u28 28) u31 31),Z2488,Z3550⟩,⟨(R Z560 u76 76),(R u37 (R u1 Z1677 1) 37),Z2688,Z3861⟩,⟨Z899,(R u101 Z1941 101),(R u57 Z2927 57),Z4011⟩,⟨(R u85 Z1103 85),(R u108 (R u106 Z2261 106) 108),(R u95 Z3252 95),Z4087⟩⟩,⟨⟨Z353,(R (R Z1443 u76 76) u96 96),(R Z2592 u122 122),Z3620⟩,⟨(R Z668 u69 69),Z1765,Z2753,Z3908⟩,⟨Z943,Z2009,(R u57 Z2950 57),Z4032⟩,⟨(R u95 (R u85 Z1169 85) 95),(R u106 Z2361 106),(R u64 Z3279 64),Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4112,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1197,(R u106 Z2368 106),(R u64 Z3284 64)⟩,⟨Z403,(R u85 Z1482 85),Z2618,Z3652⟩,⟨Z703,Z1797,Z2792,Z3940⟩,⟨Z956,Z2029,(R u57 Z3001 57),Z4037⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4138,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u57 Z1242 57),Z2395,Z3417⟩,⟨Z476,Z1517,Z2653,Z3758⟩,⟨Z781,(R Z1844 u44 44),Z2839,Z3963⟩,⟨(R Z1013 u28 28),(R u57 Z2080 57),(R u121 Z3040 121),Z4056⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4155,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1325,Z2430,Z3509⟩,⟨(R u12 Z521 12),(R u95 Z1597 95),Z2676,Z3820⟩,⟨(R (R Z824 u76 76) u96 96),Z1905,(R Z2907 u128 128),Z3981⟩,⟨(R u85 Z1060 85),(R Z2193 u44 44),Z3193,(R Z4074 u96 96)⟩⟩,⟨⟨Z287,(R u95 Z1368 95),Z2562,Z3570⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u101 (R u65 Z1704 65) 101),Z2694,Z3868⟩,⟨Z920,(R u37 Z1961 37),(R u121 Z2937 121),(R Z4019 u96 96)⟩,⟨(R u85 Z1109 85),(R u37 Z2287 37),(R u64 Z3268 64),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4126,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1206,(R u106 Z2372 106),Z3322⟩,⟨(R u1 Z411 1),(R u85 Z1490 85),Z2641,Z3660⟩,⟨Z718,Z1811,Z2796,(R Z3946 u96 96)⟩,⟨Z967,Z2046,(R u57 Z3012 57),Z4042⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4142,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u121 Z1265 121),Z2411,Z3436⟩,⟨(R u106 Z495 106),Z1533,Z2658,Z3775⟩,⟨Z787,(R u108 Z1858 108),Z2849,Z3967⟩,⟨Z1020,(R u121 (R u106 Z2100 106) 121),(R u108 Z3088 108),Z4061⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4159,(R u12 Z149 12),(R u12 Z149 12)⟩,(R Z1336 u122 122),(R Z2457 u44 44),Z3515⟩,⟨Z530,(R (R u95 Z1603 95) u96 96),Z2680,Z3825⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1932 101),(R u57 Z2914 57),Z3993⟩,⟨(R u85 Z1068 85),(R u108 Z2201 108),(R (R Z3206 u122 122) u128 128),(R Z4078 u96 96)⟩⟩,⟨⟨Z300,(R u95 Z1384 95),Z2568,Z3578⟩,⟨Z619,(R Z1734 u42 42),(R u37 (R u21 Z2710 21) 37),Z3896⟩,⟨Z927,(R u101 Z1986 101),(R u121 Z2941 121),Z4024⟩,⟨(R u21 Z1133 21),(R u101 Z2322 101),(R u64 Z3272 64),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4130,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1220,Z2379,Z3328⟩,⟨Z455,Z1503,Z2645,Z3668⟩,⟨Z724,Z1818,Z2803,Z3952⟩,⟨Z971,Z2053,(R u121 Z3026 121),Z4047⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4146,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1282 u81 81),Z2417,Z3462⟩,⟨(R u106 Z505 106),Z1545,Z2662,Z3783⟩,⟨Z793,(R u101 Z1890 101),Z2858,Z3972⟩,⟨Z1030,(R u108 (R u106 Z2154 106) 108),(R u121 Z3137 121),(R Z4065 u96 96)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4163,(R u12 Z158 12),(R u12 Z158 12)⟩,(R Z1340 u122 122),(R u108 Z2468 108),Z3525⟩,⟨Z554,(R (R Z1627 u28 28) u31 31),Z2684,Z3858⟩,⟨Z896,(R u101 Z1937 101),(R u57 Z2921 57),Z4003⟩,⟨(R u21 Z1077 21),(R u108 (R u106 Z2252 106) 108),Z3211,Z4084⟩⟩,⟨⟨Z334,Z1429,(R Z2588 u122 122),Z3616⟩,⟨Z648,(R u106 Z1755 106),(R u101 (R u85 Z2742 85) 101),(R Z3903 u96 96)⟩,⟨(R Z934 u81 81),(R u101 Z1997 101),(R (R u121 Z2945 121) u122 122),Z4029⟩,⟨(R u95 (R u85 Z1157 85) 95),(R u106 Z2356 106),(R u64 Z3276 64),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4134,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1229 u96 96),Z2388,Z3341⟩,⟨Z465,Z1512,Z2649,Z3721⟩,⟨(R u95 Z764 95),(R Z1839 u44 44),Z2823,Z3958⟩,⟨(R Z983 u81 81),Z2059,(R u121 Z3036 121),Z4051⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4150,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1311 u28 28),Z2425,Z3495⟩,⟨(R u12 Z516 12),(R u95 Z1591 95),Z2666,Z3791⟩,⟨Z805,(R u101 Z1896 101),Z2897,Z3977⟩,⟨Z1039,(R (R u106 Z2168 106) u122 122),(R u121 Z3150 121),(R Z4070 u96 96)⟩⟩,⟨⟨⟨Z173,Z4167,Z173,Z173⟩,(R (R Z1364 u28 28) u31 31),(R u57 Z2490 57),Z3563⟩,⟨(R Z561 u76 76),(R u37 (R u1 Z1678 1) 37),Z2690,Z3862⟩,⟨Z901,Z1957,(R u57 Z2928 57),Z4013⟩,⟨(R u85 Z1104 85),(R u108 (R u106 Z2263 106) 108),(R u95 Z3253 95),Z4088⟩⟩,⟨⟨Z359,(R (R Z1445 u76 76) u96 96),(R Z2593 u122 122),Z3632⟩,⟨Z671,Z1770,Z2770,Z3909⟩,⟨Z944,Z2011,(R u57 Z2951 57),Z4033⟩,⟨(R u95 (R u85 Z1170 85) 95),(R u106 Z2362 106),(R u64 Z3280 64),Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4113,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1199,Z2369,(R u64 Z3285 64)⟩,⟨Z404,(R u95 (R u85 Z1484 85) 95),Z2630,Z3653⟩,⟨Z705,Z1801,Z2793,Z3941⟩,⟨Z957,Z2030,(R u57 Z3002 57),Z4038⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4139,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1245 57),Z2399,Z3432⟩,⟨(R Z484 u42 42),Z1518,Z2655,Z3762⟩,⟨(R u12 Z782 12),(R u108 Z1846 108),Z2840,Z3964⟩,⟨(R Z1014 u28 28),(R u57 Z2083 57),(R u121 Z3041 121),Z4057⟩⟩,⟨⟨⟨Z139,Z4156,Z139,Z139⟩,Z1326,Z2434,Z3510⟩,⟨(R u12 Z522 12),(R u95 Z1598 95),Z2677,Z3821⟩,⟨(R (R Z826 u76 76) u96 96),(R u37 Z1906 37),(R Z2909 u128 128),Z3983⟩,⟨(R u85 Z1062 85),(R Z2194 u44 44),Z3194,(R Z4075 u96 96)⟩⟩,⟨⟨Z288,(R u95 Z1372 95),Z2563,Z3572⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z1712,Z2696,Z3875⟩,⟨Z922,(R u37 Z1970 37),(R u121 Z2938 121),Z4020⟩,⟨(R u85 Z1111 85),(R u101 Z2310 101),(R u64 Z3269 64),Z4096⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4127,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1214,(R u106 Z2373 106),Z3323⟩,⟨(R u65 Z434 65),(R u85 Z1493 85),Z2642,Z3661⟩,⟨Z719,Z1812,Z2797,Z3948⟩,⟨Z968,Z2047,(R u57 Z3013 57),Z4043⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4143,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u121 Z1268 121),Z2412,Z3437⟩,⟨Z502,Z1536,Z2659,Z3776⟩,⟨(R u12 Z788 12),(R u108 Z1859 108),Z2850,Z3968⟩,⟨Z1022,(R u121 Z2109 121),(R (R Z3100 u122 122) u128 128),Z4062⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4160,(R u12 Z150 12),(R u12 Z150 12)⟩,(R Z1337 u122 122),(R u108 Z2462 108),Z3517⟩,⟨Z531,(R u64 Z1621 64),Z2681,Z3830⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1933 101),(R u57 Z2916 57),Z3997⟩,⟨(R u85 Z1073 85),Z2222,(R (R Z3207 u122 122) u128 128),Z4079⟩⟩,⟨⟨(R Z323 u5 5),Z1391,Z2579,Z3579⟩,⟨Z621,(R Z1737 u42 42),(R u37 (R u21 Z2716 21) 37),Z3897⟩,⟨Z929,(R u101 Z1987 101),(R u121 Z2942 121),Z4025⟩,⟨(R u21 Z1142 21),Z2325,(R u64 Z3273 64),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4131,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1221,Z2382,Z3335⟩,⟨Z459,Z1506,Z2646,Z3670⟩,⟨(R Z747 u31 31),Z1822,Z2804,Z3953⟩,⟨Z972,Z2054,(R u121 Z3027 121),Z4048⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4147,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1288,Z2418,Z3465⟩,⟨(R Z506 u76 76),Z1546,Z2663,Z3784⟩,⟨(R u12 Z794 12),(R u101 Z1891 101),Z2859,Z3974⟩,⟨Z1036,(R u108 (R u106 Z2156 106) 108),(R u121 Z3138 121),(R Z4066 u96 96)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4164,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1341,Z2470,Z3545⟩,⟨Z555,(R u37 (R u1 Z1666 1) 37),Z2685,Z3859⟩,⟨Z897,(R u101 Z1938 101),(R u57 Z2922 57),Z4006⟩,⟨(R u21 Z1078 21),(R u108 Z2255 108),(R u64 Z3219 64),Z4085⟩⟩,⟨⟨Z335,Z1435,(R Z2589 u122 122),Z3618⟩,⟨Z651,(R u106 Z1758 106),(R u101 (R u85 Z2745 85) 101),Z3904⟩,⟨Z936,(R u101 Z1998 101),(R u57 Z2947 57),Z4030⟩,⟨(R u95 (R u85 Z1166 85) 95),Z2358,(R u64 Z3277 64),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4135,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1230 u96 96),Z2389,Z3384⟩,⟨(R u12 Z470 12),Z1513,Z2650,Z3722⟩,⟨Z777,(R Z1840 u44 44),Z2830,Z3959⟩,⟨Z989,Z2060,(R u121 Z3037 121),Z4052⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4151,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1312 u28 28),Z2426,Z3501⟩,⟨(R u12 Z518 12),(R u95 Z1592 95),Z2667,Z3792⟩,⟨Z807,(R u101 Z1898 101),Z2898,Z3978⟩,⟨Z1040,Z2170,Z3155,(R Z4071 u96 96)⟩⟩,⟨⟨Z179,(R Z1365 u28 28),(R u121 Z2516 121),Z3564⟩,⟨(R Z563 u76 76),(R u101 (R u65 Z1692 65) 101),Z2691,Z3863⟩,⟨Z903,Z1958,(R u57 Z2929 57),Z4015⟩,⟨(R u85 Z1106 85),(R u108 Z2266 108),(R Z3258 u128 128),Z4089⟩⟩,⟨⟨Z360,(R u95 (R u85 Z1475 85) 95),Z2594,Z3635⟩,⟨Z677,Z1773,Z2777,Z3915⟩,⟨Z945,Z2016,(R u57 Z2953 57),Z4034⟩,⟨Z1182,Z2365,(R u64 Z3281 64),Z4109⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
