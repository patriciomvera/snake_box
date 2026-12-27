import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2693879 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424615) (lf 57349) (lf 57349)) (lf 55528894308389) (lf 1859779) (lf 132506789388457)) (node (node (lf 92919001391241) (lf 10200834072) (lf 92919001391241) (lf 92919001391241)) (lf 7315267629) (lf 6375989319) (lf 9445818464107210014896)) (node (node (lf 86321931657349) (lf 14362001443) (lf 86321931657349) (lf 86321931657349)) (lf 3557187603) (lf 122609976533143) (lf 1153060609204256956)) (node (node (lf 86322065875085) (lf 15435874371) (lf 86322065875085) (lf 86322065875085)) (lf 68723570860085) (lf 15101206689) (lf 3326251))) (node (node (node (lf 1409359877) (lf 3359091) (lf 1409359877) (lf 1409359877)) (lf 8412490009117514285188) (lf 6912794631) (lf 62129722662989)) (node (node (lf 113809185431687) (lf 138548666662936) (lf 113809185431687) (lf 113809185431687)) (lf 4228259887) (lf 1712209) (lf 2007219)) (node (node (lf 87421443301511) (lf 16912769148) (lf 87421443301511) (lf 87421443301511)) (lf 846776247694688404) (lf 14698569883) (lf 141303956119745)) (node (node (lf 8191210140627843072142) (lf 876628) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115557073053) (lf 8707908163813707907236) (lf 3522881))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (lf 3288670247) (lf 1477237857751449668) (lf 8855504637150434525356)) (node (node (lf 7674638256168252850316) (lf 131951865233436) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8781505959783715618958) (lf 123709085556881) (lf 16980549813)) (node (node (lf 10805780629) (lf 12080144436) (lf 10805780629) (lf 10805780629)) (lf 434217) (lf 5704884253) (lf 3416479)) (node (node (lf 53330676293657) (lf 131956428636256) (lf 53330676293657) (lf 53330676293657)) (lf 516143) (lf 9076870068535266394310) (lf 3359055))) (node (node (node (lf 13356032135) (lf 92368640737296) (lf 13356032135) (lf 13356032135)) (lf 385069) (lf 663629) (lf 1080995317913796782)) (node (node (lf 1220629) (lf 15771877406) (lf 1220629) (lf 1220629)) (lf 132504104607919) (lf 5704933445) (lf 1007707)) (node (node (lf 120407060603027) (lf 123158187999296) (lf 120407060603027) (lf 120407060603027)) (lf 8120508441) (lf 105784551419033653416149022) (lf 3490073)) (node (node (lf 106113677893777) (lf 16643981419) (lf 106113677893777) (lf 106113677893777)) (lf 141300197728433) (lf 7047274537) (lf 3318163)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309933) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88253503491431971867082756) (lf 6778691653) (lf 1117024664621449384)) (node (node (lf 9887797121271134814221) (lf 105563317338136) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 11879686309) (lf 7449731087) (lf 9445818463007429755056)) (node (node (lf 702645114753925252) (lf 15301640227) (lf 702645114753925252) (lf 702645114753925252)) (lf 12148170899) (lf 16711868569) (lf 210014909087806)) (node (node (lf 846764701413228684) (lf 1597547) (lf 846764701413228684) (lf 846764701413228684)) (lf 68723570810925) (lf 6913040483) (lf 3522869))) (node (node (node (lf 78582687194285503361908741) (lf 3252619) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 6912598055) (lf 127008023109831) (lf 68726792429645)) (node (node (lf 113811198828687) (lf 92369446043676) (lf 113811198828687) (lf 113811198828687)) (lf 7449600047) (lf 62128917192783) (lf 2023603)) (node (node (lf 118208171532423) (lf 13087604776) (lf 118208171532423) (lf 118208171532423)) (lf 9002857884217955877012) (lf 8389402715) (lf 1157563658807279808)) (node (node (lf 35736342749213) (lf 16912449620) (lf 35736342749213) (lf 35736342749213)) (lf 139100905971885) (lf 1892455) (lf 3375433))) (node (node (node (lf 4764917767) (lf 3359103) (lf 4764917767) (lf 4764917767)) (lf 92919941079177) (lf 1477237857751433224) (lf 7584211047)) (node (node (lf 1543675923) (lf 10940039198) (lf 1543675923) (lf 1543675923)) (lf 62125695688721) (lf 1080987069898670224) (lf 16577781975)) (node (node (lf 1269787) (lf 123157382692916) (lf 1269787) (lf 1269787)) (lf 532505) (lf 12839492371139302883356) (lf 3383707)) (node (node (lf 88521357631641) (lf 15301697636) (lf 88521357631641) (lf 88521357631641)) (lf 105565935583406) (lf 9076870068535266164902) (lf 3424597))) (node (node (node (lf 1677795335) (lf 13087408144) (lf 1677795335) (lf 1677795335)) (lf 1417379) (lf 893005) (lf 62129856946257)) (node (node (lf 46732801122323) (lf 11274616867) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766673) (lf 1761367) (lf 16846119099)) (node (node (lf 981871590655615122) (lf 15772155968) (lf 981871590655615122) (lf 981871590655615122)) (lf 8254906427) (lf 122610245099679) (lf 3440927)) (node (node (lf 123708011454617) (lf 136355548954736) (lf 123708011454617) (lf 123708011454617)) (lf 1153027620231151776) (lf 66527500738601) (lf 3473761)))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 1597573) (lf 1597573)) (lf 125905692598437) (lf 125907840311429) (lf 876643)) (node (node (lf 95118293049477) (lf 117657945423896) (lf 95118293049477) (lf 95118293049477)) (lf 11611185293) (lf 14027448463) (lf 811091)) (node (node (lf 5838675991) (lf 1925155) (lf 5838675991) (lf 5838675991)) (lf 3557187605) (lf 136354475983000) (lf 141304224751857)) (node (node (lf 86441664369572614550798358) (lf 16643981379) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557187741) (lf 13134568226422340206660) (lf 3522871))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (lf 127005338443943) (lf 1035945575865442498) (lf 139104396091621)) (node (node (lf 1187857) (lf 13087506460) (lf 1187857) (lf 1187857)) (lf 11879702671) (lf 62127843418129) (lf 1859795)) (node (node (lf 1253401) (lf 125355600674856) (lf 1253401) (lf 1253401)) (lf 516135) (lf 8389353501) (lf 3195139)) (node (node (lf 53328528793617) (lf 15772336214) (lf 53328528793617) (lf 53328528793617)) (lf 1564735) (lf 13208364209916567371846) (lf 3490121))) (node (node (node (lf 10134560903) (lf 3473791) (lf 10134560903) (lf 10134560903)) (lf 97318121808009) (lf 1794253) (lf 7584210991)) (node (node (lf 10134659219) (lf 10603749406) (lf 10134659219) (lf 10134659219)) (lf 62126769446953) (lf 6107603027) (lf 16712130793)) (node (node (lf 32437673615379) (lf 15772057652) (lf 32437673615379) (lf 32437673615379)) (lf 991257) (lf 53332690001999) (lf 3522833)) (node (node (lf 88521357598865) (lf 138553766936676) (lf 88521357598865) (lf 88521357598865)) (lf 4362592289) (lf 66527500755045) (lf 3359063))) (node (node (node (lf 2751602697) (lf 125353990062096) (lf 2751602697) (lf 2751602697)) (lf 1532079) (lf 15906480325) (lf 13577312605488510992432)) (node (node (lf 46732801155093) (lf 12885426211) (lf 46732801155093) (lf 46732801155093)) (lf 132503030800529) (lf 1540278906820018198) (lf 1711436586065690684)) (node (node (lf 1286173) (lf 688195) (lf 1286173) (lf 1286173)) (lf 12819325083) (lf 1843297) (lf 3227941)) (node (lf 319523) (lf 1597507) (lf 8121032745) (lf 3309923)))) (node (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (lf 99517413499013) (lf 5839118407) (lf 1925347)) (node (node (lf 918828892453732493) (lf 10201423896) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906218125) (lf 16040845519) (lf 2023669)) (node (node (lf 5838659591) (lf 16107462768) (lf 5838659591) (lf 5838659591)) (lf 33538661720085) (lf 1794139) (lf 141304224686273)) (node (node (lf 7010483411371519295630) (lf 14362001492) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 139100906021021) (lf 13134568226422339960868) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (lf 1035923583015338118) (lf 7047012421) (lf 139104396091565)) (node (node (lf 114910844559503) (lf 125354795368476) (lf 114910844559503) (lf 114910844559503)) (lf 16040452263) (lf 62128917192721) (lf 16980582645)) (node (node (lf 10330320810210796666888) (lf 131952670539816) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3422871575) (lf 8389402701) (lf 3293443)) (node (node (lf 35736342732817) (lf 125359358771296) (lf 35736342732817) (lf 35736342732817)) (lf 4362592303) (lf 13208364209366475784230) (lf 3244363))) (node (node (node (lf 11208351879) (lf 85771570872336) (lf 11208351879) (lf 11208351879)) (lf 1044931881915957412) (lf 1925327) (lf 110620845065368920025317422)) (node (node (lf 10403111059) (lf 123155906297886) (lf 10403111059) (lf 10403111059)) (lf 106114751783081) (lf 14698602707) (lf 1153058410315284712)) (node (node (lf 87421711769747) (lf 12885450816) (lf 87421711769747) (lf 87421711769747)) (lf 8120606761) (lf 6510338079) (lf 3211543)) (node (node (lf 123708011454623) (lf 136354877866086) (lf 123708011454623) (lf 123708011454623)) (lf 141300197744829) (lf 7584161895) (lf 3490135))) (node (node (node (lf 92919001325703) (lf 136349106503696) (lf 92919001325703) (lf 92919001325703)) (lf 1053944579064430754) (lf 1695823) (lf 132507192107185)) (node (node (lf 83417800140907063963435012) (lf 1335363) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8855234388183685070992) (lf 14967038151) (lf 9445872513900345131196)) (node (node (lf 4093911069) (lf 15033172035) (lf 4093911069) (lf 4093911069)) (lf 9224227824150620029082) (lf 15101321425) (lf 3326247)) (node (lf 1368227) (lf 811075) (lf 136905372803303) (lf 3457381))))) (node (node (node (node (node (lf 155655) (lf 3457383) (lf 155655) (lf 155655)) (lf 55528088969221) (lf 1613893) (lf 136904835899561)) (node (node (lf 684626317392527492) (lf 10939990040) (lf 684626317392527492) (lf 684626317392527492)) (lf 4094009381) (lf 7449731143) (lf 8892402629997261095088)) (node (node (lf 99516339658901) (lf 14362632278) (lf 99516339658901) (lf 99516339658901)) (lf 483379) (lf 9076798001593970114710) (lf 8255299679)) (node (node (lf 6936696433977169445004) (lf 15436636262) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570860061) (lf 17248821409) (lf 3178801))) (node (node (node (lf 2483101701) (lf 3391859) (lf 2483101701) (lf 2483101701)) (lf 8412526040113556504708) (lf 56630687948871) (lf 62129722662957)) (node (node (lf 96217938927759) (lf 86871887822876) (lf 96217938927759) (lf 96217938927759)) (lf 7449485359) (lf 6510223439) (lf 2056439)) (node (node (lf 118208171548823) (lf 98967321215016) (lf 118208171548823) (lf 118208171548823)) (lf 1098981675319574692) (lf 16846119067) (lf 141303419248833)) (node (node (lf 8191210140077751713934) (lf 1925204) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139101174472877) (lf 9003056068993060733092) (lf 3547567))) (node (node (node (lf 4764803079) (lf 3473789) (lf 4764803079) (lf 4764803079)) (lf 2751782921) (lf 1477224662940811272) (lf 9298240007368015970476)) (node (node (lf 7674638256168252850312) (lf 136349911810076) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1450033) (lf 132506252353681) (lf 16443547829)) (node (node (lf 10268876937) (lf 13087703092) (lf 10268876937) (lf 10268876937)) (lf 434201) (lf 8389304349) (lf 3449251)) (node (node (lf 53330676293649) (lf 136354475212896) (lf 53330676293649) (lf 53330676293649)) (lf 516127) (lf 9076870068535266394278) (lf 3490127))) (node (node (node (lf 7305658333200028598407) (lf 98965710602256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 483373) (lf 7315529805) (lf 1080995317913600174)) (node (node (lf 15944596496403) (lf 131951999451166) (lf 15944596496403) (lf 15944596496403)) (lf 106114751766697) (lf 5704933397) (lf 1007675)) (node (node (lf 120409073885339) (lf 125357211287616) (lf 120409073885339) (lf 120409073885339)) (lf 11511308769137906745368) (lf 123710025195679) (lf 3522841)) (node (node (lf 123705863938193) (lf 16644923512) (lf 123705863938193) (lf 123705863938193)) (lf 141300197630113) (lf 66528037642341) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 1106053) (lf 1106053)) (lf 88255274414894044227608610) (lf 5704818693) (lf 1925227)) (node (node (lf 86321394720901) (lf 10201096216) (lf 86321394720901) (lf 86321394720901)) (lf 12685025453) (lf 100949364644900102929432590) (lf 1007715)) (node (node (lf 810731505810817156) (lf 15302156388) (lf 810731505810817156) (lf 810731505810817156)) (lf 12550824083) (lf 16711950489) (lf 210014908956734)) (node (node (lf 846764701413179532) (lf 1925315) (lf 846764701413179532) (lf 846764701413179532)) (lf 68723570745373) (lf 106993846205060452603936802) (lf 3359031))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9463472261) (lf 9463472261)) (lf 6912532487) (lf 118211393151111) (lf 68726792429613)) (node (node (lf 927837190414786694) (lf 98966515908636) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449468943) (lf 6510223437) (lf 2056419)) (node (node (lf 711652314142883974) (lf 11274977320) (lf 711652314142883974) (lf 711652314142883974)) (lf 1098981675319459988) (lf 6510305309) (lf 1157561459784024256)) (node (node (lf 53328528793629) (lf 123159664394326) (lf 53328528793629) (lf 53328528793629)) (lf 139100905971869) (lf 57731273482279) (lf 3408201))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (lf 97318121824393) (lf 12175328519692063703106) (lf 62129856897103)) (node (node (lf 1812111379) (lf 92369580261406) (lf 1812111379) (lf 1812111379)) (lf 62125695672361) (lf 1080987069898653840) (lf 2039929)) (node (node (lf 17044376608787) (lf 125356405981236) (lf 17044376608787) (lf 17044376608787)) (lf 991297) (lf 1826911) (lf 3457287)) (node (node (lf 88521357631633) (lf 15772450916) (lf 88521357631633) (lf 88521357631633)) (lf 105015844126878) (lf 9076870067985174806694) (lf 3473749))) (node (node (node (lf 1140924421) (lf 9664364560) (lf 1140924421) (lf 1140924421)) (lf 1532077) (lf 14027432133) (lf 62129856946225)) (node (node (lf 29139004497941) (lf 11275624488) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607917) (lf 52232641470535) (lf 1135045110511911098)) (node (node (lf 981886983952629915) (lf 131954281152576) (lf 981886983952629915) (lf 981886983952629915)) (lf 94905178124558541550665754) (lf 122609976598687) (lf 3522847)) (node (node (lf 123708011454609) (lf 138554572243056) (lf 123708011454609) (lf 123708011454609)) (lf 9445602264933595480224) (lf 7047258153) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (lf 99517145063557) (lf 112163408068740) (lf 1007723)) (node (node (lf 112710479093893) (lf 123155503644696) (lf 112710479093893) (lf 112710479093893)) (lf 15906218149) (lf 14966972615) (lf 811059)) (node (node (lf 5838659603) (lf 1335403) (lf 5838659603) (lf 5838659603)) (lf 29140480991253) (lf 16644751512) (lf 141304224751841)) (node (node (lf 86441664369572614550765582) (lf 16644595832) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139101174472891) (lf 13134568226422340206628) (lf 3227961))) (node (node (node (lf 10000375941) (lf 3473785) (lf 10000375941) (lf 10000375941)) (lf 127004935774343) (lf 963883583311200390) (lf 132507057823949)) (node (node (lf 82209907429036952849072140) (lf 10469670940) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16040468655) (lf 7584096337) (lf 1859763)) (node (node (lf 1677910025) (lf 126455112319016) (lf 1677910025) (lf 1677910025)) (lf 516119) (lf 6510256205) (lf 3219847)) (node (node (lf 53330676293663) (lf 131955757547606) (lf 53330676293663) (lf 53330676293663)) (lf 4362592315) (lf 13208364209916567371814) (lf 3539273))) (node (node (node (lf 11208302727) (lf 3506559) (lf 11208302727) (lf 11208302727)) (lf 128104984289445) (lf 1925325) (lf 7449927759)) (node (node (lf 10403094675) (lf 13087522846) (lf 10403094675) (lf 10403094675)) (lf 62125695639569) (lf 5704933395) (lf 17249018101)) (node (node (lf 10404368998033204142098) (lf 131953475846196) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4362510361) (lf 6510338135) (lf 3490067)) (node (node (lf 106113677910169) (lf 15435915366) (lf 106113677910169) (lf 106113677910169)) (lf 4362575921) (lf 7047274597) (lf 3408215))) (node (node (node (lf 2751668233) (lf 126453501706256) (lf 2751668233) (lf 2751668233)) (lf 1925295) (lf 13758931085) (lf 111225344864161882050265136)) (node (node (lf 46731190509573) (lf 12886237248) (lf 46731190509573) (lf 46731190509573)) (lf 132504104607889) (lf 1540282755446259734) (lf 141304224768189)) (node (node (lf 1946378261) (lf 1597524) (lf 1946378261) (lf 1946378261)) (lf 16845889723) (lf 6510338129) (lf 3309861)) (node (lf 417827) (lf 565315) (lf 132506789404901) (lf 3375461)))) (node (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (lf 125906229502117) (lf 6912860231) (lf 2056427)) (node (node (lf 918828892453707908) (lf 15771828248) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707709976289488437388) (lf 14966972559) (lf 2056437)) (node (node (lf 84023517438318590189256710) (lf 16643981347) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11363464594523139899412) (lf 778331) (lf 141304224555201)) (node (node (lf 8191075032088930599054) (lf 15033172052) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115557138605) (lf 130307766132901) (lf 3375425))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13221666949) (lf 13221666949)) (lf 1384489) (lf 4765294601) (lf 139104127590605)) (node (node (lf 6493974569610265067656) (lf 126454307012636) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226767) (lf 132506252353743) (lf 16712114405)) (node (node (lf 10268893333) (lf 136350717116456) (lf 10268893333) (lf 10268893333)) (lf 4228177943) (lf 6510190621) (lf 3326211)) (node (node (lf 53328528777233) (lf 126458870415456) (lf 53328528777233) (lf 53328528777233)) (lf 4362592287) (lf 128108608413863) (lf 3260747))) (node (node (node (lf 13355835527) (lf 86871082516496) (lf 13355835527) (lf 13355835527)) (lf 1044928033423917192) (lf 1794243) (lf 132507192058063)) (node (node (lf 12013756563) (lf 125354929586206) (lf 12013756563) (lf 12013756563)) (lf 97318524493969) (lf 14430134419) (lf 2056315)) (node (node (lf 102815008792731) (lf 13087801408) (lf 102815008792731) (lf 102815008792731)) (lf 8120606745) (lf 6376087639) (lf 3227927)) (node (node (lf 88521223381137) (lf 138553901154406) (lf 88521223381137) (lf 88521223381137)) (lf 106115691323553) (lf 62129454243881) (lf 3539287))) (node (node (node (lf 84122371432581) (lf 138548129792016) (lf 84122371432581) (lf 84122371432581)) (lf 1417261) (lf 5436465223) (lf 141303419347177)) (node (node (lf 86321931657363) (lf 1597603) (lf 86321931657363) (lf 86321931657363)) (lf 8855301943827497320592) (lf 16577716439) (lf 1153060609606975676)) (node (node (lf 4093878293) (lf 15033983072) (lf 4093878293) (lf 4093878293)) (lf 1548349) (lf 17248821471) (lf 3162411)) (node (lf 1466531) (lf 1614019) (lf 132506789404841) (lf 3506533))))) (node (node (node (node (node (lf 548871) (lf 3506535) (lf 548871) (lf 548871)) (lf 55528357404677) (lf 5704884293) (lf 136905372803241)) (node (node (lf 756683911430455428) (lf 92369177608216) (lf 756683911430455428) (lf 756683911430455428)) (lf 7315234853) (lf 5302181903) (lf 9445818464107209818288)) (node (node (lf 99516071190661) (lf 15033172003) (lf 99516071190661) (lf 99516071190661)) (lf 417811) (lf 16711950551) (lf 7449862207)) (node (node (lf 720662262378037388) (lf 876611) (lf 720662262378037388) (lf 720662262378037388)) (lf 35738221912093) (lf 1153045214564843680) (lf 3326257))) (node (node (node (lf 2483200005) (lf 3424627) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 56630687883271) (lf 68727060930637)) (node (node (lf 96217938911367) (lf 10469269532) (lf 96217938911367) (lf 96217938911367)) (lf 4228243495) (lf 7583965263) (lf 2023651)) (node (node (lf 118207768879239) (lf 105564391079976) (lf 118207768879239) (lf 118207768879239)) (lf 1098981675319574676) (lf 1126021967331868826) (lf 1157563659344281824)) (node (node (lf 1318945) (lf 16107044948) (lf 1318945) (lf 1318945)) (lf 139101174472861) (lf 9003074083391570215076) (lf 3227975))) (node (node (node (lf 4764852231) (lf 3506557) (lf 4764852231) (lf 4764852231)) (lf 7046832169) (lf 1477237857080344584) (lf 9298226494919463764140)) (node (node (lf 7674638256168252833928) (lf 138548935098396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695688745) (lf 1080987069898670284) (lf 16712130791)) (node (node (lf 10805780617) (lf 12080283700) (lf 10805780617) (lf 10805780617)) (lf 991285) (lf 8389238813) (lf 3482023)) (node (node (lf 87045020344130017658339344) (lf 138553498501216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691405471) (lf 8781695141208057757862) (lf 3375445))) (node (node (node (lf 1122313) (lf 105562780467216) (lf 1122313) (lf 1122313)) (lf 10994736881380318609442) (lf 630853) (lf 1076488969238724782)) (node (node (lf 46730922074131) (lf 136350046027806) (lf 46730922074131) (lf 46730922074131)) (lf 97318390276241) (lf 5704818709) (lf 16980599003)) (node (node (lf 102815008776339) (lf 126456722931776) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 123710025162911) (lf 3326235)) (node (node (lf 123708011454621) (lf 16912449643) (lf 123708011454621) (lf 123708011454621)) (lf 869299194305052832) (lf 7584161893) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3211631) (lf 1204357) (lf 1204357)) (lf 99517413531813) (lf 6778560517) (lf 893035)) (node (node (lf 95118293082253) (lf 13087473688) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 14027448519) (lf 1007699)) (node (node (lf 1237015) (lf 15435874339) (lf 1237015) (lf 1237015)) (lf 837768498751226002) (lf 16644833494) (lf 210014103650366)) (node (node (lf 1302559) (lf 16107044931) (lf 1302559) (lf 1302559)) (lf 95507501207548606221221916) (lf 15504023779) (lf 3408183))) (node (node (node (lf 10000343173) (lf 3408249) (lf 10000343173) (lf 10000343173)) (lf 88859811084653856798556166) (lf 127007486173319) (lf 110016824881924623630434348)) (node (node (lf 927837191354318991) (lf 105563585773596) (lf 927837191354318991) (lf 927837191354318991)) (lf 11879702695) (lf 7583965261) (lf 2056403)) (node (node (lf 963853893275631750) (lf 117659019165736) (lf 963853893275631750) (lf 963853893275631750)) (lf 516147) (lf 8389353557) (lf 3162371)) (node (node (lf 35736342749209) (lf 125358687682646) (lf 35736342749209) (lf 35736342749209)) (lf 139100905906333) (lf 61029942616103) (lf 3424585))) (node (node (node (lf 79187223900077411688054791) (lf 3408255) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 128104984289447) (lf 1695949) (lf 62129856897071)) (node (node (lf 1812127763) (lf 98966650126366) (lf 1812127763) (lf 1812127763)) (lf 62126769446957) (lf 1728595) (lf 25233924200)) (node (node (lf 32437673631771) (lf 126455917625396) (lf 32437673631771) (lf 32437673631771)) (lf 335897) (lf 53332690034775) (lf 3326221)) (node (node (lf 106113677910173) (lf 131956697071716) (lf 106113677910173) (lf 106113677910173)) (lf 1581121) (lf 1908841) (lf 3490133))) (node (node (node (lf 1677795333) (lf 117657408552976) (lf 1677795333) (lf 1677795333)) (lf 1925293) (lf 15906513101) (lf 62129856913489)) (node (node (lf 46731190542357) (lf 12080021539) (lf 46731190542357) (lf 46731190542357)) (lf 106114751733905) (lf 1540282755446358086) (lf 2072701)) (node (node (lf 981886983818403986) (lf 136352327729216) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819341499) (lf 1008928926708973774) (lf 3326241)) (node (node (lf 1335331) (lf 138555109113976) (lf 1335331) (lf 1335331)) (lf 1153027620231053472) (lf 8121098345) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 1335431) (lf 1335431)) (lf 125906229469349) (lf 125357547602052) (lf 1941739)) (node (node (lf 112711552966797) (lf 125354526933016) (lf 112711552966797) (lf 112711552966797)) (lf 12684992653) (lf 16040714439) (lf 679987)) (node (node (lf 47830836371463) (lf 1925283) (lf 47830836371463) (lf 47830836371463)) (lf 4094074917) (lf 136354475983000) (lf 141304224751809)) (node (node (lf 105014032031895) (lf 16912449603) (lf 105014032031895) (lf 105014032031895)) (lf 103916399665309) (lf 13134550210374361710628) (lf 3391803))) (node (node (node (lf 11074117765) (lf 3506553) (lf 11074117765) (lf 11074117765)) (lf 127005338427527) (lf 1035941177349128326) (lf 132507057823917)) (node (node (lf 82209907429036952849055752) (lf 117658213859356) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819226791) (lf 6510223377) (lf 1728691)) (node (node (lf 2214797333) (lf 11275165736) (lf 2214797333) (lf 2214797333)) (lf 319511) (lf 8389402709) (lf 3227907)) (node (node (lf 35736342732825) (lf 136353804124246) (lf 35736342732825) (lf 35736342732825)) (lf 4362592287) (lf 13208337187768711561254) (lf 3162443))) (node (node (node (lf 13355786375) (lf 3539327) (lf 13355786375) (lf 13355786375)) (lf 128104447385737) (lf 1695939) (lf 7449927727)) (node (node (lf 12013707411) (lf 10603888670) (lf 12013707411) (lf 12013707411)) (lf 62126769446929) (lf 6107619411) (lf 16712114409)) (node (node (lf 10404369013426501156891) (lf 136351522422836) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8120705077) (lf 53332690001951) (lf 3522835)) (node (node (lf 123705863954585) (lf 15772467302) (lf 123705863954585) (lf 123705863954585)) (lf 11806208975238779502624) (lf 57731273498665) (lf 3424599))) (node (node (node (lf 84122371432583) (lf 15771762704) (lf 84122371432583) (lf 84122371432583)) (lf 1532067) (lf 15906480269) (lf 13577312605488242360368)) (node (node (lf 46732801187861) (lf 548899) (lf 46732801187861) (lf 46732801187861)) (lf 7084346957107568115856) (lf 12617996332616565440534) (lf 141304224653501)) (node (node (lf 4093878299) (lf 14362001475) (lf 4093878299) (lf 4093878299)) (lf 12550824091) (lf 6510338081) (lf 3326245)) (node (lf 811043) (lf 581699) (lf 136904835916005) (lf 3391845)))) (node (node (node (node (lf 873787397950718084) (lf 3482023) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229436549) (lf 6912925767) (lf 1941613)) (node (node (lf 1171471) (lf 131951596797976) (lf 1171471) (lf 1171471)) (lf 1433647) (lf 16040714383) (lf 2007267)) (node (node (lf 87421443301523) (lf 16644333688) (lf 87421443301523) (lf 87421443301523)) (lf 103915996995733) (lf 1007707) (lf 141303956250849)) (node (node (lf 8191210140627843104918) (lf 15301640276) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557138589) (lf 9003074085041039229124) (lf 3408193))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (lf 26940786663461) (lf 7047094341) (lf 139104127590573)) (node (node (lf 7674566190327676371080) (lf 10469859356) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040583343) (lf 123709085573265) (lf 16712114357)) (node (node (lf 10805780631) (lf 138549740404776) (lf 10805780631) (lf 10805780631)) (lf 1396149972701069334) (lf 8389402653) (lf 3350935)) (node (node (lf 53330676293661) (lf 15033262176) (lf 53330676293661) (lf 53330676293661)) (lf 516155) (lf 127008828350631) (lf 3293515))) (node (node (node (lf 11208417415) (lf 9663963152) (lf 11208417415) (lf 11208417415)) (lf 1044931881915957384) (lf 1925339) (lf 132507192058031)) (node (node (lf 14161240211) (lf 126454441230366) (lf 14161240211) (lf 14161240211)) (lf 132503030849705) (lf 14698569875) (lf 1024123)) (node (node (lf 120407194837147) (lf 12885590080) (lf 120407194837147) (lf 120407194837147)) (lf 8120705065) (lf 6376054863) (lf 3375385)) (node (node (lf 106113677893785) (lf 16107044971) (lf 106113677893785) (lf 106113677893785)) (lf 141300197744817) (lf 8121032807) (lf 3277149))) (node (node (node (lf 92918464454789) (lf 85772107743256) (lf 92918464454789) (lf 92918464454789)) (lf 3288703013) (lf 6376005711) (lf 141303419347121)) (node (node (lf 99516071190675) (lf 688163) (lf 99516071190675) (lf 99516071190675)) (lf 1466419) (lf 14967038103) (lf 1153060609606910140)) (node (node (lf 4093878285) (lf 15301640259) (lf 4093878285) (lf 4093878285)) (lf 35738222026781) (lf 15101321377) (lf 3244331)) (node (lf 1859747) (lf 1630403) (lf 136904835915945) (lf 3359079))))) (node (node (node (node (node (lf 548883) (lf 3178861) (lf 548883) (lf 548883)) (lf 55528894275589) (lf 6778626117) (lf 1117024664621465828)) (node (node (lf 1155085) (lf 98966247473176) (lf 1155085) (lf 1155085)) (lf 7315365933) (lf 7449862223) (lf 9445818464106941382832)) (node (node (lf 99516339626117) (lf 15033720928) (lf 99516339626117) (lf 99516339626117)) (lf 12550840499) (lf 15101255833) (lf 210014909087838)) (node (node (lf 846764701413228692) (lf 1925187) (lf 846764701413228692) (lf 846764701413228692)) (lf 68723839311917) (lf 1859683) (lf 3375413))) (node (node (node (lf 4630814725) (lf 3506547) (lf 4630814725) (lf 4630814725)) (lf 6912548903) (lf 98531217821735768159698950) (lf 68727060930605)) (node (node (lf 113810124955783) (lf 10940022812) (lf 113810124955783) (lf 113810124955783)) (lf 7449468967) (lf 5436465169) (lf 2023635)) (node (node (lf 118208171532435) (lf 11274838056) (lf 118208171532435) (lf 118208171532435)) (lf 1098977826827436180) (lf 6510305365) (lf 1157563659344281792)) (node (node (lf 18144022470681) (lf 16643981396) (lf 18144022470681) (lf 18144022470681)) (lf 103915996946589) (lf 9003074085041038983332) (lf 3342663))) (node (node (node (lf 2617434119) (lf 3539325) (lf 2617434119) (lf 2617434119)) (lf 97318121824421) (lf 1477237857751449608) (lf 1957999)) (node (node (lf 1204243) (lf 10603487262) (lf 1204243) (lf 1204243)) (lf 62126769446959) (lf 1008921229322190992) (lf 16712130775)) (node (node (lf 720660063086346376) (lf 117659824472116) (lf 720660063086346376) (lf 720660063086346376)) (lf 532521) (lf 12839492374438240419868) (lf 3547567)) (node (node (lf 87046200935750735069642768) (lf 126459138850916) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115691307167) (lf 9076843046387410583718) (lf 3391829))) (node (node (node (lf 1140924423) (lf 9664225296) (lf 1140924423) (lf 1140924423)) (lf 1433773) (lf 7315497029) (lf 1974385)) (node (node (lf 46731190509587) (lf 138549069316126) (lf 46731190509587) (lf 46731190509587)) (lf 132503030833321) (lf 1531270608053633044) (lf 16980598971)) (node (node (lf 120407194820755) (lf 12885778496) (lf 120407194820755) (lf 120407194820755)) (lf 4228358203) (lf 123710025097375) (lf 3408159)) (node (node (lf 106113677861009) (lf 16913358972) (lf 106113677861009) (lf 106113677861009)) (lf 1153027620231151792) (lf 8121032805) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (lf 95119098552453) (lf 55531042086981) (lf 909419)) (node (node (lf 112710479126669) (lf 10201235480) (lf 112710479126669) (lf 112710479126669)) (lf 12684992677) (lf 16040730831) (lf 1007667)) (node (node (lf 2080579607) (lf 15436374118) (lf 2080579607) (lf 2080579607)) (lf 1482805) (lf 15034138776) (lf 1720442135247568958)) (node (node (lf 86440483642843358226989070) (lf 16107724912) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 106115557187765) (lf 1876069) (lf 3506487))) (node (node (node (lf 11074084997) (lf 3424633) (lf 11074084997) (lf 11074084997)) (lf 96218610196615) (lf 127008023044231) (lf 110016824868412175078228012)) (node (node (lf 927837191354310790) (lf 10469531676) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819243183) (lf 62128917192781) (lf 2056371)) (node (node (lf 963857191810515078) (lf 123156577386536) (lf 963857191810515078) (lf 963857191810515078)) (lf 417815) (lf 6107602973) (lf 3187075)) (node (node (lf 53328528793625) (lf 126458199326806) (lf 53328528793625) (lf 53328528793625)) (lf 9298023808194401632412) (lf 61029808365607) (lf 3457353))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (lf 128104447402121) (lf 1679555) (lf 7584211023)) (node (node (lf 82814444134824463330082835) (lf 105563719991326) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416572945) (lf 5839167571) (lf 17249018103)) (node (node (lf 50029859676187) (lf 12080472116) (lf 50029859676187) (lf 50029859676187)) (lf 991273) (lf 6510338139) (lf 3457297)) (node (node (lf 123705863954589) (lf 136354743648356) (lf 123705863954589) (lf 123705863954589)) (lf 35738356260913) (lf 62129454243941) (lf 3539285))) (node (node (node (lf 1677860873) (lf 123154966773776) (lf 1677860873) (lf 1677860873)) (lf 1433763) (lf 14027432077) (lf 13577312605488510992464)) (node (node (lf 46730922074117) (lf 12080930868) (lf 46730922074117) (lf 46730922074117)) (lf 132504104607913) (lf 1540282755446358038) (lf 8389615725)) (node (node (lf 981886983952621714) (lf 138551351017536) (lf 981886983952621714) (lf 981886983952621714)) (lf 12685107355) (lf 1008928926708908190) (lf 3178789)) (node (lf 303139) (lf 1153027620096835744) (lf 7584161833) (lf 3228003)))) (node (node (node (node (lf 1597575) (lf 3408241) (lf 1597575) (lf 1597575)) (lf 125905424130181) (lf 1630279) (lf 1958123)) (node (node (lf 918828891648401540) (lf 126454038577176) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906349229) (lf 13893165199) (lf 1666398938913718322)) (node (node (lf 5838725143) (lf 16107044899) (lf 5838725143) (lf 5838725143)) (lf 3557072917) (lf 16644833432) (lf 141304224686305)) (node (node (lf 122606218076303) (lf 16913031292) (lf 122606218076303) (lf 122606218076303)) (lf 139100906021045) (lf 13134568224772871192612) (lf 3178813))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (lf 783718705347707014) (lf 5436399685) (lf 139104396091597)) (node (node (lf 97316511015049) (lf 123155772080156) (lf 97316511015049) (lf 97316511015049)) (lf 11745419407) (lf 7583965201) (lf 9224480056518695862450)) (node (node (lf 1677893641) (lf 15771959336) (lf 1677893641) (lf 1677893641)) (lf 4228276263) (lf 6510256157) (lf 3252619)) (node (node (lf 53328528777241) (lf 138552827412566) (lf 53328528777241) (lf 53328528777241)) (lf 532543) (lf 13208364209916567142438) (lf 3195211))) (node (node (node (lf 10134610055) (lf 83572547584016) (lf 10134610055) (lf 10134610055)) (lf 792726454291169416) (lf 1794255) (lf 7449731119)) (node (node (lf 14161191059) (lf 117658348077086) (lf 14161191059) (lf 14161191059)) (lf 91880723694654925561987088) (lf 5839151123) (lf 17249018089)) (node (node (lf 10404369013426366930962) (lf 138550545711156) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 3557105689) (lf 6510338127) (lf 3178773)) (node (node (lf 106113677910161) (lf 131956831289446) (lf 106113677910161) (lf 106113677910161)) (lf 106115691421873) (lf 66528037642343) (lf 3473751))) (node (node (node (lf 92918464454791) (lf 131951059927056) (lf 92918464454791) (lf 92918464454791)) (lf 1925307) (lf 1062963875027648652) (lf 13577312604388730732592)) (node (node (lf 46732801122309) (lf 1597475) (lf 46732801122309) (lf 46732801122309)) (lf 8855301943827497320616) (lf 14430134471) (lf 1153060609606975724)) (node (node (lf 2214830101) (lf 14362894422) (lf 2214830101) (lf 2214830101)) (lf 16845856923) (lf 1585320401457250336) (lf 3227943)) (node (lf 1351843) (lf 680003) (lf 128108608659625) (lf 3424613)))) (node (node (node (node (lf 1089541) (lf 3506545) (lf 1089541) (lf 1089541)) (lf 6641602578041397330052) (lf 5839052807) (lf 68727060930661)) (node (node (lf 87420906365063) (lf 136349643374616) (lf 87420906365063) (lf 87420906365063)) (lf 3288719399) (lf 8781650092566125265038) (lf 2007251)) (node (node (lf 118207768879251) (lf 16912449571) (lf 118207768879251) (lf 118207768879251)) (lf 103915996881045) (lf 14967070875) (lf 141303956250817)) (node (node (lf 8191210140627843104910) (lf 15435874388) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 139101174472885) (lf 9003074085041039229092) (lf 3440961))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 22542605918217) (lf 7047094281) (lf 139104127393965)) (node (node (lf 7674638247921714299016) (lf 15771861020) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452239) (lf 132506252353741) (lf 16980549861)) (node (node (lf 10268893321) (lf 105565196386356) (lf 10268893321) (lf 10268893321)) (lf 532533) (lf 8389304397) (lf 3391749)) (node (node (lf 53328528744465) (lf 15772418144) (lf 53328528744465) (lf 53328528744465)) (lf 4228341791) (lf 131407143297191) (lf 3342667))) (node (node (node (lf 13355901063) (lf 10939924496) (lf 13355901063) (lf 13355901063)) (lf 1044931881915941000) (lf 1053962173398220994) (lf 131407143362735)) (node (node (lf 7748434236364146507923) (lf 10604077086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751783057) (lf 981902380672499858) (lf 8389615675)) (node (node (lf 102814874558611) (lf 117660629778496) (lf 102814874558611) (lf 102814874558611)) (lf 8120705049) (lf 6376054815) (lf 3408153)) (node (node (lf 123705863938201) (lf 16108052592) (lf 123705863938201) (lf 123705863938201)) (lf 106115557105825) (lf 66527500754985) (lf 3211615))) (node (node (node (lf 92919001325701) (lf 86871619387416) (lf 92919001325701) (lf 92919001325701)) (lf 4094042157) (lf 5436465167) (lf 9445818464107210014928)) (node (node (lf 99516339626131) (lf 1335380) (lf 99516339626131) (lf 99516339626131)) (lf 434227) (lf 14430036119) (lf 1139548161054703804)) (node (node (lf 88521223397525) (lf 15302418532) (lf 88521223397525) (lf 88521223397525)) (lf 68723839311931) (lf 17248821457) (lf 3309867)) (node (lf 1351717) (lf 1728707) (lf 136905372803301) (lf 3408231))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224f7c41d09d9 0x724f8c1130232 0xcaa4f9c07500f6 0xe9c190c3210d42) (w 0xc824fac1070432 0x1c2a4fbc1070426 0x27ee1e189f98dba 0x1c2a4fec4cf09dd)) (q (w 0x20fc3fa49ff8d1a 0x1bf2501c8171403 0xc9237ec7010d36 0x212c3e84701873a) (w 0x1e2a503c7a9140b 0x15644fd4a099096 0x283641f883c9417 0x16862d0869d0b4d))) (q (q (w 0x169e35486b30b85 0x72507c6490e11 0x2122508c0fd020a 0x285641d8a139096) (w 0x285e08e81210039 0x2866267811709e1 0x205a50dc6990649 0x1a2c3874a1d941a)) (q (w 0x255c318894a943f 0x1b044f64a2192a6 0x1c4c4b04a238d7a 0x1c844b74a258e2a) (w 0x1bda513ca25138a 0xf1c13c4a298d46 0x85412d4a2b878a 0x28be2c485b0945b)))) (q (q (q (w 0x28c6424884b1055 0x28ce3e8884b0f89 0x270c47281d912d9 0x287e50f85b0946b) (w 0x236251bc8390f6d 0x1f8a51cc1e903a6 0x28f64248a3b9096 0x28cc2734a3f8aee)) (q (w 0x290626784ed1467 0x20863a488210d2d 0x1f5a521c5d70ce9 0x1652522c803103a) (w 0x20fc3e34a478d22 0x28ee51d87d09493 0x1c1a3f5c7ed0fd5 0x20c43e44a4b8dba))) (q (q (w 0x13b434687068f93 0x8544e58278949b 0x1c2a527c1f7041a 0x7744514a51876e) (w 0x2956425883a94a7 0x46a52bc1c90331 0xb8c13c47598eb2 0x296e17783ee94b3)) (q (w 0x1bfa52ec1c90335 0x187437f4a5f88ea 0x298e425881494c3 0x299635e86b912ad) (w 0x1be2533c6310df9 0x1ae44d34a698d5e 0x29b610a832294d7 0x15da537c21504bd))))) (q (q (q (q (w 0x1f843de4a718fc6 0x29ce132844b0efe 0x29d636086b912a9 0x293253bc3090649) (w 0xc82242c4850912 0xe7c37d4a4d841a 0x1e0253dc6c114f3 0x1bea3c0c2650e7a)) (q (w 0x9e253ec3ab0d82 0x154c2bb4a7f8dce 0x1d6e414875a9503 0x2a0e45981031289) (w 0x72542c28904f1 0x1bf2543c91d1326 0x20743e54a898c6e 0x16542738a8b8ff2))) (q (q (w 0x2a3e1d58324951b 0x2282548c7ed0f99 0x7a449f4a938a6a 0x7a44ae4a959292) (w 0x7a44af4a979336 0xbbc12f4a999356 0x258254ec2151537 0x236254fc1df03ba)) (q (w 0x96a550c1df0392 0x20ba551c1f703f2 0xa3413c4aa59062 0x2aa61e383c5154f) (w 0x1fcc555c84b0ff9 0x2abe370870a955b 0x51a558c68f0e15 0x18c43404ab383a6)))) (q (q (q (w 0x1dfe3bf8264956b 0x1c24531ca631091 0x2ae6119825c956f 0x1a1a55dc7451065) (w 0x1a8437b4abd8e46 0x13740b08524957f 0x1d243fe85b089bb 0x97a560c5890c92)) (q (w 0xfb2561c2e3041a 0x27fc2774ac585de 0x1d243e88849158f 0x972564c5770fc6) (w 0x234c00e4acb85b2 0x49408f88d39192 0x285c46b4acd8246 0x2b36566890312ee))) (q (q (w 0x25cc47f8a1711a9 0x2b262a98ac8959f 0x2b460ee83a507dd 0x24b2569c8311081) (w 0x1b743784ad58682 0x2b66322868295af 0x2b6e15a82ad07c9 0x2b7608080fb0039)) (q (w 0x15b256fc4710c85 0x6840cc84930a3e 0x1ba637486b68adb 0x1102570c55309d9) (w 0x20c43ea4ae38806 0x13b4573c84f15cb 0x2bae41887ac95d3 0x15dc2238aed8fce)))))) (q (q (q (q (q (w 0x1cd2577c1c300e2 0xa4c3214af19052 0x97a579c59d0b46 0x2bd6321828d0526) (w 0x9e257bc6eb0d6d 0x221257cc3970752 0x2bc43dc4afb868e 0x15da578c44b0012)) (q (w 0x20fc3d54afd8fd6 0x13a42874aff8f8e 0x1bfa581c5711603 0xab417d828b051a) (w 0x2c1e19f8886960b 0x7e41728279060e 0x1adc38a88891136 0x136436286b90dca))) (q (q (w 0x8dc584c2ad0b7a 0x1840fc82ad160a 0x1ae437287110e2a 0x97a585cb031122) (w 0x7413c820f00fa 0xcfc4438309060e 0xff41a388850462 0x226c2dd806103f2)) (q (w 0x97c0168320961b 0x7413c820f0752 0xcfc4438309060e 0x7e41188b0f9136) (w 0x14940ae887c9623 0x2bbc2ac887f0a6e 0x2c3442b8b11110a 0x16ec03084171616)))) (q (q (q (w 0x12cc38a8889111e 0x1b9435b8711113a 0x117c26c86c50d72 0x22441fe889b0852) (w 0x1492577c5bd1606 0x2c245824b0b82ba 0x17bc4428231161e 0x136437286b715de)) (q (w 0x7e436283fd08be 0x226c2de85bb00c2 0x1ae458188910852 0x1c4444e87151112) (w 0x2c16183827895df 0x102444a863b0b39 0x18ec2cf4b098806 0x2c4637386b6961b))) (q (q (w 0x84400e82790616 0x18ec2ce859f0822 0x221c1bd83248823 0x19ac19f8b0f07aa) (w 0x1a2c52887090aea 0x7fc12385950b32 0xcaa335c3b703f2 0x19ac19f88870756)) (q (w 0x139c070853710fa 0x21243e387f50f3e 0x1eb43a487410e86 0x179422087a90f56) (w 0xff41188411112a 0x1840fc86c5082e 0x12cc38a88891136 0x1ae45848711113a))))) (q (q (q (q (w 0x2bec2dd85bd111e 0x2c0c4488aef09ee 0x9e2208c7151112 0x11da1ccc399075a) (w 0x9e400e863f0076 0x5740ad80d308be 0x19ae1cc818b0312 0x117c00e86e509b9)) (q (w 0x1376335808f0116 0xa6a3a1c2150b3d 0x34c13c801d0072 0x1bfc0c581890dce) (w 0x1314236846f0172 0x2ac057839909ba 0x1652057c1f9056e 0xb943fa88850402))) (q (q (w 0x1eac14d88870e82 0x742208039020e 0x1b9c06985e504f2 0x1bfc0c58189112a) (w 0x11b42378b090b3a 0x105c26484c508d6 0x226c1cc83fd113a 0x1d0651e870a8173)) (q (w 0x6cc3cfc5590aee 0x226c1db84dd10fe 0x1e7e1dd879e89bb 0x1ccc1db87590679) (w 0x1ac03380090e62 0x1d143c5874f016a 0x8943f187e90e92 0xf2205ac88b1102)))) (q (q (q (w 0xf260d0819b06e2 0x22398c33d021a 0x1ea2399c06b00ce 0xedc22187311412) (w 0x1ee439b87350e66 0x14cc27085570896 0x19ac04380b50aee 0xb540e1879f10fe)) (q (w 0x105c05c84dd10ae 0x16f42dd822503f2 0x222444588991102 0x1a44346889d0966) (w 0x2bc26984d10d2a 0x18444d88910852 0x2bea043c3fd0ae2 0x21e44480870462))) (q (q (w 0x1ccc057c73d0e75 0x155c22584430f7e 0x1f8c2bb853309c2 0x2d626984d10f52) (w 0x3fc05cc30901bd 0x22144fb801d02b2 0x221c1a3810d0756 0x7e41fe833f067a)) (q (w 0x1e2c1db8061044a 0x72c42b80b50e92 0x21c0d2879f10fe 0x222c44c8881082e) (w 0x1c5444486b91606 0x1334388889d0966 0x223c20886950d1a 0x2d629b887c810f))))))) (q (q (q (q (q (q (w 0x2b7a043c88f010e 0x97c2d1828d0cfa 0x2222208c2150b3e 0x1a442c844cd867e) (w 0x19ae549888e89bb 0x18433ec1f9046d 0x21e043866a8e63 0x1f62399c3cd0e51)) (q (w 0x1cf63c7873b8fda 0x743a2c0ff14ed 0x13e4219474993ee 0x21c249806107fa) (w 0x1d3e37286b6810f 0x16ec3acc6c50db1 0x1b62043c0870f17 0x17ac2ca4a098d7a))) (q (q (w 0x1ae45494a3d8402 0x258a043c88f010e 0x30c4324a778812 0x2bbe26784ec95bf) (w 0x1d8a57dc7ed0f61 0xe8451547638e8e 0x2c260e683ef07da 0x9e4515839107d1)) (q (w 0x12e42bb4b0f85c6 0x2c561a189449627 0x22aa587c1cd161d 0x1cd40044b1781da) (w 0x1aec2ce47378e6e 0xad415683e69633 0x131e263867e9637 0x1b6258ec4a10cfd)))) (q (q (q (w 0x11b43224b1f8d76 0x1112590c6810d0e 0x156446b4b238bd6 0x13643744b258aa6) (w 0x2c8e0398b228dd3 0x1e42593c4091295 0xc2400e4b298e8e 0x2cb611882789657)) (q (w 0x2cbe25985ef088d 0x104a3a3c7470f11 0x167c2d1803108e2 0x1e2635e82150822) (w 0x992598c4b30881 0x1a2c2c8477d8efa 0x2cd63dc844a9667 0x9e259bc39d0e91))) (q (q (w 0x7fc1904b39871e 0xe9c1ca82789677 0xc941098b2a967b 0x2cf44564b2b8656) (w 0x207440d4b3f92d2 0x11025a1c7e91683 0x104a5a2c4090bca 0x28043d54b47807a)) (q (w 0x1e2e35c878a9693 0x24925a5c28f0649 0x21c5a6c34d0692 0x2d463c58715169f) (w 0x8341848b1104f1 0xd241a1893e9623 0x2c4430d86b696a7 0xff400e8b530612))))) (q (q (q (q (w 0x16f403081f90d8a 0x2d4a588c2310d72 0x13dc5a88b110426 0x2c46043878b0e2a) (w 0x1b625a8c7110db1 0x2d5e35c8b558e2a 0x2d6619186f30d6d 0x27d45adc5371159)) (q (w 0x7e41a4896904f2 0x2d641848307003a 0x27d603081f907fa 0x2c5a5acc81d0f5d) (w 0x36c1864b1781e2 0x13dc4fa8b5296bb 0x2d5c11886b90b7a 0x21c58886c50b76))) (q (q (w 0x1ae42dd86c50db2 0x2c46045818a93eb 0x1b145aa89f5169d 0x167a4fac6b90b76) (w 0x29243af4b4f8c7a 0x1cbc39680088ebf 0x1cbe1a18a648e5b 0x2cdc5aac5371189)) (q (w 0x25bc4ab8a65127a 0xff41a48343069a 0x14d44fa806103f2 0x28143c349f5810e) (w 0x2cde2678ae08f0f 0xf925afc34d1279 0x15c42874b6183ae 0xd3449249f593ea)))) (q (q (q (w 0x1a1c246843296c7 0xd244ae4b6587fa 0x27d43c5871516cf 0x2be4595478b810e) (w 0x2da635c81f90462 0x2b625b5c34912d1 0xc2400e8729043a 0x1af436c83250642)) (q (w 0x8c459e874895b3 0x24aa3a4c6bd03f2 0x27d40438231069a 0x2dbe29e88b296db) (w 0x8dc4d489a30e92 0x1e2c03081f907fa 0x27d458a8b6d13ea 0x5640c34087810e))) (q (q (w 0x246048818a8f17 0x13cc4faca3b0aed 0x24b258ac5531477 0x69456f4b6d8aa6) (w 0x2cbc2bb806500e2 0x1f4442587a90fc6 0x25ac59b85530966 0x8dc1ce8ada95bf)) (q (w 0x14dc0d28789118a 0x1f8c5a2857713a2 0x2cdc3e8884b0f52 0x26a40fc896f0aa6) (w 0x8c41e447898966 0xd1c19e8923021a 0x137a5b8c93f044a 0x1a3c5b84b7381ba)))))) (q (q (q (q (q (w 0x6cc1e888cd0e16 0x213c3c78577034a 0x212c41887ed0fc6 0x2cdc3e887d50fb2) (w 0x254c49f84b30aa6 0x255c4a387110e2a 0x124c36c8417128a 0xff42848433092e)) (q (w 0x21c53285bb0d8a 0xd1c4654b7180c2 0x6940d9856d16eb 0x12cc51d4b778ae2) (w 0x28ee1a381171272 0x15c420b856d16ea 0x22a25bccb770aa6 0x232c0e48b7b8a6e))) (q (q (w 0x2de41a38a3b1256 0x2dde2a9841716ee 0xeac19080350315 0x67c50b811d02da) (w 0x6cc51d4b7983f2 0x2ddc09e8b7916ea 0x124c22b84170aa6 0x19f415a8271092e)) (q (w 0xff40fc8a110866 0x2b7c492413d80c2 0x123420b813d12ba 0xab438a8711092e) (w 0xff428484330cfa 0xd1c4af413d80c2 0x4f456fc92d1477 0x116436c871516d2)))) (q (q (q (w 0x16ec36285090866 0x7e45b88a1114ca 0x4f61fe808700c2 0xd1c49e874916a9) (w 0x1841fe843308b2 0x142409e89a916e2 0x1c7c4f54749810e 0x105c3a4896f0f12)) (q (w 0x10cc22c86d90b7a 0x26dc5b8806107fa 0x16ec3628509027a 0x166209ec08714ca) (w 0x2f23a4c7ed0ff6 0x137c35b40bd80f6 0x2da608681468f13 0x30c05d846f0989))) (q (q (w 0x2dd6284808696e3 0x4f25bbc0810185 0x1c443434b79867e 0xdd40af878896fb) (w 0x1b6c37f863d04f2 0x20a43f7858b0d2e 0x2b740c3844b0f72 0x149c29981a50732)) (q (w 0x14dc2bb8963115a 0x1ea43f18827168a 0x1f443ec884b0fda 0x12cc17f84cf166e) (w 0x25ac4ae85530462 0x2494478895912ce 0x1b64388871512be 0x16a40fc8b790682))))) (q (q (q (q (w 0x16f42dd84170d8a 0x115c22c813d010e 0xff45ba843308f2 0xa5c321415f80c2) (w 0xf401b859f0316 0x6945798add0826 0x14dc2bb89d1118a 0x212c3d487e3168a)) (q (w 0x154c59b84b30fa2 0x142421989b7089a 0x105c38f89eb1352 0x25ba01bc9e707fa) (w 0x7e401b8789867e 0x21c2de85bb00c2 0x1b1436c815f027a 0xd0449e40378b76))) (q (q (w 0xfb458788e682bf 0x27c419e83b10786 0x112c3dc88290e6a 0x149c29980f712de) (w 0x14dc273833f118a 0x212c3f687c50f1e 0x11e459b87d10fb2 0x57c11884330812)) (q (w 0xff420b81f9044a 0x27944ca891f00c2 0xbfc35d89d113ce 0x26a44db84cf027a) (w 0x25ba0afc0370d72 0x14dc19f88c503ba 0x26a409e808702be 0x21c28480370d72)))) (q (q (q (w 0x27ac38f8788827b 0xdc369813c82bf 0x4f60328446806f 0x2d743758b730d6d) (w 0xff42b6819b06e2 0x2de6249843296e7 0x25725bfc535006d 0x2dcc0e98b81867e)) (q (w 0x14242198457092e 0xff40fc89a311aa 0x2dce187857100c2 0x1841fe85090865) (w 0x16f43628b730926 0xdc36986ed010e 0xc3457b4b7396fe 0x137c0cf88b302b6))) (q (q (w 0x10cc22b84970a7a 0x27e44ae83b103a6 0x1f54418884f14a2 0x4744cc855309e6) (w 0x105c0fc88d50246 0xc3c376806107fa 0x1ada186c10d0dba 0xc321bbc37706ea)) (q (w 0x21c2de86c50a6a 0xc365b986d3006e 0x1841fe850116f1 0x23840918432892f) (w 0x2dcc24b830d08b2 0xc36043806107fa 0x45c24bc5351331 0x21543d18791067a)))))))) (q (q (q (q (q (q (q (w 0x89417f89fb0786 0xc361868559006e 0x140631383890de1 0xc3604385090619) (w 0x1f7a3c8c065028d 0x2f251bc44b146e 0xadc05540bd8116 0xcf439e84f095ef)) (q (w 0x2dce29a89448e7b 0x2ce2186c30d006e 0x45c46a4b398736 0x2b6c0d281d3162a) (w 0x284420b8b2b046e 0x2c561fe806103f2 0x12cc58a839d16dd 0x26644ae871f134a))) (q (q (w 0xc3435e803716fe 0x24aa58acb75010e 0x2dba5bcc231068e 0xdc0fc8b79167a) (w 0x1841fe843308b2 0x2de61868b75162a 0x8dc10c82ad15b1 0xc841928309003a)) (q (w 0x2b6635e81f91656 0x2de2595c3471259 0x2c541e68ad90a6a 0x10cc22c844d091a) (w 0x21c0fc8a1116ea 0x16fc2b886ed061a 0x1b141fe80610b76 0xbc45bb430d806e)))) (q (q (q (w 0x14d45c0894495b3 0x2dd629a8b6e962b 0xe845ba4b778722 0x2dde22c8b7704f2) (w 0xfa41b88b0f0795 0x2b740ee818707de 0x116458a8b7716ea 0x8dc50485090866)) (q (w 0x1841fe86c503f2 0xc3401b80870b76 0x1c1c531867095bb 0x164c3488ae0961f) (w 0x212c41887f30faa 0x257258ac849109e 0x282c52888d51612 0x13ca5bbc5530dba))) (q (q (w 0x20c410187d513e2 0x1cd45bb884f162a 0x2dbc22587b91052 0x154c4d0897111fa) (w 0x17bc30f85390a52 0x2d1c2cf4735934a 0x1cd44ce86bb15e6 0x10cc22684790c86)) (q (w 0x13a437683fd082e 0x1840fc84e916ca 0x1cd428489988e6b 0xab411885351256) (w 0xc3456e826704e6 0x16ec2de85bf010e 0x11c42cf4037806e 0x1fca186c5a3010f))))) (q (q (q (q (w 0xeec38545bb9096 0x45c39e43bb8abe 0xa2411045bd8786 0xf9c0ec83ca8b7f) (w 0xa24133826b07de 0x1cd619280390442 0x16c23dccab70ce1 0x2ce24f8c4f10d22)) (q (w 0x2b761f683e905be 0x2c5637c859b0645 0x1be435782890645 0x86c5154b47851a) (w 0x1cd619183e90e6a 0x30a5bbc4b7088d 0x19243834b798146 0x5340a78a7296ff))) (q (q (w 0x53e2dd8848829b 0x1c1c424ca630ce9 0x1d7e3af81389703 0x1c3a5c1c831109d) (w 0x1b625c2c9fd15ce 0x1b142fc8b878e3a 0x17d42c685c69713 0x2bfc2244b8b8d8a)) (q (w 0x1d7c2734b8d89ce 0x1fda3afc1a701da 0x2b4e2cc86f115a6 0x291e2048a4709cd) (w 0x1f54418884f13f1 0x2e462af89fc971f 0x2e4e1cf89e71671 0x25125cac7ed1009)))) (q (q (q (w 0x9e25cbc8ab0a86 0x16925ccc3910742 0x29dc2734b9b8806 0x1bc452a87fc973b) (w 0x29562c4861f0b66 0x2e7e2db8a4509e1 0xc8a5cacb950f61 0x2e8613583070442)) (q (w 0x1ffa5d1c1e507dd 0x150c4614ba5907e 0x2ea624a8662974f 0x29ca5d5cb490889) (w 0x16d25d6c6530caa 0x281c2224baf8d22 0x2ece41888189763 0x29ca5dac8010ce2))) (q (q (w 0x189c1de83c10ab6 0x1c24383847d08c6 0x205442786750ce2 0x1ff4400884b1062) (w 0x192436e82270b6e 0x2ade55b86748ffb 0x2ed630f8bb50b65 0x295636e864914a9)) (q (w 0x2ed62c486491769 0x22225dbc55f13f5 0x2eee1a68bb98a16 0x22825deca030ce1) (w 0x1cd41cf8bbf8ffa 0x2e7c08b887f03b2 0x222c441823b0c92 0x89c440889b1132)))))) (q (q (q (q (q (w 0x28ac17083ec9783 0x76439a839b1672 0x1fb440285b49787 0x16f45e2c7d90d26) (w 0x22745e1887f1432 0x89c1a088871782 0x1c8411d86990d52 0x10742f0889b1106)) (q (w 0x1414448888f099e 0x90c2da4bc18a16 0x20fc3d587ff088a 0x16242048a3d0fea) (w 0x1aec35e8895110e 0x178420e8bc10db2 0x142c2828891111e 0x19242d842438e42))) (q (q (w 0x2f0e32486709783 0x1af45e3c341110d 0x2f2e34585b09793 0x152c59c82b10341) (w 0x76457783ed07d2 0x45c40e887f0fae 0x16dc5cf8803021a 0x2f36267889b1106)) (q (w 0x228417087fd1139 0xfb41f4839f1672 0x220c08b887f03b2 0x220444d88991116) (w 0x17fc324889c979f 0x20142da8589112a 0x2f3c27887d90fda 0x10742e68721179a)))) (q (q (q (w 0x1f66113888f099e 0x2f162788bc50e79 0xa3444e86f9177d 0x1cd41f786af05d6) (w 0x21fc0ec8a2b0736 0x1f641d88bc5022e 0x133c1138341110e 0x1414448888f083a)) (q (w 0x1734390823b1792 0x226444588830486 0x1cd2121c8811136 0x1cd60ec8a2b0736) (w 0x1fea3ecc8310fed 0x2a2c2c847f78fda 0x2f2630e86f8977f 0x2e025c1cb831001))) (q (q (w 0xbac5154b818dba 0x200a5e6c3e907de 0x2e943e34803903a 0x133c59384e6974b) (w 0xd342858242979f 0x89c2da42439776 0x1e1e3c3831a9777 0x225a5e8c61f0de1)) (q (w 0xd341218bd38a16 0x102430f8ad28487 0x26dc2af88e695a7 0x187c3a487cc97ab) (w 0x1fe640e87f88e93 0x1eb25ebc1030641 0x112433b87ad9766 0xcaa5ecc071096e))))) (q (q (q (q (w 0x16641bd80e103fe 0x1fd45edc6f109ce 0x207441f88430f96 0x2f6a5eec81b102e) (w 0x1f1e3e387f5107a 0x28ac3fac2ad07d9 0x28aa41ec39b1672 0x2f6e1f483ef05d2)) (q (w 0x28ac16f80a30581 0x2f6c1cd8b39107a 0xb045db887e8583 0x191c3e3883f109a) (w 0x220c36e8bdd0ce2 0x7ac30f84cf1136 0x187c2048bd910ae 0x20f635783248f8f))) (q (q (w 0x139c0708bdd8df6 0x1abc5e4859897bf 0x2f26195832503fe 0x7fc2cc861d0df9) (w 0x1fec37d86af0646 0xe7c5ef87cd0fda 0x225420487c71142 0x17d444e888f099e)) (q (w 0x1b645c488910b9a 0x1c8436286bd0a0a 0x90c2858889178e 0x28144154243869a) (w 0x107436684f30f8f 0x28c651886cc8f9b 0x133c36687c709dd 0x2f860ad8378978f)))) (q (q (q (w 0x27e25f1cae713f9 0xbc1904be59462 0x191c2e04be7805a 0x2cee0708b3a97d3) (w 0x227a5f5c61f17b1 0x2fb6121834d069e 0x2fbe4f68ba7134d 0x51c0818bf1869e)) (q (w 0x1c6c11b805d00a6 0x7a411d8adb07d2 0xe741cf8bf097e7 0x2fd61a789e297e3) (w 0x269a5f9cbf117e5 0xe7c4f68bf78a86 0x14c11b4bf99186 0x1c6c5f74bfb828e))) (q (q (w 0x2ff62a189ec97df 0x2fbc1f7828d0df2 0x2ce4357830704f2 0x40c46189a713c6) (w 0x1bec4f64bff83d2 0xa2413c83730a86 0xc8c5f789e307de 0x269c4f18b3917fe)) (q (w 0x2fec0f481031186 0x2fee15a81e90476 0x8de15a805d046d 0x267a600c6310df1) (w 0x16ca601c9a50c92 0xd3c5fd4c058c92 0x8de11d8bf3046e 0x141c5f9c34f1369))))))) (q (q (q (q (q (q (w 0x133c1a789a697f7 0x16ec3e84bfb97f6 0x107420484f10b2a 0x2ff446145bb8b12) (w 0x2a161578a84980f 0x45c2af8be3176d 0x302e0818ba69813 0x171a5ffc3c717fd)) (q (w 0x18240a38c0d80aa 0x86410d8a17003a 0x1acc1848bff0656 0x264c0f4823b0d52) (w 0x302c1924bff9456 0x27b460488e517fe 0x269c38d872307b2 0x2a141b986fa87b3))) (q (q (w 0x27b41cf83ef0646 0x303e4d381e91816 0x9e41e582eb17fd 0xc1c18e83ef055e) (w 0xc761ec81e9181e 0xe6c1f782890655 0xcac1838a8497ff 0x2fc4607c3ef064a)) (q (w 0x7a41a783d9063a 0xe74603431d97ea 0x7a41ecc3e9073e 0x87450b4c07934e) (w 0xac42d381a10c12 0xc1c14482790566 0xcae1f083250656 0xf94608c39d174d)))) (q (q (q (w 0x27b460488e50656 0x301c38d87230af6 0x269c4c981e90476 0x7a45fc83e48657) (w 0x152c0d04bf98206 0x1f5c50c8aef11ca 0x17bc22387af103a 0x27a403884b7082e)) (q (w 0xac4170887900c6 0x2fbc1f447af85be 0x28445fc87af1672 0xcac081813b0286) (w 0x2fd40f48993134e 0x8de1a78237063a 0x1ec43f688350d99 0x27b43fe89e8863b))) (q (q (w 0x278438d87230657 0xcaa3d7c91b1322 0xe6c1f78bcd168e 0x2f1408b88e51456) (w 0x89c3d783d90762 0x269c4ec841d0bc2 0xd3c4f089911236 0x2fec0f48bf5046e)) (q (w 0x90c11bc50717e6 0xf845bc432b879a 0x62c5d343d99672 0x4ec50b8321006a) (w 0xf661ec81471326 0x27cc06f8159174d 0x21e460583d9027e 0x239430f840917b2))))) (q (q (q (q (w 0x1a843618c09139e 0x15fc4d389b50d3e 0x2fd40f48507046e 0x90c39189e91326) (w 0x90c4f485ef079a 0x2f1a3d7c723079a 0xd3c3d747b18abe 0x1a7435983228f5f)) (q (w 0xc8410c8a2a8ffb 0x16fc190421987d2 0x284660883ef0b7f 0xb8443c8beb13d1) (w 0x2ce451583ed15ba 0x2c09782190736 0x8ec09d8a11001a 0x10242f5850703d2))) (q (q (w 0x1122097c9a7139e 0x45c5c84219896e 0x4bc60581469423 0x7a411b89a70d86) (w 0xf3412187af17ea 0x1a743598326825f 0x2de636485ca942f 0x16fe1f78be70b7d)) (q (w 0x1692057c0af0011 0x30442df4b91851a 0x8dc0a189a70d86 0x90c0f4823b025e) (w 0x1122097c7af079a 0xec41f4423780e2 0xd3c097424386f6 0xcac1a78a22825f)))) (q (q (q (w 0x10745e2412f825e 0x16fe20e85b68657 0xfba3d7cc0911c9 0xe743c54bd997e2) (w 0x150c1ec88c313e6 0x21e44c989e31816 0x27a460482d311ca 0x1c6c391857f13da)) (q (w 0x141c4d389b517b2 0x4bc16181e90a16 0x5cc0c8412f869e 0x20c43e2876909ce) (w 0x13bc3e887d51096 0x111a0b9c4cf0812 0x12dc32486750f5a 0x15fe2c485b287b3))) (q (q (w 0x1da640d8abb0d99 0x20ba3c5cb4b064d 0x1b3433a87d19766 0x206e1a7896c8fab) (w 0x10744b2482f868e 0x1e863d187a09327 0x16d24f9c4b70ced 0x1be255dc41d0b12)) (q (w 0x1bfa5a5c61d0db6 0x13ba5d9c61d0db6 0x142c4174bd995ce 0x150c43e412f825e) (w 0x22725f7c39d17d7 0x2e7a5f8c85705a6 0x16525cfc649083a 0x4e434887610fee)))))) (q (q (q (q (q (w 0x22220d3c1a70ebe 0xd3444f475f969a 0x76451583ec8ec3 0x2284604888e8fef) (w 0xe6c3fb887f073e 0x141444882c31136 0x133c5e24bf38e42 0x2e2444b888f083a)) (q (w 0x7ac43f8bf1022e 0xf9c1f783b103b2 0x1414161889117e6 0x1d841a686bd0e42) (w 0x914120834f0ebe 0x4be097823b17da 0x906009800b0211 0x139a122cb830e19))) (q (q (w 0x20c440047498e92 0x200625b88568ec3 0x2472097c347025d 0x2fb6097834f0a16) (w 0x4bc5f6834d1105 0xe8c1c98278825f 0x2fa620b8be897db 0x25aa5f9c58d0b81)) (q (w 0x1b745694bf985a6 0x1dae3d1876a97f7 0x301e1a0834f12a9 0x2552608c12f0a16) (w 0x227a609c88706c2 0x304e609835906ae 0x304460ac34d110d 0x239a097c341025e)))) (q (q (q (w 0xbac1f74c11822e 0x185437c4c178736 0xfa41928c0f0d5e 0x45c46e4c0f873e) (w 0x2d1c53f86fa9833 0x307620489d09837 0x307e01a82910441 0x307a57bc05915ed)) (q (w 0x186c3754c1f83ee 0x199630b86648dd7 0x10c2330c6170cc1 0xff421a443187fa) (w 0x10ce1fe8432886b 0x104a26fc3ff09bd 0xfec20a441387f6 0x8e60fc8238882b))) (q (q (w 0x1902331c6170cc5 0x185432146418c2a 0x191630a86448c87 0x87a110c1f70441) (w 0x7dc111421f83ee 0x2d761ba8b5c8447 0x2ea2542c1f71509 0x40c3804ba98c2e)) (q (w 0x18be306862e9843 0x286a316c60d0c59 0x7c41164a1b8d52 0x109e1fa8426845b) (w 0x1962104c1ef0411 0x18442c546598c1e 0x82e0f7820a8b17 0x2cfa586c6bf1619))))) (q (q (q (q (w 0x1afc5a74b3f91e6 0x2f60ed80bc969f 0x2d1a55dc5d31575 0x185457a4b478752) (w 0x2e8613a8ba095eb 0x2ed25edc1d717b5 0x173c52a4bb58b9e 0x2fee2f28bfa94ab)) (q (w 0x2b4a242c55d0909 0x17645cf4ad38bca 0x2eb63078bac973f 0x1042160c1d70581) (w 0x1af45cb44118d7a 0xf662ec83d8972f 0x69a611c71b0df5 0x1b045ef41a781da))) (q (q (w 0x2f263608bc897bf 0xa2004c7390011 0x1d2c02640298e7e 0x1ce63a980ce809b) (w 0x992067c755019d 0x1e541b542658ef6 0x1cfe3da844a86d7 0x112a3a5c7b70895)) (q (w 0x1ef422547538f76 0x112e3df844a8eab 0x122a3bdc7c10915 0x1fbc2c5448b8f86) (w 0x162e3f8858a8f2b 0x1a5a3dac8230d2d 0x209c34b47b7904a 0x1dee425877a8d2f)))) (q (q (q (w 0xdaa014c83f0051 0x20fc3da436b907e 0x13640e804c8f6b 0x1ce23dbc8310f6d) (w 0x1fb424547398fda 0x1d463d187508917 0x992067c7a3019d 0x20dc39f4265906e)) (q (w 0x1d2e41c874a8e7f 0x1dda3b8c8290ee1 0x20a43c947779052 0x1e8e41487a48f27) (w 0x1d4a3cac8290f29 0x1f840044753901e 0x1d563f087548013 0x1d923bac7990ee9))) (q (q (w 0x1e643bc47658f32 0x1d363cc874c8ef3 0x1e123b6c7990ed9 0x262c00e47858f32) (w 0x115622a801c8f33 0x721ffc3ff0039 0x23dc00e43fb87f6 0x1eee4c4801c8f4b)) (q (w 0x721f8c3f10039 0x100400e43fd87fa 0x113e227801c8803 0x7222dc45b0039) (w 0x25fc00e47bd9252 0x1f064b9801c8f7f 0x723e1c95b0039 0x263c00e47e1932e))))))))) (q (q (q (q (q (q (q (q (w 0x1fbe4bb801c8fdb 0x723f8c9830039 0x25ec00e480f911a 0x208e4a1801c903b) (w 0x72412c8690039 0x6c22f401d9162 0x209e47d845e8037 0x117a008c01108bd)) (q (w 0x24544134017802e 0x1e6648a879888bf 0x1e92413c1fb16b9 0x244c3dd47a583da) (w 0xfc647c83f08f77 0x162a200c1fd0801 0x7d43ca458b83ea 0x1ef647587bc8f2b))) (q (q (w 0x1f023dfc90b0f7d 0x23cc3e147c191fe 0x1f8649087e08f87 0x1fba3f6c9190fd9) (w 0x243c3f847ef9206 0x203e441880e8fe3 0x208a40ec9071039 0x217c412482391de)) (q (w 0x76453801c904b 0x1e7a414c6c1168d 0x17743e6479f8366 0x104630184108f9b) (w 0x16ea418cb9714c9 0x8042cc45bb8ba6 0x5c00d8a868403 0xeba41bc9e30022)))) (q (q (q (w 0xc9c2cf83070c6a 0x8543618a170642 0x5d45e848398c02 0x21343b58a0d0322) (w 0x157c1e18bb710aa 0xa24111483f8dba 0xc24193484b84b6 0x187c4f9485f842a)) (q (w 0x10744a6486985aa 0x254c324894c911b 0x23de2f3899c9163 0x274247dc5e71295) (w 0x1f4433b49298bce 0x1f462f684b70d9a 0x1b6c2e586470e11 0xaec05d49438d56))) (q (q (w 0xe4191495b855e 0x25de5d0830712e7 0xfa441482af04f2 0x62a4bdcc0f07de) (w 0x2bc24bfc321183e 0x1122268c4d309a2 0x7fc2ca49838966 0x262e35186fa9313)) (q (w 0x1bf437d828d14fd 0xe7c360897a931f 0xe4149822092f7 0x1bec3578323064a) (w 0x25dc19249978dfa 0xb7c13c4977860e 0x89c2d949f385d2 0x2aba53fc5890c92))))) (q (q (q (q (w 0x12bc2254af18a9e 0x3340a944a98952 0x54e35786fe819b 0x1bea5a3c6210cdd) (w 0x19c25aec70b0db6 0x2c2a5cbc60d0c1e 0x2e86372856909b2 0xc2426d812701bd)) (q (w 0x21e260fc0ff02b2 0x309648e89e313e6 0x309e3aa88090c5d 0x1c32614c6e70df5) (w 0x1122615c3c30ab2 0x15a441b47ad8f5a 0x16245e045698ad6 0x5c00d87c2985b))) (q (q (w 0x2ecc3834c2f8022 0x18743374bb38cde 0x30ce04680ba9863 0xefc3854c35813e) (w 0x7d42c98908877f 0x187c2c84c3783de 0xfcc1fc897d132a 0x184c37889e49873)) (q (w 0x1b745e84c3b8c1a 0xe363cb838c987b 0x49e0938129150d 0x1e5e15082a30e11) (w 0xa8615082a30e19 0x183439f88070c59 0x30fe30885928547 0x7e430b82b915f1)))) (q (q (q (w 0x12602485b49883 0x2312621c7f91065 0x122622c39f073a 0x16242c84049808e) (w 0x3940718548988f 0x2cd43a987370fba 0x263438c895881c7 0x183c3834549932a)) (q (w 0x1b8c3854c498c26 0x16421d9c3b31897 0x16240244c4d88d2 0x313e30e86f68093) (w 0x1bc261fc60d187d 0x1bc2628c62b04fe 0xf41fd4b339666 0x315625a844898a7))) (q (q (w 0x4400d80170f7d 0xe7c4908b9298af 0x314e0fb8c529727 0x1642617c969185d) (w 0x1c2262cc60d0c22 0x200c4194c5b8dc6 0x109c3d18b3498bb 0x4400b87ee98bf)) (q (w 0x1122630c9b10036 0x1bfa576c57715da 0x204432c4c638dce 0x319e323870698cb) (w 0x1722634c6e70df1 0x153c3aa4c6b8cba 0x280462c4c6d8aae 0x2b7415e8b3898df)))))) (q (q (q (q (q (w 0xb060eb8bdb0582 0xbae17582e104f1 0xc8a638c4b515d9 0xc9a639c1fb03ee) (w 0xe744534c758d5e 0x31e61ce832098ef 0xfba63dca010b21 0xe746394c7d85e6)) (q (w 0x1d3c22f4c7f914e 0x320620083fd03f6 0x171c2e082b90cf9 0xb3e1678bf89907) (w 0x2ea4b9c9730649 0x43c46b4bf9813e 0x1e9e3d38426990b 0x164262ac06f18a9))) (q (q (w 0x8b2643c4070c52 0x109a644c77d0eee 0x322e224844100d2 0x1102646c4170881) (w 0x302647c3f507e6 0x972648c0c30056 0xa141044c93844a 0x325e55286cc992b)) (q (w 0x20d264cc0d902dd 0xd144914c9b8fd6 0x327e20e84f2993b 0x32860df84b50aed) (w 0x1a64651c103151d 0x40c1924ca58d52 0x66c15d80aa994f 0x32a622b8563033a)))) (q (q (q (w 0x2132655c33f1249 0x1b745874cad8f6a 0x28345e84b0f8c92 0x45c41f4caf909a) (w 0x187c36e87b8907f 0x18c41b986f88f73 0xabc41482f904f2 0x23ac49b839f07de)) (q (w 0x1b046074cb18d7e 0x1b32659c71b181f 0x18c437b4cb58bba 0x32e62ff8938996f) (w 0x306a65dc50b1275 0xfa460dc3ef055e 0xd1449186c1073e 0x23ac49b850b1276))) (q (q (w 0x2d043374cbd8e36 0x3306429870c997f 0x2494661c34b1975 0x331265eccbd198b) (w 0x32f665e8cc583d2 0x24ea663c82d0d99 0x1eb44344cc98696 0x40c45447ad896e)) (q (w 0xc5449185430642 0xc561bd859903fe 0x30f418a8a01198d 0x142c49d8c971082) (w 0x24e4498861f0812 0xc564958cbd127a 0x150c45481031939 0x22a264bccbd127a))))) (q (q (q (q (w 0x874190839d0a86 0x232c08e81210f7a 0x24b41a289231812 0x24ec64b81470a0e) (w 0x24f418a892b0a16 0x330c4928cc5197a 0xc542f68cba862b 0xb843fb43159272)) (q (w 0x232c60b8bcd1672 0x24dc1a28c091246 0x24b464bc72311d6 0x141c495893b1977) (w 0x32f449e83150a16 0xc566618925198a 0x150c454839d1939 0x2a141908c9c9997))) (q (q (w 0x332c1f483ef078a 0x2dc0424ccd926e 0x333e1ee81a1009e 0x24c430f84090b31) (w 0x333c1f28a2b0436 0x24dc5f3832103fe 0x15ec6658c9d11d6 0x20b449c8a01199a)) (q (w 0x4fc49d86cd192e 0x2494662850b0286 0x32f449e83151986 0xf6620e83d8862b) (w 0x111c49884b71971 0x1f5c3da8b590b12 0x325e20e84f10fa6 0x232a64ec4090889)))) (q (q (q (w 0x32f449e83151812 0xc54283892c862b 0x30360298c0c862b 0x17b449c85071975) (w 0x331418a850b1276 0x32f449e8cc3124a 0x32e602985ca862b 0x32ee0ff87470635)) (q (w 0x164218ac3151255 0x2fb437c4cc38c3a 0x1b3464d8576998b 0x332e2f686cc9937) (w 0x326e2f684b31935 0x1be2666c0750f79 0x2c241d283e91552 0x333e25c86769553))) (q (q (w 0x3346325841b0b61 0x27f2669c6490e19 0x3356465892d0aaa 0x335266bc11713f9) (w 0x33560868121024a 0x170266cc5dd1265 0x285c2d14cdb882e 0x19443718a7299bb)) (q (w 0x13b4386870b0906 0x27ba66fca051426 0x7745bd4baf975e 0x338e0818b7a99c3) (w 0x339631a821b0b3d 0x14d449e83a516f5 0x339e18a892f1256 0xc5449785371255))))))) (q (q (q (q (q (q (w 0xfa2674c1dd1152 0x28144fe4cb19962 0x33b629a892a99d7 0x51c23a8075012d) (w 0x87410d87bd19aa 0x40c190897f0316 0x1abc18486ff19c2 0x22a44158c21140a)) (q (w 0x17b449585370d9a 0x1c6438a89391276 0x3356676893d0d82 0x1abc29b8c211151) (w 0x338636086fb1256 0x3384676cced1279 0x339c18a892f19aa 0xc5429a892e99ab))) (q (q (w 0xabc4c74ce19256 0x1ae41f483ef19df 0x24ec670893d0e2a 0x3354491834519d2) (w 0x3356475893719ce 0x139c22480e10f21 0x24c449c84090966 0x43449985f50bf2)) (q (w 0x2b9457589fd13de 0x1c2c426884f1492 0x1a8c36d86d90b9a 0x1b623c8c4cf0d72) (w 0x1bea670c6c50bf2 0xedc3c84ce78d72 0x1424496892b19ce 0x33544928315125e)))) (q (q (q (w 0x1e4666a89251992 0x1ae419f8bdd1245 0x1e440a0834b1276 0x2db23c8ccd5124a) (w 0x24bc3c88cc90a12 0x1e4666a8925062a 0x2f7666a8cc91249 0x70c0a3807b10c1)) (q (w 0xc5c2ca4cc9834a 0xdc2e1431789ce 0x33340a34ce98b82 0x22a443081031992) (w 0x33260d281bd0386 0x2bbc3868be91265 0x1f8c5028a1313de 0x1acc1848cc90aee))) (q (q (w 0xc925f4c3b7099e 0xc544978be919c6 0x3354492833f1246 0x19242e1893297d3) (w 0xcf438682250c8e 0xbf43598b2910a6 0x13bc19287db0e76 0x248c5f4810d0276)) (q (w 0x3354492833f076e 0xc5449784b3099e 0x192439d8cc097d3 0xf445384cc193de) (w 0x12cc4f78cc1140a 0x2924500831687a3 0x2db45f48938862f 0x1b3c388892d1256))))) (q (q (q (q (w 0x2f7428486b90dae 0x1e4618a892f0f22 0x29c60d985550aed 0x2dea5b6ccd51955) (w 0x1e445b689230756 0x2cda3c8c315125e 0x1e444954b6d882e 0x2dee2c6859e8f23)) (q (w 0x1b625eeca0509dd 0x1e446764be98bfe 0x2c6218ac315125e 0x18743c8c5f50b1a) (w 0x2fa63888be89957 0x1e7c3f1868d17b9 0xf345a6479f8aee 0x2c225eec315110a))) (q (q (w 0x24ea664c39113e6 0xc544428ccd86a2 0x17d42c68ce899ab 0xb846624ce38d8a) (w 0x17fc5f486810d46 0x191c32489390c62 0x1ae438a88eb126e 0x1b142fa86d8998b)) (q (w 0x33ce299892a99e3 0x134467ac64f0e0d 0x33cc49584e70d1a 0x1a40368a491426) (w 0x2bb43f287e3026e 0x249c47484b30aee 0x33ce18a8885126a 0x265c67bc3431245)))) (q (q (q (w 0x24f445486b9074a 0xc5444285350a6e 0x2f744928cd50e3e 0x33ee14282a299f3) (w 0x33cc49c8cf91255 0x1dea679c5cd0b1e 0x28143278419090a 0x102449544859426)) (q (w 0xc54287477b99e6 0x33e62748cf38ae2 0x13cc67eca450b61 0x340635c86d899ff) (w 0x24ac29a8b571279 0x1dec67c892d0d8e 0x1dee66a8bdd124a 0x1bf43f4861d197d))) (q (q (w 0x331425983a50aee 0x24cc49c893d1152 0x17d42ff85350a6e 0x1aec36c892b0b9a) (w 0x1c546764cbf8d8e 0x24c46798cbf198b 0x2f744928cd50ef6 0x18c45148be88ef7)) (q (w 0x27cc1f74a298d76 0x298c3374cbf83c2 0x33b63248b7f14c7 0x33545ee8cc51249) (w 0xa60448028998b 0x3314044ccc917b5 0x6fc43081b71152 0x22143bd81af1196)))))) (q (q (q (q (q (w 0x249449b88eb062a 0x102454641b797ba 0x2f762c485d30ef7 0x331618a8b4d1109) (w 0x31144cb81cd1961 0x14d429b893d1152 0x24f4622871517b6 0x23ac49b85350a6e)) (q (w 0x6dc2ac88cb0d7a 0x221467b892b198a 0xc544428ccd062a 0x221435e8ccc836f) (w 0x1bc1ec4bdb862a 0x331603782189963 0x27c65028aab13e1 0x24aa664c3310e11))) (q (q (w 0xe7c454893d0a86 0x7641f74cd5873a 0x99c13588290796 0x1bc076813899e7) (w 0x7ac0f288611152 0x24bc18a8885034a 0x1d8c60d8139836e 0x232c2af89fd0fb6)) (q (w 0x23ac49b8cf31456 0x1414496811119aa 0x6dc4978bdb0e42 0x33aa3b1c315110a) (w 0x4e4465875d0abe 0x4e60db892f03b2 0x17d449884091719 0x12dc2e68c971266)))) (q (q (q (w 0x24e403780e10db2 0x21845ff86a905fa 0xb045158735179a 0x24f436e8c091196) (w 0x44409c83e90ec6 0xc5444288eb126e 0x141449684cf19aa 0x6dc4978bdb0e42)) (q (w 0x24ac18a8885199a 0x6de3d484468273 0x5d40c8473593e2 0x1d765c1870882eb) (w 0x13c23b1cbbf09cd 0x28145ac84450266 0x133c27387c50f96 0x221409c8cf68267))) (q (q (w 0x133c5cf4139862a 0x137626e84e690c3 0xc5444281391699 0x16242e785928273) (w 0x232e08884f09153 0xfbc1f483711509 0x1aec2c686b6971b 0x1dac1e18190977f)) (q (w 0x282e505855910aa 0x2f6e1a685091115 0x5745ffc537115d 0x265260dc0d90256) (w 0x17f436c87150a6a 0x1af460d8503086a 0x222c4b883431282 0x115c282850912f2))))) (q (q (q (q (w 0x249c363851f0a42 0xd24445445797b6 0x115c4ac85091837 0x325e1a4895888af) (w 0x2502666c50512f1 0x4c42874cd58686 0xe7c66a4ceb8ae2 0x161438e898c99e7)) (q (w 0x110c22284a10bde 0x33de1f983f500e6 0x1b741db866d0e11 0x1c4c4ac898d132a) (w 0x12842c287210e3a 0xfcc1fa8443088a 0x33e609b84e68cdb 0x340e4b883f307ee))) (q (q (w 0x19b42e685830db1 0x340c1f983f5088a 0x1f4c524851f0d7a 0x1cec42987d716b2) (w 0x25e41fa83f71196 0x160e4ba8ceb19aa 0x18144c08bbb124d 0x1104259898d0bf2)) (q (w 0xfe41f983f50b9a 0x1b64336c80316b2 0xfd457086b90fae 0x14d44b84cd587ee) (w 0x3354681c99519d7 0x341e22b89751a0b 0x25f4684c64719c5 0x26045a2870d1a17)))) (q (q (q (w 0x34366608b5910a6 0x154c1db87d70e76 0x25644c684b315c2 0x14d44ca87150e22) (w 0xfd428589791a0e 0x222c4b8897507ee 0x25022c1c4570b06 0xfd44654d07867e)) (q (w 0x142c4454d0f87ee 0x25e42858c1a9a23 0x306e0ae88af0a6e 0x6cc0d68d1112f1) (w 0x13d43ed876b0322 0x306c46881170abe 0xedc0a483f707ea 0x3b427341ad92e2))) (q (q (w 0x1c0227ac3f307ee 0xfc41a18941020e 0x292427a88af02c2 0x13d64ac8d0f0fa6) (w 0x2ffa380c71514f1 0x265438a86fb074a 0x222c28589790a6a 0x6b44ac897109ea)) (q (w 0x25d42c186990d52 0x25d20d6c52308ae 0x6c4589445795c2 0xfc410e864089eb) (w 0xc9419083090526 0x306e08283f08b07 0x1bfc38c858301fa 0xd144a0839f0df6)))))))) (q (q (q (q (q (q (q (w 0x160e4ca852308a2 0x1b04688c3451281 0x160e67589950b06 0x6b4675c3451321) (w 0x25f454e898c9a27 0x179c2f68065124e 0x110422185cd0be2 0x22ba54ec3f307ea)) (q (w 0x5744ca8d158a86 0x286407088d11966 0x1ea45248a0509ce 0x25d44b88a9d0f56) (w 0xfd42c284a10a0e 0x147c1f983f711f2 0x27dc1f84a9d83d2 0xd3c18a8161073a))) (q (q (w 0x26544b88543115e 0x344c4a08a9d0e36 0x6b44c8858312f2 0x160e465897482c3) (w 0x6b454ec3511321 0x2cc20b0c1611116 0x344e1f983f50bda 0x164268bc3511115)) (q (w 0x1874318897d0bce 0x161268cc3f907e6 0x256268dc7170986 0x26440b08d1d8696) (w 0x8541904161835a 0x347e12385c2835b 0x12ec00d801107e1 0x348e133809a9a43)))) (q (q (q (w 0x217a692c6dd1041 0xe740b64d278d86 0x310c2ca4d2986de 0x34ae1a789269887) (w 0x5a60ee81d302d1 0xfd44ba8b6909e1 0x139c070882b140a 0x20b452483f312e2)) (q (w 0xe9437e4d2d87ee 0x26342a488af1a32 0x14d46898537132a 0x79c696850712f2) (w 0x1114032807110ce 0xf341f983f50be2 0x25c441a8afb1402 0x1c8c2c24d19905a))) (q (q (w 0x110c2f684a1131a 0x152c0a38065088a 0x13c427681e9021a 0xfdc1fa89750a1a) (w 0x20ac50286cb07e6 0x2b42696c83515f6 0x15244c688af05de 0x14d46898537132a)) (q (w 0x384696850712f2 0xfcc1fb897109ce 0x2bec4168a49079a 0x152668c8927106a) (w 0x2eee1fc83f51775 0x306a68cc4bf1a41 0x2e341904c1b81a6 0x5ac16c87f6971b))))) (q (q (q (q (w 0xdbc1ce839b1672 0x34864c388f9171a 0x6b4361885f1a51 0x34561ce8d149a53) (w 0x7fc2f38c430d99 0xfe41f98d150642 0x306c694897d12e2 0xc2410983f09887)) (q (w 0x1b041cf83250642 0x250460d8c43132a 0x5841a78315068a 0xc241f843159a3a) (w 0x306e1908325043a 0x1bfa18ac3151a2d 0x25cc4a04c438c76 0x1ae40b6836f067e))) (q (q (w 0xeac4b94d1592b2 0x34544ac8d070d72 0x323c259898c9a2b 0xfdc36d88209a53) (w 0x34541f84d2d87f2 0x34560b083151322 0x25fa697c71314f9 0x222c0e48c1b13ee)) (q (w 0x5b41d58107192e 0x3454413837502de 0xc544c886b902c2 0x33bc1f44c1b87e2) (w 0x1b9c0b781cd1612 0x1ae44c388f90df6 0x139a677c3a50e2a 0xfdc0788d2d0f8a)))) (q (q (q (w 0x33ba68ac2ff07e6 0xc544c88c1b02c2 0x222c0b483e899df 0xdc44b989410686) (w 0x33bc0b6837506de 0x5841f88c1b0e2a 0x5a618a89910d72 0xfa41f782af154d)) (q (w 0x13c21bac98711f2 0x1bea553c3f707ea 0x341a60dc6b90e2a 0x36c06986b9064a) (w 0x306e60d895919df 0x33520a7c14f0b21 0x34544b84cd58e2a 0x25e42858d159116))) (q (q (w 0xc944a086a319aa 0x142468a4cd58d72 0xc944a08cd512ea 0x34c06d8cef12b2) (w 0xd0c44540db8d72 0x36e06d8c1a99ab 0x51c4f982d90109 0x5ac51581d307da)) (q (w 0x1c541d283a317da 0x2161b7898711f2 0x306e0e88081028d 0x142c4bc853712e1) (w 0x341a677c159115e 0xdbc677816b0756 0x34c006808512b2 0x2562006c0db01b2)))))) (q (q (q (q (q (w 0x34445834919e6 0x26440b0816901b6 0x17845dd400d862a 0x34e29a8978810b) (w 0x344ca80d992e2 0x5a635e832481b7 0x29420b5c9871a31 0x2e0c2d84bbb8dba)) (q (w 0xfe41fa8649141e 0xc54285899099df 0x4dc2224cf381b6 0x1f5c5248b5909ce) (w 0x25d44b888cb0fa6 0xfcc1fb83f50a0a 0x264406d8cf31116 0x14142c14137862a))) (q (q (w 0x1b1450489408b07 0x1f4c3da898105fe 0x14144ba84ed0bb2 0x17341fc83f707ea) (w 0x152c36e857b1a2b 0xfdc1fa85829a33 0x139c0708d208b07 0x15f42f08971124e)) (q (w 0x2eec4ac8b891302 0x1f4c39d8a4910a6 0xd0c4a086bd0b06 0x152c68c898d0e3a) (w 0x161268cc3f307ee 0x25c42a188af03ca 0x1c8468a898d02d6 0xfdc17f869682d7)))) (q (q (q (w 0x256268ac6dd07f2 0x214c36e8bbb02d6 0x84c493416b8e76 0x73c19383f119ee) (w 0x234445780e102b2 0x25c42af854309ce 0x1ed417e850512ea 0x1b741fc83f307ee)) (q (w 0x1f5c5ac87d31492 0x1cec68a89410d7a 0x4dc2c18d1902d6 0x265418a899102c2) (w 0x33cc44580db001a 0x343c0788a32801b 0xfdc282897512e2 0xd3444540db87e6))) (q (q (w 0x5865ed8926826f 0xfd4598416b8bfa 0x2bec666831587e6 0x25f44c68c2d100a) (w 0x26040b086030c0a 0x5ae1fa85cd02d6 0x250427380f11115 0xfcc1fb8a090a12)) (q (w 0x34a44bc45838d8e 0x201457d87130e22 0x160e3ff8a490b06 0x2cc635c86c70db1) (w 0x19242ec85830b61 0xfd45988711131a 0x34a2c1c97107f2 0x25c42c189950a0a))))) (q (q (q (q (w 0x33361db8cee8b07 0x160a677c7111411 0x1264331458382d6 0x33ce2e385c1046a) (w 0x33de2c685e512f9 0x171c11985ef124d 0x1b1c388898d19ee 0x140a598cb31085e)) (q (w 0x141406c4cf78252 0x2652598cb31132a 0xd0c505894119de 0x43409488d1035e) (w 0x6fc6384a0b8d8e 0x18c032807710ce 0x152c28f856f032e 0x172432d8a0b0a06))) (q (q (w 0x222c5ed89270466 0x1b1c0a483f30a12 0x5264bc86b1085e 0x3c40ff8a171281) (w 0x2804273859501c2 0x222c18a87ab1492 0xfcc1fb850912e2 0x2634505c97d07f2)) (q (w 0x14142c689790292 0x31c6318859e8293 0x33be58684130b45 0x5242e3823302c1) (w 0x160c4c0842f1662 0x526363800d02d6 0x16440b0ca030cdd 0x160e35c8d0282d7)))) (q (q (q (w 0x25e428580db1115 0x25c44ca8a038a6a 0x2cc635e86b91282 0x882681cbbb12b1) (w 0xc9c3c585fd0bea 0x139c17e80e10db2 0x343c3e98a490f6a 0xfcc1fb850b1116)) (q (w 0x1b7459886c507f2 0x25d40698a031282 0x1b1468240d392e2 0xeac5ef478b92ea) (w 0x250427380ed115e 0x26541f983f701b6 0x222c68787d31492 0x34c3c589790a16))) (q (q (w 0x139a069c97512e2 0x36e1f983f701e2 0x1102069c00b01a5 0x281457d8aef0ae6) (w 0x28f42f587f30ff6 0x1e2e1fc83f307ea 0x110438685e51a15 0x26344ac84b3076e)) (q (w 0x34544ca87110e2a 0x1f5c39d8b5910a6 0xfdc1fa855315c2 0x524069897507e6) (w 0x340c4ca4a03801a 0x28b251ec7110e3e 0x1944be89270466 0x110422185e50bde))))))) (q (q (q (q (q (w 0x214c51e898d0966 0x2b843eb873b16b2 0xfcc1fb83f50aa6 0x1b5c4ba8a031282) (w 0x280e006814901a6 0x142c3908c971115 0x340698a0312f2 0x176466640d38292)) (q (w 0x26544c689590dba 0x280e389871d0e42 0xfd4516c5d91781 0x343c3eb880307f2) (w 0x25f251ec50b1116 0xc9c0ff82150b76 0x263430286d90d52 0xfdc27380e1147a))) (q (q (w 0x249c35e811107e6 0x25043eb8803010a 0x343c3e98a4901b6 0x280c285888b12e2) (w 0x25d4069898112f2 0xfd45704a038292 0x1cec5704a3d87ee 0xfdc1fa8085100a)) (q (w 0x263417886869783 0x12d4259864710ce 0xfd422085b10942 0x16e2666c3f907e6) (w 0x1dc34386471926 0x128425a886705e2 0x17644c683f907ea 0x2d64401866d199a)))) (q (q (q (w 0x2a022dcca3d0fae 0xbbc43389590386 0x219e2ec898d05e2 0xdc419f83e712b1) (w 0x84413c894106de 0x97412f822f042a 0x174c4be898711f2 0x16e4221806510ce)) (q (w 0x200c33687e3199a 0x28f43eb8a0516b2 0xfcc1fa8bc1124e 0x26040a48975001a) (w 0x2eea1b7ca0301a6 0x1c7c4ac85b98aa6 0x1c444ca8ae115ce 0x2562433c3f707ea))) (q (q (w 0x1b741db89950e2a 0x154c3248b7f0e1a 0x26345708ae7147b 0xdbc1fb83f510ce) (w 0x25d406989811406 0x1e412e40d38292 0xdbe21585028293 0x280e373852302d9)) (q (w 0x2a060698d171321 0xc725e0c34b1321 0xf92649cd130bda 0x17444be4d039456) (w 0x97c11982151302 0x250403c82ef04ba 0xd3c1a285cd124e 0x324c4c685490d9a))))) (q (q (q (q (w 0x34c4c8800d1a3a 0x34162b8850c9927 0x34c4c88c931a2d 0x342e0698bc09927) (w 0xfdc0768a331a1d 0x1afc65b4d0f87e6 0x17b44be898d196f 0x16142508c8f0bce)) (q (w 0x152c5ac81e90e36 0xfd42738a410f96 0x4c50183f307ee 0x280e4578d0f1116) (w 0x3d44a0839f1719 0x1c6c0f48a0301c2 0x22bc687888b130e 0x344bc89711a3a))) (q (q (w 0x280e64980d31322 0x1bf41ba837107d1 0x342c4ac871b074a 0x324c4bc8a0303be) (w 0xdd606989911a2e 0xdd44ba85071501 0x1ed21bacc9312f2 0x1e46954a0385fe)) (q (w 0xcbc36e86969483 0x1f145488a05154e 0xfe41f983f709ce 0x1a5e4b8850712ea) (w 0x51c0908c0911a1 0x25d44b8869701c2 0x345c52081e90a0e 0xdd44ca8d0b12b2)))) (q (q (w 0x26440068c9312f2 0xe740c3400d81a6 0x250445780d383ca 0x139c06d80e101da) (w 0x36e4b883f307ee 0x296a1bacccb1319 0xd1465e8941073e 0xdd438d81e9069e)) (q (w 0x305c51543758a92 0x30241a288d11282 0x249c39182ef07da 0x23e42f685f1131a) (w 0x265436681e9130e 0x141c4ba854906ea 0xd444458d1d12e2 0x6eb))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14942159955973048942596),(6,1269827),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(20,567635518703615654761033194116099912826885),(27,1121523314164293729),(36,13208337187768912502791),(38,128450951049373550557331463),(66,196819494133801),(67,73753035317191154129739940),(68,77379886400846562447302801),(72,6936754982421794029701),(87,15089733908562725355524),(90,702645111263764504),(92,7748447747163028619411),(94,7674552683927042113669),(102,10404368998033204142103),(103,130869245464505973024653331),(105,8301904127413720400020),(108,15033409603),(109,12544799386151860854809),(113,168797668089339633959954334239659242078212),(147,9150553421901131186296),(151,1843241),(153,31435281426293639801413652),(155,10201096233),(156,1376296),(158,1477256001304002630),(164,8560081976655523029127),(166,17613853160286055090968586459025743899),(167,14130692406402655993924),(169,1139544861982556339),(175,9482761497890326970421),(176,13171484235866900856912),(180,1121499673456427156),(181,279807698323500494243930701892),(185,2048756128993477166661839752503318),(186,708130114515669463339425308694),(211,17282012679044234912215606724978196488),(214,1031427680908943508),(219,1855540226450571272),(256,107598382910851808959569961),(260,10773132750418941878276),(261,10773348927599370633253),(268,12101573076290526912520),(271,810742502202318980),(272,1026915284316102788),(273,1026919682631049348),(278,10847144907794660253702),(283,12101532530699741241361),(284,126455515504774),(288,85772108734599),(289,1153027618216861757),(290,197369719930942),(306,14352044302795457003554),(336,210013029539887),(337,307042983687519092713074475052),(352,77379886400857008009109649),(359,1080969466973855761),(373,8892384591956164354210),(390,9003056068993060806820),(394,1477242807164608579),(395,1032473428562000832011971362869),(398,22079807592),(400,103366241058964),(405,31435871731117794429026326),(437,126035017979635242799349786),(439,74357129229057803783684231),(442,15100485699),(443,9076897086833086128283),(454,117268165960611931365933084),(460,9335106447525364908189),(473,210013029670971),(477,1720442133703827487),(479,1720442134173540383),(484,67102467322050530428240014),(488,34155954870293305093668929),(492,4169428079251954999304),(504,80273342496835),(509,887298196832829572),(510,896305396087570564),(511,950348591616016516),(512,124804368744580),(520,5213203265182545509298726564601992),(521,13691822212),(522,15302434948),(531,12027736550504854511622),(536,126458200178887),(537,117661570228358),(538,126457663250566),(549,15053020595190753755202),(551,923326993851793540),(554,932334193106534532),(555,12618536770069408038979),(557,986377388634980484),(559,119860593524899),(578,15237519563324868132943),(581,129661352860747545828704270),(587,117656133574742),(596,123314603042287727034376258),(611,5192893617573557357054497188839568),(614,105563317248024),(616,2150145892881844370974053398265860),(622,881516070650823149021578166292),(623,119861130453138),(634,12987016787982039638033),(640,14020088513050473570349),(692,9150589481488032718968),(694,554661822473859659052858130574),(703,13208364209916567396390),(705,136905640124483),(709,1819510331262394434),(720,1062977070777794724),(723,1071984270166614182),(732,1720443783642538049),(733,31133566489239492906745878),(734,3210102802481169088543),(735,13208364209916567281702),(790,13429788193594314162220),(791,13429788191944442740780),(800,1080994217999302828),(801,1135039063399170220),(802,1135037413527748780),(812,13503521126143398363182),(816,131957436235950),(817,131957436039342),(818,131407076245678),(821,138548666441752),(822,1914166746467278915),(830,95668787273862),(884,74357940935341591244529842),(885,138555311210682),(894,140754468831420),(896,9335178538109449543861),(918,14351864145614343290884),(919,136905640345625),(920,109413085282471),(921,1157563658807279681),(922,272378244514514777173261467656),(923,14647012050793696116740),(924,129660319644891343849947155),(925,3514711),(926,26297162157932335048474646),(927,14352044320389790793794),(928,194071990353982),(929,73753182904656193364861097),(930,1098981675319402643),(931,3547445),(932,2535581006341135234069834351542292),(933,14499618272979467206722),(934,3350797),(935,76473634987712128990462130),(936,3547409),(937,14794766178158820032578),(938,14942340130748496445506),(940,1153058410180968679),(941,3252503),(942,197370525368382),(943,105564391800896),(944,3449191),(945,267426484283635822124312592404),(946,3350811),(948,24764162152),(949,3547423),(950,3350817),(952,3252517),(954,3350821),(955,3252519),(956,3350823),(957,31435797993682746101497876),(958,14610298719827390726178),(959,14905446625006743552034),(960,15089914065743839068194),(962,3350833),(963,12654736679682808512532),(964,138551351017525),(965,30528956005479587636486185),(968,1121526065091354820),(969,3252537),(970,1787985133870800962),(971,210014908588079),(972,129202415255684),(975,240188780588218509647962955798),(976,3547457),(977,3252551),(978,80273342496803),(979,15053002578593220976646),(982,309519165813126850280675221512),(983,9150296698028592652373),(984,4464580488033418338326),(986,1878068121400131634),(987,1896082519909613618),(988,37783101322570960462135344),(989,80273342496875),(990,756685010740740136),(991,1026900988382969956),(992,80273342496852),(993,864771401797632064),(995,3088727),(996,3449173),(998,544992186069606422),(1000,544997684566949905),(1002,4464621033075723862064),(1004,3449189),(1008,1134987379439861884),(1013,3514721),(1014,1080944183911415920),(1015,963850593599782998),(1016,1035908187637710950),(1018,9445602264932722991264),(1019,633896030576466281221019943071),(1020,3481957),(1022,124807187701924),(1024,684626315781480472),(1025,3481959),(1031,684627416702812184),(1037,136352327270441),(1038,1008886589873487968),(1040,1860053722890649650),(1041,810728206269186100),(1042,657604719426961424),(1043,12081062043),(1044,1153060604975915181),(1047,16644571177),(1048,136905640607796),(1051,1117012568181407864),(1052,623994626029937016361509421204),(1054,1130537659506532500),(1055,37783101282029213336199197),(1060,14130714927699528908848),(1061,574473093641759578005508784260),(1071,9003042531802073956499),(1072,4169428079254438199318),(1075,9482747982691586203715),(1076,111225787599528250736910353),(1094,1035926876180766772),(1108,13134590746619634556964),(1112,1080990366486618164),(1125,1540278906820018201),(1129,711649014467035166),(1147,125352446599252),(1149,1026919679208005684),(1172,1135032458745421929),(1185,115461677146734603594416190),(1197,7047444454062500708488),(1209,1098981675319574661),(1211,9003038032051945513128),(1213,5192923326925279062997258722361504),(1215,68915708509049480019157140),(1217,12101573076292473487368),(1220,13134824931601100324932),(1221,1153060609405649084),(1223,633901773675270379692690358434),(1225,1035933473250533440),(1227,77380587606841230236229800),(1271,1540287703718486098),(1272,124825649627337670324174870),(1273,8633945523490613641361),(1274,1544788004810915872),(1275,846776247090651269),(1276,210015110283326),(1277,210015110283295),(1278,1540282755446382614),(1279,210013029818430),(1280,3416421),(1281,1878068121400131637),(1282,3383639),(1283,2810185),(1284,1153058410315186357),(1285,616563056711627556276130291779),(1286,3416445),(1287,1720442135448969278),(1288,188022327517215),(1289,3383679),(1290,3137917),(1291,124806717800596),(1292,1540278907021344799),(1293,135802303979668),(1294,3121521),(1295,945894392933638166542572634174),(1296,8744567407048492089396),(1297,134702322122872),(1298,1157564209166024768),(1299,1157562001754161216),(1300,1153060609539842277),(1301,8633945526239057166495),(1302,1612350795918622790),(1303,13208364209916567396422),(1304,25703686248),(1305,1544781406935744532),(1306,9150310206077084893214),(1307,12950091770787864870978),(1308,869283249036984350),(1309,117660629778473),(1310,945863872684928282044014452803),(1311,1724931989905735712),(1313,111225640025578959729721392),(1314,2941271),(1315,107606942200102011332231188),(1316,3416405),(1317,210015110414430),(1318,846776247359185044),(1319,6863004042621361627236),(1320,210014908956737),(1321,7121168378863580069916),(1322,4612194981816908087334),(1323,57429843203460139597349006),(1324,70729281728435107755532450),(1325,9445818439364976648352),(1326,67101249760377172994998414),(1327,9335178535358053187725),(1328,1139548161054310509),(1329,14130714927699797540944),(1330,136905640345652),(1331,1153060609002873020),(1332,9445872510601272983731),(1333,139104663568468),(1334,9003042535651170205865),(1335,8560320674033514651784),(1336,12986944724889504325663),(1337,2150158270771006118241827568320546),(1338,139104663568436),(1339,1026926273861558336),(1340,9445872513900344778933),(1341,1153060609606557877),(1342,1153060609606459549),(1343,13208377720715449507881),(1345,689132662241525788),(1346,1053947328648847525),(1347,1116972980930379896),(1348,1153060609002676412),(1349,2924885),(1350,257522057164249056065618214932),(1351,9335151479123860496532),(1352,3514709),(1353,1134990675491332120),(1354,6641553030194527731764),(1355,725163659089313856),(1356,7895931627206777421888),(1357,8892375584755768656008),(1358,16643547161),(1359,725165861937872960),(1360,725165861937872926),(1361,127554691555464),(1362,3449209),(1364,42540427933790804557171224708098810013),(1365,3383655),(1366,2941285),(1367,210013029883966),(1368,210013029646387),(1369,7121159368915345899656),(1370,77380587593335931865440432),(1371,36876406957859987171819568),(1372,8560329678483520290951),(1373,1612345298226176038),(1374,72846562326919316090921136),(1375,1153060609606910131),(1376,15237519568823500185670),(1377,8560158544446727987336),(1378,9445818439365110866080),(1379,14094852755069543628822),(1380,3579060207451860369430),(1381,8560158541147924643976),(1382,689133764974657566),(1383,689133764974641182),(1384,9445872482559699689625),(1385,37783433377473435774976036),(1386,117659019165749),(1387,208915598770236),(1388,72845455238512379174199438),(1389,869298093920936096),(1390,633896029395861152452834492561),(1391,117660630450262),(1392,1540284404713799750),(1393,1477288986652835910),(1394,3449175),(1395,3137879),(1396,1724930340168548422),(1397,3449161),(1398,31435650401713008196976648),(1399,1540282755446382662),(1400,210013231210558),(1401,5111771407403575510474127448834244),(1402,76171182140357687318487176),(1403,113260906021007),(1404,9335106447525834768546),(1405,3514697),(1406,1932097572764778528),(1407,2793801),(1408,15033630807),(1409,10201342039),(1410,8633891476446593253538),(1411,98966247579672),(1412,77379886400854259230040221),(1413,9224371956382669463709),(1414,9335097462319832735908),(1415,37783101313563761341874224),(1416,6936696433976766767237),(1417,12987016787982039646225),(1418,5192923331761572817436508843057330),(1419,810733700538114069),(1420,9187541525778134745284),(1421,1153027620096827559),(1422,9445818464107210014801),(1423,1153058410315186405),(1424,5192920853161189796119410466226348),(1425,12101519014403300991001),(1426,117658348167263),(1427,1026919676791791668),(1428,3547447),(1429,117659019165761),(1430,70730683680981960566825122),(1431,12101573072442370629640),(1432,16712114243),(1433,940942028867007175288410374204),(1434,14610298737421724516418),(1435,1540284404713824326),(1436,8633945525140149616802),(1437,103366240018453),(1438,8633927506343123763357),(1439,7084401004151520624668),(1440,3481969),(1441,3023201),(1442,12101573074642400837702),(1443,111225344864159682825683021),(1444,2924873),(1445,9445872510598051225709),(1446,12886278169),(1447,9335097462319832473764),(1448,9335174032860555124968),(1449,12886376473),(1450,1134992876326625365),(1451,1139547611433074881),(1452,3481929),(1453,864776896872357952),(1454,115461861645707684235427902),(1455,138549740404761),(1456,7121298999746992791697),(1457,105564391079961),(1458,633898146676441614016524451974),(1459,12885590041),(1460,720660062952030231),(1461,15772155929),(1462,1540340480477945941),(1463,85770296369236),(1464,594278926303732231058777817224),(1465,98964435902516),(1466,10470006881),(1467,12101573076290661130248),(1468,8781690634858913120422),(1469,9003074085041173471396),(1470,76473745654672370307825840),(1471,1720442135448969310),(1472,37783101322570959992520752),(1473,3137895),(1474,36876296205328605363290134),(1475,9187586568372283572449),(1476,1121530463808970977),(1477,1121523316177813670),(1478,633896029395852145253445492884),(1479,188574633541694),(1480,73752924623199418436657316),(1481,869298644079460476),(1482,2941257),(1483,1657386792460812336),(1484,8633945525139679756445),(1485,9003074083391569952837),(1486,102767107247278954608328724),(1487,4169428079254236872726),(1488,1139531116677685405),(1489,9445746381770938777757),(1490,2941269),(1491,1116978477884440661),(1492,131957435981998),(1493,1607842246274088968),(1494,274853821881965740856030101538),(1495,886468435123296017398301769766),(1496,1544791851490902024),(1497,63478101351935288035756450148277534800),(1498,4612194981816907989030),(1499,210015110225951),(1500,1121520015158804504),(1501,210015110283329),(1502,13171484235866900856880),(1503,75567051312475548071641266),(1504,16643547201),(1505,13577312604388730921008),(1506,257522661221316976362240917526),(1507,4464580491881843695638),(1508,7221171720671603667255883295662148),(1509,13208422760010325221446),(1510,633898146528692006745246269599),(1511,102767107193236858792738836),(1512,14020088513050473963580),(1513,1121522766152777752),(1514,1135024764445753439),(1515,846776246755106969),(1516,1724930340168548374),(1517,136903626612777),(1518,3800484189481279455252),(1519,841876607301413200737071677508),(1520,75564874335441879278280861),(1521,1724930340168572950),(1522,563016480854884414),(1523,103366240837765),(1524,9335174032860555124965),(1525,702645113142812696),(1526,9335106449725394895010),(1527,58337644480900823717158936),(1528,8855121781692070961176),(1529,9076870068535266418886),(1530,16644923433),(1531,136347831435293),(1532,53198639737299335484866695),(1533,4612194980716322717732),(1534,1135043453592969245),(1535,85768417222723),(1536,77380587633871627650638012),(1537,131956831281236),(1538,13208377720715449483302),(1539,16644472873),(1540,68725315903519),(1541,74960079226594356683014229),(1542,9076843046387410083975),(1543,77380587377131808972079252),(1544,1134993975838171159),(1545,136351522684969),(1546,98966247473193),(1547,9445818439364506919072),(1548,1035914782559625239),(1549,6235715653377287422097),(1550,1135032458745126981),(1551,968373436358566035),(1552,9002880402216092672153),(1553,9335178535359395406012),(1554,9150454357554480742416),(1555,2515288693821595319438654726225964),(1556,1153060609203863739),(1557,210014103674911),(1558,13208377720715449507910),(1559,981897982156210240),(1560,13577871053491706593360),(1561,53199119357155448965939336),(1562,435807185773826451725500874887),(1563,1603406818918072355),(1564,13135216812939207835715),(1565,208924121587772),(1566,1711436585461653564),(1567,1603340298196131876),(1568,1139542110049312935),(1569,9335178535359663939772),(1570,869298644079050780),(1571,13134568226422474448964),(1572,25636462686),(1573,210013029646395),(1574,13134550210374361784388),(1575,1153060609606975597),(1576,14020088513049668231213),(1577,108312969494662),(1578,12101532540045589946385),(1579,8634103167071704154212),(1580,1603340298196131908),(1581,210014103388219),(1582,3088743),(1583,2150187984959095415146879673450502),(1584,981902380337037398),(1585,1139544861982556347),(1586,14905473675745324285998),(1587,210022760923230),(1588,9445872510601272983739),(1589,74357830281905342680260774),(1590,14942340134597927993410),(1591,1878059875465732164),(1592,76473561187228334476247204),(1593,134153036538019),(1594,1130537659036631188),(1595,869298644079370268),(1596,869294244891959444),(1597,15385071003414905503812),(1598,9445818439364976574609),(1599,1098984424098521116),(1600,42041825443638678169279933591151755396),(1601,74357498236005667501834374),(1602,963857187447447575),(1603,13134644787616005505101),(1604,2150187975286212965561768824029190),(1605,6653437518339196800118881595719705),(1606,1477290086164463684),(1607,180326886932547),(1608,7674638256168252850309),(1610,10773389459995748507652),(1611,12885450777),(1612,981886983952621719),(1613,544997683829129248),(1614,12101532542245754421256),(1615,1540287703718486038),(1616,1585320401456799761),(1617,9335151479123860496537),(1618,1139546507558756505),(1619,9002857884217955819673),(1620,557139212270719285252192338054),(1621,1121523316177797229),(1622,1724945734069534770),(1623,14130768977492731273276),(1624,4169428079251955064849),(1625,76472859994752709356159124),(1626,25233924199),(1627,1153060609606951141),(1628,74357719596934552016199815),(1629,15975623494759893843988),(1631,633896029395852148002358796433),(1632,4169428083102863474750),(1633,13135149190774271000644),(1634,12101573076290526978065),(1635,27918278760),(1636,210014909087783),(1637,25233924209),(1638,7261914804152881726985436742295619),(1639,111225344855152483302244369),(1640,13208377720715449483343),(1641,1720437186975481918),(1642,10201096245),(1643,1540282755446382623),(1644,1035920281392980008),(1645,9076870068535266394183),(1646,73753035317174659844440212),(1647,4605257708740599656420994075173146015035654178),(1648,1153058410181042407),(1649,1121527164602982497),(1650,73753367372096930460377261),(1651,1153060609607016636),(1652,75264709141079201391853665),(1653,16643547189),(1654,36876406948852789460844624),(1655,76473561146694288360636548),(1656,1153058410180960485),(1657,609139043437913678975786860679),(1658,1720442135448895567),(1659,74357129229057803179778183),(1660,12544168821175361937417),(1661,307042983687519092713074475045),(1662,12654961887705280823366),(1663,272378244514564324466885181462),(1664,1153060609539883240),(1665,579414275993122874328551260319),(1666,16644751457),(1667,12080144449),(1668,1121523316177100897),(1670,39099908045896355585687807740389958893818006233150),(1672,12080586819),(1677,9335137992517187010705),(1678,12885893187),(1679,609138438975003871658112262309),(1681,918830541721149572),(1682,1860055372158091314),(1683,1031423831812767891),(1687,9335178538108174377117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693879,get4 s2693879 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693879 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f418484db01bd 0xad41f64549823e 0x18c4634469784b2 0x29062c685a291a3) (w 0x3002540c71b14f1 0xb446444aa78d7e 0x144c288f5059a 0x17e404289809803)) (q (w 0x30b62e78c2c98d3 0x322616a84b70ce9 0x1ea2649c2970c85 0x36c64b4ac19582) (w 0x232c3e98a49001a 0x14144ba83f507ee 0xdd44c8850b1116 0x1b14516898081b7))) (q (q (w 0x25e21bac3f907ea 0x2d642e680db062a 0xfd45ed8456862b 0x25e418a87d707ee) (w 0x2b04647431581b6 0x25e425985cd07ea 0x2604301897d01b6 0xc5618a89270bfa)) (q (w 0xc5455583750db1 0x17643ac898086eb 0x12cc1ba87a9191e 0x2cc418a80db12f2) (w 0x25f42f28c38862b 0x1c1c4c0864719c6 0x1cec5008853147a 0xfdc1fa84ed0fa6)))) (q (q (q (w 0x1b7406d89790aa6 0xdd618a8715132a 0x1f5c39d84b31a19 0xfdc1fa84ed12e2) (w 0x36c4bc83b70aa6 0x1cca1bac37512b2 0x36222bc6670dda 0x2e542d840d981b6)) (q (w 0xfd432485d9191e 0x1d6c08d4a2d87f2 0x30043be8349067a 0x19d434782cd058e) (w 0x23d43848c5b1856 0x25e40038005130a 0x33a2002c3b701b6 0x25d436385fd1416))) (q (q (w 0x207c002864719c6 0x2ca43d48a1315f6 0x1c544ac8c8f0f66 0x12cc516898106ea) (w 0x25e418a80d9132a 0xd1c493400581b6 0x265438a8959000a 0xc82002c31501b2)) (q (w 0x2c3420986f50076 0x1ae410a85a30b3e 0x46e51f870c800f 0x25f42c680071a0d) (w 0x17342f785e5124e 0x12cc5168981000a 0x3644ca871512b2 0x1618a80db12f2))))) (q (q (q (q (w 0x1aec4a0878b12f9 0x25d406d89790d7a 0x1b6206cc9710a12 0x2634284897510ce) (w 0x36406d8979000a 0x2bec2b98c8e81b3 0x26043eb880513de 0x17342fc866d18d2)) (q (w 0x36c4bc83f701b2 0x14244ba8005131a 0x18142c186d881b3 0x25d443380d9124e) (w 0x25e4002898d0a12 0x28a44be40d981b6 0x26544938ccd0ba6 0x2d644018535010a))) (q (q (w 0x1b444c08ae10fae 0x25c443380d90d8a 0xfdc1fa850912ea 0x144c680db12f2) (w 0x21406d8b00810b 0x4de042813681b3 0x325a18ac08519a9 0xc544a08a090e3e)) (q (w 0x1b1c09b89270c0a 0x21444580d912ea 0x1f4a002c005131a 0x1454e408598f6) (w 0x774081818681b3 0xc56119825a826f 0x4dc1bac53d115d 0x265406d8979001a)))) (q (q (q (w 0xdd22c1c0d91116 0x36c4bc8583073a 0x144c88d1d132a 0xdd600289911a22) (w 0x2f022c1c00519d5 0x4dc4ac4005800a 0x222c00683ab000a 0x160c4a0837501b2)) (q (w 0x36c4bc897117fe 0x3635d8be8800b 0x36636180fd10bd 0x51a06dc4a10b09) (w 0x313c2c8437581c2 0x19b618987b48b07 0x15ba347c6b916a1 0x17e4347475b88a2))) (q (q (w 0x1e2e0ef81468efb 0x1f020b2c16506f1 0x268c00b80110036 0x3f408287c08f67) (w 0x222e159866290cf 0x22be10a83070645 0x97247ac2d914b1 0x1112493c23105ba)) (q (w 0x8fe55d841d047e 0x25c61de83c114e5 0x22b24bec03d043d 0x176466849818756) (w 0xe9438c86fc930b 0x9e41cc8c62931b 0x3a407b80ae9417 0x5c00d880e945b)))))) (q (q (q (q (q (w 0x275a51ec89b0022 0x9e252cc5dd0bda 0xac12b4a9d86da 0xb412b402b806a) (w 0x1c54607402d8072 0x12d40d885769583 0x2d4619f88f09663 0xb4442e808111d1)) (q (w 0x217c3d242d185aa 0x16ea42fc07900fe 0x291427945bb899e 0x13ca5cac41d1576) (w 0x15645ca4bc1882e 0x7c420e85b497b7 0x4bc4744be983ea 0x165420488fc97ff))) (q (q (w 0x10242ca4c019402 0x313e0fa81ef1873 0x37a62ecc5d0b65 0x4143d24c638d3e) (w 0x317436647a581fa 0x2aac6024c5d8c92 0x8543188b7a98d3 0x179c2ee8909121a)) (q (w 0xc9a63dc5cd0d82 0xd3c4744c8f8d6a 0x1c6c1a588f0992f 0x17b463d8916997b) (w 0xfa41b98c2298f7 0xe7c0f483ef11ea 0xd3c474834b11e2 0x246c360891103da)))) (q (q (q (w 0x142c48d8cbd0a16 0x1c4c1a8891a86e7 0x23a2611c3731102 0x220263dcc7b0be2) (w 0x33361b98cbd86a2 0x29e650486a314f1 0x333448d8c230d82 0x308c1a488f09847)) (q (w 0x2202611c3731102 0x33561b98cd1869a 0x232c675c4cf11f9 0x2aec20e88050e76) (w 0x1414484890d1202 0x335447486030bfa 0x2204666891b1846 0x2c021b9c1f106e6))) (q (q (w 0x33361b98c238262 0x245c6278c690fe5 0x17f43028909121a 0x1b1c36c88fd0c06) (w 0x7d40f88ccd1202 0x33344804c698d82 0x31a42e68a090d8e 0x2bec5a288fc98d3)) (q (w 0x2aec20e84b3100a 0x1814484890d122e 0x24140f886030bfa 0x2204284890106e6) (w 0x31c448b4ccd98d2 0x2fa448485d9042a 0x2bbc3eb88031576 0x243447e8553083a))))) (q (q (q (q (w 0x333450486a50d8a 0x31a444085091202 0xdcc48286c103e2 0x2fa41a688e897d3) (w 0x33360e983e898d3 0xfbc1f488291455 0xe7c48881ed03a6 0x33541e188c699ab)) (q (w 0x2fa4474834711e2 0x23f2683cc691102 0xcf43c7873b13fa 0x231c08b85551a0e) (w 0x22041a388f119aa 0x24140f981f118d2 0x1e3e5f488e906e6 0x2fa4474850919a1))) (q (q (w 0x246a3c7c78f1202 0x2d725f4c78f18f6 0x231c36083c30ab2 0x1b344158a1319aa) (w 0x22045f48373120a 0xd2c478839f06a2 0x2c123c7c78f1236 0x7b41908325041a)) (q (w 0x317448d4b059222 0x7c438c8715122e 0x14244804b5d83ea 0x21443868be98aa6) (w 0x245c32485b31006 0xd2448d88810e22 0x2d7447883b70696 0x22025aec1f503e2)))) (q (q (q (w 0x21441a4870d17d2 0xb445374be9876e 0x313c33a89090586 0x23a42fe88fd0966) (w 0x24141a483471102 0x245c38a88f106e6 0x1fe45a0878f0e22 0x23c41b9890517d2)) (q (w 0x23f2168c78f0e2a 0x2fa64848a6f989e 0x23f429b8ca31149 0x23a42fe8ce90d66) (w 0x191c1a483471102 0x1c5436288f105a2 0x1e3c1b989050d82 0x8cc3d28b0485a3))) (q (q (w 0x2cdc4804b058462 0x105c3d288fd085e 0x1b042d385c9064a 0x2fa262ec373120a) (w 0x2db447e4be98bee 0x1a9436485c51202 0x23a45828be918ba 0x1b041a8834f1102)) (q (w 0x28043238373120a 0xe7c4158a05105a 0x246c366834b11e2 0x24145ae890d05a2) (w 0x21725b6c78f06e6 0xb0c17686750972 0x83412c485d992e 0x22044748b0517d2))))))) (q (q (q (q (q (q (w 0x7b45158351069e 0xe7c4168a011222 0x20ac5098c2b118e 0x1c6448b8b6d10ba) (w 0x20cc5a0834b11e2 0x2434168891b0d9a 0x24143c786c116ba 0x74c65e4b0586e6)) (q (w 0x231c42e8b0507ca 0x1c6448b8b6d1856 0x2d041a588f1073e 0x1b3441588331426) (w 0x2d7448682d11236 0xb463c78373120a 0x104c1b9c1050641 0x167c2d18b0d0dea))) (q (q (w 0x1794484858d042a 0x1c4448b85cd0d82 0x1764486485d8f1e 0x23a4388891710ba) (w 0xd241a3891b1102 0x2176168878f0696 0x1c5448b85ed1235 0x23c23c7c78f0e32)) (q (w 0xb46168878f10ba 0x104a122c2450b65 0x2176018878f88e2 0x23f2582c5091101) (w 0xb4448f8b5d8a6a 0x2db4282890496db 0x7cc675882096db 0x1d644864be983ea)))) (q (q (q (w 0x1fcc2c988a90b9a 0x7d40f7861f17d2 0x243443088fc97d3 0x1b6444086c50222) (w 0x317639081f10a16 0x240462e860317fd 0x2fa25ffc6bd16da 0x247c5ff89090dba)) (q (w 0x2db448086bd05a2 0x1f4c4654be98e42 0x1b742678bff8f6a 0x7cc285888111fa) (w 0x1074168891f03ea 0x2fa448b8b89121a 0x2db65b689010d7a 0x23c428583491101))) (q (q (w 0x2d744824b6d96da 0xb4448f8b6d16bb 0x7d40f88c0496db 0x1b742a9870697d3) (w 0x2db41a5891a980b 0x1e963d2885e98bb 0x31a647e85431149 0x31ee59c88af04f1)) (q (w 0x9642cf82310c6a 0xbbc361858d042a 0x17c448b890911d2 0x7b42e685ed0bce) (w 0x23c45b6891b1222 0x8c463d4ca398ba 0x7b4177863504b2 0x167c62e88f11222))))) (q (q (q (q (w 0x17dc2c686c3042a 0x31ae1188c6a98f7 0xb4448f810318d1 0x33462388af498d3) (w 0x217e2cf85a310be 0x33462cf8cd10b45 0x16342fb821510bd 0xd4444082d10d86)) (q (w 0x2db448d834f11d2 0x242430f8c3690bf 0x20b45008c6910be 0xb4448f89170d9a) (w 0x2db448d83511102 0x328c53742d19946 0x23a41688c7b1212 0x28045b6891b069e))) (q (q (w 0x246c65186cd105a 0x74c68142d196da 0x1b0c1c788ae90bf 0x20ac5558be894df) (w 0x24345b6891b0bae 0x246c2eb86cd05a2 0x30de168890d16da 0x32f436180790f49)) (q (w 0x30dc48b860104be 0x7b410a8a6f11ea 0x23c45b6891b1222 0x2db448d8c9718ba) (w 0x24242e886cc8f4b 0x246c168890d0f4a 0x30044164c3796da 0x17440fa8c3703de)))) (q (q (q (w 0xb4448687a51212 0x23a20f7cb6d1236 0xd1448d42d18682 0x23a624a84328f4b) (w 0x1e40a34b6d8b86 0xbbc2fd825c9803 0x7bc1a288ec986f 0x31a6119843298bb)) (q (w 0x31ee0f7834311d9 0x142c5ae4c979102 0x7bc19f88ec96bb 0x2aec5568c4e9947) (w 0x17fc2fc8909121a 0x1e9265ec5cd03e2 0x325c0f788ed16ba 0x11d414c86408f4b))) (q (q (w 0x246e62e891a8533 0x24342fa8c4f1211 0x20843ff87f317d2 0x7d40f986db0f6a) (w 0xe9445241f58b9a 0x2a4427380f50df6 0x23b462784090ff6 0x180c1684b5d83de)) (q (w 0x173435c8b5d1212 0x23b465e891703ea 0x247c267891b03de 0x74c55441f58f4a) (w 0x16f429b88c7114a 0x24342858905083a 0x7d436c86a30d8a 0x24440f681f303e2)))))) (q (q (q (q (q (w 0x247c48d86b9099e 0x7b663d88810f4a 0x7b60f68ca311e1 0x23b40f6871516a1) (w 0x1e9448f891b03de 0x31ec58241ed91fa 0x104a0f6c1ed1202 0x12fc34441ef807a)) (q (w 0x1bac35b41f18c6e 0x7ce1bb882702ba 0x246a0facb8316fd 0xfe42c541ed83da) (w 0xfe61fc879485a3 0x23422c5c6c519d1 0x1b145df47958d7e 0x22063888a288f4b))) (q (q (w 0x2a02380c6bd0e01 0x17ec49348a58d82 0x4de1ce8136918f 0x31aa457c6c3115d) (w 0x176c53f48d18bf6 0x21a62f2886891db 0x262a478c60d184d 0x1b044cb48fd8d32)) (q (w 0x1a5e16c86969203 0x1eb2482c6a31285 0x157424247ad8bca 0x1e3018006890b) (w 0x13223cfc5530f3d 0x1722264c4cb089a 0x3302265c5c50d4a 0x129424245c58aa6)))) (q (q (q (w 0xf462a983d0890b 0x172629385330895 0x139a484c5f119b1 0xa640c5490d8cda) (w 0x2a3a48bc6fd1223 0x1814347491b8d5e 0x299c3518901123f 0x249e1d5871114fa)) (q (w 0x16524a1cba51575 0x4bc4b0498b847e 0x249c456895d0a6e 0x1bf24cbc605124a) (w 0x18c43a14a2988e2 0x232c3e98a49173a 0x25944af841d099e 0x282435286c50d8e))) (q (q (w 0x3b438889970d72 0x222449388ad12ba 0x14dc4ae47438ebe 0x1d0c28589610ebf) (w 0x17223a1c927115a 0x249e0f684e7145a 0x16244cbc41d0b61 0x2a064e58c5694ff)) (q (w 0x18e631c83a90df9 0x5b2547c41d09e1 0x2aa60d081a30392 0x7b4396875701f1) (w 0x2d460d58c9a960b 0x2d762f685e71399 0x2b1a5d2c61f0fa1 0x2b1e08b855f0786))))) (q (q (q (q (w 0x2efe4158a051426 0x2fa62af83c317c9 0x51a613c22f04ad 0x6c4124c4f8492) (w 0x315e43a80170022 0x44408981191609 0xa7c153867498bb 0x31ae3468cf4853f)) (q (w 0x19bc33a828111e1 0x28fe51f8b7e91e3 0x61c15d82951539 0x6160ce8a5d030a) (w 0x29ca14ac8490e19 0x16542c984670c46 0x1574539446783da 0x532424c1ed0ab6))) (q (q (w 0x7b45d6414d83da 0x1cb60f6872c953b 0x2ba268c1ed09a1 0x7b439b40af83da) (w 0x260f680088e6f 0x1e023bfc1ed0efd 0x7b4132478183da 0x29ce0f68a7284cb)) (q (w 0x337a071c1ed01c5 0x7b44b84bad83da 0x7b60f68a2c92e3 0x28b62fe8603138d) (w 0x266463dc509111d 0x26a438889a4992f 0x3ec0808a869947 0x3240658190997b)))) (q (q (q (w 0x32e25a887a8193 0x330627381ed0895 0x912332c6650d05 0x9162c486490b9e) (w 0xa5266ac55d0e19 0x12cc33a4cd98966 0x102418b87fe99bf 0x1c3218bc58914fe)) (q (w 0x16243bd4ce98aa6 0x4400b881c8ef7 0x112a675c9bf0036 0x10642204d03815e) (w 0xc244074d078946 0x2e8a685c32317ce 0xbc12c4ba39732 0x1abc55f4d0d84ba))) (q (q (w 0x2006400889c957f 0x132c596c1f91659 0x34465d585909a1f 0x193c383847d0cdd) (w 0x20cc5a0882b1426 0x157420c84ec9a27 0x8cc21785c69a2b 0x153459a4d178d92)) (q (w 0x1014681454d8aa2 0x1aac35983788aa3 0x34662a188be86f3 0x28f268ec1031346) (w 0xc8468e8d21869a 0x1164229845d126e 0x1af437c89e70bfa 0x282430a861b07ae)))))))) (q (q (q (q (q (q (q (w 0x33aa694c6c507ba 0x10cc28289a30a6a 0x884005867d0b96 0x1864139861704da) (w 0x1164229845d0d8a 0x114c2848d209a57 0x34a2690c45d08b2 0x33c42fe89e71a56)) (q (w 0x186c35e8a090df2 0x1b141eb83dd0c2a 0x142c1a18a3c9a53 0x34ae22e845908a6) (w 0x1b5437c853513cd 0x185430b861b0b16 0x34ac4df46d58c32 0xf5c1ee89a30daa))) (q (q (w 0x26fa36acd2912a2 0xd144f14d29825e 0x24da696c6d51a57 0x19f42e54d3186b2) (w 0x277c17789369a67 0x34de2f185e91a6b 0x167a0c1c0970305 0x1854229859d03de)) (q (w 0x17b469a41ef8c32 0x1bf44f34d398be2 0x277a69dc6150a6a 0x10ca69ec87505e6) (w 0x100c6464d3f80aa 0x350e5fa89369a83 0x347a6a2c3511479 0x347e30c861704a6)))) (q (q (q (w 0x351e2e180610b81 0x350a6a4c6190c2e 0x150c4f34d4b849a 0x1adc08186c1117e) (w 0x17c28984df028e 0x352c2e5842f00aa 0x185c30d80131a92 0x268c4a8861908ba)) (q (w 0x26fc06d84409a97 0x1b3441a853515f6 0x1b0454089e70812 0x13e427b86b70d86) (w 0x1164229861b0866 0x105c2e6861908ba 0x1adc06b879881b7 0x186430d8973064a))) (q (q (w 0x315c5d289de81af 0x114c16182ed05de 0x172a6a6c45d08b2 0x186430b85c301b6) (w 0x36c6a6867c81b7 0x1b044f389a304e6 0x352c06b86c31502 0x25441eb83db07ba)) (q (w 0x1164229845d1a5a 0x346206bc6d513c6 0xd4444d80db8206 0x1a6437c832513ce) (w 0xf7430a861b01ae 0x254436a89e307ae 0x88206bc9a31a5a 0x351268cc26d1a3e))))) (q (q (q (q (w 0x163c68c832101b6 0x1ed429f8b3507f2 0x116422984cf0ab6 0x16a44c3860b08ba) (w 0x1c24243882d0016 0x1b74366882b1426 0x34666a485cd17ca 0x318467bc42f19ed)) (q (w 0x2f941e5854b1a32 0x1164229827704e6 0x35242e683b108ba 0xbf44d186d513c6) (w 0x279c69689510d6a 0x186c1eb86a10df2 0x35c354861507ba 0x347c27f8d329a33))) (q (q (w 0x185c0828321028e 0x35145f3861904e6 0x1aa422e845908a6 0xc2468c879907ae) (w 0x278c696895101ae 0x172a699c3db0daa 0x347c33e8d4b8866 0xd4444d81050642)) (q (w 0xc2468c87991a66 0x34b44a880d70d52 0x9cc30b86d513c6 0x35e1eb861908b2) (w 0x87454085bb1345 0x7fc22c845308ba 0xf2a36ac1050642 0x1b546308d198246)))) (q (q (q (w 0x2f9c0828147021a 0x1164229827704e6 0xf5c69d46d588ba 0x1b0437c4d1f87ba) (w 0x33aa696c6150c36 0x114c28389a31a3e 0x143268fc45d08b2 0x167449b86d1025e)) (q (w 0x104c3bd89cb149e 0x1854229827704e6 0x268c26781ff0c32 0x293c49b4d339362) (w 0x9dc13985df0ba2 0x7bc2e98a809a9b 0xc8c0708d330b9a 0x116422986a9064a))) (q (q (w 0x167c4e54d3388ba 0x1b644f185d11a9a 0x353630c86150b9a 0x293c6a7c34f126d) (w 0x9cc36e88210b12 0x133c366882b04ee 0x347419282fd0642 0xf6c36a8d331a9a)) (q (w 0x347c4d880d713aa 0xf5c1ee8d2d13ce 0x2cda699c9e31346 0x33ac20e8553171e) (w 0x114c699850b1346 0x279c1d8845d08b2 0x26c41ee83d71a5a 0x2e3e06b89d51a3e)))))) (q (q (q (q (q (w 0x8842dd825116d1 0x2a0468e832103fe 0x26c45c786c31346 0x1164229826d1a3e) (w 0x35c4ea86d508ba 0xf5c69689e707b6 0xd144a8422187ba 0x1b561a0893687b7)) (q (w 0x1be25b4c35913c5 0x1b544a84b8f8d72 0x26c426785c48dab 0x142c28489a319d6) (w 0xec422e845908a6 0x12dc32487d49a3f 0x277c3eacd1f13c6 0x1b5417682ef18ae))) (q (q (w 0x117422c84530586 0x1b5611080d713aa 0x114c30b82f3098d 0x347c4ef861508b2) (w 0x35c4ea83dd0a16 0x175c2ef8d3485e7 0xbcc4f186d50bbf 0x33aa179c0d713aa)) (q (w 0x278c28589a31a76 0x114c4ef82ef1a62 0xf5c1ee845d08b2 0x315a36ac22112a2) (w 0x278c69882ed0faa 0xbcc2e686d51a3e 0x114c161822112a2 0x35c4ea845d08b2)))) (q (q (q (w 0xbce36e8a0e8443 0x8846a246d59426 0x1f56229845908ba 0xb0c3dcc6490f71) (w 0x347e06b89d50762 0x2e3e30a861b171d 0xbbc698c34d126d 0x88451e8d1f13be)) (q (w 0x279c229845908ba 0xf5c3ea89e3171e 0x175469a43d787ba 0x35c4ea83d70b9e) (w 0xf5e1a1895081af 0x9cc301859f149e 0x28f430c861504ee 0x114c22c845d0442))) (q (q (w 0x278c06b89cb0d76 0x88451e8d310faa 0x35e22e845908a6 0x7ba110c97d0b3d) (w 0x2fd436b87d58d76 0x268a68fc9cb126e 0x189c5394d338a6a 0x24dc6998d289a6b)) (q (w 0x34a437b89e69a53 0x1aec68f86150c36 0x278a68fc9cb1a86 0x114c6308d4f1a42) (w 0x348649b845d08b2 0x133c55d8a4513dd 0x4bc67585531346 0x89c22e845908a6))))) (q (q (q (q (w 0x2e4c5c74d29926e 0x347a69dc27313ce 0xf6a68fcd211a52 0x2e4c1ed4d218d82) (w 0x9cc30d8d210df2 0x290a690c9e70c2a 0x1c6c67584b90ed2 0x315c16185df1a42)) (q (w 0x114c22e845905da 0x347c17789df0c92 0x185437b45df93ce 0x1da635c87150c36) (w 0x177e4f385df13c6 0xa0c1b3851b14e5 0x2f444c282a50b26 0x16245da861f190e))) (q (q (w 0x176436e89870c16 0x1f5630187d49a43 0x1c243ea8d211501 0x28045068aab1426) (w 0x2e0433a8817102a 0x116422985d9096e 0x1f5636e864908ba 0x290c40c8aa51995)) (q (w 0xb0c3ea89e3096e 0x117422c82ed18ae 0x277c2ef864908a6 0x34c22efcd1f05de) (w 0x1f562ef89d50bfa 0x162c2198505137d 0x185c3ea85c11a92 0x2754362861908b2)))) (q (q (q (w 0x12d469e47d58bbe 0xd444f148198966 0x114c51e87d51703 0x33aa3eac45d08b2) (w 0x1b3262bc50b0b16 0x206433b4d1f9a6e 0x1c844f38ceb0c3e 0x116422982c30e2a)) (q (w 0x1ae437b4d2188ba 0x279a694c6150c36 0xfa41bd8d29187a 0xf6a690c0d71a42) (w 0x34c613b8273149e 0x34c42cf86c307b5 0x350c4e586190c2a 0x1b2c68f86cd0b9a))) (q (q (w 0x34cc3b489e69a3f 0x17f449b812f19d6 0x185c68f89e318ae 0x186422e845908a6) (w 0x1da63ea85df13aa 0x117463085090fa9 0x34b268fc45308b2 0x34b64f382731726)) (q (w 0x34c62cf897d0b39 0x117430c8c571a55 0x1f5430b845308b2 0x2a0262bc5df13aa) (w 0x116422985f51a42 0x28342ef89d508ba 0x1da44198b41105a 0x4040a34d218b9a))))))) (q (q (q (q (q (q (w 0xbe40f38d209a6f 0x9cc13685f913be 0x34863ea85df13aa 0x2da662b893716d2) (w 0x34aa69ec11309dd 0x275462b8b690bfa 0x16c5544b698bbe 0x4e2009c01300be)) (q (w 0x3f40b64aa9825e 0x2ac05b81470206 0x9dc139819d0342 0x74c06b845d08b2) (w 0x1f5409184f90faa 0x2542055c4590866 0x1da2055c0ab16d2 0x2ac47089b1177e))) (q (q (w 0x2de3ea85070157 0x79c08f80fd028d 0x17dc10e82f907fa 0x1b0c0f785f30b4a) (w 0x19420184091396 0x26fc40c84470882 0x9cc48a826d016e 0x254420b86190c2a)) (q (w 0x20d457d87d516d2 0x347c4f18d390ed2 0x177c4ea80ab09d2 0x4c47040ab9346) (w 0x28145778a190a96 0x117413b87691056 0x26c420b87d501ae 0x177c4ea80ab085e)))) (q (q (q (w 0x34845fa40139346 0x172c2e0824d126e 0x2de2a18b928157 0x2dc2a186ff13cd) (w 0x1a643548c21117e 0x35e30a82730c36 0x2aa0b6c4091395 0x185c5b4895101ae)) (q (w 0x177c4ea87d50c32 0x25a2009c9a30026 0x117600980ab8696 0x26fc38e84c30cfd) (w 0x186430a86170b16 0x177e1a589e289f3 0x9b417a82f709f2 0xbd6009896904e6))) (q (q (w 0x2c1429785411669 0x17e42ef44f98e6e 0x9cc13682f705ea 0x177a136c01312d2) (w 0x186430b82f58b16 0x2d1217bc01312d2 0x20d42e58afb082e 0x154c4d886cd0d92)) (q (w 0x277c25986190c2e 0x17ec12689e31396 0xbdc2e685fd0bee 0x9364df826d1346) (w 0x188c3c085c91345 0x337c33b864f0ca2 0x20cc5098b410766 0x277c25986cd1056))))) (q (q (q (q (w 0x17dc2fd89e31396 0x261c30585cd0bfa 0x9b400989690586 0x167a126c24d137e) (w 0x9dc13989cb149e 0xbd217bc6190c2a 0x18644df8617049a 0x10ca126c01312d2)) (q (w 0x17f46a485c10a0a 0x185c22e89e30d8a 0x934136861908b2 0x272c36182f6849b) (w 0xa0c143859284db 0xbd60918146850f 0x14d44ef868f13cd 0x268c4d884cf07a2))) (q (q (w 0x25a412689d50a12 0xd2444d42f78026 0x4c4b482f70767 0x131a17bc45d13c6) (w 0x133c1e889df05e2 0x1b1c36789b11346 0x114c30b857105ee 0x4c4b4861508b2)) (q (w 0x11744f1824d13aa 0x26fc28583b285ef 0x278c009896905ee 0x34a44f342f788ba) (w 0x114e2e787b887a3 0xc8c1938103075d 0x11761a38968875f 0xbdc263c013126e)))) (q (q (q (w 0x186e20e8bae85ef 0x306a33fc53507a1 0x34a23b4c0fb023a 0x26fc30f89e70e26) (w 0x2aac40a8cdf0ce2 0x16242e682c3132e 0x277c32486031396 0x275417b84c70c0a)) (q (w 0x142444d424d849a 0x25a412689b10692 0x1aa4191424d8026 0x9342ef42f78d32) (w 0x186a009c01312d2 0x10d2126ca051556 0x193453944c780c2 0x186e33f89a28bbf))) (q (q (w 0x1ee6285867f937e 0x30144278ae5193d 0x26c432485530222 0x1fcc2c847d58d8e) (w 0x187c2c4840913e2 0x272c2ec841d0c92 0x277c3ac81ef13aa 0x185430b80130d02)) (q (w 0x20664d185051362 0x162c26785c513a9 0x14244df89a31362 0x1a044ef86190a16) (w 0x245630a86170026 0x26fa1ebcd3b07ad 0x26c43ea81111032 0x1af436286c713aa)))))) (q (q (q (q (q (w 0x277c1a189511412 0x185430b80130d02 0x107409943d787ae 0xf5c44d41338812) (w 0x245444d43d78f72 0xf5c4b483b70692 0x1c8469989be87af 0x1ee61eb871513ce)) (q (w 0x27bc4e58a071689 0x133c0f784b3083a 0x185c2c589d51346 0x154c38889df0c32) (w 0x26fc35c85091362 0x265a0f7c3d70e26 0x28fc3f1868b1556 0x192425985d90aee))) (q (q (w 0x7bc1d943d78aa6 0x279a0f7c7b912d2 0x26fa0f7c1ef1a66 0x97a0f7c1ef0a16) (w 0x1ee45b543b383fe 0x2a720f7c1ef1136 0xe7445f47b98a52 0x206620e8c2c8fab)) (q (w 0x1d844f78691132d 0x154c602884f15ca 0x15640d78a3e922b 0x17f4554867e947f) (w 0xd3444d467f83de 0x7bc36b867e949f 0x26fc38f861a8cff 0x277c0f786051552)))) (q (q (q (w 0x19242678316960b 0x254428489b11346 0x19fc4ea85cd1a76 0x7bc30189cb160a) (w 0x1b746578708862f 0xdec18b8b698c92 0x7a41f683ef0762 0x2c1433f89d50026)) (q (w 0x26fc0f786031396 0x3ac09943178c36 0x141445f89b11346 0x34ec5c783a512a2) (w 0x19fc4ea85cd13ce 0x26fc0f786031396 0x3ae18b889b0c36 0x29ca099c33105e5))) (q (q (w 0xa9462884ad06ce 0x19c43378bd10a36 0x15fc4c28b7f05e6 0x2aac50988171086) (w 0x16443f98a010ff2 0x192436e89a30812 0x272c2c480eb0c3e 0x17344c3860b0c06)) (q (w 0x2c1433f89d503de 0x142448a89b081d7 0x27540f785cd0c92 0x2aa44df8b050cfe) (w 0x24dc52783d101d6 0x1b5c0f740eb81d6 0xf3c50740eb81d6 0x20544288bd10ce2))))) (q (q (q (q (w 0x1ffc5558803141a 0xc5e36e86490c3e 0x268c1798409029d 0x34a44f3861f076e) (w 0x277c07589690b9a 0x180c4e585890c0a 0x53e0f785fd13aa 0xd9e2c88b490881)) (q (w 0x7bc49b86d7029d 0x53c075845c829f 0x188c3108a7281d7 0x7be5748b7e829f) (w 0x213c3488761132d 0x10743248b7f03de 0xf4620484e6879f 0x238222ec0eb1701))) (q (q (w 0x1804554461b8ab2 0x117622e889a8cff 0x1642136c26d126d 0x201a44dc595192a) (w 0x135c39b480784ca 0x1b7c1c086f0926f 0x272e36e8b7e92d3 0x293e33a82810cdd)) (q (w 0x22fa574c4070881 0x283a582c39d016e 0x34b25a4c6491796 0x33d25b5c9e70e36) (w 0x189431389711092 0x277c37888bf0a62 0xf94391837b073a 0xec41de83c107da)))) (q (q (q (w 0x1b7400989870c16 0x172a5c0c45d03d2 0x19f421989a301ae 0x186422c82730c2e) (w 0x15465c467d88ba 0x268c06d80d7028e 0x11740f486190c2e 0x2e3e68e845c81b7)) (q (w 0x10cc2e5824f0b81 0x185c06d80d70cfa 0x51c274861908b2 0x11740f48b8f1346) (w 0x44c20580ae81af 0x107454784450232 0x14fc22580d713aa 0x51c03289a3099e))) (q (q (w 0x11740f489870c16 0x2ac4f140d7971e 0x2c144d140ab81d6 0x4843cc82130642) (w 0x121c2ad80d7023a 0x2e0447089f90e12 0x28145098afb176e 0x20b44158835141a)) (q (w 0x11741398b8f0d9a 0x2dac36e80eb13c6 0x35c28389b081af 0xf6c554845d0156) (w 0x35e4df80eb13c6 0x278c2f885e704d9 0x35c06dc5cd01d6 0x25440758d2a81af))))))))) (q (q (q (q (q (q (q (q (w 0x16ca06bc0d7049f 0x19245bf826d8d16 0x121e38c89e688b3 0x3ac305c4e91a09) (w 0x1fc69b461981ae 0x238601884128cfb 0x6940dd87d507c9 0x121a3eac0d70026)) (q (w 0x277c4d186850a6a 0x1f542bb84a10972 0x35c00986150c2e 0x18560758d42890f) (w 0x79c1f285351725 0x20d43f5848710ea 0x4c13989a30d9a 0x2ac06b80eb13c6))) (q (q (w 0x14dc45f401388ba 0x35c22e8103090f 0x11740ee84868c2f 0x5b4224468581ae) (w 0x21d43cc84b501b2 0x19403f808100f2 0x51a0b6c0d708ba 0x268c342816d0c2e)) (q (w 0x20d457d8d1908ba 0x9cc00986150d9a 0x117407589e304ee 0xf6c05586191362) (w 0x95a009c0eb13c6 0x35a139c22503fe 0x5b2009c0130c36 0x278c0818147063a)))) (q (q (q (w 0x185405581dd01d6 0x3ac4f183db08ba 0x2ae4d180d7090e 0x26c405581230025) (w 0x93c06d845d0c32 0x2ae08c80ae8027 0x35e38b83ab0df5 0x151a06dc40f1899)) (q (w 0x112a075c7530fba 0x1bc20b6c0af0a5a 0xe7c4c0424f8c56 0xf6e1b0813884ef) (w 0x103e37f86db0e0d 0x236222ec66f13b9 0x1c22243c1cd03ca 0x14fc2254547876e))) (q (q (w 0x93a30ac55b0aba 0x8f42bf424f870e 0x40c1ce897e847b 0x102c20c8d028c2f) (w 0xe7c38d83ee8c33 0x185e0ee86168c37 0x15046814685918a 0x11223a9c0f30a5e)) (q (w 0x1e664b085850942 0x1f5630986111041 0x11ee23d84830cdd 0xefa3eec1e90c35) (w 0x1b8422543bf8dc6 0x22fe1de8c4a90eb 0x106420e875505a1 0x2606168882092a3))))) (q (q (q (q (w 0x261e29f852d1669 0x268e202841f0c31 0x54a4d8c1d51145 0x44c27841538c7a) (w 0x275611385b6937f 0x1c0e38186491301 0x1d4a4c0c6ab0b39 0x18f410f49df81ce)) (q (w 0x9e6009827893c7 0x2c224f3c0131455 0x4c2084a2b8026 0x2c160098b208823) (w 0x2cf21ccc0130731 0x4c5794b098026 0x2c860098b3895e7 0x2f3259cc0131731))) (q (q (w 0x4c5424b3d8026 0x1fde00987f6950b 0x2be25b5c01317d9 0x4c56e4af98026) (w 0x46009801095bb 0x263a4bdc01312f5 0x4c4f9498f8026 0x5e009801693e7)) (q (w 0xb0200dc0130035 0x4c17542c18026 0x2e060098b8c85d7 0x32fa044c0130111) (w 0x4c47a4b8d8026 0x282e0098a0a91eb 0x217a0c2c0130309 0x4c5d1485f8026)))) (q (q (q (w 0x2e660098d0e971f 0x2082009c0131659 0x28e40a34b2d8606 0x2ebe08e87e09747) (w 0xa4404b89f310bd 0x62c190815b006a 0x1b0c6228c7f026e 0x1b7e36f8b2c8523)) (q (w 0x28e444981d910fd 0x7740f488b6965b 0x51c0868a8e977f 0x2f3616183e49797) (w 0x30825f6c0111045 0x185c45b4bf58d86 0x312e449894912c2 0xfa21c6c2650719))) (q (q (w 0x31cc4bd4c4d873a 0x6c00b87f098af 0x52c0674c958022 0xe740f28a5a8297) (w 0x120423e8440993f 0xbbc60b87f688fb 0x1b0c66e4caf8e46 0x228a65cc2150c02)) (q (w 0x121e24388b703b2 0x2fb600d801717d9 0x180410886350b3d 0x2a5407a8bbe997f) (w 0x84431a85a099bb 0x1a5c5904cf58c02 0x1fc12f4d0f842a 0x23d41f24d198826)))))) (q (q (q (q (q (w 0xfb268fc9e71a3b 0x74c5294d2191ea 0x34a616c898e94a7 0x34ae360839f0c36) (w 0x34b616686230ced 0x1682699c5f71481 0x13c269bc6010c62 0x7dc1934d39883e)) (q (w 0x16242ca4d3b83f6 0x4f6250813c9a87 0x2c5c43e80f5110d 0x2340478640962f) (w 0x34e26a2c18b0dfe 0x26c445b4d398232 0x74442c49b19542 0x76c42d4d498392))) (q (q (w 0x166242dcd491146 0x258c0ff8d498c3e 0x34ca6a6c1ad0642 0x29dc6a7c6c3042a) (w 0x107c4ef4d518806 0x292457d84e70882 0x354e267882d106a 0x355607d81011039)) (q (w 0x355e52981c9119d 0x2346acc15b04f1 0x356e1cc818b030e 0x35126aec1ed09cd) (w 0xc9419086af042a 0x25a6afc6c10756 0x35c6a286ff08ea 0x62c19086af041a)))) (q (q (q (w 0x40c4fb8ca7035a 0x2f8206bc6c10756 0x13a42864d458d42 0x15c46b1c6cb1ac3) (w 0x8bc05280629acb 0x6c00b801c9acf 0xa3c37e4d698022 0x35b60868bc69ad7)) (q (w 0x264e2768d511325 0x20926b7c1590309 0x20403f887101b2 0x564411487180f2) (w 0x51c0c2807f00f2 0x17dc2d1418591de 0x85420e8a1713b6 0x35c62018c1d0d86))) (q (q (w 0x2620a5c3010295 0xfe01f863b0c7a 0x297a04cc34f0271 0x357c10680970d5e) (w 0x1b04190818b064a 0x15c4288430193ee 0x3522288c6cb09d2 0xc8444a81ff09ca)) (q (w 0x22745f780e1035a 0x220c43f8b2d195e 0x1b344168a011126 0x144404c835114bf) (w 0xd444444bef8abe 0x6725f7cbef1abf 0x95a02bc19f00ae 0x8cc2e5842d1a7e))))) (q (q (q (q (w 0x56c68f4d738c8e 0x34c190820d1a3f 0x279c02b40d3873a 0x35cc44b40579a3e) (w 0x1ff417b82f30e12 0x9ec10682e312e2 0x34c07f880f00ae 0x32bc1ce889d13ee)) (q (w 0x224c441887f10fa 0x264274848706a2 0x156c2af854b0a22 0x284c36e853f0aba) (w 0x139c1f985431056 0x20b452484cf17de 0x61a069cd5f0d9a 0xd4444344879a3e))) (q (q (w 0x121a069c0d317df 0x2cb26b9c3e505c6 0x1c6c6954d7586a2 0x224c44188a11a57) (w 0x34c6ba83511aef 0x357c04c85110abe 0x335c52f40d397de 0x1b344158a0506a2)) (q (w 0x1ec608b87b094bf 0x335e1a88d77165a 0x264069851114be 0x268e08989a294bf) (w 0x281427384ed07e6 0x20b4415852d1492 0x35d626786cd178e 0x1b041cf883d14f5)))) (q (q (q (w 0x297c6ba8cd6907b 0x357c06985110132 0x2e9441240d397de 0x47409087bf0fda) (w 0xb0c17682511746 0x8340d68caf10be 0x144651c83210426 0x238c52fc723193d)) (q (w 0x10242a18d491146 0x7fc286851111b6 0x1b2c2748321035a 0x1446366882d1402) (w 0xbcc168c2d10dbd 0x187c31389711092 0x228c45b8caf1182 0x2c842a186f1053a))) (q (q (w 0x133c288837b073a 0x20ac5098a0d1472 0x1b34416853f0eaa 0x142ae855b0dba) (w 0x31da288c5530abe 0x7dc1378321016e 0x12dc6a940b78a22 0xbb446286cd10f6)) (q (w 0x32bc42f848713d6 0x14346958bd5183a 0xc840d681f7041a 0x157400286cb09d2) (w 0x2dc2a9855f1472 0x281469c89de8a23 0x144462286cd1056 0x1426780e1016e))))))) (q (q (q (q (q (q (w 0x254441046df8aba 0x2bc089830509e2 0x104273840b0812 0x745248615140a) (w 0x414416882b0a7e 0x2dc366810301fa 0x1426786dd0a86 0x2ba05bc6df0ab6)) (q (w 0x34e42058d71137e 0x2924502844b09ce 0x1b34416882b0a82 0x133c288839f188a) (w 0x1b7c2ae855b000a 0x10dc4784511816e 0x44c18284f10e06 0x139c2058409015e))) (q (q (w 0x28145a087550896 0x20ac41985411492 0x1044f586cd105a 0x2f5446287e1195e) (w 0x1426784e91a56 0x157c51c855d0ab6 0x40c05b86df0aa6 0x358c288810501fa)) (q (w 0x2e4c3608c728a23 0x2dc288826f1242 0x170a05bc0d30132 0x17ec0ad86470026) (w 0x25c44b281870e12 0x18ac2c38589115a 0x16642ca854312d6 0x8344b18a771a9a)))) (q (q (q (w 0xc8450d81ad03fe 0xb42288c6dd000a 0x189c03288491796 0x1c9c4b587990c3e) (w 0x157c46781d50a96 0x2814376855312c2 0x142ae855b0eaa 0x1e4090814685a3)) (q (w 0x1b7e08e8d6e8c4f 0x25946a888c705a1 0x1b7c3e1807f1796 0x22b459f829d0c4e) (w 0x14441bd85430de2 0x156c2a586cb099e 0x233c0ea88f30aba 0x14fc5068a0112c2))) (q (q (w 0x284c50286dd105a 0x1b3441a8afb1056 0x22b2168c5530abe 0xb4616881030a86) (w 0xc9410983090f85 0x1fc5e545118642 0x354406c89650f86 0x34e44ef84e7173a)) (q (w 0x20b44158a49140a 0x1b34381c005099e 0x1574313851104ee 0x25842af88cf03aa) (w 0xb444b786c10aa6 0x25940898a8e85a3 0x139c2058d51015e 0x15045248a050896))))) (q (q (q (q (w 0x133c366882d1056 0x1f0c020855d0ab6 0x40c07e8105115a 0x26405b82d101c2) (w 0x121a05bc0d3000a 0x208c2a188ab0122 0x24631388ef023a 0x139c07981851155)) (q (w 0x208c06387370816 0x34e4048814700fe 0x29243138005099e 0x3ce4a887b48123) (w 0x2bc4a983050c3e 0x13c400f8723083e 0xb6408688230fee 0x2ce41d081850dbe))) (q (q (w 0xdec2a186f11156 0x14fc5028b350122 0x20b44158a0d0c2a 0x1426786dd0d9a) (w 0x23bc2ae855b0a96 0x157c4668627127e 0x34c54a80991292 0x279a00fc0b70aa6)) (q (w 0x33341f7809185c6 0xb4647a87f6830b 0x614393c3a30726 0x3cc27847998e36) (w 0x10240578113060a 0x3ec41180410816 0x281445584e70202 0x150c52486150a7e)))) (q (q (q (w 0x1b34070882d1056 0x1e644ab86dd003e 0x252454a893f119a 0x157c2ad80b711de) (w 0x1404c84cf0aa6 0x1ec451c401f81a6 0x45c5e340b79aca 0x2de05b80d281e7)) (q (w 0x946190825107c9 0x238e3aa821918c9 0x216429684e5083a 0xaa4128839d0a86) (w 0x292c03280810906 0x284c57d814709da 0x20d4086853f140a 0x1b345e383b11056))) (q (q (w 0x142678be51aea 0x264069801f016e 0x51c4f38250937f 0x8340fb810d1822) (w 0x358c6958bc70642 0x862128c32103ee 0x1944f5887b1ae2 0x51c6578c1b09da)) (q (w 0x4346088a0515f6 0x1b345e3882b106a 0xe7c4e28921099e 0x2dc6b289bf04a2) (w 0x94604c80d3003e 0x14462852f1345 0x1b046398d2a9347 0x139c4d184ec937f)))))) (q (q (q (q (q (w 0x20b44158a49140a 0x26fc26786cd178e 0x1e412b49a39ac6 0x1f8447a8b3f845e) (w 0xe3c5c9831f1242 0x4146ba89a3073e 0x944070810301fa 0x7c0698099016e)) (q (w 0x9466b28960816f 0x9440ea80f3119d 0x94605b801f01a6 0x112443284b70cb1) (w 0x20420e82a91022 0x3454525875500ca 0x14b4272814709da 0x14fc5028a1315f6))) (q (q (w 0x2f1c4158835021a 0x133c5f28d750d9a 0x264069801f000a 0x51a4d1c0b704a2) (w 0x1b0428880791ada 0x189c68a87029727 0x3cc41588cf140a 0x2e4c13b84cf0d9a)) (q (w 0x2dc12889a312de 0x3ce04c80d3003e 0x2924502899309cd 0x133c366882d1056) (w 0x26405b80f301c2 0x359454a40b7803e 0x1e6408b88cc81e7 0x1394471425192ae)))) (q (q (q (w 0x292c29f82a90a5a 0x284c0028be51aea 0x107468a883515f6 0x1b344158a0509da) (w 0x218c128801f099e 0x4340a380650102 0x358c49f88ef178e 0x264069801f01e6)) (q (w 0x18041114251816e 0x2522381c25704ba 0x2332471c0b71aca 0x255c47187990f62) (w 0x3cc12880e11aea 0x7c05b88ef127e 0x8b200fc09901a6 0x102c2a840b7854e))) (q (q (w 0x3ce3bc822c81a7 0x94607280ef015d 0x6436f42a789ce 0x2be415782568817) (w 0x8cc2fb825a8aa3 0x28042c480da8f63 0x264e10a8a4091c7 0x51a00fc34b003d)) (q (w 0x268e07080f51362 0x161638b84bb0b09 0x290639182ef1455 0x261a54ac6510ce1) (w 0x139c07480f70e6e 0x10745d884ec9727 0x18c435f89809747 0x7a4c0ccb70c02))))) (q (q (q (q (w 0x2f345cb401f868a 0x32bc61d89dd06f6 0x26f44b381d91a56 0x237c2a983b1076e) (w 0x2d0456387070e12 0x20cc5068a051426 0x244c366882d1056 0x7c49a860f0c26)) (q (w 0x2e5e00f894f069e 0x20b25d2c4090b21 0x184426786131406 0x7e00f86cd172e) (w 0x2aea5cbc2d91671 0x171a5e3ca8f148a 0x170a5b6c5fd16da 0x3b444f4bcb9752))) (q (q (w 0x29145474bd59186 0x29164a6888d145e 0x187c2c48085151d 0x2d0e5a18674810b) (w 0x30ee4e88c1d0b29 0x319645b80ed1125 0x16da2a8c31f0aa1 0x2e0e32482f31706)) (q (w 0x23ca63bc0d309cd 0xb746864c9f98fe 0x1c4c37d4ccd8c0a 0x345669f825c99af) (w 0x2f3a63bca4918ed 0x29924a1c94b1286 0x17f43ac4d4d8a86 0x1c1c684894c9aa3)))) (q (q (q (w 0x8445a74d5396fe 0x287650e8bd09abf 0xb7443c89e910d2 0x2f1c4ec4d6385b6) (w 0x358c12b82250462 0x27dc03f837b1612 0x4740908a870426 0x227a6b1c10d123a)) (q (w 0x230c6b18d658692 0x239436e84cf0a86 0x2a1a6b1c01f1812 0x121a6b6c11d0242) (w 0x95a243c39d149a 0x7fc02b82e300ba 0x1fe44fe8d490a96 0x1f143e58051140a))) (q (q (w 0x38406884e7025a 0xe744fb8d6d090e 0x13a400f891d099e 0x23942048ba7021a) (w 0x32bc4f4801f1812 0x270c6b1896d146a 0x3024472891d0a6a 0x19742e14051803e)) (q (w 0x10745d5859480bb 0x92402e89d90b12 0xc9c58481ff04aa 0x1a9c34f86b1064a) (w 0x27a4184815901be 0x19403f87ad150e 0x189c60d814710f2 0x10246b2891d0206)))))))) (q (q (q (q (q (q (w 0x7c60488e5039e 0x2e9c02884e90a1a 0x13a42894051803e 0x7342438103025b) (w 0x3024472801f123a 0x2e9c00f805112da 0x130441b4051803e 0x1942224513897a)) (q (w 0x97a526cb590f5b 0x318c1924bab85ba 0x318e18480ff02b2 0x32be16e822f04b9) (w 0x27b46b1c0d71ac9 0x2a226b7c1a5003e 0x158c051883715f2 0x1c5c2618ad90ace))) (q (q (w 0x26a544c91d1a36 0x30c05d802b0982 0xea405182db0462 0x834009402b95f2) (w 0x1abc37389050646 0x1c24328822c920b 0x1644349868b067a 0xac48286ff0c3a)) (q (w 0x276459a83b70eee 0x27f4547847d082e 0x2d643fc8d3909e2 0x1f2c5948a051426) (w 0x102427387cf0f8a 0x270c48e823b099e 0x2a244f48905803e 0x6d443c889f0102)))) (q (q (q (w 0x5dc2a0852f0372 0x288c0d28d6f1186 0x5de00f89c313da 0x270c4f681cf1ac5) (w 0x16ec1398bc6836b 0xb7426788c713b2 0x19745b28b9884e7 0x7fc12a85bb13b2)) (q (w 0x2a1c18480fd064e 0xb74139807f00f2 0x24742748af9072e 0x159e2b3858484e7) (w 0x1bf43728637106e 0x1c5c31c82730df6 0x277c273458583aa 0x28142428a491a72))) (q (q (w 0x1e76267879b0f3a 0x276430383b30b75 0x2042c7891d0056 0x75416182d510f2) (w 0x1e741ea43b393d2 0xdec1d9879d876e 0xece20489e91186 0x2cc53982ab1911)) (q (w 0x1f2c3a884851682 0x5f427387cf0f8a 0x1e740bd838506fa 0x150426784b705aa) (w 0x84c6b640b38a5e 0x24120bdcc1b0642 0x21e40bd808101c2 0x150420483b30166))))) (q (q (q (q (w 0x16144f488c30a5e 0x359400f89c303aa 0x27b45118177036a 0x181c12f4177803e) (w 0x2be4015831f05b6 0x263c2bd83c882f7 0x348c1e4417d85b6 0x30c05d85790982)) (q (w 0x2a1c04f817b02fa 0x2a2460d80fd020a 0x75406b891d0102 0xc7c6138a86813f) (w 0x5ee0a380fd020a 0x7c20b3c1671951 0x59c193883704aa 0x1e4543830901fa))) (q (q (w 0x2be416e817b00fe 0x1c5c0ea8a23123a 0x18dc41b416793da 0x59c37d86fd0dca) (w 0x27b451187170ace 0x2cc4f4416783aa 0x27c43c81b902ce 0x75406b88c30812)) (q (w 0x5dc0868111113e 0x27b4511858f000a 0x27e00f89c3079a 0x7544f68a8902cd) (w 0x5de03c8a8682cf 0x9ca04fc60b013d 0x2f8c1dd417b8e2e 0x5ec37d86db0abe)))) (q (q (q (w 0x359400f87170c72 0x5320bec117003e 0x64438682cd0912 0x1dac42983d50326) (w 0x27f43ed873b0f42 0xe140a6c1a90abe 0x194406d8a7301d6 0x1c34345851d0c9e)) (q (w 0x280442983bb077e 0x157c4fe87d30e76 0x23941da8117000a 0x270c0be801f13d2) (w 0x27c47289ed1446 0x3241e840eb803e 0x6cc1da83bf02ae 0x40c0ed83008193))) (q (q (w 0x1d94064417d8756 0x644538847f0b92 0x29243f188530326 0x1cec29b85270ed6) (w 0x27f43ed87d3140a 0xed407585550366 0x133c04f88e5022e 0x1c2a04fc01f000a)) (q (w 0x1b6c1e1855f17c6 0x34ac51a8117114a 0x3264b6891d1386 0x194419e80f30b91) (w 0x1c345588cd30c9e 0x32630580c881d7 0x7c028809f13da 0x11c416e8d1880a3)))))) (q (q (q (q (q (w 0x285c65c8b090b3e 0x85436181030642 0x27e48e8d650c02 0x8b43da878d0679) (w 0x34e42788a8f12a2 0x214c17983f881e7 0x3cc3e9873b0f6a 0x2eea079c6dd0eee)) (q (w 0x261c2ae89fd15ce 0x14fc26783b701e6 0xb6c12b41918a5a 0x273c10a887910e2) (w 0xbf414e81908327 0x40c19083271612 0x854361891d0476 0x35942a188c3139e))) (q (q (w 0x150c461809f13d2 0x27e00f89cf000a 0x189c0a3807f150d 0x6a606c8c0b0323) (w 0x444472889f03aa 0x270c04f810d022e 0x13a4682801f139e 0x40c243409f80a2)) (q (w 0x7a460488e5174e 0x14d44e141b5923a 0x2ada0dac1b503e3 0x3cc25b86510592) (w 0x1dc61a40f38dba 0x121420c81b684e7 0x14b40798986836f 0x1bc0db84cf0a7e)))) (q (q (q (w 0x279c1398879096e 0xbf454383b111ca 0x27dc1f28c0901fe 0xe744f483210646) (w 0x1b0c11d81e514be 0x273c53788f5042a 0x227c5d3801f123a 0x140da81f1003e)) (q (w 0x7c04f896d00a2 0x227c0e981a881e7 0x43408b811111ca 0x273c04f896d01e6) (w 0x25b204fc01f00a2 0x227c45280f38692 0xc8419181030d5e 0x6a64e786c30756))) (q (q (w 0x27620dac717196d 0x64c015822510c2 0x75448e8af910f2 0x100c01f85a48057) (w 0xac05881b90166 0x7540c88d6d00fe 0xc8406c81a91186 0x1abc0da89e9142e)) (q (w 0x273c10a86c3064e 0x534472402b803e 0xa740da89e90056 0xc9c1bd8af90d5e) (w 0xedc361891d0642 0x8540d488c30a82 0x2d22015c01f139e 0x1cec4f4880310a6))))) (q (q (w 0x2a3c20e81670fae 0x34dc4f4403f9ada 0x214c2738cd30806 0x27f43e9873b1492) (w 0x276401f88e50abe 0x41454380790f62 0x854267802b01c2 0x7c4e780d913da)) (w 0x2b876e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(3,77682819084263437972709545),(4,1823994134176776196),(6,1139547611433148645),(8,119860593524869),(9,1040433780048076967),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,66527433515093),(20,567635518703615654761033194116099912826885),(21,185596186286951191535178973999319536312248961073684502),(22,792726454291046533),(27,1121523314164293729),(36,13208337187768912502791),(38,128450951049373550557331463),(40,614072969614363113975834140757),(43,36889991853602365062748048183925121159),(46,74357830281905344559308966),(66,2535581006341209093106472946532374),(67,73753035317191154129739940),(68,9445602249538486378641),(72,7121303497298836471967),(76,1376377),(79,614072969614448683468467134549),(85,15089828501747421822980),(87,1842008532686258180),(90,702645111263764504),(91,10847185470977632165894),(92,7748447747163028619411),(94,7674552683927042113669),(100,626472619957701055104208773184),(101,1134986279256858705),(102,10404368998033204142103),(103,130869245464505973024653331),(105,262470492295739758674184388614),(107,76472859940702916623704217),(108,1031423831812808851),(109,13134550210374361849933),(113,20605184092936967036127233118293770244),(117,4259864301831826599796721070788746884931567622),(121,136352327729177),(141,4058720597062372016160),(147,9150553421901131186296),(150,16644243543),(151,1843241),(153,1720443784716410919),(155,869294244422172825),(156,1376296),(158,1477295585937391686),(164,8560081976655523029127),(165,1072080858955935917306779172883),(167,2292182188181463838263381710028846),(169,9335151505512810832045),(175,9482761497890326970421),(176,13171484235866900856912),(178,75564874335441879278280851),(179,41210956487174599920064529208299192440),(180,1121499673456427156),(181,279807698323500494243930701892),(182,2535563669437339004807910449528836),(185,2048756128993477166661839752503318),(186,708130114515669463339425308694),(187,74959636504734939191738488),(189,1551071085278768768765818377043257101312177572187334156310),(190,76473413343025127708893329),(193,4138077076589425978151056727736452),(194,633883637721648075729028767897),(200,5030456053801792262005657141657720),(211,17282012679044234912215606724978196488),(212,626472621581068600980131479652),(214,1031427680908943508),(219,4169432582853730361352),(246,15089819494550180372486),(247,36876406926329292692013126),(248,1117015861279785045),(249,5111776360372363224598542533501083),(250,1616859344019447902),(256,107598382910851808959569961),(260,10773132750418941878276),(261,10773348927599370633253),(268,12101573076290526912520),(271,810742502202318980),(272,4949492321115697447288962570092712),(273,1026919682631049348),(278,10847144907794660253702),(283,12101532530699741241361),(284,126455515504774),(286,886398317425758372751909134373),(287,7261914758208941015404388179845157),(288,85772108734599),(289,1153027618216861757),(290,4169428086951623770150),(294,15237479035876493942822),(295,14020088513049668362285),(296,15089819494548301324294),(306,1751958533056086060),(310,13208422760010325221414),(315,1139514621720789020),(316,102266259734690),(323,13134550210374361653293),(328,311732547328425384049103443318740507131932),(330,34156213156235533949059120),(332,131957302001805),(335,13577312602188096593959),(336,210013029539887),(337,307042983687519092713074475052),(339,1012737713966424133435226529798),(352,9445602259984048185489),(359,1080969466973855761),(360,633893309312749000191349375135),(373,1085473625552068770),(377,1720443784716410942),(378,7932820615056929751176),(379,135802303979684),(384,626470202364370313016255946900),(390,9003056068993060806820),(394,8560329674634894049415),(395,108505704505395335228334145),(398,22079807592),(400,103366241058964),(405,31435871731117794429026326),(435,32644834507279763107266628),(437,126035017979635242799349786),(439,74357129229057803783684231),(441,846776246755074181),(442,720660063086247957),(443,9076897086833086128283),(444,1022421581635739802),(454,262462633392378466706752110620),(460,1139514621251829917),(471,5111771392894694557955879068795033),(479,210013029621791),(484,67102467322050530428240014),(487,4501514517924541087831),(488,1531279404348096532),(491,508963389251969056),(492,4169428079251954999304),(493,11275280409),(504,80273342496835),(509,887298196832829572),(510,896305396087570564),(511,950348591616016516),(512,124804368744580),(517,67101286662874168936267923),(519,115461750924706447285403742),(520,636377351706831180215142916232),(521,13691822212),(522,15302434948),(531,12027736550504854511622),(536,126458200178887),(537,117661570228358),(538,126457663250566),(549,15053020595190753755202),(551,923326993851793540),(553,4612194981816908103728),(554,932334193106534532),(555,1157548257926062145),(556,115465624150917801633890342),(557,986377388634980484),(558,111230030337156604477898832),(559,119860593524899),(563,3969686470582679748221268326546125840978395172),(573,13577312604388730724423),(574,1477237858758156356),(578,227056735150159),(579,477899565293223516106281689236),(581,129661352860747545828704270),(587,117656133574742),(596,123314603042287727034376258),(611,126457663250599),(612,131956429430928),(613,1071984270166769830),(614,105563317248024),(616,262468981064678267941168398340),(622,881516070650823149021578166292),(623,119861130453138),(634,12987016787982039638033),(636,17613995142105041031073924933650268164),(640,14020088513050473570349),(648,604172774547398092517169741888),(649,9150598490336890331256),(675,210014909087809),(676,968373436022988947),(678,119687567288493311217205314),(680,5131922579947303091869184766943368),(692,9150589481488032718968),(694,554661822473859659052858130574),(703,13208364209916567396390),(705,7221171720673891347223610347241540),(706,189339732089693453218321399612593464804316363176452118),(709,9187550532977523703905),(720,1062977070777794724),(723,1071984270166614182),(732,1720443783642538049),(733,3800484190580992409622),(734,3210102802481169088543),(735,13208364209916567281702),(738,4169428084752130916414),(740,15053020599039514230850),(751,18777597050402363529304283675741339692),(773,16643792983),(778,123315045764144396350693442),(779,8412584591856715931801),(780,17614096576441723279861470218716069894),(781,9335065917328211706016),(787,6235720160275651002503),(790,13429788193594314162220),(791,13429788191944442740780),(800,1080994217999302828),(801,1135039063399170220),(802,1135037413527748780),(812,13503521126143398363182),(816,131957436235950),(817,131957436039342),(818,596758434119235748101247860910),(821,138548666441752),(822,126035018141776923609833493),(830,6235720159176139391109),(831,132506789388513),(834,623990695692808148765803249692),(839,1139547611433148648),(843,77379812613877415105822880),(874,1860055373164896318),(879,549694344842077496786526830739),(884,74357940935341591244529842),(885,138555311210682),(894,140754468831420),(896,1139548161389895861),(897,596741507091464576815783280772),(915,633901772974109457856224051359),(918,1751936540138848260),(919,136905640345625),(920,109413085282471),(921,1157563658807279681),(922,272378244514514777173261467656),(923,1787965337157812228),(924,129660319644891343849947155),(925,3514711),(926,26297162157932335048474646),(927,14352044320389790793794),(928,194071990353982),(929,9335174030108285902912),(930,1098981675319402643),(931,3547445),(932,2535581006341135234069834351542292),(933,14499618272979467206722),(934,3350797),(935,76473634987712128990462130),(937,262468980880156758167001382918),(938,14942340130748496445506),(940,1153058410180968679),(941,1008928925903593630),(942,197370525368382),(943,105559626350621),(944,3449191),(945,267426484283635822124312592404),(946,3350811),(948,6235715655576511996049),(949,3547423),(950,3350817),(952,3252517),(954,3350821),(955,3252519),(956,3350823),(957,31435871794169839821815828),(958,1139547611433148647),(959,1819512527466643500),(960,1842030525603495980),(962,3350833),(963,12654736679682808512532),(964,138551351017525),(965,8301741982433502462088),(967,15906414724),(968,1121526065091354820),(969,3252537),(970,9445872508951535780027),(971,210014908588079),(972,626465669076960151850127188121),(974,153825243883988441499309335966241639366685),(975,29319661219447289413885974),(977,3252551),(978,9224493560170953719986),(979,15053002578593220976646),(982,1477256001303920708),(983,9150296698028592652373),(984,8523427179288220205191),(985,119860593524820),(986,1878068121400131634),(987,1896082519909613618),(988,309518561313305544818273239084),(989,80273342496875),(990,756685010740740136),(991,1026900988382969956),(992,80273342496852),(993,864771401797632064),(995,3088727),(996,3449173),(998,544992186069606422),(1000,544997684566949905),(1002,227056332455986),(1004,3449189),(1006,9335065917328211706009),(1008,1134987379439861884),(1013,3514721),(1014,1080944183911415920),(1015,963850593599782998),(1016,1035908187637710950),(1018,9445602264932722991264),(1019,77379554359460933129224351),(1020,3481957),(1022,124807187701924),(1024,1080947483116970008),(1025,3481959),(1027,1643872141999194156),(1031,684627416702812184),(1036,1612350795918647383),(1037,136352327270441),(1038,1008886589873487968),(1040,1860053722890649650),(1041,810728206269186100),(1042,657604719426961424),(1043,12081062043),(1044,1153060604975915181),(1047,16644571177),(1048,136905640607796),(1051,1117012568181407864),(1052,623994626029937016361509421204),(1054,1153060605781254292),(1055,37783101282029213336199197),(1060,262472003526792244406432153644),(1061,574473093641759578005508784260),(1069,725163654659670032),(1070,15906414729),(1071,58337607564905675761115289),(1072,4169428079254438199318),(1075,815235655193903188),(1076,13577366650332836798481),(1082,15053097165180512075842),(1088,139104932995301),(1093,131957436039345),(1094,1035926876180766772),(1101,7221260807318735326679160785797124),(1108,13134590746619634556964),(1111,1031427681311695017),(1112,1080990366486618164),(1119,25636356155),(1123,1085494515534733448),(1125,1540278906820018201),(1128,9076883578782177681577),(1129,711649014467035166),(1136,13691822217),(1137,15385052988466640101453),(1140,131406002446470),(1142,1612350795918647337),(1144,500916249433740747871160036878566971506754),(1146,869296994543542434),(1147,125352446599252),(1149,1026919679208005684),(1150,140754468921532),(1152,9445872501801958678696),(1156,126455112474729),(1158,8458606640825314068308624958464037),(1160,72544293960492768682025108),(1162,4612181471567916310615),(1163,633901773527669405504108732564),(1165,9335183038956069691540),(1167,1139547611433148585),(1171,56494339996462971996124668918069895174),(1172,1135032458745421929),(1179,14647106653327127003140),(1185,564555063376437202751345442836),(1197,7047444454062500708488),(1204,1711436585125765173),(1208,32039854985043497655459884),(1209,1098981675319574661),(1211,9003038032051945513128),(1213,633901773084789917900367741088),(1214,887308094182588581),(1215,68915708509049480019157140),(1216,9445872508951535845545),(1217,12101573076292473487368),(1218,1612350795918622799),(1219,14610384314611207356482),(1220,13134824931601100324932),(1221,59490174161313986950119928489811935273),(1222,1139543212715155613),(1223,77380587606819239265419426),(1225,73753035326200002047811753),(1227,13208364209916567371863),(1233,378854991757508693059210297365),(1240,725163659088871452),(1247,76472859994756558921998496),(1253,1720443784716410974),(1258,13208364209916567142441),(1263,32039670517597260518432774),(1265,76473302878739515617616004),(1267,869299742987010207),(1271,1540287703718486098),(1272,124825649627337670324174870),(1273,869296994543485073),(1274,1544788004810915872),(1275,846776247090651269),(1276,210015110283326),(1277,210015110283295),(1278,1540282755446382614),(1279,210013029818430),(1280,3416421),(1281,1878068121400131637),(1282,3383639),(1283,2810185),(1284,1153058410315186357),(1285,76473561164678446676459677),(1286,3416445),(1287,1720442135448969278),(1288,188022327517215),(1289,3383679),(1290,3137917),(1291,124806717800596),(1292,1540278907021344799),(1293,135802303979668),(1294,13614260143428863828028),(1295,945894392933638166542572634174),(1296,8744567407048492089396),(1297,134702322122872),(1298,1157564209166024768),(1299,1157562001754161216),(1300,1153060606586691772),(1301,9445602257235269116061),(1302,1121524411662123108),(1303,13208364209916567396422),(1304,25703686248),(1305,1544781406935744532),(1306,9150310206077084893214),(1307,12950091770787864870978),(1308,869283249036984350),(1309,117660629778473),(1310,981897982155882520),(1311,36876406926330941489274905),(1312,72846082535902224762265757),(1313,111225640025578959729721392),(1314,4665399900503324351487861995241494),(1315,107606942200102011332231188),(1316,3416405),(1317,210015110414430),(1318,1914105165158858820),(1319,13577312605488242360365),(1320,210014908956737),(1321,869283249036443676),(1322,4612194981816908087334),(1323,57429843203460139597349006),(1324,131956831363177),(1325,9445818439364976648352),(1326,67101249760377172994998414),(1327,8892344059559182409885),(1328,1139548161054310509),(1329,14130714927699797540944),(1330,136905640345652),(1331,1153060609002873020),(1332,9445872510601272983731),(1333,139104663568468),(1334,9003042535651170205865),(1335,1031430430090764457),(1337,262470492037476332793191841836),(1338,139104663568436),(1339,1026926273861558336),(1340,77380587629368027418992821),(1341,1153060609606557877),(1342,1153060609606459549),(1343,13208364209916567396439),(1344,1026940575633997924),(1345,689132662241525788),(1346,105015844151461),(1347,1116972980930379896),(1349,2924885),(1350,257522057164249056065618214932),(1351,1540287703248683030),(1352,3514709),(1353,1134990675491332120),(1354,13577312604388730470447),(1355,725163659089313856),(1356,7895931627206777421888),(1357,8892375584755768656008),(1358,33551491928950896100589612),(1359,725165861937872960),(1360,725165861937872926),(1361,127554691555464),(1362,3449209),(1363,9445872513900143747260),(1364,1843368),(1365,3383655),(1366,2941285),(1367,210013029883966),(1369,7121159368915345899656),(1370,77380587593335931865440432),(1372,8560329678483520290951),(1373,1612345298226176038),(1374,72846562326919316090921136),(1375,140754468831411),(1376,76473745438468247414636692),(1377,8560158544446727987336),(1378,9445818439365110866080),(1379,210029672849439),(1380,3579060207451860369430),(1381,8560158541147924643976),(1382,689133764974657566),(1383,689133764974641182),(1384,9445872482559699689625),(1385,37783433377473435774976036),(1386,117659019165749),(1387,208915598770236),(1388,72845455238512379174199438),(1389,869298093920936096),(1390,77378373754332164943773841),(1391,117660630450262),(1392,1540284404713799750),(1393,1477288986652835910),(1394,3449175),(1396,12101532542245418934342),(1397,3449161),(1398,31435650401713008196976648),(1399,1540282755446382662),(1400,210013231210558),(1401,623995533130310267332200071364),(1402,76171182140357687318487176),(1403,113260906021007),(1404,1139514621721690274),(1405,3514697),(1406,1932097572764778528),(1407,2793801),(1408,15033630807),(1409,10201342039),(1410,633901471333153050184327233708),(1411,98966247579672),(1412,851279847053607069),(1413,9224371956382669463709),(1414,9335097462319832735908),(1415,37783101313563761341874224),(1416,6936696433976766767237),(1417,12987016787982039646225),(1418,5192923331761572817436508843057330),(1419,810733705034899477),(1420,9187541525778134745284),(1421,1153027620096827559),(1422,9445818464107210014801),(1423,1153058410315186405),(1424,869298644079460514),(1425,12101519014403300991001),(1426,117658348167263),(1427,1026919676791791668),(1428,3547447),(1429,117659019165761),(1430,869283245211238424),(1431,12101573072442370629640),(1432,1585320401456848913),(1433,940942028867007175288410374204),(1434,14610298737421724516418),(1435,1540284404713824326),(1436,869298643609600157),(1437,103366240018453),(1438,77380144655277888233537695),(1439,6494042136800291659911),(1440,3481969),(1441,13023910283276955811888),(1442,12101573074642400837702),(1443,111225344864159682825683021),(1445,9445872510598051225709),(1446,12886278169),(1447,9335097462319832473764),(1448,4464621025928226791453),(1449,12886376473),(1450,1134992876326625365),(1451,1139547611433074881),(1452,3481929),(1453,864776896872357952),(1454,131956697145449),(1455,138549740404761),(1456,7121298999746992791697),(1457,105564391079961),(1459,12885590041),(1460,4612194981816908103740),(1461,1139516821281816738),(1462,616568497025439369822693802118),(1463,85770296369236),(1464,594278926303732231058777817224),(1465,98964435902516),(1466,10470006881),(1467,12101573076290661130248),(1468,8781690634858913120422),(1469,9003074085041173471396),(1470,76473745654672370307825840),(1471,1720442135448969310),(1472,77378373745324965554774164),(1473,37783101295548810861723686),(1474,36876296205328605363290134),(1475,9187586568372283572449),(1476,1121530463808970977),(1477,1121523316177813670),(1478,77378373745327714468077713),(1479,77379554359460933263442077),(1480,73752924623199418436657316),(1481,56494725384528362084999568864028565510),(1482,3800484194429417340950),(1483,7121294490099581730973),(1484,71939646596761015184359593),(1485,9003074083391569952837),(1486,102767107247278954608328724),(1487,4169428079254236872726),(1488,1139531116677685405),(1489,31435871762645741942112264),(1490,13134568226422340206677),(1491,1116978477884440661),(1492,131957435981998),(1493,8892375574860164006024),(1494,562165247648998981496703378317034425663532),(1495,76168193389470842753155196),(1496,1544791851490902024),(1497,63478101351935288035756450148277534800),(1498,4612194981816907989030),(1499,210015110225951),(1500,1121520015158804504),(1501,210015110283329),(1502,13171484235866900856880),(1503,869283249036984348),(1504,1540340480276619286),(1505,13577312604388730921008),(1506,257522661221316976362240917526),(1507,3800484190580791099414),(1508,7221171720671603667255883295662148),(1509,609139043437913678974176051366),(1510,869299194304921649),(1511,102767107193236858792738836),(1512,14020088513050473963580),(1513,1121522766152777752),(1514,9150287705672744869909),(1515,846776246755106969),(1516,1724930340168548374),(1517,31133566534276585739247638),(1518,3800484189481279455252),(1519,841876607301413200737071677508),(1520,75564874335441879278280861),(1522,563016480854884414),(1523,103366240837765),(1524,563016480854827039),(1525,702645113142812696),(1526,981897982156111924),(1527,98966248038452),(1528,8855121781692070961176),(1529,9076870068535266418886),(1530,8449478080004806123673),(1531,136347831435293),(1532,53198639737299335484866695),(1533,4612194980716322717732),(1534,1135043453592969245),(1535,36875853451942889156657177),(1536,6235720156976914792583),(1537,131956831281236),(1538,1720443784515035223),(1539,16644472873),(1540,68725315903519),(1541,74960079226594356683014229),(1542,9076843046387410083975),(1543,77380587377131808972079252),(1544,1134993975838171159),(1545,136351522684969),(1546,98966247473193),(1547,9445818439364506919072),(1548,1035914782559625239),(1549,6235715653377287422097),(1550,1135032458745126981),(1551,968373436358566035),(1552,9002880402216092672153),(1553,15033098265),(1554,9150454357554480742416),(1556,1153060609203863739),(1557,210014103674911),(1558,1612350795918647366),(1559,981897982156210240),(1560,13577871053491706593360),(1561,53199119357155448965939336),(1563,8892371081156141301896),(1564,13134550210374361849892),(1565,881489478710100278512714424356),(1566,1711436585461653564),(1567,1603340298196131876),(1568,1139542110049312935),(1569,9335178535359663939772),(1570,869298644079050780),(1571,13134568226422474448964),(1572,25636462686),(1573,564568363958570214106283081752),(1574,9445602264933125587101),(1575,51083277834420611336814740),(1576,14020088513049668231213),(1577,108312969494662),(1578,12101532540045589946385),(1579,5192923329947593612037680822288544),(1580,1603340298196131908),(1581,210014103388219),(1582,26296571781038489540403204),(1583,2150187984959095415146879673450502),(1584,981902380337037398),(1585,6936791010669057196179),(1586,8264843990133075779605),(1587,210022760923230),(1588,8523359645637123842215),(1589,1720437186371412047),(1590,14942340134597927993410),(1591,1878059875465732164),(1592,76473561187228334476247204),(1593,134153036538019),(1594,1130537659036631188),(1595,69288159438561626722828486922081550342),(1596,869294244891959444),(1597,136903626752024),(1598,9445818439364976574609),(1599,1098984424098521116),(1600,42041825443638678169279933591151755396),(1601,74357498236005667501834374),(1602,963857187447447575),(1603,13134644787616005505101),(1604,13577312605488242237457),(1605,6653437518339196800118881595719705),(1606,1477290086164463684),(1607,1098994319703179412),(1608,7674638256168252850309),(1609,1135039063399170237),(1610,1035947774888738918),(1611,136894969708568),(1612,981886983952621719),(1613,544997683829129248),(1614,12101532542245754421256),(1615,1098977825819983900),(1616,1585320401456799761),(1617,1157562001754292308),(1618,1139546507558756505),(1619,9002857884217955819673),(1621,1121523316177797229),(1622,1724945734069534770),(1623,8892375574860163776647),(1624,4169428079251955064849),(1625,76472859994752709356159124),(1626,25233924199),(1627,1153060609606951141),(1629,15975623494759893843988),(1630,9150292209824074612856),(1631,9003096601389706879145),(1632,462801633109047799366691630839095225655302),(1633,13135149190774271000644),(1634,12101573076290526978065),(1635,27918278760),(1636,210014909087783),(1637,25233924209),(1638,9187564012436163182725),(1639,111225344855152483302244369),(1640,5111771407403501709985380635541640),(1641,1720437186975481918),(1642,1720435536634175550),(1643,9335178538109449806012),(1644,34156213156237184156024880),(1645,9076870068535266394183),(1646,477899262766580139683649945621),(1647,13577312605488242499632),(1648,1153058410181042407),(1649,1121527164602982497),(1650,73753367372096930460377261),(1651,1153060609607016636),(1652,1720435537305329726),(1653,1008926177124515936),(1654,36876406948852789460844624),(1655,76473561146694288360636548),(1656,1153058410180960485),(1657,609139043437913678975786860679),(1658,1085493417432424617),(1659,74357461301979076927676551),(1660,12544168821175361937417),(1661,307042983687519092713074475045),(1662,12654961887705280823366),(1663,272378244514564324466885181462),(1664,1153060609539883240),(1665,262470492037476332790507159556),(1666,16644751457),(1667,12101532540046865457220),(1668,1121523316177100897),(1669,604171565363247490315808981016),(1670,1044931881915957381),(1671,5192871331931180512407868379775136),(1672,32644834507279762436161544),(1673,13909394532861196697679),(1674,70125593671962976278880422),(1675,8560329705974398263431),(1676,70125224696536460587991193),(1678,58337681405932863178948768),(1679,3914970570949589667402261145559195),(1680,77378373754334914192621728),(1682,1860055372158091314),(1683,1031423831812767891),(1684,633901773675085732107968127138),(1685,76472859994752709825937568),(1686,111225344837136434384609325),(1687,9335178538108174377117),(1688,604186074354943536044875022504),(1689,9003051565391419875492),(1690,20771479616327491572077834781940203566),(1692,188022327492615),(1693,134152566628500),(1694,1540282755446358035),(1695,117661570228361),(1696,1477290092405784656),(1697,13134550211474074664996),(1698,75566903486297736943493277),(1699,9076870068535266394247),(1700,107599010140684363212816420),(1701,609138438938087858917432672390),(1702,1121531003094335517),(1703,1040457421158785193),(1704,1153058410180960425),(1705,7748497031952146771630088902131764),(1706,8264848494286016135264),(1707,5940558740992907526172),(1708,6420241645857945133211),(1709,626450254129021398712042291345),(1710,1012737713966424133435226759174),(1711,9335097462319832473769),(1712,16644833367),(1714,136349643374657),(1715,59848285192545700758487175),(1716,981897982155915292),(1717,1153060608666869925),(1718,9150301217023463555192),(1721,3914975527545450087381877440880788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693879 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfe31886010b3d 0x1f72015c0050055 0xac4b68a6f11ea 0x7c4f689cf123a) (w 0xb415a82788057 0xc2437c81090c7a 0xc8419183e70d5e 0xe7c537871b11ea)) (q (w 0x6a40158d6512da 0x273c10a86c3123a 0x2f5a015c01f13da 0x18f413c402d8756) (w 0xac30589c28167 0x124c0d0402b803e 0x2946b385510862 0x6820a6caf9045e))) (q (q (w 0x8bc0528257055e 0x1bec31e857b04f2 0x22bc19186af0dfe 0x2a1c03c87b1029a) (w 0x24740ea8191020a 0x53610a80d90d86 0x270a0c9cb4f04f1 0x13a4086814d0a6e)) (q (w 0x7c10a802d1186 0x54e0a9885e829b 0x444472814d113d 0x27c4f6802b022e) (w 0xae00f8051139e 0x64a028c1e91a55 0xab457c88af0ffa 0xf9204fc25b04be)))) (q (q (q (w 0x33544ef414d83c2 0x1cec42884e71a72 0x1ffc40288031492 0xedc20e8649185a) (w 0x6a6285802a8327 0x26ea0dac6051755 0x20ec2fe8a05151e 0x27043948bd11412)) (q (w 0x1fc0a3810d036a 0x2a8446c8627103a 0xe741bd84cf0a6a 0x1aa469d83211612) (w 0x40c35e83270612 0x2e8a0eacc090dba 0x1744dd86df0a96 0x19412486a70d62))) (q (q (w 0x318c0a380b91612 0x189c40e811d02b2 0x40c2678aa111b2 0x2b4c4e084090426) (w 0x318c0a3837b04aa 0x2364313881d023a 0x1b7408185351542 0x75410981ff1812)) (q (w 0x1af40818d3b0352 0x150c45b40b98056 0x2e412ac53503ab 0x1e43f040b98352) (w 0x17f44ed427380fe 0x1ca44f58a090b8a 0x25bc1db8273036a 0xe7458486a90612))))) (q (q (q (q (w 0x248435e8321064e 0x313a155c103138a 0x43460885c70392 0x2b844fe8587082e) (w 0x213c5008ae50b2a 0x1c7c4b78a51109a 0x154c26786c50eb2 0x3172164c60503fe)) (q (w 0x16ec3bd8ba30042 0x313c265431f899e 0x105c08686470392 0x2b844fe870d11ce) (w 0x1fcc5028a13158e 0x1a2c4b78c3b076e 0x18143ac82c90e3e 0x154c2c78c1d099e))) (q (q (w 0x9cc12e42c983fe 0xc1c184801311ea 0x17f43ac87291842 0x83418f89db0592) (w 0x133c2a982ab03fe 0x307449086bd000a 0x40c0b889c50b1e 0x9e41838ca682e3)) (q (w 0x5c45aa42ab9612 0xac0d480b9138a 0x1fc20886d88173 0x285c193881d0d52) (w 0x180c10a80d90c4e 0x1af44dc8aa111b2 0x5c660485350206 0x5c20d4c62711b5)))) (q (q (q (w 0x5c605c802b0a16 0x167a164c6d51075 0x142c12a431f8f1e 0xc820b8c02b02e2) (w 0x27121bec1031612 0x231428583858a6e 0x97c12d82ad06fa 0x180c10a80d904e6)) (q (w 0x2e40b8892113a2 0x302446e40b98056 0x2704204819282e3 0x133c45b89bb12c2) (w 0xece29b88ba8327 0x16446838c2d19f5 0x2d6440185270b2a 0x1f4c3eb8a0111c6))) (q (q (w 0xecc2c4841d13de 0x64c2a984cf0812 0x18142fe8193800a 0xc841cf802d0dda) (w 0x1e45b643b58a16 0x64c1ddc23104b6 0x1aa428583b50d1e 0x285c1938af9073e)) (q (w 0x1af42748d3b0642 0xfba1dac02d0dda 0xc8c0a0830711ea 0x1af41cf871518e6) (w 0x100444585c087f3 0x96c11983fd08aa 0x17f40a18aa304be 0x1bb448f83f90326)))))) (q (q (q (q (q (w 0xfe608280fd005a 0x50c55181b515f1 0xbdc1cf81930c0a 0xb437683f90d8a) (w 0xece1d989ba8327 0x64e1da850b0325 0x22e428585371371 0x271a1fcc02d076b)) (q (w 0xfe218aca2d062a 0xacc0a441938326 0x1acc2e18b6d07f3 0xeac1558ca70462) (w 0x2f245458bde8863 0x2eb4311859888ff 0x1f943f185331402 0x21cc0e18b130a4e))) (q (q (w 0xedc36b825d05b6 0x102400284cf0aa6 0x1fc423f822f00f2 0xeac1558ca70612) (w 0x26ec4eb89650766 0x7fc0fb86bd099e 0xaae2048213041a 0x111423e802109f1)) (q (w 0x1fec5028afb15de 0x165408981190fe6 0x162420e877b0b76 0x11fa244c409099e) (w 0x1224155839f0e2a 0xac00284cf0812 0x142c0ff80b90262 0xac05c8193123e)))) (q (q (q (w 0x7dc35e84308557 0x1d4a218c5fd041a 0x1fcc50284851a72 0x161c0638a8d0b2a) (w 0x133c2748b6d103a 0x6e443744f98812 0x97416182db0f3a 0x10242fe84f900f2)) (q (w 0x1c2432385c28373 0x2be400981b889f3 0x7fc0fb837b072e 0x247c4e08213041a) (w 0x25842748431116e 0x1af42fe86d90e2a 0xacc12e41b98a16 0x20741fc85a68a3b))) (q (q (w 0xc1c18482790026 0x7dc35e81b9064a 0x17f42858213041a 0xfe629b88c08373) (w 0x28045d688171a59 0x1ea464645518fe6 0x188c2c38bad0b8e 0xedc2a885990b2a)) (q (w 0x14dc299852704ee 0x12cc2a98409099e 0x7fc1cb801307f2 0x34542e34567841a) (w 0x9e400982b30cbe 0xc9435983070b16 0x8340fb81b90ace 0x10c435e85fd123e))))) (q (q (q (q (w 0x64c00282ab09d2 0x26ea0dcc02b0172 0x122445d850b0a6e 0x1b140ff8131000a) (w 0x2e450d83ab0056 0xac05c81930372 0xedc11984f88373 0x319a155c961103a)) (q (w 0x1c54155858b0aa6 0x284c1d985fd0db2 0x139c34585870f8a 0x133c204877b151a) (w 0xeca155c6bd0a16 0xaac36284cf0ef6 0x38408180fd0a16 0x64c10981ff0372))) (q (q (w 0x6a20dcc02b0172 0x17141eb83c3034a 0x10c418489c70f7e 0x1af427483ab194e) (w 0x273428589b90426 0x14dc45c8103123e 0x6a6267850b1372 0xaae50d83ab0769)) (q (w 0x6a415581030769 0x2e401581930372 0x285c37a859e8327 0x2a8c04f41b98642) (w 0x2c34209409f842a 0x1e42008cee8557 0x85406c809f00fe 0xac35e81930c06)))) (q (q (q (w 0xd2444b40b98172 0x2ffa1dac9650327 0xf5e4f5889d0dba 0x1cec36e88cb1141) (w 0x30b43ff88050f6a 0x10741ebc58907ae 0xc9c17e83b509f3 0x232c616889c8acf)) (q (w 0x139c3e28a051556 0x15e62678409083a 0x159c07083b5876a 0x1af4267871d0e42) (w 0x5c60b889da8c6f 0xe6c47a87f709f2 0xc9c17e83070ace 0x13e62678d3b0642))) (q (q (w 0x1f2c0378b590431 0x102416084e710e6 0x243c4eb889702e2 0x3841da8579099e) (w 0x18dc504860509f2 0x5c605c802b0d7a 0x27344b183b705e5 0x258a1dac71d0e42)) (q (w 0xbcc1d883b7189a 0xed45048605139a 0x214c2a188b9039e 0x302446588db0e76) (w 0x27444e38895083a 0x2e401584cf02e2 0x25ac1a4889c82e3 0xedc116833c876b))))))) (q (q (q (q (q (q (w 0x82462e888904c2 0x1dd43bc802504a2 0x1f2469c844b09ce 0x14b45948a05090a) (w 0x20ec42085430a7e 0x1b745fd8bd1108e 0x289a012c409099e 0x159e45084f98692)) (q (w 0xdec17e83b5004a 0x9635e8321064e 0x111231bc22504b5 0x1c24011864719b6) (w 0xa0c2c389710412 0x164429f852d0ee2 0x187c6a4898717a2 0x12142b384090dba))) (q (q (w 0x2d643fc8845076a 0x1f143e58a911426 0x8ec267840909ce 0x17f43ac80b9000a) (w 0x94070802b0d7a 0x15c405c80050476 0x1d643908b890b52 0xac0b886bd0bfa)) (q (w 0x159e1a48962804b 0x1d643908025112a 0xac35e81710bfa 0x18145c340258172) (w 0x13a4012850e82e3 0x191c58e40258172 0x18e620e8a7f0882 0x1c24584829d0cb1)))) (q (q (q (w 0x1d544b888bb1022 0x232c20c85430a5a 0x18e448788970dba 0x2ccc30e862b0c52) (w 0xdec3628005099e 0x232a353c4090cce 0x22844ed86d5883a 0x2d643fc88450d4e)) (q (w 0x2a445028aab1426 0x102427387c50f96 0x181438e86c5099e 0x1aa419380e105ee) (w 0x15e44eb46a78d7a 0x1f2c3fc8b330c3e 0x10242738a91108a 0x15e44ed46f5899e))) (q (q (w 0x1b1405c86a70dea 0xc9c07082f706f6 0xac35e80250d52 0xe741a48a768d4f) (w 0x150c52488b909ce 0x271c0888a8f0fa6 0x38426789d1112a 0x224c36a89ba8deb)) (q (w 0x276c20e8b368dab 0x1f1450286d50a6a 0x1b14267840909ce 0xc9c07086f50d4e) (w 0x9435486c505ee 0x9605c802b0d7a 0x112a353c489112d 0x12145488d39054e))))) (q (q (q (q (w 0x1fec29f852d140a 0x16ec4eb8d490fe6 0x102426786a70222 0x1b563cb8a94854f) (w 0x2eb44248a13102e 0x1fcc500853f0a5a 0x35241db837f070e 0x2274444861f17f6)) (q (w 0xe1e36e8409099e 0x121469c82510895 0x1fcc29f852d140a 0x102426783b51a92) (w 0x35241da4387870e 0xe1c27387cb0ff2 0xa9c2fe87590e42 0xac35e8005099e))) (q (q (w 0x1d62153c4090172 0xed64ed85fd09f2 0xa9c45081110b76 0x7fc05c802b0d7a) (w 0x159a153c571004a 0x3b445c81cf090e 0x13e660488db01c2 0x271c3ac87210acd)) (q (w 0x55406746f5945a 0xbcc0698693077a 0x214c2738765132e 0x8ac52486151006) (w 0x1cec2a1852d0aba 0x21843ed87d30fae 0x1bd45478649079e 0x133c36e8c0909f2)))) (q (q (q (w 0x2734067c1110d7a 0x5c415389d1112a 0x2e401586bd000a 0x25920aac02503ee) (w 0x22ec1ce82a78692 0x13e607080ed1436 0x1de438480b70679 0x18ac314844b12e2)) (q (w 0x27f42cc84190ab6 0x284c3fc8d391196 0x1f2c3498b29140a 0x139c54687cf0f8a) (w 0x4442dd86dd09f2 0x7fc00284cf0d4e 0x16ea05bc4090d8a 0x2dc45089db0222))) (q (q (w 0x2e411d86c503fe 0x2de0158155004a 0x150c45c8a5f0acd 0x274444a80cf139a) (w 0x2e40158005016e 0x13a4287802503ee 0xeac23f40258172 0xe7c0ec89be816f)) (q (w 0x2b1c46e834912ca 0x11fc1d588ba819f 0x33a0aac0e101da 0x139c3e28a13140a) (w 0x1024267889702aa 0x33e35e87131aa2 0x214469c8cd50ea5 0x30b440288030e76)))))) (q (q (q (q (q (w 0x107426783b70c92 0x21f448f889d01ce 0xe7c1d586a91112 0x133c070847f064e) (w 0x33c35e87130812 0x202431640e7800a 0x8c23186690012 0x29fc22284410226)) (q (w 0x2aac5ac8d39151e 0x1f143e58285140a 0x7fc07384e70ec6 0x102437684cf0912) (w 0x2e4067841d0b12 0xc9a073c0050056 0x1644070861d157e 0x7fc5248a0109ce))) (q (q (w 0x44446585bb0fa6 0x33c2c4841d01ce 0xac35e84cf0e26 0x13a428784090172) (w 0x34ba067c0250172 0x38407688b91236 0x1c042b340e78d7a 0x2e7c3248cc882ab)) (q (w 0x1a8c36d891f139a 0x2a3c39d885302aa 0x1af43898d51138e 0x225428784cf0222) (w 0xac2748025019e 0x21742cf40258172 0x16344c98d510822 0x33e10a86030d7a)))) (q (q (q (w 0xa5c23881710c85 0xc842d1859f0d52 0x180c35e8a17064e 0xec3c74155842a) (w 0xbca01dc5a30b3e 0x265c1db880310a2 0x225c44e86491112 0xbcc4b544639142)) (q (w 0x16d41a4833112de 0x1f5c39d880310a6 0x118c153841d1196 0x5c45048721099e) (w 0x55401d86a50b0e 0x33c10a86030d7a 0x1aa401d8326819f 0x1c4c06741558d4a))) (q (q (w 0x8540aa8a090a1e 0x1af427480250c06 0x2f12012c0b90056 0x316a015c4250456) (w 0x2e63718303195a 0x2be462082b304b1 0x33e50b83210b16 0xc84183820d04f1)) (q (w 0xa9e5848171864a 0x118e35e871514f1 0x13e632682290b65 0x25822b3c6251a69) (w 0x142c4a445b58692 0x14d400f89550c4b 0x2532314c025110e 0x18142fe8953010a))))) (q (q (q (q (w 0xe442a188aa810b 0xb8c47a89e707d2 0xd2449f872103b2 0x302446688ef04be) (w 0x1fdc14783ee8c9b 0x2c111428f83b2 0xa3c123828916da 0x25341a4893f0e42)) (q (w 0x13a432681ff0b76 0x1a64088894b11de 0x91e60488cd0d3a 0x25344468bb1151d) (w 0x1bd66a688aa8d4f 0x30345b6824b1455 0x24fc39086a70dea 0x233412380650692))) (q (q (w 0x21447784e91812 0x252c59386290222 0x133c012801f12aa 0x18da123c69d0d32) (w 0x133c2dd8bc703fe 0x9412389488497 0x1c841c38748848f 0x25345c48d5112a6)) (q (w 0x14326824b03fe 0x255c08880850262 0x94267801f12aa 0x35443908b52810b) (w 0x91c04280650d4e 0x2c9c31481111292 0x7c4aa89571296 0x255c29a84cf004a)))) (q (q (q (w 0x14d44a44085804a 0x255c443850b048f 0xe1e00f802512aa 0x10cc11886630b81) (w 0xe1a314c6c516da 0xb0c65846378692 0x224515895310c6 0x25342a188ab1482)) (q (w 0x18dc49f87211aa2 0x255c4778c09119a 0x7c4aa80850d76 0x255c1238025070e) (w 0x212c12e4085804a 0x96c3028952848f 0x7fc11280650cd2 0x2f1c35384410b22))) (q (q (w 0x2c9c2c485bb148a 0x7c4aa84cf1296 0x1a9a1c3c88d129a 0x1f4c524811119f2) (w 0x133c44688871196 0x265c3458cc88c6f 0x2c6451088610c92 0x44400f89550806)) (q (w 0x1b6435286370b1e 0x200c42983870c06 0x1f5c39d8a0116b2 0x221c08888cb0fa6) (w 0x35444a6888d0a16 0x1ae437684cf0e26 0x7c0128955010a 0x2d1420f80ea8c6f)))))))) (q (q (q (q (q (q (q (w 0x254c49f84b3076e 0x1b146a8891f0e2a 0x28045ac8853070e 0x1f4c3eb873b1652) (w 0x1411d89fd0fb6 0x7c4aa80850d72 0x18dc4a485531296 0x341c2e440eb804a)) (q (w 0x8c3eb80af16b2 0x133c24489ef1746 0x2bb40e18862870f 0x122607080211836) (w 0x814233c68b08cd 0x2eb4528826304c2 0x12245e787c51426 0x43459385c9015e))) (q (q (w 0x45c46681190226 0x12cc293855101d6 0x252429983b70aa6 0x14012894b0c6e) (w 0x1ea46834205899e 0x24fc1028489890a 0x354448f871512a6 0x4641c3894d0d8a)) (q (w 0x142a980eb0226 0x7c4aa80850d72 0x252c44386371292 0x254a102c025164e) (w 0x191c47843879102 0x2234299852719c6 0x1f5c5ac8b410882 0x12cc2c7801f12aa)))) (q (q (q (w 0xb5443145518912 0xedc1e48cd903a2 0x198c49f8499093a 0x233411886470e2a) (w 0x45c5c58ce31aa2 0x27f420b888d021a 0xe1c33386b9166e 0x19362a9801f12aa)) (q (w 0x19a64a688b1132d 0x338c3c886471861 0x354c34586690d4f 0x200c5a088530806) (w 0x19343eb873b0aa2 0x199c37680050aa6 0x7c4aa83870966 0x25240428887040a))) (q (q (w 0x3aa102c0250c6e 0x24fa075c2050222 0xd241c3c8ab074a 0x1b6435185370df6) (w 0x3ac3018b530e2a 0x1ae431b8949040a 0x9400f8955010a 0x34e420f8bb0810b)) (q (w 0x8162098af281d7 0x287a2a8cb59088d 0x1f5c39d880310a6 0x108c2ae865309da) (w 0x8540aa8a088c6f 0xbbc4f4464d8c06 0x1bd663485c28cd3 0x29245ef83a902f5))))) (q (q (q (q (w 0x23942af89fd0fa6 0x10020bdc4cf0b0a 0x27c01f807f00f2 0xea610a80d90c02) (w 0x2da2c2c58d007d 0x1ff401d40b78206 0x1eb41254751835a 0x2d6420e89d1183a)) (q (w 0x92e2678a8f0fae 0x5ca326c6bd0c99 0x22ec46e855f0786 0x34ac0d281e503b2) (w 0x271c4b2890f0222 0x85417b4753912e 0xfb415a805c8ee3 0x4f609e86868ef3))) (q (q (w 0x1dee13c801300b9 0x1be41f4863d13cd 0x2432393c1d90e4e 0x2a3c2dd87d31492) (w 0x1e3e2c48409099e 0x1ed427383130b29 0x212189ca491402 0x3a40b6479d867e)) (q (w 0x13c4273847b083e 0x210c50287c91682 0x2f44103883b1082 0x187c29f840915a6) (w 0x107c0b647a1899e 0x281440b84f108f6 0x3a407b87f31402 0x1e8434587630b22)))) (q (q (q (w 0x187c26784090a7e 0x13c6070876282db 0x2eba3d0c3431139 0x15ec36f47ad8242) (w 0x6460e7891d0322 0x227a36fc41f1a05 0x1ec607080f10322 0x15fa3dac7b50ffd)) (q (w 0x281c4fe457f8eba 0x1cdc2e4854d1a0e 0x14cc07480f703da 0x102451989ee81d3) (w 0xab411c40f7899e 0x14044b88708855b 0x156c41d853f10a6 0x10744f8873b0aba))) (q (q (w 0x133c3248a8f079e 0x6540c3454d8dba 0x85c12b41959ae6 0x2ce40b68231139e) (w 0x27640ca837b07c2 0x150c46181010a9a 0x7a448e8005010a 0x1fc086872313d2)) (q (w 0x7c60488e51ada 0x1c223aec01f1386 0x2aac50985b70676 0x44c06984e70f8a) (w 0x10742a6855d0ab6 0x1b742678649079e 0xb8c1f080568f9f 0x273c204874880af)))))) (q (q (q (q (q (w 0x95c0a481ff0bee 0x1f3c4ec823300ae 0x2a1c02080790af6 0x19f43d8819101f6) (w 0x23943ae85431186 0x1c8c0f489e91812 0x133c48e89c312da 0x646002801f010a)) (q (w 0x2140b6837b0329 0x1634668416d821a 0x1b5c0b689b9042e 0x22dc4dd8d550da6) (w 0x43400285430a9a 0x28e438f89c1120e 0x48408e881d00fe 0x142c4b08c0911b2))) (q (q (w 0x5b6042879d0322 0x2e4c4d18a4d0f95 0x44c08c80d30f9e 0x10742a6855d0ab6) (w 0x1b7400284cf079e 0x2bfc5c941959812 0x3ae26780eb0432 0x1634579844d0c51)) (q (w 0x3ac20184091372 0x19443784b7036e 0x13a40a38c1b0c4e 0x26ec60488d9000a) (w 0x3ae04289c1032a 0xde452b805b19e5 0xf841ee80571a3e 0x8cc12e82e311ea)))) (q (q (q (w 0x1b5c0758d550286 0x236448386d30d9e 0x150c45b8c091472 0x1c7c4e081951376) (w 0x6440b6850b12c2 0x1cd202bc0850f3a 0x227a075c649083a 0x7c042816d8686)) (q (w 0xc3c5a9419180ae 0x14b453942199112 0x2d4c44443798a7e 0x21418781910e42) (w 0x224a0c8c0570f3a 0x2140c886298686 0x289c4f6405780ae 0x15e3ce801f00ae))) (q (q (w 0x14d44b741918c16 0x1cd602b879d0d9f 0x32aa3a4c53500ad 0x249a3aec66f0806) (w 0x12244c184410086 0x1f4c52484cf183a 0x122625987d716b2 0x10744f7868b19f9)) (q (w 0x19242a987b1879e 0x18bc37188069013 0x19bc38382810542 0x338c323853319be) (w 0x12245a088530b1e 0x12cc2a987d70e76 0xa86267880913b6 0x260c2bb806b0389))))) (q (q (q (q (w 0x1f2c5248b590fca 0x1db40f680af09ce 0x14cc29385c90c32 0x12cc00284cf0a6e) (w 0x44c08b80af8832 0xa844fe84ed1a72 0xa862a98005099e 0x1e74042874913d6)) (q (w 0x64439a871f00ae 0x164202bc0850686 0x1624204878f0dde 0x133c54787d31402) (w 0x7c3ce896c8323 0x230c51587ae8913 0x61230cc91d0a86 0x239447a88c30722))) (q (q (w 0x247460486190a86 0x27b4244889f03d2 0x27b40f8801f00ae 0x7c60428343003e) (w 0x212244c33f12d9 0x7c42858b53099a 0x268a266c085061e 0x18663b18d1100ca)) (q (w 0x2c7a31cc6050c71 0x1aec6a847358c06 0x1e7429a89608e93 0x1e2404244cd899a) (w 0x2e5c51544cd899a 0x26ea3c7c1850f13 0xe445f0481197a6 0x28ac17188f513ce)))) (q (q (q (w 0x1a6c5f58c0910fe 0x354428588830d42 0x211615e8b048723 0xfb41f783a11672) (w 0xbbc0ea83cd153e 0x1e3a423c9070b1e 0x302412a88d91472 0x20441c88893120e)) (q (w 0x107426783d68723 0xf5c5208bea87af 0x220c17f811710fe 0xf5e1c881910a16) (w 0x211a30cc4090c31 0x186430f89c10c0a 0x4341eb8893022e 0x1624267841d0322))) (q (q (w 0x133402b80850722 0x2ce41f7419183e2 0x14d40c8439183ba 0xf5e13388448323) (w 0x18660fb81f904b1 0x64604283430321 0x22523c7c6c516d9 0x211e4dc88458a16)) (q (w 0x1f5c03284a10aa1 0x154650c825d0d0e 0xfb443f82b5057a 0x18640f28a41171e) (w 0x225c20e8beb05de 0x181435d8d510a16 0xad42a888d89093 0xfb41c88a2b057a))))))) (q (q (q (q (q (q (w 0xc3c07a8cdd116e 0x15461778619079a 0xdec0ff87871431 0x28ac1f7869711b2) (w 0x18641e68a9f0722 0x10742a881d505fe 0xbbc42488931376 0x211c30286bb1aa2)) (q (w 0x133402b80850a6a 0x6522a8c19103e2 0x27044dd854d021a 0x7b430a41958a16) (w 0xf3c2a681190f9e 0x35440ca8897113a 0x154400288470d76 0x21402b81f10322))) (q (q (w 0x2120c8c5350dba 0xd0c0c841958686 0x2acc6084191810a 0x92c0708065021a) (w 0x163c26780f71746 0xe445aa40f78812 0x1a742c5865d0497 0xbbc07b89db1aa2)) (q (w 0x27142a989210c0a 0x4f412e40f78a16 0xe441f682b5057a 0x1f5c4628b5903ba) (w 0x276c20e89ef0a6e 0x3dc4e886bb1aa2 0xa844f5860505de 0x228428589c50aa6)))) (q (q (q (w 0xf3402b8085099e 0x64449081f1099a 0x340a02bc0850686 0x122207bc4250846) (w 0x270c02b80850e36 0x4f62748d05003e 0x19d20c8c0230889 0x157c47241f18972)) (q (w 0x24744b681e90f32 0x270c3ce82a1913e 0x10962a9801f00ae 0x2b441d282ef122d) (w 0x7a407080f51186 0x27f43e98a4907a2 0x214267879d12da 0x163c44f813d00ae))) (q (q (w 0x122600f89c3084a 0x7a43cc811711c9 0x270c244879d12da 0x7c44f891d00ae) (w 0x112402184408913 0x7b42e440e981d2 0x27a427a88e4899b 0xbb4177818510f2)) (q (w 0x230c0ee8ad1074a 0x27f450287e30a6e 0x1e744b6854d923a 0x7c44f813d00ae) (w 0x3482212c489084a 0x6141d1839313ce 0x45c472848983a6 0x15c212879d12da))))) (q (q (q (q (w 0x7c44f813d123a 0x2b441d28d28884b 0x5d60bc81748aa3 0x276432480f7143d) (w 0xc6c0ff80271a66 0x100c4c089e902ea 0x52c27384650a5e 0x133c2a888c301ea)) (q (w 0x10944e786bf1322 0x1dac1e1808505fe 0x1f4c52487db0e8e 0x1cec42987d71006) (w 0x239409e811713fa 0x247444f81e90f32 0x270c3ce82a112da 0x1532013c01f00ae))) (q (q (w 0x6142a988e5022e 0x3de48e81dd074a 0x3dc212c5371185 0x227c013879d12da) (w 0x9e09e801f00ae 0x9a07bc08506a6 0x289a013c0850686 0x9c3768085067e)) (q (w 0xd4e2a9813d80ae 0x3a22a6c1c31625 0x2d6400284b309ca 0x4f4388896b0fae) (w 0x2141a989fd067e 0x3a601380570e2a 0x47608e81210f85 0x12cc40486a712c9)))) (q (q (q (w 0x3a42738403173a 0x29245a0833f12d6 0x133c4fe87d30fae 0x15c01387110e2a) (w 0x3a60428353027a 0x1722272cba919c5 0x12e40a38065036e 0x306c45688651aae)) (q (w 0x4f407080f503da 0x4640868085000a 0x233c388896b1112 0x1c5407481170f3a) (w 0x2bba0dbc02700ae 0x2be3e28a05015e 0x187424288150cdd 0x338c3c880d30c8e))) (q (q (w 0x139c5ce84030a4e 0x12cc4048965015e 0x25ac0db8005099e 0x45c08c81130f3a) (w 0x1c4438a808501d2 0xd4c09e8057004e 0x26ea02bc0850686 0x1ec2057cd510a16)) (q (w 0x1b6c2c140e98c92 0x18e2089ca010626 0x4f63d587ff0c3a 0x44e2c484090225) (w 0xbbc1e185c51399 0x22e42448ad111b6 0x13320dbc90b12c6 0x16f41e1822b0c6e)))))) (q (q (q (q (q (w 0xc4e20e84cf05fe 0xd4e0fb803f1231 0xd4c440855112d5 0x6dc39a86a51012) (w 0x14dc57087d30226 0x133c02b841d010a 0xc4c18d44cd8d72 0xfc451837b03fe)) (q (w 0x22b44608489154e 0x1a944048353099a 0x44c0db87350d46 0x2b843ed87d30e8e) (w 0x15c35c84cf0a6e 0x107404282ff000a 0x21cc27a89d68627 0x22ec56882ed05de))) (q (q (w 0x13bc50287e30a6e 0x122460c88dd0aaa 0x133c1898965121e 0x143c35c80571aa2) (w 0x30aa189c57109d2 0x13362a9811717b2 0x1d8a2c1c9e707d1 0x10240898579027a)) (q (w 0x44e35c84cf0b12 0x1f4c297814b18ed 0x286401586370fb6 0x21fc09ec1170786) (w 0x225439a86a30e4e 0x133c43e8b170226 0x220c0028085061e 0x15c6a88897083a)))) (q (q (q (w 0x1b9c47a41138d72 0xe940f28cd707de 0x224c089814b8d72 0x15c18988831112) (w 0x3d409e88d88227 0x142c48388b70912 0x140428057099e 0x142c4b0413d883a)) (q (w 0xc4c089813d0af3 0x18745a08672827b 0x12dc32486f90fae 0x21bc4e086e71432) (w 0x12240a588f511b2 0xb0c1d2841d0d72 0x185656882ef05da 0x185431cc50b120d))) (q (q (w 0x15c189813d0af2 0x1ae402b80af0226 0xfa2089c1130626 0x73451580918122) (w 0x76404883ee827b 0x2141a181128123 0xc4e1a081388227 0xabc4c746158226)) (q (w 0x26ec67889b88ce7 0x126424e83c88d4f 0x15b45c543c98cbe 0x198c15c82bd057e) (w 0x1e1e09788928e4f 0x271a11bc4b5046d 0x221a3ccc5f90bfe 0x77448b47b1907a))))) (q (q (q (q (w 0x20f44a485371156 0x11fe204847e8f9f 0x1e662fc8799129a 0x28045ac88031315) (w 0x2b842c487d30fae 0x248c4a4894b164e 0x24c2424c41d099e 0x11fc46d85bd044e)) (q (w 0x5a44bd82fd03a6 0x1e6420e88491a76 0x1ae436c84cf0f9e 0x166c53447998a16) (w 0x166e35c832102d2 0x25344a4880912a5 0x342fa859b0f9f 0x1ae436c84cf0f32))) (q (q (w 0x14dc4a4459b8a16 0x1e661d2839f1156 0x18922cdc50b0b36 0x1a8c67346259012) (w 0x212242ec59b1097 0x88458c48498a16 0x142c4a488091442 0x18944a942218b1e)) (q (w 0x253442482210bfe 0x1b1442e83a3073e 0x133c3d8859b0d4a 0x24022cdc6b90dda) (w 0x20a44f34625873e 0x2cb430dc61b07d2 0x15c41cf888310fe 0x1f5c40189d48f63)))) (q (q (q (w 0x10743d8855f09da 0x17d444e88970c92 0x1b642878625001a 0x23f444286b909d2) (w 0x263a3d8c887073e 0x1ae462b86b911de 0x21261f783e9055e 0x9e437383071629)) (q (w 0x17d43e78c731052 0xfbc1578849001a 0x1ae436c84cf07d2 0x1e6628581410f32) (w 0x1b4411047cf9096 0x248c4a682271286 0x1b143e783a3073e 0x3843d887990d4a))) (q (q (w 0x1ae437684cf0b36 0x2d6a110c6150226 0x17d44b18a77016e 0x25ac267880912ca) (w 0x258435c86d90e86 0x20242bc40b78a16 0x25ac05b86c512ca 0x884444893f0e86)) (q (w 0x1c9a05bc4cf0c2a 0x23a464142218792 0x15e61a089248793 0x198c21982b91715) (w 0x1c542bc893e8b37 0x337a2bcc113016e 0x21943f482cf1682 0x2bb40388864859f))))))))) (q (q (q (q (q (q (q (q (w 0x40c4bf81a503b6 0x29dc29b8277115a 0x18562598553124a 0x4ec08e821d0371) (w 0x13a426688cf0442 0x1c5438987110d72 0x289467186470bea 0x15dc0e882ce8da3)) (q (w 0x1b4426681a5119e 0x12cc30a8ce30c8e 0x2494388896b099e 0xb3e51285530e2a) (w 0x15e4167880912c9 0x2224388896b099e 0x2dc51281130e2a 0xb3e1a68138816f))) (q (q (w 0x34a05bc0b70226 0x20244ee40d387e6 0x362fa800d13a6 0x2724089c4090ec5) (w 0x11fc20484f087e7 0x1834267800d1392 0x1f543f9447f8c22 0x10240898c590622)) (q (w 0x1834267800d1392 0x1c5435c86d90c22 0x1b62006c0b712ce 0xe7c38a86b908fe) (w 0x2dc4b3800d129e 0x27240768112801b 0x52c39a8899117a 0x344de8aa90a16)))) (q (q (q (w 0x1844489860d099e 0x3605b89670e2a 0x13bc2d9833b0e1d 0x44e3e987ff109a) (w 0x44c5018a7b129d 0x183c30984cf0aa6 0x274c35187150c22 0x1ffc4cb41138d8a)) (q (w 0x183c30984cf1406 0x7642c1414b8c22 0x157c1e18b848623 0x2264088831111be) (w 0xbdc37c82930a16 0x26f40a5894f073e 0x1a8c36289d30226 0x183c4b38715001a))) (q (q (w 0x1ae405b89130c26 0x342e68b56801b 0x342e68d00816f 0x342f789248227) (w 0xbea0a5c71112d6 0xeec247849d017a 0x48410b859b04be 0x355c110813f023a)) (q (w 0x15c427484cd119e 0x338c323858d115a 0x17944b1858d1abe 0x1734267814b0a6e) (w 0x2f6388896b001a 0x2f408ec5d912c9 0x34089871112d6 0x2c0a05bc0b71112))))) (q (q (q (q (w 0x2de05b80bd8262 0x1ae405b8a250db1 0x5ca05bc00d0b9a 0x2b441e188bb0356) (w 0x122417788dd1832 0x17ac2f2893313ae 0x1b1444b890f0aa6 0x2dc00685d30e2a)) (q (w 0x44c2e988108227 0x44e05b86c5001a 0x24cc29b85511175 0x271c44089d70bde) (w 0x1b1435c8897121e 0x220449c413f8e2a 0x6da0a5c9310bb2 0x23020b9c4cf0a6e))) (q (q (w 0x17641a985370aa2 0x52c58181731102 0x3435c813f0bc2 0x44c38a80b70d4a) (w 0x227428589c0827f 0x204442385d91102 0x1b140068113027e 0xd0c4a64113816e)) (q (w 0x26ec2f589330ea6 0x2dc362800d017a 0x174c2c781130262 0xd3449940bd801a) (w 0x25341cf8323042a 0x1b1435486b90686 0x44a09fc6c5138e 0x118c4a5414b8686)))) (q (q (q (w 0x6de2ec895282e7 0x22040db839f14d9 0x173435c813902e6 0xd340a586a9001a) (w 0x2dc08980bd027e 0x22042ec896a817b 0x259400685d312c6 0x3605b80bd0d8a)) (q (w 0x9e205bc743127d 0xe8c51440bd814a 0x167c01e897d0826 0x1afc31885f30b3a) (w 0xd0449d403d8b1a 0x44e006801f004e 0x270a09fc1dd0849 0x40c607414b825e))) (q (q (w 0x6de212817383ba 0x247444f811312aa 0x6da089c01f001a 0x44c0a541b7923a) (w 0x3400f80271276 0x194432784668227 0x52e1df870d0e16 0x44c17dc71b0a19)) (q (w 0x168a089c00d09d2 0xc4635f859d13c6 0x273a19dcaa91385 0xd4e49d803d0bd6) (w 0x3d434b8cbb0fb5 0x230c1bd8b6b13fa 0x239456883ef022e 0xd4c24482a105de)))))) (q (q (q (q (q (w 0xc3c48e85cd05fe 0xd4e006889f03d2 0x100c18d81ff1a65 0x230c07a84e702ea) (w 0x1dac3a38a490aa2 0xbfc4fe87db0fa6 0x1afc47281170786 0x24ec4e784890542)) (q (w 0xd4c4f485ef0bca 0x227c267860b1386 0x13a417d800d123a 0x17944f440f5801a) (w 0x3d40894175939e 0x104a07ac00d13b2 0xbee10e82a19452 0x1634318859f0b3a))) (q (q (w 0x17ac2f789cf13d2 0x6dc4e1431b8b9a 0xc6c49d8051036f 0xea18dc39f123a) (w 0x273c2c681ad042a 0x17342f785e51276 0x27a438c831a86a7 0x29d44aa839f06a6)) (q (w 0x3444f89d901ea 0x1afc63840f58226 0x2a8c47a825c8637 0xeee10a858486a7) (w 0x357c47a801304b1 0xefe2c68a6f042a 0x167c2ce839f05f5 0x1afc2c68631007a)))) (q (q (q (w 0x173448489391262 0x85c150859c807b 0x1afc2c6803f0c62 0x26e429b88b88543) (w 0x2254028817305f7 0xbbc15086191296 0x2d7448c83be82e7 0x17341a2817312a6)) (q (w 0x296453389c682e7 0x17b42f3803d02e6 0x52421941738be2 0x2e64318848d112a) (w 0x2dac32e86870d02 0xe8c00982ef0c32 0xd144a944678726 0xe7c274846708ff))) (q (q (w 0x119c1a2894c88cf 0x179c01e8173073e 0x44c2e685f10bda 0xefc23f403d81ea) (w 0x2d7449c87191232 0x1c642f885ed14b2 0x44c2e680f5007a 0x1c6423382a0807b)) (q (w 0x179c49a89dd1392 0x7c2e685f10bda 0x3401e89e113a6 0x2aac5098458807b) (w 0x7a409f89c281eb 0xfbc2ec86688227 0x44c1a0893b004e 0x3444f89e1007a))))) (q (q (q (q (w 0x8ec2c7890082e7 0xbac3ee81b68543 0xcea0dbc91d0f2a 0x133c0db89e91012) (w 0xa844e785e10476 0x273c1d489e8836f 0x24ec04285d30bb2 0x5cc53a8955036e)) (q (w 0x3444f89e1007a 0x8ec29b833a82e7 0x27a415e8ab4836f 0x174c2ec83ed139e) (w 0x24ec01388f50b9a 0x2dac4618113036e 0xf40b98393074a 0x3448e889f13c2))) (q (q (w 0x5ce2ec88088227 0x1c6438d89e91386 0xf400684cf0226 0x6de2ee801e8227) (w 0x171a01ec03d0226 0xd0c01e41139796 0xcee1a6803c8543 0x18621dfc6410dfd)) (q (w 0xa844aa446785de 0xa8601e8351001a 0x1d4223fc79505d5 0x324150448f842a) (w 0xd44006833b1276 0xd1449f403d807a 0x3401e896d0193 0x3401e881a8543)))) (q (q (q (w 0x258c1dd89648677 0x25b400f85e70bba 0x249415086c1001a 0x25aa150c03d0676) (w 0x25b400f82a10bda 0xd1c006c00d007a 0xa8637286fe807b 0x2dea01ec03d0271)) (q (w 0x2ef4454433b8be6 0x2ce37380b28777 0x13be37b86ab1a61 0x1bf2110c22119c5) (w 0x2ce1cc86fb0166 0x2c188c4130621 0x18f46b58b4e89e3 0x15e632585de8aa3))) (q (q (w 0x5ba2c1c1011621 0x148426f451f8a3e 0xafc6a540dd81ba 0xfa054c0a9014a) (w 0xfdc268403f8d7e 0x137e2eb8bc289a3 0x35a18bc5cf062d 0x34ec15340d783be)) (q (w 0xa3e0fb828e83bf 0x5c2153c55909e9 0x1afc059417198e6 0x13d60d9879e8167) (w 0x5520c2c1d30309 0x18342b341558d32 0x53e306814e8a43 0x123a015c1190055))))))) (q (q (q (q (q (q (w 0x183c2bc448f8d86 0x2a615b80a88acf 0xc0215bc5d9079d 0x176407443018756) (w 0x2e61de80b881d3 0x8fa1ddc5cf0775 0x724148423f8ba6 0x1b041d587448523)) (q (w 0x15e62e98a7e879f 0xea22c2c39f137d 0x3ec20543a98d7e 0x121e0e684868817) (w 0xa42067c5fd019d 0x1b143be42918206 0x16ce1fc89c08b37 0x322efc3490019))) (q (q (w 0x18441f9460b867e 0x1e721f9c79d0c1a 0x17943ce461598b2 0x1906389850e8c33) (w 0x133c2e6860307e5 0x25342cd895287e7 0x174c2f2833f0cd3 0x1f2c3fc8615001a)) (q (w 0x34267840907a2 0x1bde19f894a8da3 0x254a37cc00d1102 0x1b4400686f9067e) (w 0xc5618a87be8df3 0x14dc086885b0441 0x2b943f589fd0a9a 0x1c34466884f10a6)))) (q (q (q (w 0x8866718647099a 0x154c37b833f129a 0xedc1e684cf09d2 0xcfc4a4454d8cce) (w 0x143c37c85d90a9a 0xf4368800d09d2 0x154c4268c488a9b 0x18444a789bd1406)) (q (w 0x133c2a6879d0c26 0x322a6c03d001a 0x177c2a6850b160e 0x6e40a186408a9b) (w 0x1ae404f82150c9a 0x23042cd83b28373 0xa8c2cb81ff005a 0x1d2c406865904c2))) (q (q (w 0x1c3420c868b0a66 0x2b845788c4914a2 0x102437685530a6e 0x174c3e587f91426) (w 0x1400683b70bca 0x133c1e887c5140a 0x26ec2cd89c08767 0x174c2f2850f0766)) (q (w 0x1f2c3fc861509d2 0x34267840907a2 0x3f40a183148767 0x1b140d480cf020a) (w 0x247a0d4c90b138e 0x176417d89cd194a 0x27243ce850f0352 0x13a40dc83b31372))))) (q (q (q (q (w 0x64a17dc00d07e6 0x1fe430a800d0ba6 0x133c20483d10f96 0xd2444a4315801a) (w 0x142c6a883150767 0x15340dc82fb0e26 0x13a4006803d07e6 0x182c4aa42fb8d72)) (q (w 0x2a1a1f9c2fb062b 0x27dc3a28171195e 0xbec6b0454d8756 0x27c58688e08b2f) (w 0x177e2c682151a9e 0x43408b816711c9 0xea44e7840902f6 0x59e36086ed0e2e))) (q (q (w 0x16346a7807f0555 0x273c4ec8215013e 0x59c4f485e50bb2 0x2aa444f80f70b9a) (w 0xbec4f085970692 0x276204fc3f3001a 0x17942ec89cf0bbe 0x9c450540f78b9a)) (q (w 0xaae3708a7282f7 0x225217dc3470271 0x178419540e781ce 0xd24443432b844e) (w 0xfce006833f0753 0x220433485d31295 0x8844a545978cce 0x254c2ec85e5129a)))) (q (q (q (w 0x2142a983b70b2e 0x13a43058949129e 0xf3401e83f3099e 0x8861f9850b001a) (w 0x22e41f9c5d30109 0x165e29b88bd1176 0x26f405783f31371 0x166c3478ca50b2e)) (q (w 0x6e418786b90e22 0x329421840af89d2 0x2bc2d989d7005a 0x10c4067459789d2) (w 0x944e988bd0d8a 0x6a42cb85e50a6e 0x38435c8d3b061e 0x2c0427481b9013e))) (q (q (w 0x2732012c03d0442 0x942e289dd07e6 0x2bc1db830f099e 0x3458084e90372) (w 0x212012c03d0442 0x26f44e089b90bca 0x13a40dc80af004a 0x2c0401e8221061e)) (q (w 0x10742048366804b 0x27744e989c90966 0x1e743068611137a 0x17342fe86030c0a) (w 0x96006803d004a 0x2be44b80ed1175 0x16ec3ce81111131 0x7fc05780e70ba6)))))) (q (q (q (q (q (w 0x1a8c3548d2f064e 0x27c070850b1412 0x1c4c6a8864d001a 0x1ae401e8221004a) (w 0x102463787fe815f 0x183c4e989c90af2 0x354405785cd0f3a 0x3401287130c9a)) (q (w 0x9601e82210d72 0x946b240af862a 0x39e360854c819f 0x39c1e789f702ed) (w 0x38406784250756 0x9c2e6800d013e 0x25544e189e1007a 0x2ba067c0250c16))) (q (q (w 0x9c06789e901ee 0x33e01289e1007a 0x9401e80d71ac9 0x35e05780cf001a) (w 0x2f5401e8167019d 0x94057809f01ae 0x27c07b89e8813f 0x278401e8027015e)) (q (w 0xd2c0064025804a 0x40c0ef400d804a 0x2be46148278804f 0x17744e3403d8d82) (w 0x34fc5cc409f8bce 0x2be138865d118e 0x263a067cb430aed 0xfba06bc3eb05be)))) (q (q (q (w 0x88a073c3e90ce6 0x3b612c8d0d0526 0x354207bc2af04f1 0x25545a981678e2a) (w 0x341a88a6b0686 0xd0c1a6892282ef 0x1544277417782ee 0x5dc006888e8353)) (q (w 0x6e62f6866e82ef 0x112422384070dbd 0xc560f280e68443 0xc521f9c1d91199) (w 0x39a18ac3a50e36 0x135c69e4407874a 0x135e0e58d5a8863 0x10b42e5849d00c5))) (q (q (w 0x13be19f8960885b 0xcea2a6c61d1735 0xd144d345518d7e 0x266c285800d128a) (w 0x9322cbc177001a 0x12ac57445b3844e 0x177e10683228957 0xf2a305c06f10f1)) (q (w 0x21fa1e5c26704d6 0x2aea308c1170222 0x10342ca4613844e 0xc8a101c5eb0406) (w 0x18560fb81fb073e 0xc8a320c39f0ee1 0xe7c53d82150d5e 0x47608e896a8cd3))))) (q (q (q (q (w 0x2daa339c2f104b9 0xfdc276468f85c2 0x9dc1c343f787ea 0xadc34680e884ef) (w 0xade63988ee81d3 0x2aa1c3c075028d 0x1962055c3f70862 0x27ba154c7070552)) (q (w 0xfde5028a1313fe 0x13b6307857913a5 0x1176306860f08b9 0x13ae34884eb0b61) (w 0x16720bbc177112d 0x16c6262846d08d6 0x17464b285d112c5 0x23ea307c5e712c5))) (q (q (w 0x17b446046d1868a 0x1bde2ee894c8dbf 0x19ba37cc5dd112d 0x185447744b18962) (w 0x1d0e1a588888e4f 0x23ca3a3c2ed16c1 0x1c644b646158c2a 0x3a44b547118e22)) (q (w 0x3a23a8c55312ca 0xc4c44347538aa6 0x1e0a3b1c139069a 0x2abc0a5476b84ca) (w 0x2774259845c8297 0xf445458c4688bb 0x102462c47718812 0x196e32d8bf28efb)))) (q (q (q (w 0x1e564e2871d13d5 0x15fa3ccc1c30aed 0x35122bfc3c10452 0x1cc42e0479f8d36) (w 0xe3c17547318b86 0x1ec660b8b3d0fee 0x1ebe01287af13d9 0x2fba15ac2b50fe9)) (q (w 0xd244af47c5868a 0x1c6038886a8f97 0x1f3e59384dd1295 0x1f564a2800d128d) (w 0x964da802514d5 0x311a3edc06f10d5 0x102462347f59402 0x61c01980969013))) (q (q (w 0x3447f40338312 0x1eca408c903012f 0x208a3d9cc61001a 0xd44407481b868a) (w 0xd0c41148498a0e 0x155c327870c9097 0x1d8411e859290b7 0x2c3c426884f1402)) (q (w 0x187c2c489cb0c92 0xe8e1d189e6847b 0xe4e373839302c9 0xbe6135827105f1) (w 0x2441cd838f05a1 0x14d43e0485d9552 0x219600f895e90c7 0x21c6328864f029d)))))))) (q (q (q (q (q (q (w 0x18be3c0880b0c5d 0x2062257c4af168d 0x17d42d14819862e 0x79459c83e890e7) (w 0x13542ad89ee910b 0x22be0188af4914b 0x11ae226846b0cc9 0x181a332c00d1335)) (q (w 0x96c17788f514de 0x191434148bd84ae 0x1a0e28288108c8b 0x2de2408c5ff163d) (w 0xeba46fc1fd03f2 0x7dc0fd82690d7a 0x13945c5427584ea 0x219a137c26f03f2))) (q (q (w 0x1af41938275001a 0x240c0fb801503f6 0xcfc3e141fb8a12 0x24740fd882304eb) (w 0x220c00c800f002a 0xebe318855083f7 0x3c272c34b0f85 0x15822a8c019002a)) (q (w 0x15440fd48e3946e 0x117e26c845e83f7 0x8ae11584210b6d 0x220c1a285091239) (w 0x3c00a80190fde 0x241c3a989188843 0x7ec441850b08ce 0xd9c25986388aa3)))) (q (q (q (w 0x24642c4861f0812 0x173430186050f7e 0x3c00c841d0aa2 0x344908883002a) (w 0x247447f84210626 0x108621088ff036e 0x241a11ec5d50479 0x6dc3f785350a0e)) (q (w 0x54007888311fe 0xada0dbc9210032 0xade477839f0d82 0x248447f854318fd) (w 0xadc0db891d0d7a 0x6de0fd842111de 0xc32210ca311495 0x7ea186c1fd03ee))) (q (q (w 0x190a2a8c3cd0692 0x32022dbc59f061a 0x642e5842908be 0x7f40fc8015001e) (w 0x7dc13485b688bf 0x7c3e0426983fa 0x14d447f45b78bda 0x25e04b89210c73)) (q (w 0x5400c800f0f81 0x105c57185a491d3 0x117c46f88fd8c76 0x1924323890f0d92) (w 0x229c35f83a51766 0x2d0429a85371242 0x20d44198a1315f6 0x7dc47486cd1056))))) (q (q (q (q (w 0x154447984b303fa 0x6400780970fde 0x243a474c5ed002a 0x2ecc324864711be) (w 0x2404360881a9203 0x248420b88a7074a 0x23cc29a8b450a6e 0x284c04b87ef0aa2)) (q (w 0x20cc5a08afb1056 0x23a43df86cd106a 0x17b400a800f0032 0x1dac16b48e98966) (w 0x3c47487c08ed7 0x2482474c0150032 0x1af415b8c9f0a7a 0x24742a888f311de))) (q (q (w 0x1cd4475490191d2 0x24061a18900920b 0x2404484c5091105 0x25c3f788e9123a) (w 0x25e00a8019001e 0x23a638a83a51451 0x6da3c2c78505ad 0x2a1a480c7bd069a)) (q (w 0xef462d490b86a2 0x18540858916921b 0x14dc45381cd074a 0x23cc35c87150a12) (w 0x6400787ef11fe 0x14d4490410b802a 0x15642a988c90216 0x23fc04b85510cce)))) (q (q (q (w 0x109c1a881b68217 0x10c2998b350f46 0x149c5a2847d0892 0x7c366883515f6) (w 0x1794204810b150e 0x5400780190f7e 0x25c259891311f2 0x1cc482410b91fe)) (q (w 0x1ce48487150d8e 0x1b242e588fd08bd 0x23c43238649121e 0x20d44198afb1682) (w 0x1cc54385ed0d9a 0x3435f87ef0aae 0x146c29985351242 0x7dc00a800f0032))) (q (q (w 0x12cc47c81fd03f2 0x23fc04b855111e6 0x2402039c10b0b1e 0x9bc13487f10c06) (w 0x5400780190d76 0x2a1c2f6801e84df 0x64333800d04de 0x42c47f8015001e)) (q (w 0x6dc1a1872684df 0x23c432388df0fe2 0x18e449086bf0a9e 0x111c20284170902) (w 0x20cc57d8b410892 0x2a1c2f686cd106a 0x154447984b311f2 0x42c2c788ff012e)))))) (w 0x3c13787ef00e6 0x39c0150032 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,67),(3,77682819084263437972709545),(4,1823994134176776196),(6,16979255381),(8,119860593524869),(9,1040433780048076967),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,66527433515093),(18,1139547061610004600),(19,9002826355171669549209),(20,567635518703615654761033194116099912826885),(21,3837386685927465140231),(22,1139510222534189209),(25,61662153550824910076723344),(27,1121523314164293729),(29,9003056068993060470933),(30,9445872475962495828130),(31,9335137994716478775460),(36,13208337187768912502791),(38,128450951049373550557331463),(40,76472859994752709825937561),(43,9482387620504831451221),(46,74357830281905344559308966),(56,79170474680329),(57,136350381514849),(66,6235476935654773530676),(67,73753035317191154129739940),(68,9445602249538486378641),(72,77379554359467529997664415),(76,1376377),(79,126459139006569),(84,74357461319992923332534415),(85,15090976935049859096580),(87,596757225156450586629024088233),(89,9445872502350774812829),(90,702645111263764504),(91,9335174030108284944436),(92,60479716868155),(94,6862963503626974257287),(100,105565196853312),(101,1134986279256858705),(102,10404368998033204142103),(103,279807698175895012607363776544),(105,32039855016569794759639046),(107,5192923329946302326441720996429969),(108,1031423831812808851),(109,13134550210374361849933),(110,14363025563),(113,20605184092936967036127233118293770244),(115,77380587606821988782588064),(116,62129319952471),(117,34155991790799201516044296),(118,71637415128336662732808358),(121,136352327729177),(122,15237519568823500128294),(123,860289795288826018),(133,125355265237089),(137,74357793388417197140197542),(141,4058720597062372016160),(142,1080990367291875392),(147,9150553421901131186296),(150,16644243543),(151,1843241),(153,1720443784716410919),(155,869294244422172825),(156,1376296),(158,77378373745318368619258013),(159,74960521984483121418739797),(164,8560081976655523029127),(165,520010609593181160865145853752143201468447),(166,7121298999746992775313),(167,279807395833728110513388732462),(169,42041784841676131088448925988145062041),(170,1112516666678747300),(175,9482761497890326970421),(176,13171484235866900856912),(178,75564874335441879278280851),(179,9335174031760170688681),(180,1121499673456427156),(181,279807698323500494243930701892),(182,136349643374645),(184,9002857884217687482516),(185,508963389251969106),(186,1117024664285020265),(187,9334863232799689334808),(189,76473561164685593502040221),(190,76473413343025127708893329),(193,4138077076589425978151056727736452),(194,77378373745318368619258009),(200,12101532525202183069701),(201,126454038577217),(202,6235476935654773530649),(211,17282012679044234912215606724978196488),(212,5192923329947888935605788650930344),(214,1031427680908943508),(218,9187564012436163166344),(219,10939588632),(220,13577348635934931648592),(234,1008892086827352149),(239,9002826355171669549204),(246,15089819494550180372486),(247,36876406926329292692013126),(248,111225344864159682556985361),(249,5111776360372363224598542533501083),(250,1616859344019447902),(253,12886237208),(256,107598382910851808959569961),(257,1603336999258103813),(258,623995533130310267332200071300),(260,10773132750418941878276),(261,10773348927599370633253),(268,105563317338165),(271,810742502202318980),(272,3657466509564609364549745593785629328673931268),(273,1026919682631049348),(277,1612349146718330887),(278,10847144907794660253702),(283,12101532540045590077457),(284,126455515504774),(286,4612194981816908365865),(287,886464203846024866999950450725),(288,85772108734599),(289,1153027618216861757),(290,4169428086951623770150),(291,70126110063686956488917124),(293,42540407510235482474285095342563926101),(294,15237479035876493942822),(295,14020088513049668362285),(296,15089819494548301324294),(298,123155772317781),(306,1751958533056086060),(308,9298258023415658881187),(310,13208422760010325221414),(311,89617781760087),(313,9297920205609078169724),(314,864771401797632053),(315,1139514613868953628),(316,102266259734690),(323,13134550210374361653293),(327,9445746381770133381279),(328,4645176937109610196155282607800348),(330,34156213156235533949059120),(332,131957302001805),(335,13577312602188096593959),(336,1139544861982810300),(337,307042983687519092713074475052),(339,1585329197751197713),(340,945896811228035281817214500927),(341,304565289076457720656460890156),(342,126455716831366),(346,1153027619224346784),(347,139101174259764),(352,9445602259984048185489),(356,1715940185089040446),(359,1376281),(360,633893309312749000191349375135),(373,1085473625552068770),(377,1720443784716410942),(378,7932820615056929751176),(379,135802303979684),(380,1080966726785761424),(381,1376321),(384,76473413343025127910252692),(390,1099005867796832419),(392,626467786025566779028117192836),(393,1376309),(394,9335151503314122981533),(395,13245325257006199382081),(397,9335137996365948010660),(398,22079807592),(399,73753035317191153592598660),(400,103366241058964),(405,3800421137435886690326),(413,9003096605238333579428),(425,8560158547195238596744),(435,32644834507279763107266628),(437,126035017979635242799349786),(439,74357129229057803783684231),(441,846776246755074181),(442,720660063086247957),(443,9076897086833086128283),(444,309517049491862665987245850668),(446,6678505071188846551193),(450,1135030259721871389),(451,5903647236803349586055),(454,262462633392378466706752110620),(456,77378373691277921869865113),(457,76471679389624492671361171),(460,1139514621251829917),(465,9334921801041160978591),(468,98966247579700),(471,1139543212379906212),(473,125354526933057),(474,623997044434874953699137683481),(477,34156213174254881670037540),(479,626473226745220430661223415980),(484,609138741206458775317888958598),(485,12819210398),(487,139100368904339),(488,1531279404348096532),(491,633901471333126026385056727215),(492,4169428079251954999304),(493,11275280409),(504,80273342496835),(505,8301904126864232185886),(507,1860043277261791294),(508,1080949679992873045),(509,887298196832829572),(510,896305396087570564),(511,950348591616016516),(512,124804368744580),(515,77380587606821987037741213),(517,8191075032089131950227),(519,115461750924706447285403742),(520,636377351706831180215142916232),(521,13691822212),(522,15302434948),(528,563016481257619550),(530,1116978477548707925),(531,12027736550504854511622),(534,609136323133350497794323972231),(536,188022797295635),(537,117661570228358),(538,126457663250566),(549,15053020595190753755202),(551,923326993851793540),(553,4612194981816908103728),(554,932334193106534532),(555,1157548257926062145),(556,115465624150917801633890342),(557,986377388634980484),(558,1657456611449176161),(561,1139547610493231285),(563,1085495066498506915),(565,596758434119235746451376439470),(573,13577312604388730724423),(575,633901773564567400001813487778),(578,227056735150159),(579,58337349278957948676317332),(580,77380587377125211902304409),(581,129661352860747545828704270),(583,1044961020249284777),(587,117656133574742),(596,123314603042287727034376258),(597,12101532542246559785030),(599,111225344864159682825822285),(600,111225344864161882050240529),(611,126457663250599),(612,131956429430928),(613,1071984270166769830),(614,495449291163844639),(616,32039670540121858879045636),(619,76470978287233507569860753),(622,881516070650823149021578166292),(623,13577348635934797389872),(626,864771401797632121),(629,108202919607636519708975187),(630,1612415117617307735),(631,123158187999285),(632,626467786025566779028117192839),(634,3579060207452061687830),(636,13208377720715449483311),(640,14020088513050473570349),(648,604172774547398092517169741888),(649,9150598490336890331256),(654,8818588598565325815944),(655,1004404982089474194),(656,309519165997544756919495245870),(675,210014909087809),(676,968373436022988947),(678,9003042556540749717573),(680,1335361),(691,279808000370424893023302664236),(692,9150589481488032718968),(694,554661822473859659052858130574),(700,1612349146651205719),(703,4501501007125659033647),(705,6936696433977102311557),(706,9335065917328211648672),(709,9187550532977523703905),(715,1139537711398125655),(717,139104932995303),(720,1062977070777794724),(723,1071984270166614182),(728,604187283280763150677002821838),(729,15237479035876493942825),(730,123158187999257),(731,5387052824449145249879),(732,1720443783642538049),(733,3800484190580992409622),(734,3210102802481169088543),(735,13208364209916567281702),(738,4169428084752130916414),(740,15053020599039514230850),(744,8486529200182671515712),(751,9002857884217955950761),(773,1116971880478351369),(775,1026926276277772352),(776,86871619854359),(777,1612345298226176041),(779,8412584591856715931801),(780,51081285320315832667643969),(781,5192923324203904674261184871137439),(786,9445872501802294223016),(787,6235720160275651002503),(788,123155503644725),(790,13429788193594314162220),(791,307042076882518952194490089516),(795,3837386685927465279550),(800,9335165016312028504233),(801,1135039063399170220),(802,5111763979158803083382923770331308),(806,1153058409173917865),(812,13503521126143398363182),(813,74357830281905344760897734),(816,131957436235950),(817,131957436039342),(818,139103254085719),(820,77380587606841780327588009),(821,138548666441752),(822,126035018141776923609833493),(825,8892375571561427640456),(830,6235720159176139391109),(831,132506789388513),(833,139104932864163),(834,623990695692808148765803249692),(839,9335137974922786513058),(843,77379812613877415105822880),(851,77380440032886435764535392),(871,1135012665723887680),(872,125356406153321),(874,115465993126336620609208367),(879,1080949680596918300),(884,74357940935341591244529842),(885,138555311210682),(890,4990062092083231716643599101255849),(891,1035926878462746676),(892,1035911485299957784),(894,140754468831420),(896,1139548161389895861),(897,596741507091464576815783280772),(904,1157564208629350464),(918,1751936540138848260),(919,136905640345625),(920,74357719601440902301991080),(921,1157563658807279681),(922,1153058410315161769),(923,1787965337157812228),(924,129660319644891343849947155),(925,3514711),(926,26297162157932335048474646),(927,14352044320389790793794),(928,194071990353982),(929,105563317805080),(930,1098981675319402643),(931,7121298999746523029649),(932,1153058409308528809),(933,14499618272979467206722),(934,3350797),(935,76473634987712128990462130),(936,8855473088854506528832),(937,62129319977047),(938,14942340130748496445506),(940,1153058410180968679),(941,1008928925903593630),(942,7464543298107294035887320063410245),(943,105559626350621),(944,3449191),(945,12080971928),(946,3350811),(948,6235715655576511996049),(949,262462633281657466569179332624),(950,3350817),(952,32644834516288611965091860),(954,3350821),(955,3252519),(956,42540285934637031400350739630581473440),(957,4990069519723467428909853051265186),(958,1603340298196131925),(959,1819512527466643500),(960,1842030525603495980),(962,123615026459538941398024208),(963,83569326497816),(964,77378373749821968246628509),(965,8301741982433502462088),(967,75264155684703894810968198),(968,1121526065091354820),(969,3252537),(970,9482761497890326970464),(971,210014908588079),(972,12986944728737795022865),(974,6235476935654773530689),(975,9039760383413524357277),(976,131951596798005),(977,3252551),(978,9224493560170953719986),(979,15053002578593220976646),(982,9297875169613139968124),(983,1116979577060253781),(984,633898146196650609570183643295),(985,1139530566855147724),(986,1616859343012642866),(987,1896082519909613618),(988,309518561313305544818273239084),(989,80273342496875),(990,756685010740740136),(991,1026900988382969956),(992,80273342496852),(993,864771401797632064),(994,12080840825),(995,3088727),(996,3449173),(997,117660629778457),(998,544992186069606422),(999,7221379687042121761858491324465172),(1000,544997684566949905),(1002,139102583685172),(1004,3449189),(1005,79170474549257),(1006,9335065917328211706009),(1008,1134987379439861884),(1013,3514721),(1014,1080944183911415920),(1015,963850593599782998),(1016,1035908187637710950),(1018,15385071003415039746116),(1019,77379554359460933129224351),(1020,3481957),(1022,124807187701924),(1024,1080947483116970008),(1025,3481959),(1027,1643872141999194156),(1028,13134568226422474448981),(1031,684627416702812184),(1032,1153058410315260133),(1036,4612194981816908308545),(1037,810728206269186169),(1038,1008886589873487968),(1040,1860053722890649650),(1041,810728206269186100),(1042,657604719426961424),(1043,12081062043),(1044,1153060604975915181),(1047,16644571177),(1048,136905640607796),(1051,1117012568181407864),(1052,623994626029937016361509421204),(1054,1153060605781254292),(1055,37783101282029213336199197),(1058,1121521666641133592),(1059,1121521658252492824),(1060,8302003187362525380729),(1061,810728206269186073),(1069,1720437186572705854),(1070,9445746381770468901023),(1071,58337607564905675761115289),(1072,4169428079254438199318),(1073,657599221734547553),(1074,7896071221203576725568),(1075,815235655193903188),(1076,13577366650332836798481),(1080,34156250072245528466833466),(1081,75264635322576059558822052),(1082,15053097165180512075842),(1088,139104932995301),(1090,77379554359468629844836509),(1093,131957436039345),(1094,1035926876180766772),(1101,7221260807318735326679160785797124),(1106,188023401308247),(1108,13134590746619634556964),(1111,623994324093810174514926264453),(1112,1080990366486618164),(1118,5030607092461034819025519951233160),(1119,25636356155),(1123,1085494515534733448),(1125,1540278906820018201),(1128,9076883578782177681577),(1129,711649014467035166),(1136,13691822217),(1137,2150173131189928875084353894891550),(1140,9335174010317412245661),(1142,1612350795918647337),(1144,500916249433740747871160036878566971506754),(1146,869296994543542434),(1147,125352446599252),(1149,1026919679208005684),(1156,136903627399192),(1157,1116972980930379801),(1158,25636487227),(1160,72544293960492768682025108),(1162,4612181471567916310615),(1167,1139547611433148585),(1171,56494339996462971996124668918069895174),(1172,1135032458745421929),(1179,14647106653327127003140),(1197,7047444454062500708488),(1204,1711436585125765173),(1208,32039854985043497655459884),(1209,1098981675319574661),(1211,9003038032051945513128),(1215,68915708509049480019157140),(1217,12101573076292473487368),(1218,1612350795918622799),(1219,14610384314611207356482),(1220,13134824931601100324932),(1222,1139543212715155613),(1223,77380587606819239265419426),(1240,725163659088871452),(1253,1720443784716410974),(1267,869299742987010207),(1271,1540287703718486098),(1273,869296994543485073),(1274,1544788004810915872),(1275,846776247090651269),(1276,210015110283326),(1277,210015110283295),(1278,1540282755446382614),(1279,210013029818430),(1280,3416421),(1281,1878068121400131637),(1282,3383639),(1284,1153058410315186357),(1285,76473561164678446676459677),(1286,3416445),(1287,1720442135448969278),(1288,188022327517215),(1289,3383679),(1290,3137917),(1293,135802303979668),(1294,13614260143428863828028),(1295,945894392933638166542572634174),(1296,8744567407048492089396),(1297,134702322122872),(1299,1157562001754161216),(1301,9445602257235269116061),(1303,13208364209916567396422),(1305,1544781406935744532),(1306,9150310206077084893214),(1309,117660629778473),(1310,981897982155882520),(1311,36876406926330941489274905),(1312,72846082535902224762265757),(1313,111225640025578959729721392),(1315,107606942200102011332231188),(1316,3416405),(1317,210015110414430),(1319,13577312605488242360365),(1321,869283249036443676),(1322,4612194981816908087334),(1323,57429843203460139597349006),(1324,131956831363177),(1325,9445818439364976648352),(1326,67101249760377172994998414),(1328,1139548161054310509),(1329,14130714927699797540944),(1330,136905640345652),(1331,1153060609002873020),(1335,1031430430090764457),(1337,262470492037476332793191841836),(1339,1026926273861558336),(1341,1153060609606557877),(1342,1153060609606459549),(1344,1026940575633997924),(1345,689132662241525788),(1346,105015844151461),(1347,1116972980930379896),(1351,1540287703248683030),(1352,3514709),(1353,1134990675491332120),(1355,725163659089313856),(1356,7895931627206777421888),(1357,8892375584755768656008),(1358,33551491928950896100589612),(1362,3449209),(1364,1843368),(1365,3383655),(1366,2941285),(1372,8560329678483520290951),(1373,1612345298226176038),(1374,72846562326919316090921136),(1376,76473745438468247414636692),(1377,8560158544446727987336),(1378,9445818439365110866080),(1379,210029672849439),(1380,3579060207451860369430),(1381,8560158541147924643976),(1382,689133764974657566),(1383,689133764974641182),(1384,9445872482559699689625),(1385,37783433377473435774976036),(1386,117659019165749),(1387,208915598770236),(1388,72845455238512379174199438),(1389,869298093920936096),(1390,77378373754332164943773841),(1391,117660630450262),(1392,1540284404713799750),(1394,3449175),(1397,3449161),(1398,31435650401713008196976648),(1399,1540282755446382662),(1400,210013231210558),(1401,623995533130310267332200071364),(1403,113260906021007),(1404,1139514621721690274),(1405,3514697),(1406,1932097572764778528),(1408,15033630807),(1410,633901471333153050184327233708),(1412,851279847053607069),(1413,9224371956382669463709),(1415,37783101313563761341874224),(1421,1153027620096827559),(1424,869298644079460514),(1425,12101519014403300991001),(1426,117658348167263),(1427,1026919676791791668),(1428,3547447),(1429,117659019165761),(1430,869283245211238424),(1431,12101573072442370629640),(1432,1585320401456848913),(1433,940942028867007175288410374204),(1434,14610298737421724516418),(1435,1540284404713824326),(1436,869298643609600157),(1437,103366240018453),(1438,77380144655277888233537695),(1439,6494042136800291659911),(1440,3481969),(1442,12101573074642400837702),(1445,9445872510598051225709),(1446,12886278169),(1448,4464621025928226791453),(1450,1134992876326625365),(1451,1139547611433074881),(1452,3481929),(1453,864776896872357952),(1454,131956697145449),(1455,138549740404761),(1457,105564391079961),(1459,12885590041),(1460,4612194981816908103740),(1461,1139516821281816738),(1463,85770296369236),(1464,594278926303732231058777817224),(1465,98964435902516),(1466,10470006881),(1467,12101573076290661130248),(1470,76473745654672370307825840),(1471,1720442135448969310),(1472,77378373745324965554774164),(1473,37783101295548810861723686),(1474,36876296205328605363290134),(1476,1121530463808970977),(1477,1121523316177813670),(1478,77378373745327714468077713),(1479,77379554359460933263442077),(1480,73752924623199418436657316),(1481,56494725384528362084999568864028565510),(1482,3800484194429417340950),(1483,7121294490099581730973),(1487,4169428079254236872726),(1488,1139531116677685405),(1490,13134568226422340206677),(1491,1116978477884440661),(1492,131957435981998),(1498,4612194981816907989030),(1499,210015110225951),(1500,1121520015158804504),(1501,210015110283329),(1503,869283249036984348),(1504,1540340480276619286),(1510,869299194304921649),(1512,14020088513050473963580),(1517,31133566534276585739247638),(1518,3800484189481279455252),(1520,75564874335441879278280861),(1522,563016480854884414),(1523,103366240837765),(1524,563016480854827039),(1525,702645113142812696),(1526,981897982156111924),(1528,8855121781692070961176),(1530,8449478080004806123673),(1531,136347831435293),(1532,53198639737299335484866695),(1534,1135043453592969245),(1536,6235720156976914792583),(1537,131956831281236),(1538,1720443784515035223),(1539,16644472873),(1540,68725315903519),(1541,74960079226594356683014229),(1542,9076843046387410083975),(1543,77380587377131808972079252),(1544,1134993975838171159),(1545,136351522684969),(1546,98966247473193),(1547,9445818439364506919072),(1550,1135032458745126981),(1551,968373436358566035),(1553,15033098265),(1554,9150454357554480742416),(1557,210014103674911),(1558,1612350795918647366),(1559,981897982156210240),(1561,53199119357155448965939336),(1563,8892371081156141301896),(1564,13134550210374361849892),(1566,1711436585461653564),(1567,1603340298196131876),(1568,1139542110049312935),(1569,9335178535359663939772),(1570,869298644079050780),(1573,564568363958570214106283081752),(1576,14020088513049668231213),(1577,108312969494662),(1578,12101532540045589946385),(1581,210014103388219),(1583,2150187984959095415146879673450502),(1584,981902380337037398),(1585,6936791010669057196179),(1586,8264843990133075779605),(1589,1720437186371412047),(1590,14942340134597927993410),(1594,1130537659036631188),(1596,869294244891959444),(1597,136903626752024),(1598,9445818439364976574609),(1601,74357498236005667501834374),(1602,963857187447447575),(1603,13134644787616005505101),(1604,13577312605488242237457),(1605,6653437518339196800118881595719705),(1607,1098994319703179412),(1608,7674638256168252850309),(1609,1135039063399170237),(1610,1035947774888738918),(1611,136894969708568),(1612,981886983952621719),(1613,544997683829129248),(1614,12101532542245754421256),(1616,1585320401456799761),(1617,1157562001754292308),(1618,1139546507558756505),(1619,9002857884217955819673),(1625,76472859994752709356159124),(1626,25233924199),(1627,1153060609606951141),(1630,9150292209824074612856),(1631,9003096601389706879145),(1632,462801633109047799366691630839095225655302),(1633,13135149190774271000644),(1634,12101573076290526978065),(1635,27918278760),(1637,25233924209),(1638,9187564012436163182725),(1639,111225344855152483302244369),(1641,1720437186975481918),(1644,34156213156237184156024880),(1647,13577312605488242499632),(1648,1153058410181042407),(1649,1121527164602982497),(1650,73753367372096930460377261),(1652,1720435537305329726),(1653,1008926177124515936),(1654,36876406948852789460844624),(1656,1153058410180960485),(1658,1085493417432424617),(1659,74357461301979076927676551),(1663,272378244514564324466885181462),(1666,16644751457),(1668,1121523316177100897),(1669,604171565363247490315808981016),(1670,1044931881915957381),(1671,5192871331931180512407868379775136),(1672,32644834507279762436161544),(1673,13909394532861196697679),(1675,8560329705974398263431),(1676,70125224696536460587991193),(1678,58337681405932863178948768),(1682,1860055372158091314),(1683,1031423831812767891),(1688,604186074354943536044875022504),(1689,9003051565391419875492),(1692,188022327492615),(1695,117661570228361),(1696,1477290092405784656),(1697,13134550211474074664996),(1699,9076870068535266394247),(1700,107599010140684363212816420),(1703,1040457421158785193),(1704,1153058410180960425),(1708,6420241645857945133211),(1710,1012737713966424133435226759174),(1711,9335097462319832473769),(1712,16644833367),(1716,981897982155915292),(1718,9150301217023463555192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693879 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x180c04bc34d0f79 0x7f40fb85a3080b 0x1cc08589090d76 0x64007826f0fde) (w 0x14dc00e445f802a 0x23cc47f841311d2 0x6400780730aa2 0x9a222fc45f002a)) (q (w 0x1aec484845f080a 0x42c13787ef00e6 0x5400780190cce 0x42e15b88f280e7) (w 0xada137c35f06b6 0x4bc483435b861e 0x1dc43f8440580e6 0x133c042878f01e2))) (q (q (w 0x244c0fe81f909d2 0x7e600c8015001e 0x17940fc85050fdd 0x23fc34189210c3e) (w 0x540078073120e 0x142c44141f98032 0x241c20288eb03f2 0x3c00c87bf00e6)) (q (w 0x1a0c48341f9802a 0x180c55441fd80e6 0x1cc48381fd04d2 0x1ce33381f90d76) (w 0x192436e8a1d0ce1 0x2a1a0fcc61f0b9e 0xf340fd807304de 0x42c0078019002a)))) (q (q (q (w 0x150c47f41fd861e 0x3c0fe8921003a 0x242a0fec0150032 0x5400c800f00e6) (w 0x7ec0818c7884d3 0x9a4137c1f71106 0x1cc543881b03fa 0x1ce00a8019001e)) (q (w 0x1b1c0fec34b150d 0x7f628281fc84d3 0x1b6c53e83551045 0x20ac3f08a130e16) (w 0x2a1c2f686cd17ca 0x140c2a585090e56 0x1cc1e683ff07fa 0x35a456682690cce))) (q (q (w 0x7040d981bd147a 0x115422d81fd19d6 0xedc2748073089e 0x7f621b85908383) (w 0x191c3f885fd0b81 0xff4200870d19a6 0x326c543426980e6 0x704283850919d6)) (q (w 0x11542278349147a 0x152c0e0c07308b6 0x141c2ac8cea86ab 0xff422d8503159a) (w 0x13a41ff844f08aa 0xd2c3638836880b 0x28f41aa81c1080a 0x116c22a844f0692))))) (q (q (q (q (w 0x261453941c180e6 0xa9434583690502 0x3d45218b7f0cde 0x284c55585ed0c92) (w 0xa960e98bcc81eb 0x182414883591045 0x35a454386670f7a 0x1cc22a845b089e)) (q (w 0x2bdc52b815b1a3a 0x112c3b681c50162 0x191c32785c10b96 0x3d43f882a50cea) (w 0x14dc3f08d69074a 0x2d0429a85330a4e 0x1b3464d882b1066 0x6340e985ed0966))) (q (q (w 0x33ac2b78a870f82 0x1004283850909fa 0x30bc1fe83f10f76 0x113c22d84550382) (w 0x152c09883b100e6 0x13a41e18acc8163 0x2c627d80b081eb 0x2dfc34589850b91)) (q (w 0x7142ab85c8838b 0x337c33782810f02 0x20cc5558a131682 0xef41e086491056) (w 0x29643f886cd0966 0x1b246758a870f82 0x2c428185070a12 0xfc43dd866701ea)))) (q (q (q (w 0x116c22a83ff07fa 0xb5a058c073089e 0x3bc00440f580de 0xae4331400981ca) (w 0x203a072c5c70b82 0xa4605881c58686 0x2c440785051215 0x35a4622813c854b)) (q (w 0x234c3e0853710c6 0x33ac0e08c2f0786 0x116c2278455054a 0xd3440742d780e6) (w 0xb5c3de80b106ab 0xd6643187e085af 0x33ac0e08c2f0e2a 0x116c2278455054a))) (q (q (w 0x203c48582d700e6 0x14d43f040b18162 0x2c41488822854b 0xb0438a87e08163) (w 0xa46650882510c6 0x1f8c5098269012d 0x2c40e08c2f0522 0x33ac284880f0d8e)) (q (w 0x116c22784550a0a 0x203c04bc84b00e6 0x1154282856f0a12 0x4aa134c07308b6) (w 0x140c284880f012e 0x1b1c1ff83fd04d2 0xe3c375409780e6 0x2a141f74269873e)))))) (q (q (q (q (q (w 0x1c54373829187d2 0xc8c08481cd06b2 0x100435b826902d2 0x30bc35e86c707fe) (w 0x113c22d84550382 0x1c04152426980e6 0x113c22a8ceb0f82 0x9a4357807308b6)) (q (w 0x234c40783431046 0x25c2a58559080a 0x30bc363850519d6 0x113c22d84550382) (w 0x150c3e0409780e6 0xe7c1ce87e1003a 0x116c22a81c1185e 0x2a0200ec073089e))) (q (q (w 0x199c2e685e315e6 0x9a43618a8084d3 0x218c67542698bc6 0x1f8422d8455089e) (w 0x63409542a580e6 0x1f0428d853f11c6 0x101428182a50ae2 0xbcc32787f10d92)) (q (w 0x152c4158a130e12 0x1b741348be50d9a 0xfc43dd84010fc2 0x13a41ff83fd07f6) (w 0x1cc227845b08aa 0x4ae04b8a870162 0x9a604b8849150d 0x1f043df814f1749)))) (q (q (q (w 0xd3c50087bd1a9e 0x17042e686cd105a 0x1fc432386510d92 0x334c386868b0dc6) (w 0xff41f884010e16 0x2c4578885b07f6 0x9a46758097150e 0x1cc22d844f08aa)) (q (w 0x1aa42ef83be8163 0x1ef420286410d46 0x152c1a8834f147a 0x70461786670162) (w 0x1b0400e8097150e 0x116c22784550256 0x175c366401d80e6 0x25c54386c90fe2))) (q (q (w 0x2c600e884f154a 0x17342eb80e50fe1 0x11541fe84010cce 0x2a1c05886cd00e6) (w 0x744278aa5012e 0x7604b8a871036 0x1fc45408d4f0f79 0x116c2ec85e50bde)) (q (w 0x1cc227845507f6 0x2c62fe80e4812f 0xc3c3dd80850f81 0x115400e8c61012e) (w 0x25e039845b089e 0x187430f87911501 0x14d42858cea8257 0xd3451e87b30fc2))))) (q (q (q (q (w 0x743e080970f7a 0x1cc22d8455089e 0x9a62858a3c812f 0x33ac00e8c610222) (w 0x1cc22d844f08aa 0x87c32185a4854b 0x31842678172843f 0x116c2278455003a)) (q (w 0x2cca0b9c2a500e6 0x28341e885990632 0xa962048a491402 0xf42078c0f104d1) (w 0x33ac3fd80f11522 0x10242f285350402 0x2c605887bc81e3 0xff4200866701e2))) (q (q (w 0x1b1426780971046 0x1f840b987f10256 0x113c00e8c61001a 0x1cc22d83fb08aa) (w 0x1aec2fa8af281e3 0x5cc3f880f11502 0x341fd84010cce 0x113c22a801d18c2)) (q (w 0x2e42078c07308b6 0x1714675412b8512 0xe441f287210762 0x115400e8c6103ba) (w 0xe84039845b089e 0xd5c51e827504ce 0x87c2a18d690256 0x17d430187f10f7a)))) (q (q (q (w 0x100433386bb15e6 0x25c41184cf07f6 0x74630800d0fc2 0x1cc22d844f08aa) (w 0xd5c1348cea8257 0x318400687e10a6a 0x116c2278455003a 0x2c404b882300e6)) (q (w 0x1f4c54787f10d8a 0x1efc2f2861f054a 0x133c3f080f10256 0xff42008667001a) (w 0x113c22a801d18c2 0x25c411807308b6 0x1b5453940978f82 0x151429883830716))) (q (q (w 0x742db8c608163 0x1cc22d844f08aa 0x2f4200ec097150e 0x187c36e8d130162) (w 0x20ac509882d141a 0x317a04bc8331682 0x2d144c1847b0086 0x102429985270966)) (q (w 0x3c6081878a8163 0x1ee03d80750fdd 0x4ae03c807f0fdd 0x1b0435786f30649) (w 0x80603b8ab882e7 0x2ea10fc4290cb5 0x2042134c0c50922 0x2e5c09e42758e3e))))))) (q (q (q (q (q (q (w 0x2ce43a342d79456 0x83c05d89e70146 0xbe176802f006a 0x102a01acafd0ff5) (w 0x163443940a38392 0xbbc12c40bb8d76 0x37e07d80de841f 0xff207dcd0f091d)) (q (w 0x2b2a06ac03901aa 0x1ca433180371a7e 0xde24c86c501ca 0x7e60fc824308a5) (w 0xdec1d882c90de1 0x7e416183ef07da 0x25120fcc6dd0c3e 0x193c1bc4243810a))) (q (q (w 0xc5e18b8c2c8593 0x9e218cc347127d 0xd44044357857a 0x1f5201ac5cf0966) (w 0x221a1acc95709d2 0xd644a383490a12 0x28fc5a5803486d3 0x4f44668559035e)) (q (w 0x12cc29b88ab04ee 0x247c443894b12a6 0x24fc38a85090e6a 0x255c477894506d2) (w 0xd644a386c714ca 0x59c1a4893e806b 0x2534284888712ae 0x29941ac8947006a)))) (q (q (q (w 0x251c2848c14806b 0xd601a892306b2 0x2fb209ec1e118f9 0x252213bc4bb097e) (w 0x255c3ea80350a0a 0xd663028aa8806b 0x3a40fc855f07e5 0x254c55486031296)) (q (w 0x1c8401a894d06b2 0x34a1acc505128e 0x20c28c83050082 0x130c13b85bd0886) (w 0x1942d686530942 0x85c381870f0d0e 0xad41e1855f057a 0x23341f682670d2e))) (q (q (w 0x22ac52081e5171e 0x2d6442982ef0a86 0x1f5c39d89531296 0x21446585d90ba6) (w 0x23bc4468945099e 0x1b74390894d129e 0x251c2858887006a 0x9de55483590a0a)) (q (w 0x1a24343829706ad 0x9f4454429786da 0x251a1abc62309be 0x90e4a785050486) (w 0x2aac3ec81fd145d 0x7f62c4883b1082 0x17644a587491299 0x1de45c743598bca))))) (q (q (q (q (w 0x1b1434e883103ca 0x254c17782771712 0x1c8412185cd06b2 0x2522121c8ef1552) (w 0x90e01a824316e6 0x167c2d18471115d 0x90c4aa4277842e 0xd6629a80348487)) (q (w 0x17e436c869d0b15 0x197458243698d8a 0x2ce21c1cb390742 0x3921c5cb3d05c2) (w 0x1aec67843a1889a 0x37606e81f2877f 0xddc35b85230dd5 0xb845b5847e83e7))) (q (q (w 0x87e364821e86ef 0x1cda1f8c34b127d 0x254a1f9c06d00d2 0x195c40343fd8bda) (w 0x25121ffc2a30c5a 0x193c0a78591164e 0x1c3445f89410ca2 0xf0c38586e10d16)) (q (w 0x2554366882d1402 0x10162c789fb006a 0x102e4a2858f164d 0x16442ca828507fd) (w 0x22fc4a789410816 0x1c2c370868b0e1a 0x1b344168a010786 0x10144fd803512aa)))) (q (q (q (w 0xffc06d894487ff 0x28041e1870b0d16 0xd44aa86cd105a 0x57445543ff93f6) (w 0x156429b8525119a 0xdda0aec5770a96 0x6bc2bb43778e32 0x284c1ff44058ab2)) (q (w 0x1d6a1ffc6cd1056 0x15641ff440b889a 0x87e2f9821e87ff 0x1b8c49f83b90f01) (w 0x22ac3868707131a 0x202c22085370906 0xa8c31685570946 0x1bb4333894f1282))) (q (q (w 0xa1406d82a38c3a 0x284c5008c390b22 0x149c41a8afb1056 0x25542f386cd105a) (w 0x1c2a06dc6ed006a 0x11042b982858552 0x203407c8003084e 0x2cd43a587570f46)) (q (w 0x120c22040038e7e 0x3e62ab84a30e0e 0x401084270889 0x3e459a80030f46) (w 0x162429983d10a6e 0x149c06d868b0d22 0x13a44a78941164e 0x20b452486670faa)))))) (q (q (q (q (q (w 0x20d457d882b1426 0x25544a585e70d9a 0x822000c6ed006a 0x3e42e487751826) (w 0x16442cc80ef0d16 0x253c4a082a30f9e 0x2bec4158a131402 0x20b45248527106a)) (q (w 0x221c4a585e70d9a 0x2c9c376803512aa 0x15cc38340038a66 0x203403486590892) (w 0x1a2c07c874b01c6 0x1f3c404859101de 0x284c500894f1282 0x149c41a8afb1056))) (q (q (w 0x179c366882d1492 0x1bb401a89551296 0x326a010c533164e 0x15645f240db8ab2) (w 0x16342fb8d1681c7 0x8c07c84d081df 0x1a343488c390047 0x1f3c1e8898308d2)) (q (w 0x29245008a1315f6 0x1b34416882b106a 0x252c12185ed129e 0x24345394209964e) (w 0x16241ab84f9095e 0x24dc59a42a38c92 0xaa62a9865313de 0x2d421abc7f5102d)))) (q (q (q (w 0xa8c47843b98ab2 0x22c425982f310b6 0x25344a7894112a6 0x132423b42a395e2) (w 0x28045068b32886f 0x173c1ab86708887 0x17dc6af43578c92 0x187c26e444f8b1a)) (q (w 0x116e5008a490812 0x3de1b6828b01ed 0x2bc226848d0c89 0xaa2145c2dd11a2) (w 0x13cc20684d50092 0x1d84643859513de 0x21344278a0115ca 0x245420e85890aa6))) (q (q (w 0x10340c840498ba6 0x321c02384d50552 0x2aec4f7857909e6 0x154c20e80490ba6) (w 0x2bac572884d1402 0x13b42c4884f0ec2 0x213c3b080050b52 0x1260408672808f)) (q (w 0x1e3c0058079048d 0x1b143ac8a090d3a 0x24620c8c5fd0a12 0x24840fb8073075e) (w 0xaa63618ce4848f 0x246222fc01d0fd9 0x13643a7407380e6 0x3fc083845e88ef))))) (q (q (q (q (w 0x223c006889088fb 0x269c00689b488ff 0x11d423987908903 0x2ea413886ea88e7) (w 0xe7c38d861a88eb 0x8c4584448383b2 0x5540d688390b86 0x163436182150076)) (q (w 0x318c3e0448d8bf6 0x40c4fb8627159e 0xe1a0c6c18d0392 0xc2400e43878242) (w 0xc84361821d064a 0x2426983d0803b 0x1b43b787730e5a 0x56c0cf400980d2))) (q (q (w 0x9635c8024833f 0x1ca0b3c6b902cd 0x7dc06a446788ce 0x12661ad8ac081ab) (w 0x160a028c35b00a1 0xe6c2ef435b83b6 0x13560e986268987 0x1221c9c3c50725)) (q (w 0x1b0433440498c0a 0x13762f38c9c878b 0xa5a26fc60d0c5d 0x1c8c3d8429781ee) (w 0x11ae238846a89db 0x2ba075c5d901d5 0x1afc0d440af84ce 0x7f62e981fc8353)))) (q (q (q (w 0x52a04bc5e3012d 0x17744ed414b987e 0x19740ef883889f7 0x13f62c6848d0076) (w 0x146600f85e71129 0x29bc1cd80130df1 0x146c0298d0a8a37 0x85447a825904be)) (q (w 0x222428c8a6f0d86 0x2aa400f85cd1106 0x14663e283510696 0x25aa064c34b0191) (w 0x17742f6896509fa 0x85436188f30b9a 0x3400f80c90c1e 0x1b42064c34b1552))) (q (q (w 0xa5c25d80af1642 0x1c8c17783ed07de 0x119c0f4809f16ba 0x33d204fcaa90b9a) (w 0x1bda27ec2111a32 0x13f413c80af068a 0xa5c1b684bb097e 0x1c8c17783ed07de)) (q (w 0x2aa42e6846703d2 0xd141fe4297813e 0x8c452c4297852e 0x23d4590872304b2) (w 0x854537848f01f6 0x173423381e9052e 0x1464064809f1552 0x83a04fc01f09d2)))))))) (q (q (q (q (q (q (q (w 0xaa410a8a6f0026 0x17b44f540c98b1a 0x83e008845e81f7 0x1b0c6a78215063d) (w 0x156c14242978b1a 0x97a142c8130896 0x12342cf80310cf2 0x1b0c6a78215052e)) (q (w 0xa1218fc0c90b1a 0x1c7c504428590ea 0x46a25dc605091b 0x267225fc5590786) (w 0x164a27ec9ad001a 0x21043ec867704fa 0x9f634888431682 0x25b44ae809f12bd))) (q (q (w 0x3460489c48a33 0x146e0988b2d03d2 0x148e08f81251039 0x68424f82bd0cc1) (w 0x26da215c1290856 0x149628389a9013e 0x15162678a33151d 0x1546397850b1141)) (q (w 0x22822b7c5e500ad 0x17640ca45738686 0x24f42b883b513ca 0x26a428588a10aa2) (w 0xd0c4ab43b5936e 0x22842e989d10c9a 0x1e545c489db032a 0x142c45083b513d6)))) (q (q (q (w 0x24f42b889e51352 0x65628289b70aa2 0x11121dacc1d0891 0x652224cb5901a6) (w 0x28045234195825e 0xf0c47345519492 0x29bc47a82588af3 0x6fc43d4583842a)) (q (w 0x16563008582837f 0x27b22d2c34b12dd 0x7a2d6c195013e 0x27b22dbc9ed01f6) (w 0x13ec00f45c58696 0x32449445c993da 0xd141a78957127a 0x27b400f85cd0b92))) (q (q (w 0x16de2db85c512de 0x24f22e2c34f1279 0xd1c4b745c98bd6 0x17ae18989568bbf) (w 0x276a304c34d1141 0x25bc38f83bf0bc2 0x27ac2e489d1068e 0x24f42f7893d0b6e)) (q (w 0x10cc02f856c8b93 0x2ea424a80a9057a 0x1134005820480bf 0x2a62c680e51906) (w 0x15b62d685531389 0x105c265864719d1 0x27145028a1315de 0x15b42db85f90b5a))))) (q (q (q (q (w 0x338438f85de8adb 0x1b2c2f58a23127a 0x24f22efc9db0b6e 0x14dc342460d868e) (w 0x25bc1df850f0c2b 0x16b44e284e90c1a 0x186e2db89db0bd6 0x27144b786150c11)) (q (w 0x1ccc2f5893d0b5a 0x186e30d85df0b5a 0x2a447381d300bd 0x13a4306896f099a) (w 0x1b2c2f58a23099e 0x16342fa85df0d8a 0x16dc30d8ce30c8e 0x18242d689c513b6))) (q (q (w 0x40c5aa45df927a 0xd1c30a896e8c13 0x228449e85ad138a 0x2712306c5eb16be) (w 0xb0230ac5ad0c12 0x111c4f580cb0e3e 0x74c0a38065165e 0x18241a3896f088f)) (q (w 0x304420e824d0f52 0x16b44e28921021a 0x24f42ef82270b92 0x17ac2db8b5f1142) (w 0x15e44908446849b 0x1eb410e8154888f 0x27ac47385ff04ea 0xcb422387530b7a)))) (q (q (q (w 0x1724267841d0656 0x2d7c450893d044e 0x2d6430685eb0b6e 0x177c12689fd0fae) (w 0x18244b785ad138a 0x27142f58b5f1142 0x154c49e83470b5a 0x2d52126c5ad138a)) (q (w 0x1d4c4ed432b83ba 0x12cc2a980ce865b 0x162c32385ad138a 0x15c2fe8d510d3a) (w 0x271412685b713ca 0x1d4c4e244478b5a 0x8c412545798b5a 0xefc22381910586))) (q (q (w 0x1e744b7857913b6 0x271449089e500ae 0x16dc12688a10b5a 0x276c1df89d08497) (w 0x249a223c5d90bca 0x27f408c84850872 0x1f8c5248a0515de 0x27942a985770fca)) (q (w 0x16b44e284cf132a 0x16b44e284b30496 0x57e2db815f0497 0x106421c8d5d0509) (w 0x284c2998b3713de 0x1f943f18a49140a 0x154c26784b50aee 0x18dc0158448850b)))))) (q (q (q (q (q (w 0x276c3eb80c7083a 0xda4508806504e6 0xad415e88e706a6 0x14dc46283911456) (w 0x181426789210a4e 0xbbc1f7836d0762 0x1e744b78ac50b6e 0x9342d689c513ca)) (q (w 0x464026402b9142 0x12404e81ed044a 0x32c56c844b09ce 0x1284251843f087a) (w 0x133c4ca89e513ea 0x154c01585330a4e 0x27ac2db824d02be 0x16b44e288a10496))) (q (q (w 0x1363e98a490fae 0x107c20c84391981 0x27943e98a49009a 0x14cc29384cf132a) (w 0x92c4f5815f0056 0x37a015c5ad138a 0x64411987e102b2 0x33841df869f0d42)) (q (w 0x43460889db0cfa 0x231401589fd13de 0x271426785530a6e 0x16dc126815f0b5a) (w 0xae450824b13d6 0x27943ce832b12dd 0x2714015824d1142 0x454142404d8b5a)))) (q (q (q (w 0x21ec06588e709ea 0x7740ed81c912de 0x26544f28537118a 0xac02685ad138a) (w 0xe12015c8a10496 0x8044ed404d8b5a 0xbc02b87e10bb2 0x24844f280890ed2)) (q (w 0x1332017c24d05da 0x17944ed89d11a12 0x133c4f280570bb2 0x9342db85ad138a) (w 0x22415a83908113 0x97412f802f11ce 0xbe126892105da 0x66a044c7890309))) (q (q (w 0x39406e87ad093a 0x1aec13b803700be 0x27443628ce30b1a 0x15c2ec85e513b6) (w 0x13a449089e50112 0x9342db85ad138a 0x204017403793d6 0xdc47381b110f6)) (q (w 0x16b44e2824d034a 0x1ca4223402f93d6 0x27ac017896f0f3a 0x16dc12688a113ca) (w 0x12443d402f8b5a 0xe4447382b50362 0x25bc38f82ef0112 0x2714490802f067e))))) (q (q (q (q (w 0x934450830f0b5a 0x231401581a50b6e 0x15e44ed402b809a 0xac30285fd13d6) (w 0xae1a1824d0b6e 0x1934017c5d313a1 0x12ec38f86c513b6 0xac04285b7006a)) (q (w 0xa5a01bc9e5049a 0x276c4e8858d04ee 0x27ac2e685d90bca 0x16dc01a8a65006e) (w 0x2794126802b010a 0x21422385b6806f 0x27ac4f2824d0056 0x1262d680370e52))) (q (q (w 0x174c3f1856d13b5 0x27440e185770492 0x36443d80cb064e 0x9cc04080fd0612) (w 0x2141a483b71142 0x154c01b896f13ca 0x299412680350092 0x16b44e285b70056)) (q (w 0xd2430a88a0809b 0x25bc2db802b006a 0xbc4ed4037806e 0xbe0da88c7042a) (w 0xdc01781df16a9 0x29940428049009a 0x16dc126802b006a 0xae4f285ad138a)))) (q (q (q (w 0xbe092811f0fc1 0x3ec494831f09f5 0xe1a01ac9210b9a 0x1a6c63a403783a2) (w 0x13634f8c8e8093 0x9cc06580d90769 0x26a401a80650102 0x169429b8c44818f)) (q (w 0x141c4e283211352 0x32e4d4802b136e 0x3664d4832b0b49 0x3640a3831d018d) (w 0xac4db802f006a 0xbe06582131352 0xbe01785251389 0xbc01ac50913d9))) (q (q (w 0xbe4d4802b136e 0x40c46285070709 0x26a401589b7005e 0xac4db80350b8a) (w 0x11a4268402f9352 0x9443d3403587a2 0x2804509814a818f 0x32e15387e50fc6)) (q (w 0x2804315828715ad 0x90c18c40d9941a 0x3e206ecc070d96 0x253c1e880350d1a) (w 0x14a425440df8812 0x24fc28583a881f7 0x248a08ac6cb0486 0xd644a440dd81ba))))))) (q (q (q (q (q (q (w 0x15da08ac945022a 0x1a8437f41198946 0x32d43e38a8e8297 0x17046a0859c82bf) (w 0x191c45886c90b1a 0x61429988f0830b 0x25144a0858f0d7e 0x254c259895715e2)) (q (w 0x113c0bd877a836b 0x288435f86c90b1a 0x17b42f388fb0dee 0x255447785cd07fa) (w 0xfc20bdc957022a 0x14dc4558957131a 0x25544a489450a6a 0x98400141c3822a))) (q (q (w 0x18c400081310042 0x199c29a89570c3a 0x64a489450386 0x37c34580f9018d) (w 0x8ec004806d1136 0x284c4168a011492 0x20cc5a080b11056 0x10c4a7894109d2)) (q (w 0x254c2598b451306 0x1b3441a8afb0002 0x14d429b88ab02f6 0x4544aa894901ba) (w 0xffc4aa4003928a 0xdd41044009822a 0x216c62f40219292 0x48c010893f076e)))) (q (q (q (w 0x221c00488cd0392 0x260c03280430006 0x181c5938b450b52 0x13a44a0894f1296) (w 0x20ac50985270a66 0x5ec366883515f6 0x251429a85371156 0x12cc08a895501ba)) (q (w 0xe4a4800112a6 0x6e41e0828109bd 0x22c41518a43121a 0x163c2fb894d0163) (w 0x20b450085330006 0x2d044158a131556 0x22ac0bd86cd1066 0x3744a285350a6e))) (q (q (w 0x254c259811512aa 0x2c2001c9490002 0x12cc08a89550b52 0xa0466f40b192a6) (w 0x2bec30e84df030a 0x1b344198b41106a 0x254c259811512aa 0xef44ab86bf0b1e)) (q (w 0x10a45f640df8782 0x191c0c285c10c76 0x23345d080df0372 0x12cc41a8afb0786) (w 0x1b244ab86bf12a6 0x163c058894d0b1a 0x2aac50988331682 0x1b344168a011056))))) (q (q (q (q (w 0x61a06fc11512aa 0x58c69980d5034a 0x100c26c847702ba 0x11045f683990dce) (w 0x105c21482310026 0x18ec32385c10b86 0x37c42d81b511e2 0x1b24077858d089e)) (q (w 0x163c35f80b1129a 0x149c299894111de 0x2aac4168a0112ae 0x1fac57d882b1426) (w 0x1b344198b41106a 0x14d429b88ab02f6 0x4544aa80dd128a 0x252400089530966))) (q (q (w 0x16a462f40038006 0x25044a782a310b6 0x2c64a9811512aa 0x7343e281230041) (w 0x10c05883b7127e 0x244c188cd00ca 0xc4a58b27168a 0x2d0400089530966)) (q (w 0x28045558a1315f6 0x20b441588351066 0x149c455817b0d9a 0x251429a85370a66) (w 0x4544aa80dd09d2 0x2dcc4ab40019292 0x64a480010faa 0x141c4a2809f128d)))) (q (q (q (w 0x6000811512aa 0x1f12001c0530471 0x608a89550002 0x26378827f0ce1) (w 0x19bc33a82810ed5 0x10e365850c8043 0x2c618480fd02d1 0x1c5406ac497005d)) (q (w 0x26ac0f3890315ba 0x30c237809a81bb 0xe6c07b82bb12b6 0x14dc4cc409b9642) (w 0x40c45a89ab01bf 0xfbc1768aa881df 0x240c04d80ef0e42 0x1ec0f381050206))) (q (q (w 0x1c8406e407b81fa 0x240c0f3807b15ba 0xe7c38a83e880f7 0x22d42a189988137) (w 0x22d2077c10301bb 0x1c6c07340f78a86 0x3bc01786c1073e 0xbaa077c1e91206)) (q (w 0x161407cc37712ee 0x7a4360839f0fba 0xe7c36080f8822b 0x37c45a40f985de) (w 0x45407c89ab15a2 0x2a6206fc9030e32 0x37c01783cd0a7a 0x45652d81dd116a)))))) (q (q (q (q (q (w 0xbc08a839d01b9 0x37c06a40dd81be 0x35606e87231356 0x206ecb210001) (w 0xe7c000411594de 0x58e5a08cce82bb 0x279c590821b0641 0x17cc154417b878e)) (q (w 0xef41b541858b1a 0x26a20dac6e30606 0xf1c59c41b98a6e 0x27fc63589708387) (w 0xba44f3819e83a3 0xe2c515419f93e6 0x26dc01589a883b7 0xe7c07c83ee83db))) (q (q (w 0x8e62b18b0a8413 0x227211dc00d1349 0x126c0cc424386a2 0x27c4594199833a) (w 0x25a45394249916a 0x98601788a08497 0x1ee2139c6651355 0x1c5450442818a72)) (q (w 0x167c10e8d30850b 0x113457986430826 0x170413382350866 0x8d62c687310b86) (w 0x260a143c5f5052d 0x191c25985ef0eba 0x2d042fa858d0b16 0xa8e427885115d6)))) (q (q (q (w 0x258a154c1951389 0x259c4b5895f0ade 0xeac4fb81c085d3 0x298c60241c1879e) (w 0x22cc00688b485d7 0x213c57284f28633 0x1b142fc848c863b 0x320c22684f08657)) (q (w 0xd4e2c68ba90cc6 0x2a4217847d0039 0x1c018841086b3 0x1b1450482971a9e) (w 0xa1a003c5f50b1a 0x1b4c2fe858d04ee 0x142c22b8a088063 0xa1e2fe86c50002))) (q (q (w 0x77c133865d0515 0x269429e8a831166 0x13a435e86ed050e 0x223c285899b192e) (w 0x17f4362833f0002 0xa1c18f8030850f 0x282437683cd03f6 0xcfc00085fd0d8a)) (q (w 0x10ec2068220850f 0x17940a78ae10b22 0x10c457888bf13fe 0x284c575899d0b0e) (w 0x338c2c58a01140a 0x193c3f287e30fce 0x46c2bb86470ca2 0xedc25989a1000a))))) (q (q (q (q (w 0xeac0c642218aa6 0xa2e19f8000831b 0x6f446a8319031a 0x266c64b82210366) (w 0x166c2858509134a 0x17f4143888f1352 0x17c1d08204831b 0x1aec2c68ce304ee)) (q (w 0x92a0d9c5fd0d8a 0x9f40e842218a02 0x88441d8a131042 0x1944327858b0b0e) (w 0x14a429c82eb0c8e 0xbfc00284b30bca 0x74630f85530dba 0x1c7c4d281b3133a))) (q (q (w 0x77447f89a10112 0x142c4cd89990002 0x59c4d4888f0bfa 0x7420d9c18d12ba) (w 0x266c0b389a91342 0x42fe895d0a16 0x8865e08b8a83a3 0x7444d2871f0321)) (q (w 0xcf41128221133a 0x21544278b2915ca 0x23544fd81170786 0x26a44cc85530366) (w 0x2574285899b02ce 0x417f888f031a 0xb640a487c08323 0x77c3a289f70462)))) (q (q (q (w 0x64435e8103073a 0x257444785fd0a12 0x59c4d48b75031a 0x6344ae850b1336) (w 0x14d40f6418d911e 0x26aa0c8c18d02ce 0x74644881b38a16 0x9d41f7838303a9)) (q (w 0x146c4e0871f05de 0x119c0b386c50a16 0xfba110c18d0bfa 0x9d45f581e50706) (w 0x224c44e872105de 0x59c0c686c50442 0x2faa110c5fd08ce 0x302443f80910f12))) (q (q (w 0x119c0c688930e42 0x22445b40918bfa 0x179446c80570a86 0x119c42389bd1812) (w 0x2442858221031a 0x17c37a40898bfa 0x146c22688d901ca 0x163413b82051812)) (q (w 0x24428580890d76 0x7b436282210cce 0x6440e8818d02ce 0xcfc5dc40898bfa) (w 0x142c5c4889c8123 0x24400040e58d7a 0x1152048c08901ca 0x234466684930146))))))))) (q (q (q (q (q (q (q (q (w 0x9c3138231015e 0x150c45b89b10206 0x236436286bd0bfa 0x258419f80011812) (w 0x24444989c11356 0x24604481fb031a 0x6341df86191371 0x26ac4b08729137a)) (q (w 0x24433380890dda 0x224430c8894815f 0x282428580311132 0x6342fe86c50516) (w 0x2bc04886670dda 0x24604480af1772 0xaa400681b308fd 0x632048c18d0122))) (q (q (w 0x39604880af8a6a 0xf3c0c8c5370631 0x169a095c00d0256 0x9c65382310a3a) (w 0x4ac29b83190756 0x14dc0be8318804f 0x257c013828a8257 0x3940f686b9001a)) (q (w 0x244044818d0bfa 0x9c23f8a92804f 0x224a013c18d0122 0x1424044c505015e) (w 0x58461c4091804e 0x191c37f81ff0c3a 0x132c35585870ffa 0x70421782331a2e)))) (q (q (q (w 0x179429b887d0756 0x22842cd889d0966 0x1c44988950122 0x17f435e85090a0a) (w 0x2461458027031a 0x22240b380891141 0xa92044c0270122 0x179430f845b09c6)) (q (w 0x9c28480888123 0x14242828892804f 0x2be2a18c4a8113 0x9c1e6858f0626) (w 0x302402f88d881cb 0x9d411a80a90a36 0x26e435d858d0bea 0x1bb401386c501ca))) (q (q (w 0x2aa444980891356 0x9c554405f804e 0x9ca02fc05f1336 0x11fa044c50b0a12) (w 0xaa404488930a0a 0x3446a405f80be 0x187c204844281cb 0x6361a3896082fb)) (q (w 0x2aa4013892f00be 0x9c189405f804e 0x3429a824c8367 0x9c284895f12ba) (w 0x14d44ce41c180be 0x7ee30b8b7483a3 0x9c18986250001 0x7044d48715077e))))) (q (q (q (q (w 0x240c0ee84068443 0x1c5400681918322 0x17c11081ed0d72 0x125a110c1c10a12) (w 0x92e02f82358a12 0x7ea126c5351349 0x17c0e08221004e 0x7ec0d9800083f7)) (q (w 0x16c405f80708367 0x24ac4d282a31116 0x301424a805b08e6 0x303405482050a6a) (w 0x9d432383c90016 0x1aec2c685f519c6 0x9c362824b0366 0x704284805f0ae2))) (q (q (w 0x1d8a02dc2210dda 0x16c4474071891a 0x2fc0068a92817f 0x325a05fc05b00be) (w 0x2fc02f81b38a6a 0x1d8c38a86248383 0x2224450858f004e 0xd4a0e0c05b0382)) (q (w 0x7ee2fa86c50cbe 0x1b14231839d06b1 0xc42110c5f50d76 0x1bec31d86e50022) (w 0x1c541d281a903f6 0x16c44480270cd6 0x338c2fa858d0d76 0x2244444822100be)))) (q (q (q (w 0x2254013889d017e 0x223a05fc05b0382 0x2fc0d4c87d0a6e 0x1c202fc05b00be) (w 0x9c362805f0bf2 0x2ea02dc05b1112 0x5a4000405f810e 0x21e28484fc80e3)) (q (w 0x9e01382fb00b5 0x24ba02dc1111909 0x10bc26540bb869a 0x5a600b820e817f) (w 0x5a20e0cb4d004d 0x11ec22041698036 0x7ee40b87ab094a 0x11d437582710e61))) (q (q (w 0x81418484510f4a 0x1af4054858d08be 0xb3c013420f8d8a 0x17d42c6805e8443) (w 0x2574006895e80bf 0x9c0038b4c8497 0x161c4c442718002 0x9de1198d1704b6)) (q (w 0x9f601385050b69 0x9a143c349004d 0x2e24174428b8b6a 0x1af436285fd1412) (w 0x9c1438b630002 0x35241bd8b3a850f 0x1024500817d08b6 0xa1c14542a38bca)))))) (q (q (q (q (q (w 0x9c5b3827d04e2 0x2584282895e84e3 0x9c2fe80ba84fb 0xa2e6118026850f) (w 0x77c176820108f9 0x11f402084268403 0x804497897f1646 0x261c43787a303c2)) (q (w 0xa8c3d581fb198a 0x16a45048a270c3e 0x1af401380050d8a 0x10242c789bd079a) (w 0x270414585e51336 0x9c4000839d0656 0x132c02a845e8403 0xaec15e80c31922))) (q (q (w 0x322c56d83e50942 0x21bc3d181e105be 0x1eac0fd8cc5130e 0x804513861f0546) (w 0xe743a282871412 0x9c00286c50b52 0x10244de83cd0d7a 0x270414585e51336)) (q (w 0x80600082710656 0x2ea143c543144d 0x80445b82871aa2 0x9c41e686bd004e) (w 0xc8205dc99b0002 0xec02f859f1926 0x13dc217820f043a 0x17d400387150152)))) (q (q (q (w 0x2ec4dc86a70b1a 0x1b142d4828b1356 0x4138832b0d7a 0x1af46a88aa8800f) (w 0x1c00082710e42 0x17e29a88e6800f 0x7fc32381610b25 0x10bc2c387fd0996)) (q (w 0x27dc22f82331a2e 0x187c5ba839d0e8a 0x26744d484b30bca 0x14d400340a9934a) (w 0x2ee0b3800716aa 0x2a20b0c53513a1 0x4c428780310176 0x17f40b38d510ae2))) (q (q (w 0x435e80070656 0x2f8447a40bb804e 0x8060e689e707ca 0x12fc29a84b313d5) (w 0x191c100805f035e 0x1aac35984cb0986 0x117c1198d17085e 0x2ec1ce874513ee)) (q (w 0x4c428780310152 0x1cc0038571004e 0x35440b385fd0656 0xc611080010d7a) (w 0x17e00385710515 0x2572054c0310381 0xc405dc96f0a6a 0x1c05486c5123e))))) (q (q (q (q (w 0x100411980be82cf 0x59a05fc5fd0b16 0x143a0b3c0270692 0x117a0e0c47d1a2e) (w 0x34fc394842f079e 0x197c68685c704ba 0x7040ef82310566 0x3fc05f850e83bf)) (q (w 0x40138131020e 0x345a05fc0070ae2 0xeac28883250d66 0x1c35e853512de) (w 0x257405485fd0002 0x17e018805f12be 0x4c42c681df19c5 0x1c2b886bd004e))) (q (q (w 0x1b140008a090062 0x3fe0b380a90bfa 0x187c4b783ab0dfd 0x161c323816b0c3a) (w 0x70405f8a770d56 0x12cc2f2805f12ba 0x3fc1a4896b12c6 0x4c405485fd02ce)) (q (w 0x15c400086bd004e 0x1a02fc031000e 0x17c1a488ad0ebe 0x9c1a18031004e) (w 0x73438f81da800f 0x272c50a8c3c804f 0x17e1a188908063 0x2a600685430055)))) (q (q (q (w 0x12fa05fc39d0001 0x25cc00040ff8c92 0xfb434783e882cf 0x40e08180008383) (w 0x5fe0d1817f0341 0x19d20d1c3090001 0x23520edc6510f2e 0x23fc56385970906)) (q (w 0x1b2c68284e904e6 0x284c502801f09d2 0x123a0efc6cd1056 0xe9c00042018bee) (w 0x8361068000841f 0x2110c3230001 0xc940004271864e 0xa2e1c78000850f))) (q (q (w 0x2152c39b0001 0xc8400042bb8652 0x41e0838000859f 0x207ec0fd0001) (w 0x1af40004105820a 0xba6360800085bf 0x2175c6c30001 0xc1c00042138426)) (q (w 0xc1e1ca800085f7 0x2184c3970001 0x86c0004215842a 0x87610e80008437) (w 0x2111c30f0445 0x288c00043118756 0xc8653e8000863f 0x2191cac30001))))))) (q (q (q (q (q (q (w 0xc3c41343259612 0xca660b8000864f 0x2195cbe70001 0x2be400043539052) (w 0xda6605800086b3 0x21b5c7fd0001 0x303c000436d983e 0xdde693800086eb)) (q (w 0x21c1cc410001 0x6b400042c18582 0xe165c08000835b 0x21c3ca7b0001) (w 0x1524000438b8e02 0xe5624c8000871f 0x21cbc8670001 0x286c0004137826e))) (q (q (w 0xbde17b80008733 0x21cdc6170001 0x318c000439d97ea 0xe862c28000873f) (w 0x21d3ccb30001 0x20f400043018602 0xeae24380008753 0x2028c0510001)) (q (w 0xdf400043b588c6 0x5560aa800086fb 0x2016c02d0001 0x193400043bf8e8a) (w 0x5c60b880008793 0x21f8c48f0001 0xf3c00043fd994a 0xf161e28000879f)))) (q (q (q (w 0x201ec03d0001 0xc3c07643ff8986 0x5de187817681db 0x2187c85d0001) (w 0x13b40004403917a 0x3c60788000880f 0x2137c26f0001 0x120c000417382e6)) (q (w 0x3260648000881b 0x2208c4bb0001 0x11f40004297852e 0x7600e80008833) (w 0x220fc5830001 0x124000402f805e 0x13602680008093 0x21b9c3730001))) (q (q (w 0x98400040ef81de 0x826104800084c3 0x2214c48d0001 0x1ec00040df81be) (w 0x35606a800080f7 0x20bdc17b0001 0x3e4000409b8136 0x2c6058800081f3)) (q (w 0x20c2c1850001 0x4ac00044318b2a 0xa8e15180008257 0x2142c2850001) (w 0x1c4cf40018402 0x1ebc4da4201934e 0x2aa41a283a08867 0x7a41a8847e8873))))) (q (q (q (q (w 0xd44448443b8872 0x2fc2a18248887b 0x20b415189ad035a 0x3544d980ef1996) (w 0x2aa41a883451122 0x3be21d81ed1332 0x10f44d9834501a9 0x3446b40d5925a)) (q (w 0x344d7443b91aa 0xc1c15d443d8402 0xd2c4b142bb85f6 0x10fe1a88742860f) (w 0x804221c351111d 0x111c54b8438888f 0x10e61e682010ae2 0x89432380ed0d01))) (q (q (w 0x45c5ed40ed99fe 0x11261a68c7a888f 0x13a42088343192d 0x1124495444d8d8e) (w 0x1c645334449889a 0x34015444d82ba 0x113e1a8896c8057 0x9162ac83c30489)) (q (w 0xaa124c2491185 0xe6c46144559812 0x21e46128c3288af 0x15ec281426b84d6) (w 0x7041d18b3c88b7 0x316c15541c18e32 0x12942568a13141e 0x5ac3f982c7059a)))) (q (q (q (w 0x1624204880906ae 0x26d2155c6490ba6 0x8d44d542c78a16 0x22d211ac9b5058e) (w 0x247c19f83fd0a6e 0xb364da82c71356 0xedc46b8b250195 0xc044d681c90b9e)) (q (w 0xb408181ff042a 0x14dc09588b510da 0x26bc16389ab12ea 0xb344d989b5000e) (w 0x8d44db895f067e 0x32e4da8131192e 0x7741c883d71589 0x64464b412b85de))) (q (q (w 0x8d44db80250e2a 0x26d416389ab0262 0x8d44db40258196 0x24b41a080de8197) (w 0xb4c14a4191804a 0x8d62ed86490972 0x8d44d981911475 0x9449682c71356)) (q (w 0x6464da8007135e 0x64443681e715bd 0x26ac2ac80250786 0x22d20c8c9b7058e) (w 0x6440ee82358a7a 0x9456f82c71356 0xb1e0128b2a8323 0x64446b81d312be)))))) (q (q (q (q (q (w 0xc4408182868323 0xabc17c8278859b 0x57403d83ef06a6 0xe5438a809b01be) (w 0x257c0c880251206 0x2b5203dc9b5058e 0x1ec0654025804a 0x1ee1a58025804a)) (q (w 0x257c01280ef0085 0x26d204dc07b0087 0x76420340cb86a2 0x6460df88a081bf) (w 0x1e620dfcc93059d 0x41c0c542c7896a 0x129433741078116 0x1d4092814685f3))) (q (q (w 0x76c14f826c80eb 0x20ac5098aab0c92 0x350a0edc8331682 0x330c37f426d83fe) (w 0x3ba14fc6db0d16 0xf2c1f340ef801a 0xe56282889e8723 0x12021d1c34508fe)) (q (w 0xd141d185070112 0x273a1d1c3430ae2 0x1c64a43d78a0a 0x1df44e44407906e) (w 0xe561a1839488c7 0x1461d180511551 0xed2075c4b701d5 0x26941a884810c0a)))) (q (q (q (w 0x7ac43587db01d6 0x4441a681390742 0x223c1d189990872 0xfc447b40eb80a2) (w 0xed62f881390b9a 0x3ac2828351134d 0x26d2075c051111e 0x57414340d581aa)) (q (w 0x10e60d183f185d2 0x1342237c213059d 0x19c0358461094e 0x2a4426e844107a2) (w 0x10242cc87fb15f6 0xd4444c8857112a 0x43c20481a680cf 0x230c472860b139e))) (q (q (w 0x173420b8067113e 0x2c6c068825d0a06 0xf4041810903fe 0xffc0b3822111ea) (w 0x1ab435786e70c3a 0xf1407082410d46 0x15f41d483870dfa 0xe840f281eb03b2)) (q (w 0x57438d83cd0216 0x3ac1d1850505d2 0x2aa201ecaa900a2 0x3bc240871b0792) (w 0x19e01e80eb0746 0x7fc436806f034d 0x1abc1d0822103d6 0x10242e986fb0272))))) (q (q (q (q (w 0xc6403384fd069a 0x103418a843b00b6 0x240c2408007135e 0x3401e847f01de) (w 0x574174805101d6 0x92a01ec71b0746 0x11fa02dc03d0692 0x120202dc05b0a16)) (q (w 0xf402d824b0696 0x19e1a4889080b7 0x3401e834b12b9 0x20e0fa8c2c80d7) (w 0x2022068c5350055 0x2fc40f840ef8ba6 0x107a085c89d10ae 0x4e2fb81150026))) (q (q (w 0x23120f8c5f70646 0x295a0dccb750372 0x6660e4819915ee 0x726435800d10d9) (w 0x19e365802500cd 0x94448803d0f95 0x1b2c012850f0d96 0x906531870883eb)) (q (w 0x111202fc02500bd 0xd3c4e1404b8096 0xe8604c89c2862b 0x26212fc25f0271) (w 0xe8e082815d08de 0xb3c237821d015d 0x2be08283cd0262 0x2bc1e2c0bf03a9)))) (q (q (q (w 0x14244e183a3005e 0x26c283809b1336 0x4e406487be815f 0x17742f885e70fe2) (w 0x26e2064c45f0b9a 0x17c42f3813906ee 0x23641b681d486ef 0x1b344158a1313f6)) (q (w 0x1c641ba43a386ee 0xbac2c681f28793 0x140c20b84dd1372 0xe740ea41f38d92) (w 0x103605f82ce873b 0x150c6a188b703fe 0x26ec1ce89b90812 0x20d45008afb03e6))) (q (q (w 0xe8c366854b105a 0x68c48383c9005e 0x51c032838f09b6 0xfc439280fd06ee) (w 0xe1436580fd0346 0x3f41c7899b0a46 0x26c0578507103a 0x68c1f8802f078a)) (q (w 0x141c4cd881d01fa 0x2efa0f9c09b015e 0xbc4cd81f30a86 0x207407e81a307e2) (w 0x2be04d80af0a0e 0x141c05785091385 0x8cc04c40af8136 0x28044168cb483e7)))))))) (q (q (q (q (q (q (w 0x26e21bbc4091a86 0x179c4dd81390002 0xdda1c7c5dd0be2 0xdde16781ff0bba) (w 0xe764dc82150131 0xba1bbc2cf06ee 0xf260ae83a38a86 0x270c5df89bb06ee)) (q (w 0xf245df43778a12 0x1a7435982868793 0x172c15f80ac883f 0x107c0f98063085a) (w 0x10bc0f381d30792 0x5040a283770d92 0x266c28489c3024a 0xba056c09b015e))) (q (q (w 0x5160ae80bf03aa 0x51c0f9c0790131 0xba41d142bf9386 0x884129827686ef) (w 0x23d44dc82fb0812 0x7cc1bb83a10002 0xf94366882d1402 0x22dc4e18015071e)) (q (w 0x266c28482bf0206 0x94e4cd8145024a 0x188c310852f0acd 0x12dc3e888b70cea) (w 0x45443781031372 0xbb40a389c106ca 0x4e403c82ef11ea 0x1b344198b41069e)))) (q (q (q (w 0x17740a283e50586 0x5400282531376 0x266c28489c3024a 0x884204826c84a7) (w 0x9b608a82fb1372 0x116401781c11381 0x140c2a583cb13f2 0x100c35a822500c2)) (q (w 0x9e410683ff05ee 0x28045558a1304da 0x1b341bb882d1056 0x1e40a38103116e) (w 0x270c1d88125002a 0x270c04c85a90a12 0x142418a41c18a12 0x172c216888a84db))) (q (q (w 0x8cc61b836b04ae 0x7fc2a88cc684ef 0x51c4dc80e104ee 0x9b409c80790002) (w 0x7044dd86c9085e 0x270c1c78253024a 0x4e20e0c99b0a12 0x15441ce426d842a)) (q (w 0x7fc0f9814701c2 0x7cc59f809883e7 0x70415786cd105a 0x270c1c78253024a) (w 0x2bc056899b0a12 0x2b64cd81450136 0x2be39182e107dd 0x2b604d85070159))))) (q (q (q (q (w 0x10320a2c1b7121d 0x68c13841c18206 0xec407141f381fa 0x94e0e982f481c7) (w 0x72104c7190411 0x3f421c407580ea 0x87610e837284ef 0xeaa0a0c1410751)) (q (w 0x9be098826f0206 0xadc38c81410411 0x235407183e48283 0x2fc0ee826f076a) (w 0x50401781b90a6a 0x38e056809905de 0x5060ee8385026d 0x1c940dc8103017e))) (q (q (w 0x40c180426f8ae2 0x117c0928c00855f 0xade13b815d08de 0x269445983b911a9) (w 0xf4400088b8857f 0x284c66989ff1176 0x20ac2ac83c31492 0x1b3446088a3105a)) (q (w 0x60ae82bf0a6e 0xafc00085370dbd 0x260c14f80228003 0x2924204855107a2) (w 0x54c11040239402 0xba408a821511ea 0x14cc011411582ba 0x8e45988c11172)))) (q (q (q (w 0xc8c12b82330c0d 0x1e4039885f041a 0x19dc1b2887082a7 0x54c16188f519be) (w 0x14ac4d2899d0966 0x2d0422e80230a6e 0x20d44198a1315f6 0x2d74366882d1056)) (q (w 0x117c0208001022a 0xabc15b80e1020a 0x5741748073000a 0x6365826f04ee) (w 0x14dc46080db14a5 0x74c0ee81a5057e 0x26c04c80e30002 0x7741574001815a))) (q (q (w 0x14244d385371186 0x8c284826e8047 0x8e05680010136 0xba06dc6c70821) (w 0x77410480e38a6a 0x109406d89a7123a 0x26c01180db134e 0x1092011c0ad0002)) (q (w 0xf3438880f915a2 0x147c0c140db923a 0xbec02a85030816 0x1d40a3821b0d6a) (w 0x40c0e083fd059a 0xbac2b885371186 0x87413b8a87024a 0x4fc4d380db13d2)))))) (q (q (q (q (w 0x42124075934e 0x310c2b440db815a 0xdd40b9804f0342 0x36c081817b04a6) (w 0x2a1c092807503a6 0xbac48e80ad04ee 0x26c4d389cf043a 0xbec54240758002)) (q (w 0x269a06dc3ef07d2 0x14d44d340e381c6 0x2b403a80e2822b 0x14f446140758002) (w 0x1d40ae802f017e 0x2a1a03ac001015a 0x115a071c11f024a 0x1d42c789a70a6e))) (q (q (w 0x14240118001015a 0x8e6b080018136 0x1d634d86af050d 0x7a056c1b91335) (w 0x2352056c0ad16ba 0x2b2208fc99b0aaa 0xf0c08b81ab0966 0x9cc072823b1166)) (q (w 0x266a092c00109d2 0x54e100813f8ea6 0xbc000802b0249 0x270429e88c0824b) (w 0x157c07489ba82e7 0x2dd44e188d9000e 0x5ce09281730002 0x409286ed015a)))) (q (q (q (w 0x2b40d68098815b 0x1b5c0a4409982e6 0x5c447a845f15b6 0x77416781f708de) (w 0xbec05882df0282 0x5bc09b40ad80e2 0x87436b820508a2 0x2c417d80ad0736)) (q (w 0x107c39282df00e2 0x1432056c0990282 0x2640a080ad0e2a 0x235204cc00109d2) (w 0x27c1da80ad97d2 0x49621989a68163 0x2c600084e90162 0x7dc1d3802f0a16))) (q (w 0x26604c81e9059e 0xe9c01780710161 0x2c60f482cf03ee 0x117c47a81a302c9) (w 0x11bc26a89e710be 0xb3c0fb8075041a 0x1378132 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,106113140441140),(1,126455515504777),(2,67),(3,2040039),(4,7708226811039982178460666365280301),(6,16979255381),(8,119860593524869),(9,69823915560819891239141428),(11,119860593524871),(13,119860593524883),(14,8449455543861774262324),(15,66527433515093),(16,500914421684389411279827512961182669799440),(17,1117015865843458100),(18,117658012811350),(19,9187564022331298013341),(20,567635518703615654761033194116099912826885),(21,8322211925),(22,1139500876215558196),(23,138548733771828),(24,4612194981816908365884),(25,61662153550824910076723344),(26,6896289168210393001981406527668228),(27,716156463324733575),(29,9003056068993060470933),(30,16980385985),(31,9335137994716478775460),(33,117658012532800),(35,14130768967046565470295),(36,137999716352052),(37,12101532524100725047303),(38,116009483796532),(40,139103321989273),(43,9482387620504831451221),(45,16980386006),(46,74357830281905344559308966),(47,117655797940277),(51,136903559659585),(53,139103321399383),(56,1121499673254854708),(57,1966243),(58,138001326964788),(61,117658012532801),(65,4501514517374651056198),(66,6235476935654773530676),(67,1139547610224468068),(68,139104932274272),(72,15385147569556373020725),(75,933444573017660715312148398109),(76,72542670466853804002410548),(77,14362550358),(79,123703179010133),(81,999886538988003475),(84,5839167517),(85,15090976935049859096580),(86,5829734143773073137748),(87,8892344059559652221088),(88,557131355285995028882436292660),(89,9445872502350774812829),(90,702645111263764504),(91,9335174030108284944436),(92,60479716868155),(93,138551350796352),(94,6862963503626974257287),(95,106115556941876),(99,2069018730951779147328130038013958),(100,58336057849230306824757300),(101,136353803845657),(102,10404368998033204142103),(103,279807698175895012607363776544),(104,6510272597),(105,32039855016569794759639046),(106,9150548936990583865384),(107,5192923329946302326441720996429969),(108,15385147564608570802221),(109,77378373745323866378731572),(110,869298643609600052),(111,8892344059557907259444),(113,9150553418602596302968),(114,139098824826910),(115,77380587606821988782588064),(116,62129319952471),(117,139103321989204),(118,1569455792651019991569423513249638953937425223349872943126),(119,1603340847884836949),(120,8301741982433502363700),(121,136352327729177),(122,752686888506613150203798298633),(123,963856090553565269),(124,9335137974921981083700),(125,123315045795675641727295554),(126,84122639949876),(127,4169428084751660744735),(129,86321931657268),(130,84122639835188),(131,6936696433976565342260),(133,7464520991307166001646817167876120),(137,74357793388417197140197542),(138,136347831435361),(140,1585320401457242144),(141,4058720597062372016160),(142,1080990367291875392),(143,1008893184325640276),(146,136353804435576),(147,9150553421901131186296),(149,42540407629094653199544186889049448601),(150,16644243543),(151,1843241),(153,1720443784716410919),(155,72542670466859851316363316),(156,1376296),(158,9445818439364976550033),(159,1008868445850886228),(162,15436374040),(165,1139548160517439667),(166,7121298999746992775313),(167,279807395833728110513388732462),(169,1008872294812672084),(170,1112516666678607924),(174,139101174472756),(175,544992185599803414),(176,1135032457134612565),(177,128452537784660949041807377),(179,1098981675117879348),(180,131956026753228),(181,279807698323500494243930701892),(182,136349643374645),(186,1117024664285020265),(187,9334737104521325355032),(190,126035128889807458127224892),(191,67102393467518591308046478),(194,1085494519158644788),(198,123158187999273),(200,9297843639466133823521),(201,126454038577217),(202,138555177050236),(204,470467693448185180483509993616),(207,4503172830366779974592985813885070),(209,12013690932),(211,17282012679044234912215606724978196488),(212,85772108308504),(217,1121465033202253848),(218,229252201406490),(219,10939588632),(220,16912711777),(223,76171182140342291471171636),(225,7121303503895436451997),(226,684627416702812213),(228,139102583390224),(232,125352714993761),(234,1008892086827352149),(237,13909353995516412297263),(239,9335092938921948807255),(246,16913186940),(247,36876406926329292692013126),(248,69823915560818241501724724),(249,1098968479300739124),(250,139104932773974),(252,77378373619193386508279909),(253,15348200035464847679556),(254,14056914439506230026321),(256,8053899348),(257,1603336999258103813),(260,9335137974920974434356),(261,10773348927599370633253),(262,95119098552372),(263,103915459944500),(265,92919806599220),(266,125905424130100),(268,105563317338165),(270,1031427679029600308),(271,1085494519158989007),(272,1098981675118133300),(273,1026915284114505781),(277,1612349146718330887),(278,10847144907794660253702),(282,963856090553655382),(283,12101532540045590077457),(284,9224385467181551575197),(286,4612194981816908365865),(287,886464203846024866999950450725),(288,36876406957862187805835326),(289,131951596871792),(290,4169428086951824900127),(291,127008962273404),(292,1117016417008582684),(293,139102583783488),(294,131949784858721),(295,14020088513049668362285),(296,15089819494548301324294),(297,7932969233844632977544),(298,123155772317781),(303,1044931881580167208),(304,138546787024920),(306,1751958533056086060),(308,7637744768020833730696),(309,5030515478852723785504544193970192),(310,125905154768936),(312,1098976176620339252),(313,139103255052384),(314,1121531563320582337),(316,102266259734690),(318,1121501866774675520),(320,37783027504065617592795180),(322,9335174032859749425204),(325,106115557187636),(327,9445746381770133381279),(328,9445602263833949544608),(330,34156213156235533949059120),(331,8560329707620578394164),(332,131957302001805),(335,881489781532139233350628712516),(336,1139544861982810300),(337,15385147569556373020724),(338,106115557072948),(339,1585329197751197713),(340,138555176222816),(341,2292179712301459104022570941816894),(342,126455716831366),(346,1153027619224346784),(349,9002853371271070253108),(352,9445602249538486280244),(355,1585320401457127441),(356,2535581008456939885827375738765356),(358,9335151477473183735860),(359,103365100077108),(360,633893309312749000191349375135),(363,9445602253386978418845),(367,16712114228),(372,16980549684),(373,16443547700),(377,1720443784716410942),(379,135802303840308),(380,13577312605488510992463),(381,12550823988),(387,125357211459684),(388,139100906020916),(390,1099005867796832419),(391,9445746381769193807924),(392,139100905775156),(393,1376309),(395,4612194981816908169281),(396,139102583488540),(397,9335137996365948010660),(398,1724930340168450070),(399,134698496884788),(400,1153060609606262836),(402,851275997957562420),(403,12013756469),(404,9445818439363969941556),(405,103363288014900),(406,9298194909241214246999),(413,9003096605238333579428),(425,1153060604707446836),(426,684627416702812201),(427,4169450606049742061616),(428,1139514621251829812),(429,846763051877277829),(435,32644834507279763107266628),(436,74959046190898635963277364),(437,124807187562548),(438,968361341596360756),(439,74357129229057803783684231),(444,309517049491862665987245850668),(446,6420205617060791918644),(449,1139542110049198132),(451,1153060609606557748),(453,1139548161389895732),(454,262462633392378466706752110620),(456,9445602263833278521502),(457,9334921798841399500947),(458,1013428123859877941),(459,689132665597231156),(460,135802303709236),(463,6936691930377273630772),(465,1134991224441569309),(471,1139543212379906212),(473,125354526933057),(477,34156213174254881670037540),(479,1098981673708707892),(482,67706967192880741163376692),(485,12819210398),(487,139098758209588),(488,1531279404348096532),(491,1026944424527986788),(492,4169428079251954999304),(493,11275280409),(504,1139516820543406132),(505,1787965337627672585),(507,1860043277261791294),(508,1080949679992873045),(509,887298196832829572),(512,124804368744580),(514,1585320400517324825),(515,981897982155620454),(519,115461750924706447285403742),(520,9187586566719794389044),(521,13691822212),(522,15302434948),(524,1080950232232017972),(528,563016481257619550),(530,1116978477548707925),(531,12027736550504854511622),(532,9187586566722411831348),(533,39881505377466680951602715807198593159),(536,72846230109854814707138612),(537,1117010365936238677),(538,126457663250566),(539,72544257048999571018088588),(542,1139537163924209766),(543,12886147193),(545,10201538644),(547,3800484196078684782623),(548,1121528812796387412),(549,15053020595190753755202),(550,1139543212245393460),(551,136352327270425),(553,4612194981816908103728),(554,5839167519),(557,77682560721752317327098006),(559,131951194325124),(561,1603406818850963541),(563,127556302217379),(565,72846340956972236466946222),(576,139104865665144),(578,227056735150159),(580,77380587377125211902304409),(581,129661352860747545828704270),(597,12101532542246559785030),(599,111225344864159682825822285),(600,111225344864161882050240529),(607,495449290693672991),(611,126457663250599),(612,131956429430928),(616,32039670540121858879045636),(619,76470978287233507569860753),(626,864771401797632121),(629,108202919607636519708975187),(631,123158187999285),(636,13208377720715449483311),(638,139103523487844),(649,9150598490336890331256),(652,1117016417008877632),(653,7121168376110976262229),(656,309519165997544756919495245870),(674,3800421139085556629524),(675,210014909087809),(678,9003042556540749717573),(680,15385052987366054330388),(692,9150589481488032718968),(697,138548666662965),(703,4501501007125659033647),(720,1062977070777794724),(729,15237479035876493942825),(730,123158187999257),(732,1720443783642538049),(733,3800484190580992409622),(734,3210102802481169088543),(735,13208364209916567281702),(744,8486529200182671515712),(773,1116971880478351369),(775,1026926276277772352),(776,86871619854359),(777,1612345298226176041),(788,123155503644725),(817,131957436039342),(821,138548666441752),(822,126035018141776923609833493),(831,132506789388513),(871,1135012665723887680),(874,115465993126336620609208367),(884,74357940935341591244529842),(894,140754468831420),(924,129660319644891343849947155),(925,3514711),(926,26297162157932335048474646),(928,194071990353982),(929,105563317805080),(933,14499618272979467206722),(934,3350797),(936,8855473088854506528832),(937,62129319977047),(938,14942340130748496445506),(944,3449191),(946,3350811),(950,3350817),(955,3252519),(959,1819512527466643500),(962,123615026459538941398024208),(963,83569326497816),(969,3252537),(975,9039760383413524357277),(976,131951596798005),(977,3252551),(983,1116979577060253781),(986,1616859343012642866),(987,1896082519909613618),(991,1026900988382969956),(992,80273342496852),(993,864771401797632064),(996,3449173),(997,117660629778457),(998,544992186069606422),(1008,1134987379439861884),(1013,3514721),(1015,963850593599782998),(1016,1035908187637710950),(1019,77379554359460933129224351),(1020,3481957),(1024,1080947483116970008),(1025,3481959),(1031,684627416702812184),(1036,4612194981816908308545),(1038,1008886589873487968),(1047,16644571177),(1051,1117012568181407864),(1055,37783101282029213336199197),(1058,1121521666641133592),(1071,58337607564905675761115289),(1072,4169428079254438199318),(1073,657599221734547553),(1074,7896071221203576725568),(1076,13577366650332836798481),(1088,139104932995301),(1090,77379554359468629844836509),(1106,188023401308247),(1108,13134590746619634556964),(1119,25636356155),(1136,13691822217),(1142,1612350795918647337),(1144,500916249433740747871160036878566971506754),(1146,869296994543542434),(1147,125352446599252),(1158,25636487227),(1160,72544293960492768682025108),(1162,4612181471567916310615),(1167,1139547611433148585),(1208,32039854985043497655459884),(1217,12101573076292473487368),(1218,1612350795918622799),(1219,14610384314611207356482),(1222,1139543212715155613),(1223,77380587606819239265419426),(1253,1720443784716410974),(1267,869299742987010207),(1276,210015110283326),(1277,210015110283295),(1278,1540282755446382614),(1280,3416421),(1281,1878068121400131637),(1285,76473561164678446676459677),(1286,3416445),(1287,1720442135448969278),(1288,188022327517215),(1289,3383679),(1295,945894392933638166542572634174),(1301,9445602257235269116061),(1306,9150310206077084893214),(1316,3416405),(1317,210015110414430),(1319,13577312605488242360365),(1322,4612194981816908087334),(1324,131956831363177),(1326,67101249760377172994998414),(1328,1139548161054310509),(1337,262470492037476332793191841836),(1339,1026926273861558336),(1345,689132662241525788),(1347,1116972980930379896),(1351,1540287703248683030),(1352,3514709),(1355,725163659089313856),(1357,8892375584755768656008),(1358,33551491928950896100589612),(1364,1843368),(1365,3383655),(1366,2941285),(1373,1612345298226176038),(1374,72846562326919316090921136),(1384,9445872482559699689625),(1385,37783433377473435774976036),(1387,208915598770236),(1394,3449175),(1397,3449161),(1398,31435650401713008196976648),(1405,3514697),(1408,15033630807),(1410,633901471333153050184327233708),(1415,37783101313563761341874224),(1428,3547447),(1430,869283245211238424),(1432,1585320401456848913),(1434,14610298737421724516418),(1436,869298643609600157),(1440,3481969),(1442,12101573074642400837702),(1451,1139547611433074881),(1452,3481929),(1453,864776896872357952),(1454,131956697145449),(1459,12885590041),(1460,4612194981816908103740),(1463,85770296369236),(1464,594278926303732231058777817224),(1466,10470006881),(1467,12101573076290661130248),(1470,76473745654672370307825840),(1471,1720442135448969310),(1473,37783101295548810861723686),(1474,36876296205328605363290134),(1478,77378373745327714468077713),(1479,77379554359460933263442077),(1481,56494725384528362084999568864028565510),(1482,3800484194429417340950),(1487,4169428079254236872726),(1488,1139531116677685405),(1491,1116978477884440661),(1498,4612194981816907989030),(1499,210015110225951),(1500,1121520015158804504),(1501,210015110283329),(1510,869299194304921649),(1518,3800484189481279455252),(1522,563016480854884414),(1524,563016480854827039),(1525,702645113142812696),(1531,136347831435293),(1532,53198639737299335484866695),(1534,1135043453592969245),(1537,131956831281236),(1557,210014103674911),(1564,13134550210374361849892),(1566,1711436585461653564),(1576,14020088513049668231213),(1577,108312969494662),(1578,12101532540045589946385),(1581,210014103388219),(1586,8264843990133075779605),(1590,14942340134597927993410),(1604,13577312605488242237457),(1612,981886983952621719),(1617,1157562001754292308),(1627,1153060609606951141),(1630,9150292209824074612856),(1631,9003096601389706879145),(1634,12101573076290526978065),(1635,27918278760),(1637,25233924209),(1644,34156213156237184156024880),(1654,36876406948852789460844624),(1659,74357461301979076927676551),(1663,272378244514564324466885181462),(1672,32644834507279762436161544),(1682,1860055372158091314),(1692,188022327492615),(1697,13134550211474074664996),(1699,9076870068535266394247),(1708,6420241645857945133211),(1712,16644833367),(1718,9150301217023463555192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2693879 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4dc0388aa90045 0x52609b8aa88283 0x26ea0b2c0d11371 0x280430f85351152) (w 0x5bc06889c082df 0x5be4fe87d302ca 0x26920b8c7530401 0x26ea0a9c6cb02a6)) (q (w 0x5940b785530b76 0x8741958147021a 0xa4438a802f03fe 0x5040a9800705f6) (w 0x52404c802303a6 0xf620b2c001059e 0x27044dd886f05a6 0xdc0a380650a6a))) (q (q (w 0x54c0b2845f0242 0x8c0038715005e 0xbec0d182910292 0x74c09b81390282) (w 0xde16780010132 0x36a04cc8f717d1 0x13a428680710e3e 0x1c601b82cf0002)) (q (w 0x10f40728227088d 0x1c27480870112 0x2a5a043c1390d96 0x9d404381b90a36) (w 0x7740e980230822 0xe6400083cd00e2 0xbec0584023806e 0x7a439180df0522)))) (q (q (q (w 0xb3c0fb80370046 0x13a404f84328047 0x26942f68be8806f 0x1c601b89a711aa) (w 0x4c2908c031219 0x12144ce853115ae 0x20ac04b8a0d1426 0x26844d28ccb105a)) (q (w 0x2762043c073134e 0x2140ba85d90026 0x21c04f89e113d2 0x1cc06e829d0492) (w 0x13a400287230e42 0xa9405f837b0002 0x2aa4011815d005e 0xdc48e82d08027))) (q (q (w 0x404f828b054a 0x2354218809880e7 0x23d43fb82b500e2 0x1cc47f89a701ba) (w 0xbc14582a50002 0x142c0f4802302ba 0x2dd2009caa90026 0x266c0ae802f017e)) (q (w 0xbc00983c500e3 0x1c429a802302ba 0x8c009815d005e 0x13ac199815e8027) (w 0x2aac5098b7f05e6 0x8e32485d70dba 0x8e011882b0d99 0x4028802f0bae))))) (q (q (q (q (w 0x45c2af87cc80a3 0x1444d280df11aa 0x404f8131036e 0x1c62a1824880a3) (w 0x120401789a70206 0x4274801300a2 0xfdc3f140518a16 0x235443583b11662)) (q (w 0x3e40e981e707ce 0xbc0ae87190412 0x1d4c2a989a50a7a 0x266c5418131036e) (w 0x1ce00080510026 0x4c08182550055 0x146000807300a2 0x97410a8233138d))) (q (q (w 0x1e402882ef1536 0x296414b8b5c80e7 0x17c4064813900e6 0x4c07e81050bce) (w 0x1e409c40738b9a 0x40c0398ba6810f 0x226000802b0026 0x4c08180a91185)) (q (w 0x7e0008089003e 0x2674554807903e1 0xbc6658d61012e 0x2a0c00285ed03be) (w 0x410089a111fe 0x7c1cb8051133e 0x37c05640798026 0xbc03c89a511fe)))) (q (q (q (w 0x804000807303be 0x1434028801f133e 0x267a00fc00109d2 0x7c00388bb0152) (w 0x402880130206 0x4e29a899e8003 0x214c2d785ab143d 0x1f5c39d8a031006)) (q (w 0xf0c2de801f8fa6 0xbfc2678a110abe 0x17644e0402f883a 0x26ec16b802700ae) (w 0x23640ea89bd000e 0x51428589bb005e 0x3440008131000e 0x9e00083130dba))) (q (q (w 0x9c017c5090049 0xac01740278d96 0x7b2013c6cb004e 0x1d4c012402f8a12) (w 0x14636582010a12 0x9c01780eb1336 0x45c076844680af 0x181417788d5023e)) (q (w 0x16242e983130912 0x269420e8881133a 0x804075899b00ae 0x1424012802f0e2a) (w 0x1c0a286cb0002 0x266a017c0270262 0x1814285812b16de 0x1bb40988007028a)))))) (q (q (q (q (q (w 0x9c4d2871f005e 0x1b2c224802480af 0x15c1894073804e 0xfb202bc0010b1e) (w 0x1c0a281d313ce 0xc745db40798262 0xbbc03c88d5022e 0x154c1a08139197e)) (q (w 0x1aec352850b1336 0x107402b899d04ea 0x44d2871f00e6 0x9c3658201005e) (w 0x94285813e805f 0x1b2c01382010a12 0x96c09c4027805e 0x15e00389ae805f))) (q (q (w 0x1ce2ec85ed13b1 0x21b443c809f10d5 0x266c13983a280f3 0xd7c23387c28113) (w 0x141454383fb07b6 0x25c2838882812f 0x105422f867f07f6 0x4e41b08144812f)) (q (w 0x1aec18684128133 0x27c48e845f0bfe 0xfec04b87ef0f82 0x218c40e4097882a) (w 0x105418d87e1012e 0x17fc22f840118a6 0x262056c41508be 0x117c4908247007e)))) (q (q (q (w 0xfec20a8c530802 0x1f0429a80ad150e 0x3ba01fc097103a 0xd243e14035806a) (w 0x26648f8138812f 0xb32056c30b0725 0x19542bf40b185d2 0x31e1fa80c68193)) (q (w 0x67a06dc5e10b65 0x17940be40dd839a 0x3ae1b489a681cb 0x19b2076c0a70855) (w 0x2142c480ef0dde 0x200c5ac823f0272 0x15142c784630fae 0x2a3c3e98a011a86))) (q (q (w 0x102401585d3099e 0x3e63028138810b 0x4e207ec2e30271 0xb9c09c411f85ca) (w 0x4ae10681388243 0x4e209bc2d90271 0xbbc09c413f85da 0x51630181388283)) (q (w 0x4e20a4c6010271 0x17ec09c41538bee 0x596178813882bf 0x4e20b7c2dd0271) (w 0x20409c417385b6 0x1fe03f81388103 0x4e203ec07d0271 0x84c09c407780ee))))) (q (q (q (q (w 0x5f6117813882f7 0x4e20c1c2310271 0x84409c419f8466 0x6b610b81388357) (w 0x4e20dbc2590271 0x97409c41c184ae 0x74e00084e48273 0x77e175826d0b45)) (q (w 0x30e20e9c34503a5 0x79e2c48abb155a 0x1fba0efc14903bd 0x20743e0850901a2) (w 0x74e0e98a870a16 0x74c1aa41c5838a 0x1efc088808483e3 0xfc22f81f103be))) (q (q (w 0x7140e9880f0802 0x6da01fc0070fe2 0x8943408b050526 0xfc3e041df8c8e) (w 0x10a404b403f950e 0x74c407845f01f2 0xfc3f786c7038a 0x74c407834d150e)) (q (w 0x74c4078351007f 0x1b941d286fa812f 0x225c013896483a7 0x5bc13c41f1800e) (w 0x182c5bb41f78242 0x192c17c420590f2 0x31402780c08413 0x3060438096809f)))) (q (q (q (w 0xb3a106c3511385 0x13ba082c10502f6 0x22445b4211804e 0xab401740898206) (w 0xdf40ea421384be 0x9c4b08907067e 0x8564cd802b04ce 0xfa10bc5d91705)) (q (w 0xbec0d1827902fa 0x1b2c483808904e2 0x2584274833f05be 0x26e2044c215004e) (w 0x3e40a289c1062e 0x7cc01f8087005e 0x9c4b086cb05be 0xac00389bb083a))) (q (q (w 0x22610880891336 0x5640ad80bd007d 0x349205ec19d0342 0x30e40f387f30672) (w 0x26e42c485d3010a 0x1c4dd821104da 0x7fc4cd802b099e 0xaa044c089033b)) (q (w 0x5144e089b91032 0x1fc0ce821301f2 0x26ec4cd80890016 0x2260138961000e) (w 0x22604480270319 0xd2c1a2800112c1 0x224a044c0891386 0x68e044819d8692))))))) (q (q (q (q (q (q (w 0x2b420f3c07717f1 0x4ac12f42118282 0x14e0be805304f2 0x1760af818300b9) (w 0x25a10ac61d1319 0x4600880170036 0x3ba00bc03d12b9 0x70200dc7ab1402)) (q (w 0x14c0db421b8356 0x18f40d5859e843b 0x1fc0e2422f8d7e 0xa4c12f41c5810e) (w 0x1dc0e04231851a 0x8ee432895c8467 0x181a11fc0891355 0x91e0e0813904da))) (q (q (w 0x87412f807f012d 0x40c1be82bb02de 0x9b417581f30292 0x23c050816884ab) (w 0x5a2027c04f0186 0x13e02784c1097a 0x640078015012d 0x560b7825e801f)) (q (w 0x6601780610425 0x2212030c13f0299 0x2860f283ed026e 0x9a414d846d0989) (w 0x224a061c08d018a 0x11c40df414d847e 0xbac2cf85a30076 0x5a62c6815304da)))) (q (q (q (w 0xec13c82fb04e1 0x61413682eb00ba 0x6fe0af800f0b1a 0x4e212bc2fb0441) (w 0x9660af816f0306 0x7201dc36b0075 0xbec374401d8832 0x7605f801c84b7)) (q (w 0x9764b180011129 0x117a137c12906dd 0x91a03bc07700fa 0x15621a84c700aa) (w 0xa6a03ec7190421 0xe9442f80950c7e 0x5640e24211801e 0x19d2123c253030e))) (q (q (w 0x94e1d88705179a 0x662138c79f04f1 0x4dc089827902b6 0x8bc42f89e7027e) (w 0x44e007858d074a 0x46a0adc1dd07c9 0x46e2ab84a30ca6 0x1b620a5c6af0295)) (q (w 0x8be35d8199828a 0x1dc04b80390185 0x135c0c481e702b2 0x47c1d682670396) (w 0xfa01cc00f011a 0x78c134804f0116 0x23c008403f80ee 0x78c289803f018a))))) (q (q (q (q (w 0x1b3c4b0403f80ee 0x14d42b9404f92ba 0x1b1c1a080988117 0xcfc224804e811b) (w 0x23c0458628811f 0x13fc24f408b811a 0xacc264856b0342 0xfac06b80110562)) (q (w 0x73437e83c70c76 0x3c1d281d30166 0x187400d8c54811b 0x1924120408f90ee) (w 0x1ae41a081988167 0x10240b540c58e2a 0x16242e78b8d1002 0x1b9c30e80c5112a))) (q (q (w 0x21f41d286fb0dfa 0x223c44e86490a6e 0x1b1c0038343112e 0x22c10c87150d72) (w 0x22e314800f067e 0x276a062c24d13d5 0xd0c33540138026 0x3312045c08b0c52)) (q (w 0x22c0b6401b8036 0x35e3648cf68117 0x223a08fc6510591 0xe54045415997d6) (w 0x1b2409181128117 0x67c65e411382a6 0x4fc0718139028e 0x38e0ee835b0102)))) (q (q (q (w 0x32f435b8327030d 0x17046a386db09ee 0x12fc50986470e16 0x21e415381b10fc6) (w 0x23942ac83c301c6 0x1b240a9858d0226 0x27a425981dd074a 0x269c29b88c30d7e)) (q (w 0x38e19f896d0116 0x84407e83dd0179 0x48c0ee80ed0022 0x282a008c00f1742) (w 0x18ec10880fd026e 0x79a076c00f0d7e 0x132452e80dd0302 0x15a441b80110922))) (q (q (w 0xe9435f80e701da 0x4045d0812303ba 0x15a2008c00f197a 0x4dc05e8a0b0c76) (w 0x440d5885f13ce 0xe9409182470202 0x269c29b88c303ba 0x22c19f896d1386)) (q (w 0x2dc2008c00f0d7e 0x11e420d848b013a 0x21e45a0808111e2 0x6c442888530586) (w 0xf0c07f8c2b19b2 0x27a432484b3000a 0x4447289c30ab2 0x163c07189d900e6)))))) (q (q (q (q (q (w 0x774299852713d2 0x27b44d385371186 0x22c19f896d1386 0x4e414482228023) (w 0x140c13784c70032 0x27635686a30033 0x28042a882070069 0x103c20d884d1492)) (q (w 0x1b6c04e854b0106 0xd602086490dfe 0xe601c8095086d 0x217c4f3813704e1) (w 0x1a7c00c85690072 0x5ac30e80350d32 0x32f40a18649082a 0x48c12380e10202))) (q (q (w 0x230c0ee83a513c2 0x270c4f484b30a6e 0x25b44d3840902ea 0x16240458607067e) (w 0x6600789cf13b2 0xb0c43c80810271 0x91466c81b1044a 0x19242ac83c301fe)) (q (w 0x181c00c88e50966 0x270c4f689e913b2 0x22c0088175139e 0xa640cb81888033) (w 0x1a7435886ff01ae 0x29433185cb0d56 0x67c2178063014e 0x48c1238cbd0286)))) (q (q (q (w 0xcfc4b681dd074a 0x260a01ac6c90116 0x1c2c032884f15d6 0xa8464c86db028e) (w 0x61c48883710dfe 0x88c0cf81c08073 0x18e0808cbd0286 0x27a40ad83cb0072)) (q (w 0x15640ba81dd074a 0x58c3f4403991ca 0x21e450582a70c3a 0xb0c09f80fd026e) (w 0x27a447281750072 0xa9c43c4039801e 0x51c5ac80810fd2 0x172c20b84ff168a))) (q (q (w 0xdc413c8183057a 0x3c36484b3030e 0x7740ad83cb00c6 0x23944e785371186) (w 0x18e045833f12da 0xd943f4814f02c5 0x9e4328864f054e 0x3f409b829510f2)) (q (w 0x1a7403182c3027e 0x142ac83c30072 0x27a425983a50a4e 0x23944e7840902ea) (w 0x269c29b88c3006a 0x3c045833f12da 0x270c4f680110032 0x10944d340118682))))) (q (q (q (q (w 0x441a0807d0033 0xcfc4b6808b13da 0x141c4e181151386 0x4604585090116) (w 0xce0078d590065 0x9e201ac1ab0535 0x3c4f34039801e 0x1960078a2a80c7)) (q (w 0x2ce203ec00f0649 0x3c3fb4083801e 0x25600783588117 0x2e3a04ec00f131d) (w 0x3c07340a7801e 0x376007830e81af 0xb02071c00f0385 0x3c06f40e7801e))) (q (q (w 0x2f600780bc81bf 0x282076c00f04a9 0x3c0fb40a1801e 0x48e007821c8227) (w 0xfa2007c00f00a5 0x3f40ad405380c6 0x3f40294143817a 0x271a029c065039a)) (q (w 0x23820adc5d90bca 0x6ac12f85a108d6 0x48613381210c6a 0xe0db800304bd) (w 0x28602980e30141 0x58e211855d03dd 0x61e232846102d5 0x61a0c4c3b10165)))) (q (q (q (w 0xfc43c418788d2 0xfe4f482c305aa 0xf8c09b83df0139 0x14c09b8082813b) (w 0x3f401c405380ca 0x65e06889a680cb 0x2f20ccc011136a 0xf45fe419f80c6)) (q (w 0x269c0cc89c312da 0x60401a41a19186 0x66c071806307ba 0xf7410d403582fe) (w 0x294041814300c6 0x2cc4ec405980b2 0x8c425b85cd02a6 0xec4031861d04d6))) (q (q (w 0x4ec02c817f006a 0x276201ac101197a 0x7040a98225173e 0x3f4019405984be) (w 0x4dc1f0818b0126 0x35b40d68059027e 0xce01a8147021a 0x1f4c3e48d391725)) (q (w 0x30f407281fb1082 0x273c0ba84090c3e 0x133c4f489e11322 0xca01ac011136a) (w 0x26d42bd80a3038a 0x1b7405081e90022 0x25b401e89ed02da 0xde2019c1991386)))))))) (q (q (q (q (q (q (q (w 0x7ec40b884d0daa 0x187c04883810712 0x273c0ba80350812 0x27a44f089910066) (w 0x444da89a7099e 0x25b401e89ed0dba 0x4940d081991386 0xdc4d340338022)) (q (w 0xcc39181a100a6 0x270c00889b512da 0x270c097833f0332 0xf44b640338332) (w 0x1d4c45d403593da 0xd0c0a640599182 0x8d429e80588107 0x16601980070022))) (q (q (w 0x27aa048c235136d 0xcc0038059065a 0x5da02cc0110122 0x440fa87530686) (w 0x20a048c7a10066 0x20c02c80910022 0xcfc3a840598022 0x940198027000e)) (q (w 0x16401280890022 0x4402f40598022 0x2264013896680bf 0x223c013895c8107) (w 0x9c19f88ac8113 0x2461a1803310fa 0x5a049c03d12d5 0x4415481f5001a)))) (q (q (q (w 0x2242052c0330ae2 0x150c44740e3804a 0xd0c0528033004e 0x4cc2df40a580b2) (w 0x3963248aab1426 0x1641a18bb90065 0x9c44e4059814a 0xcfc02c40a592d6)) (q (w 0x7d44db40598122 0x4061a180888123 0xcc19f875303e1 0x441a1814d01c6) (w 0xcc19f80a4821b 0x21fa052c343021a 0xca013c8cf004e 0x1c8405041018202))) (q (q (w 0x17c22a80271772 0xcc02c80a50202 0x4bc05240598686 0xa02cc33f00b2) (w 0x17e147808b04ce 0x10242e9806f1a21 0x22e442c841d0b12 0x1aac18d40a59176)) (q (w 0x5c139410d996e 0xcfc080400d801a 0x4ce285888e8203 0xd0c09dc0d101c5) (w 0x1cf20a1c1010022 0x157c1e18a11003e 0x1b7443f861105fe 0x133c01581210116))))) (q (q (q (q (w 0x107407c871d0202 0x5040718007112e 0x50c0a6850b1112 0x1641a180330022) (w 0x21402f8610803f 0x22240a0801f112a 0x3e438e810101c6 0x50c0a6850b112e)) (q (w 0xcc00380590022 0x534097833f0686 0xd1400883430286 0x7e01e895e8023) (w 0x26da00bc0171351 0x4dc032401f803e 0x16601e88a08067 0x14ac63681190ea9))) (q (q (w 0x53c258405f8a76 0x7c4d5406594e6 0x5e00b899a803f 0x2af2045c0d512bd) (w 0x1ec00f40d58282 0x406068895c80f7 0x6ec02f41198696 0x486008825a80bf)) (q (w 0x293c3bf805f0041 0x284c32481db121a 0x2d0441a87eb1056 0x432010c4b31066) (w 0x4413687170292 0x3ce01e80f280bf 0x440ae82f70509 0x4de04d8890821b)))) (q (q (q (w 0x48a0a1c743113d 0x157c074412382de 0x25c03f8212828f 0x5b61a5889e829f) (w 0x5f404a82570071 0x21c12f802f06a6 0x60c04a41778022 0x53c03f8105005e)) (q (w 0x440f98177012e 0xb41a58018805f 0x66008826d04c2 0x5b400c834b0229) (w 0x22b200cc3cd105e 0x4400080ed0a7a 0x45600882610cd6 0x2541848123029d))) (q (q (w 0xc6c444836b03e6 0x5540df8115089a 0x440a4826d05d6 0x10c4484115869e) (w 0x22b401089648087 0x2ec017802d02a6 0xbac13685ed0d9a 0x44b58967000a)) (q (w 0x4395834f0022 0x4400c81150ae2 0x842b885168043 0x227c000896c8043) (w 0x6600880190042 0xdac04380150129 0x5241d7831b029e 0x4413682eb03e6)))))) (q (q (q (q (q (w 0x8601d82ce802b 0x52413682eb017e 0x6bc07f402f8022 0x6409885168077) (w 0xac04d40198ae2 0x220444e89a50a12 0x6404ac01104c2 0xd1c0768b6e8177)) (q (w 0x2ec06880110112 0x22600c85090136 0x2ec04486ed0cd5 0x34428480e28113) (w 0x22444e89a50137 0x26a2044c0190d96 0x2dc4b740bb9102 0x24436384290692))) (q (q (w 0x442ff80bb0056 0x143a05dc0190112 0x45600884290d8e 0x17fc08a86ed009d) (w 0xd242b880190262 0x8ba05dc0890176 0xd244b58715069a 0xac04886c713d6)) (q (w 0x2ec4d28535134a 0x223a044c0190112 0x14600c808900a2 0x8600882eb0041) (w 0x142401083110169 0x38c130826d028a 0xd1c00886cb0056 0x8ba05ac01900a2)))) (q (q (q (w 0x34407186c7068e 0x199c36585710e52 0x14405a86ed079a 0x8205ac0190112) (w 0x86008826d028a 0x14400c86cb0135 0x14dc046887c8137 0x98438a80ff004e)) (q (w 0x12cc333857105d6 0x14d400881f11112 0x1c540ae80d6804f 0x14d4008888904c2) (w 0x441758027034a 0x14405a809b0276 0x9e04480190d96 0xac04840518692))) (q (q (w 0x8405f8b6e811b 0x9b40a2810d1352 0x26e4ae834d0022 0x4405f83110e51) (w 0x15c43338b5b016b 0x2ec08681b88177 0x26c3338571016a 0x9b40aa822f0042)) (q (w 0x2240288011028a 0x9c1a680270032 0x9e1a589a68033 0x266c000895d0266) (w 0x1460088019111e 0x6400a805f1125 0x17e0088362802b 0x882044c011041d))))) (q (q (q (q (w 0x44152409b8022 0x3fe00882ce8177 0xba2086c01105bd 0x4417541238022) (w 0x53e00882fa8277 0x5720a9c0110415 0x44188415d8022 0x5f6008831e82ef)) (q (w 0x1f20bfc0110641 0x44194407d8022 0x3ae00880ea8303 0xe0a0c5c01106d9) (w 0x440b341998022 0x66e008838682cf 0x2da0d0c0110715 0x4417b40b78022))) (q (q (w 0x6ae008839e834b 0x5520d6c0110719 0x4401641558022 0x6be00883be805b) (w 0x3720d8c011079d 0x4407840dd8022 0x126008804881e3 0x982026c0110099)) (q (w 0x4421441bb8022 0x6160088184837f 0x40a073c01101cd 0x4405f41038022) (w 0x70e0088418817f 0x37a0e2c0110545 0x4408340df8022 0x2c600880b0820f)))) (q (q (q (w 0x20e5c01104d9 0x441f840018022 0x1d6008807483a7 0x4aa0bdc01102f5) (w 0x440f9412b8022 0x3b600880ec83b7 0x3a082c0110209 0x440b4400f8022)) (q (w 0x776008825c82d3 0x7202ac01100a9 0xd2c04940118022 0x25400a89c113d2) (w 0x20ba00ac1bb0032 0x64000807b0a12 0x1e1c00a80510056 0x270a00ac0150032))) (q (q (w 0x764b085090696 0x1c203dc001029a 0x3b403d850b0a0e 0x14140b6407b8032) (w 0x5403d80191126 0xbc0ac409380a2 0x5403d80931112 0x554117409380a2)) (q (w 0x27c44f80958e3a 0x1ec44980931122 0x14400c81cb0292 0x640c64015802a) (w 0x540978001002a 0x5600c80150f0e 0x142c028c34b13d1 0x44b580191382))))))) (q (q (q (q (q (q (w 0x25aa00ac015113a 0xd4400a407b8696 0x1b1c0df85b48127 0x24c4e180190bfe) (w 0x3b600a80191382 0x25820b6c0190345 0x3b44d5816d022a 0x270404989c30bfe)) (q (w 0x3b600a81310032 0x101a08ac3490029 0xcec01c86330242 0x61410f86c900ba) (w 0x72c09d89d90b1a 0x5240e580948073 0xc15c81b680bb 0xad204ac14101aa))) (q (q (w 0x6dc00180950b02 0xe439181410b52 0x72c0a4809312da 0xd340768505022a) (w 0xd3402e4003802a 0x1c44d340398a32 0xf40f6805d005e 0xc1a88039069a)) (q (w 0xe00a80ed022a 0xbe4b280070a31 0x54282835113d1 0x55201cc00301da) (w 0xd3411781cb028a 0x27c4f4896b0e42 0xe44d98349134a 0xe00a80ed0006)))) (q (q (q (w 0x224c00c80010039 0x761a480158032 0x25840ae80210419 0xd3400a8019003a) (w 0x7600a8019138a 0x75201cc3510029 0x840a286d9016a 0x4ec01c89c30d8e)) (q (w 0x7400c899b0cce 0x5600a834d0006 0x143a00ec3510299 0x5600a8019047e) (w 0x6ec01e85070e85 0x141c44f4021802a 0x5401085050073 0x17628380148043))) (q (q (w 0x2fc030880104a5 0x2cb40ac83b10cce 0x284c5a082f30786 0x1084444882b1066) (w 0x225c324834b0d9a 0x199c00c8a5900ba 0x141401c80030042 0x843768169002a)) (q (w 0xd44010c0030cce 0x8407989ec80bb 0x24e00a850500ba 0x82422085870a99) (w 0x4ec252841b130a 0x2d04427876115d6 0x3f40cf409590a2 0x441f2800b0252))))) (q (q (q (q (w 0x2e9c05ac667017e 0xf0c2a588e5146a 0x6438489cb0762 0xd244b686dd0c92) (w 0x27644d380030126 0x17400a85050042 0xde4290800881ab 0x34c0a887388013)) (q (w 0x331401440d389ce 0x134c27084d107e6 0x24131815301a6 0x2cd4087833d0452) (w 0x9443a687550ee6 0x283429f844b0a86 0xf7402a40299492 0x4a405a826f08b6))) (q (q (w 0x79428285650142 0x1ad40d286670022 0x72c09d80bf0136 0x23941e1802880ab) (w 0x2fc04d82fd00aa 0x2d0411585431186 0x2ca42968aeb0ec2 0x213c4288853012a)) (q (w 0x25b406a8855109a 0x1cc04986dd0692 0x269c4f089d90c92 0x1409d858f00ba) (w 0x5428281cb0006 0x1bb40b440218042 0xc33380210126 0xb2c162877e8043)))) (q (q (q (w 0x15628289a68053 0x8600a812f0041 0x4da02bc0571369 0x1ac240405d8196) (w 0x269c011899e80d7 0xfc1ea402380e6 0x9240e3823906f6 0x3224026804901fe)) (q (w 0x76c07583b70a86 0x6409d889f00be 0x192409284550396 0x2cd43c988150f36) (w 0x39429f844b0eda 0x14074855b00e6 0x276436e84cf02c6 0x5a4011809f13c2))) (q (q (w 0xc03581ed0cce 0x54010812f00ba 0x4411282328033 0x1464430813f0492) (w 0xd2408882050152 0x107407287a90032 0x1cc011809f13b2 0x17403581ed02d2)) (q (w 0x72c01080030cce 0x223a008c015025e 0x1f2c09b401996ce 0xcd45728a8e8047) (w 0xedc2a38217109e 0x225c4448649083a 0x214c179403f8dba 0x218454783310e76)))))) (q (q (q (q (q (w 0xfc1a4811112ca 0x7b400c8023099e 0x142c11787130e42 0x44003814502aa) (w 0x54010812f0396 0x5cc0e040038006 0x73c05e40118102 0x2574000888e802b)) (q (w 0x861a580e28033 0x113a011c02712b9 0x29842cc403f8692 0x5dc016807503fe) (w 0xb60918a010206 0x5dc08180750df5 0x21c00781388093 0x25c0bf81130cf6))) (q (q (w 0x41403a814f0296 0x6ec0bb80b10362 0x122007c1030a6a 0x3c0dd817d0e56) (w 0x8c4e1889f0a6a 0x8c212882f0696 0x3e1a4834b1386 0x14d4416802d0375)) (q (w 0x25843078a770d9a 0x25b4001888912c6 0x2582016c00f0046 0x8c007802d16b6) (w 0xf92007c00f089e 0x8e05f81cd00c6 0x70c04b817b01fd 0x12606383d0805b)))) (q (q (q (w 0x2b40e981670211 0x5740918001029e 0x10e1a88042809b 0x3e00780010a2d) (w 0x2a440fd86490091 0x1fec500816b06ce 0x48c37f829f0c3a 0x1024346868b0db6)) (q (w 0x17636d819a8093 0x13a02fc5090cd5 0x13e007805f0692 0x13c4af8067001d) (w 0x17e284819c809f 0x19e4b0800f1356 0x14241d9404f809e 0x1ae00189630006))) (q (q (w 0x1ce0ff85511099 0x26c507809381c2 0x1bfc0a586db00ea 0xedc0b5861d0bca) (w 0x179420484b30c92 0x16240bb888f113a 0x26403585090692 0x43402781f50d8e)) (q (w 0x14240038193001e 0x256007804f03ea 0x52c38480730135 0x149c22582510092) (w 0x12632484b30236 0x31b406780f515d9 0xf04132877f0f06 0x188430e8049077a))))) (q (q (q (q (w 0x12cc324816b0c46 0x24c04d40498b12 0x1bfc0a5840f00ea 0x5ac30e80490aea) (w 0x25ac2c484b30c92 0x2574444811d14ee 0x142404a896712ca 0x5dc002802d0082)) (q (w 0x26408680070362 0x13c0fa806b0d8e 0x6a2020c003001e 0x3c02781f50a12) (w 0x2572024c3490082 0x106020804916b6 0x7d4020805f12c1 0x6fa020c00f009e))) (q (q (w 0x4ac061404981f2 0x2fc0c5802300ee 0x2702011c1d7027e 0x13e3638049018a) (w 0x4a4539827b033d 0x14a42a58557039a 0x33b429c88d5077a 0x2c01d80c90166)) (q (w 0x1b74000888f1342 0x804001899d0c3e 0x6ea005c0051352 0xc0b0405f8366) (w 0x13e462d806480d7 0x2aac509881f12e2 0x1ea457d854f0aae 0x21ec0378cc515da)))) (q (q (q (w 0x8c31086230322 0x10244f288e702d6 0xec03585890a6a 0x1432480010966) (w 0x12cc005805f0026 0x2fc0d7802d02b6 0x12408686cb000e 0x3c020804f0d8e)) (q (w 0x25c2005c1b90006 0xd5c17981fd18a2 0x14b442681fb02d6 0x61c4cd81c50812) (w 0x162430f86490dba 0x26f44dd82a90ba6 0x13c00589b912f2 0xc0078041000e))) (q (q (w 0x1bf40f0808e8017 0x444e815d01ae 0x43400189cd0812 0xfe400389d70e2a) (w 0xf9a009c9c1134a 0x1b6c04e861d0312 0x4340d080d70dfa 0x8e259871502ba)) (q (w 0xf0c202805d0e81 0x8c0f888dd0ab2 0x12cc38a83cd000e 0x26c357819a8047) (w 0xcc1f380630256 0x5740868053009a 0x6c437402d8e2a 0x35c37e81e10c3a))))))))) (q (q (q (q (q (q (q (w 0x1024000889302ba 0x134200dc0031372 0x1a403689850a82 0x15445ee81a70ffe) (w 0x1bec357809b03fe 0x43c00d88b718ca 0x266c46c85890812 0x26e44de89bb1126)) (q (w 0x1734009802d0046 0x2c0ae871516ae 0x43400386c70092 0xc0208001001e) (w 0x104000850e8017 0x1424007400b8016 0x6e1a3800a8027 0x4c00d834d1111))) (q (q (w 0x85433540138016 0x8dc3d58a0101de 0x4f42ea840910ae 0x227444a88970e3e) (w 0x2fc0008007111e 0x6a2011c34d0006 0x2c00980230002 0x8e005834d001e)) (q (w 0xd34005402d80ce 0x8c01680011126 0x41a688928047 0x2ed46368028805b) (w 0x39c38a81bb047a 0x21fc257810b121a 0x200c122881510a2 0x23b432482271556)))) (q (q (q (w 0x7740f880830baa 0xf34333834d000a 0x3c00980030002 0x2582009c0230016) (w 0x2c009801b005a 0x941a688908027 0x3c365800b0026 0xc18389ce8017)) (q (w 0x269c1a5824a801f 0x6ec015800b09d2 0x11c2dc40138016 0x364140401b8016) (w 0x2f94210882d077a 0x154c4b685d10d9a 0x16242d480050016 0x3c009801b0006))) (q (q (w 0x464005400f807e 0x4c06882008027 0x1bea007c00f0016 0x12845be81390332) (w 0x7242bb81650102 0x1f8c18c82c7037a 0x1aa444783f70162 0xd241db80f90d46)) (q (w 0x25744d28ca30132 0x1b2c2a981ed0402 0x13a4007808d021a 0x1d9406640138016) (w 0x112c1bf81b5022e 0x93c3298a9d09e6 0x174c48a841d114a 0x344100899d1342))))) (q (q (q (q (w 0x213c5068ae50a72 0x154c5dd853d109a 0xc00286dd0d96 0x4c007800b0202) (w 0x2c1ae81968027 0x25b42f4823a8037 0x13a400d800312c6 0x4a00dc0130016)) (q (w 0x2dc4b74023868e 0x9600d802312d6 0x80c45280ab0895 0x1fcc5ca873b0956) (w 0x36c11388050f52 0x17542c485530c26 0x256448a8653083a 0x1c4b285d512ce))) (q (q (w 0x94011800312c6 0x4e00d80130016 0x6e00084e90a29 0x2c02011c1df19fd) (w 0x4e009800b0002 0x16242e980231729 0x2742011c003083a 0x5c2012c00309fa)) (q (w 0x3c365800b01a2 0x2c00d800f8026 0x3ec13f87848037 0x3246768b0f0972) (w 0x110a014c0310b9e 0xac0b880010056 0xb600780130016 0xa2019c00303a1)))) (q (q (q (w 0x3444d0899f047a 0x187c36e8553000a 0xb400d80070066 0x2c009800f079a) (w 0x2c274801c801f 0x2144dd4013801e 0x44400989c3000e 0x266c4dc84e9029a)) (q (w 0x2e001800b001e 0xc005803d060d 0xc00589ad07ae 0x4e1a589ce801f) (w 0x3e001800f13a1 0x3e00784e90049 0x77444a85090025 0xf5c1a88003135a))) (q (q (w 0x4e00189ad0016 0xd44001834b03b9 0x7940c08b048037 0x2a438788b90c8e) (w 0x236c429855f0786 0x2a3c06f81410e76 0xd2408884cf12c6 0x142c07c8895133a)) (q (w 0x1c38e89c7025e 0x1b74009801b139e 0x2c4e6800f0dda 0x2ec1c8400f8006) (w 0x2fc05780a68027 0x6e0a0872303ca 0x7628387430071 0x2c097801b0692)))))) (q (q (q (q (q (w 0x4bc00d801d089e 0xd2c01c401d8016 0x141c44440258016 0xa600581bb007a) (w 0x2c014850702b1 0x152014c01d004a 0x25b401e89ed0a86 0x74461800b0692)) (q (w 0x10fa00ec02906a2 0xd2c04540298a0e 0x2c097801d136a 0x257c00d80f6803b) (w 0x38c04889990692 0x4bc00e86cb0a0a 0x403d401d8016 0xb600e8243003a))) (q (q (w 0x27a400585051365 0x30200ec01d005a 0x4146b680f10356 0x15ec0518096805b) (w 0x964582807f010e 0xc0b7815f0cba 0xce016807d0112 0xe6274805b0329)) (q (w 0x8044ae81410045 0x235404288dc8047 0x9e01580268077 0xcd419787b51575) (w 0xf62678589010a 0xf44ec803300e1 0x1bb436e89a70f5e 0xd240a180270696)))) (q (q (q (w 0x4bc00e84e9001e 0x223a013c3cd0016 0xd24019c897007a 0x1c28580390dba) (w 0x2c00e800f004e 0x25b4000889e804f 0x10604f8018807f 0x2fda023c00b007e)) (q (w 0x7b400d824906a2 0x15c4023800d0a32 0x2c097801d09d2 0xf44ae400d804e) (w 0x8a00dc4e9005e 0x157c1e18647170a 0x444009803b160a 0xcc00d80df0282))) (q (q (w 0x3e401c86ed0dba 0x1c365871d0a16 0x2c0978027001a 0x36001801d001e) (w 0x4121401380a2 0x344f4801312d6 0x1c01e89d68027 0xac36e800f0026)) (q (w 0x3600e800d134a 0x2a007c0250041 0xf4c5b440138a0a 0x225c1db800d08a6) (w 0x84009800e8037 0x7fc008400f8692 0x2c282803e8023 0xc1eb4013801e))))) (q (q (q (q (w 0x15c413e896c803b 0x22010c00b001e 0x205c4268843121a 0x71429687f903f6) (w 0x32402a80ef0812 0x187c36e86490b9e 0x14144f0800d003a 0x9ec00a40098016)) (q (w 0x47c1d88565024e 0x292c4fc88bf11ca 0x2784006800b13f6 0x12dc1e180b2802b) (w 0x96014800a8047 0x2c000835100b1 0x141401a4001804a 0x6005800f0002))) (q (q (w 0x96001835103b9 0xd4400c81c5198d 0x3c01285e30002 0x1a40254025801a) (w 0x4d41e84027845a 0x2a442138045031e 0x55c1f987fb088a 0x1a5418183050b22)) (q (w 0x43c013833d0d26 0x1f7c1d880150ac2 0x79403081070eca 0x1d2c3bb87a3017e) (w 0x230c36a88790896 0x331429f852d130e 0x1eac40b884d03f6 0x10242a1878d0ece)))) (q (q (q (w 0x240ba8055038a 0x14010850513c2 0x9400e80130c3e 0x199c2b880010dba) (w 0xc005812f001a 0x2600780430003 0x235c0f5802310d9 0x1c842e780dd03f2)) (q (w 0x1b7400489b500ae 0x26b400f895f0c3e 0x2c2b8800f0002 0x2a000c003001a) (w 0x20fa004c0010082 0x3e000800d02f2 0x261a583510011 0x2c0158133134d))) (q (q (w 0x1e2009c0090002 0x21a456981830022 0x276440b837b00fa 0xdc15581c5005a) (w 0x1400084e90016 0x269c44f89e10dba 0x244e7861f076e 0x1c40018013001a)) (q (w 0x4274800b134e 0x2a002c0130012 0x2a008c003108a 0x4c008801b0a16) (w 0x4bc1a48005000e 0xac00b40058016 0x46000800b0ae2 0xcdc55584eb0f6d))))))) (q (q (q (w 0xc452a883b1082 0x2009cc3d16d2 0x2401f8131025a 0x3c0184009800a) (w 0x3e000800d0abe 0x192436e80130001 0x4e2c4800d0b9e 0x2c0a380dd11b5)) (q (w 0x560018001001a 0x2cb200bcbb90015 0x5c39081f908aa 0x15c40ee801903e2) (w 0x44000800d0016 0xa0c1dd40178006 0x2e42a181ad04fe 0x4c26786490192))) (q (q (w 0xbc30f85cf0b12 0x2c4b1896712ba 0x3436e800109d2 0x29445940138006) (w 0x3c01d40038006 0x7940f581d90006 0x2c00a861f03f2 0xe0008111001a)) (q (w 0x115445d805311b9 0x1c84001899f0a86 0x400580170026 0x1400480070022) (w 0xb025e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h27 h28 h36 h46 h58 h63 h64 h91 h106 h108
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693879 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3787,(R u1 Z3 1),(R u1 Z3 1)⟩,Z898,(R u101 (R u65 Z1704 65) 101),Z2686⟩,⟨⟨Z184,Z3920,Z184,Z184⟩,(R u21 Z1080 21),(R u37 Z1969 37),Z2907⟩,⟨⟨Z496,Z3997,Z496,Z496⟩,(R u57 Z1245 57),Z2214,(R Z3210 u110 110)⟩,⟨⟨Z702,Z4089,Z702,Z702⟩,Z1507,(R u108 Z2479 108),Z3525⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,(R u1 Z37 1),(R u1 Z37 1)⟩,Z932,(R u36 Z1775 36),Z2765⟩,⟨⟨Z333,Z3938,Z333,Z333⟩,(R u21 Z1131 21),Z2011,(R u121 Z2934 121)⟩,⟨⟨Z543,Z4014,Z543,Z543⟩,(R Z1335 u92 92),(R u101 Z2320 101),Z3309⟩,⟨⟨Z775,(R Z4118 u106 106),Z775,Z775⟩,Z1540,Z2590,Z3619⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,(R u28 Z994 28),(R (R u36 Z1839 36) u44 44),Z2802⟩,⟨⟨Z403,Z3957,Z403,Z403⟩,Z1180,Z2052,(R u121 Z2979 121)⟩,⟨⟨(R u108 Z604 108),Z4036,(R u108 Z604 108),(R u108 Z604 108)⟩,(R u28 (R u27 Z1396 27) 28),(R u46 Z2347 46),Z3331⟩,⟨⟨Z796,Z4137,Z796,Z796⟩,(R u63 (R u27 Z1571 27) 63),Z2641,Z3680⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3900,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1044 21),(R u46 (R u37 Z1907 37) 46),(R Z2854 u127 127)⟩,⟨⟨Z459,Z3976,Z459,Z459⟩,Z1217,(R u46 Z2122 46),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z651,Z4070,Z651,Z651⟩,(R u28 Z1414 28),Z2404,Z3437⟩,⟨⟨Z817,Z4156,Z817,Z817⟩,Z1647,(R u36 Z2657 36),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3816,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z904,(R u36 Z1726 36),(R Z2699 u100 100)⟩,⟨⟨(R Z271 u5 5),Z3925,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 Z1103 85),(R u37 Z1974 37),Z2911⟩,⟨⟨(R Z507 u106 106),Z4001,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u121 Z1271 121),(R u108 Z2259 108),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R Z721 u110 110),Z4093,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1518,(R u57 Z2490 57),Z3570⟩⟩,⟨⟨⟨Z61,Z3854,Z61,Z61⟩,(R u27 Z954 27),Z1808,Z2770⟩,⟨⟨Z346,Z3943,Z346,Z346⟩,(R u21 Z1144 21),Z2019,(R u121 Z2938 121)⟩,⟨⟨Z556,Z4021,Z556,Z556⟩,Z1339,(R u46 Z2332 46),(R Z3314 u127 127)⟩,⟨⟨Z780,(R Z4122 u106 106),Z780,Z780⟩,Z1544,Z2594,Z3652⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3880,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1018,(R (R u36 Z1844 36) u44 44),(R u63 Z2811 63)⟩,⟨⟨(R u1 Z408 1),Z3962,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1192,(R Z2062 u100 100),(R u121 Z3039 121)⟩,⟨⟨Z618,Z4041,Z618,Z618⟩,(R u28 (R u27 Z1400 27) 28),(R u46 Z2354 46),Z3341⟩,⟨⟨Z804,Z4142,Z804,Z804⟩,(R (R Z1601 u91 91) u127 127),Z2645,Z3710⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3905,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1061 85),(R u46 (R u37 Z1913 37) 46),Z2862⟩,⟨⟨Z469,Z3981,Z469,Z469⟩,Z1222,Z2170,(R u121 Z3150 121)⟩,⟨⟨(R Z666 u69 69),Z4074,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u21 Z1462 21),Z2421,Z3463⟩,⟨⟨Z822,Z4162,Z822,Z822⟩,(R Z1655 u92 92),Z2662,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R u65 Z23 65),(R u65 Z23 65)⟩,Z922,Z1757,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z290,Z3930,Z290,Z290⟩,(R u85 Z1108 85),(R u101 Z1988 101),(R u57 Z2926 57)⟩,⟨⟨(R u27 Z522 27),Z4006,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u28 Z1291 28),(R u108 (R Z2272 u106 106) 108),Z3301⟩,⟨⟨Z747,Z4097,Z747,Z747⟩,Z1529,(R Z2562 u58 58),Z3579⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,Z969,(R Z1812 u100 100),Z2790⟩,⟨⟨Z353,Z3948,Z353,Z353⟩,(R u85 Z1158 85),Z2027,(R u121 Z2942 121)⟩,⟨⟨Z565,Z4026,Z565,Z565⟩,(R u28 (R u27 Z1346 27) 28),(R u46 Z2339 46),Z3319⟩,⟨⟨Z786,Z4128,Z786,Z786⟩,Z1553,(R Z2615 u59 59),Z3658⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1027,(R u101 Z1891 101),(R u63 Z2815 63)⟩,⟨⟨(R u65 Z434 65),Z3967,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1200,(R u57 Z2070 57),(R u108 Z3086 108)⟩,⟨⟨Z630,Z4045,Z630,Z630⟩,(R u28 (R u27 Z1404 27) 28),Z2387,Z3399⟩,⟨⟨Z808,Z4146,Z808,Z808⟩,(R u28 Z1612 28),Z2649,Z3716⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3910,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1066 85),(R u101 Z1937 101),(R Z2881 u64 64)⟩,⟨⟨Z475,Z3987,Z475,Z475⟩,Z1227,(R (R Z2194 u44 44) u59 59),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z671,(R Z4081 u106 106),Z671,Z671⟩,(R u85 Z1487 85),Z2435,Z3491⟩,⟨(R u21 (R u1 Z842 1) 21),Z1659,(R u36 Z2667 36),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,Z926,(R u36 Z1770 36),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z297 u69 69),Z3934,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1112 85),(R u101 Z1998 101),(R u121 Z2930 121)⟩,⟨⟨(R u27 Z532 27),Z4010,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1305,Z2276,Z3305⟩,⟨⟨Z771,(R Z4114 u106 106),Z771,Z771⟩,Z1536,(R Z2567 u58 58),Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z988 u91 91),(R u36 Z1821 36),Z2794⟩,⟨⟨Z389,Z3953,Z389,Z389⟩,(R u85 Z1168 85),Z2031,(R u121 Z2973 121)⟩,⟨⟨(R Z587 u44 44),Z4030,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u27 Z1355 27),(R u46 Z2343 46),Z3325⟩,⟨⟨Z791,Z4133,Z791,Z791⟩,(R u63 Z1562 63),(R Z2620 u59 59),Z3665⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3896,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1037 u92 92),(R u101 Z1896 101),Z2829⟩,⟨⟨(R u65 Z443 65),Z3972,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1213,(R u121 Z2102 121),(R Z3100 u92 92)⟩,⟨⟨Z645,Z4065,Z645,Z645⟩,(R u28 Z1409 28),(R u63 Z2392 63),Z3424⟩,⟨⟨Z813,Z4151,Z813,Z813⟩,Z1636,(R u36 Z2653 36),Z3722⟩⟩,⟨⟨⟨Z175,Z3915,Z175,Z175⟩,(R u85 (R Z1075 u69 69) 85),Z1958,Z2889⟩,⟨⟨Z480,Z3991,Z480,Z480⟩,Z1231,(R u108 Z2201 108),Z3206⟩,⟨⟨(R u46 Z687 46),Z4085,(R u46 Z687 46),(R u46 Z687 46)⟩,Z1496,(R u108 Z2466 108),Z3506⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1678 1) 37),Z2678,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3789,(R u1 Z9 1),(R u1 Z9 1)⟩,Z899,Z1712,Z2688⟩,⟨⟨(R Z189 u100 100),Z3921,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1081 21),(R u37 Z1970 37),Z2908⟩,⟨⟨Z497,Z3998,Z497,Z497⟩,(R u57 (R u27 Z1248 27) 57),Z2222,(R u63 Z3225 63)⟩,⟨⟨Z718,Z4090,Z718,Z718⟩,Z1510,(R u108 Z2480 108),Z3545⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R u1 Z38 1),(R u1 Z38 1)⟩,Z934,Z1782,Z2766⟩,⟨⟨Z334,Z3940,Z334,Z334⟩,(R u21 Z1133 21),(R u36 Z2016 36),(R u121 Z2935 121)⟩,⟨⟨Z545,Z4017,Z545,Z545⟩,(R Z1336 u92 92),(R u101 Z2322 101),Z3310⟩,⟨⟨Z776,(R Z4119 u106 106),Z776,Z776⟩,Z1541,Z2591,Z3620⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3877,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u28 Z997 28),(R (R u36 Z1840 36) u44 44),Z2803⟩,⟨⟨Z404,Z3958,Z404,Z404⟩,Z1182,Z2057,(R u121 Z2981 121)⟩,⟨⟨(R u108 Z606 108),Z4037,(R u108 Z606 108),(R u108 Z606 108)⟩,(R u28 (R u27 Z1397 27) 28),(R u46 Z2348 46),Z3333⟩,⟨⟨Z797,Z4138,Z797,Z797⟩,(R u63 (R u27 Z1572 27) 63),Z2642,Z3686⟩⟩,⟨⟨⟨Z139,Z3901,Z139,Z139⟩,(R u21 Z1046 21),(R u37 Z1908 37),(R Z2856 u127 127)⟩,⟨⟨Z460,Z3977,Z460,Z460⟩,Z1219,(R u46 Z2124 46),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z654,Z4071,Z654,Z654⟩,(R u28 Z1420 28),Z2412,Z3439⟩,⟨⟨Z818,Z4157,Z818,Z818⟩,Z1652,Z2658,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R u65 Z19 65),(R u65 Z19 65)⟩,Z905,(R u36 Z1727 36),Z2700⟩,⟨⟨Z284,Z3926,Z284,Z284⟩,(R u85 Z1104 85),Z1983,(R u57 Z2923 57)⟩,⟨⟨(R Z509 u106 106),Z4002,(R Z509 u106 106),(R Z509 u106 106)⟩,(R u121 Z1280 121),(R u108 Z2268 108),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R Z723 u110 110),Z4094,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1520,Z2511,Z3572⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u27 Z956 27),Z1809,Z2771⟩,⟨⟨(R Z349 u69 69),Z3944,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1145 21),(R u36 Z2022 36),(R u121 Z2939 121)⟩,⟨⟨(R Z559 u91 91),(R Z4023 u106 106),(R Z559 u91 91),(R Z559 u91 91)⟩,(R Z1340 u92 92),(R u46 Z2333 46),(R Z3315 u127 127)⟩,⟨⟨Z781,Z4124,Z781,Z781⟩,Z1545,Z2598,Z3653⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1021,(R u37 (R Z1888 u5 5) 37),Z2812⟩,⟨⟨(R u1 Z411 1),Z3963,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1195,(R Z2063 u100 100),Z3052⟩,⟨⟨Z619,Z4042,Z619,Z619⟩,(R u28 (R u27 Z1401 27) 28),Z2382,Z3345⟩,⟨⟨Z805,Z4143,Z805,Z805⟩,(R (R Z1605 u91 91) u127 127),Z2646,Z3712⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z3907 u106 106),(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1062 85),(R u101 Z1932 101),Z2863⟩,⟨⟨Z471,Z3982,Z471,Z471⟩,Z1223,Z2181,(R Z3155 u127 127)⟩,⟨⟨(R Z668 u69 69),Z4075,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1470,Z2426,Z3467⟩,⟨⟨Z823,Z4163,Z823,Z823⟩,Z1656,(R u36 Z2663 36),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,Z923,(R (R Z1760 u100 100) u106 106),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z291,Z3931,Z291,Z291⟩,(R u85 Z1109 85),(R u101 Z1995 101),(R u57 Z2927 57)⟩,⟨⟨(R u27 Z528 27),Z4007,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1296,(R u108 (R (R Z2273 u100 100) u106 106) 108),Z3302⟩,⟨⟨Z749,Z4098,Z749,Z749⟩,Z1530,(R Z2563 u58 58),Z3583⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R u65 Z66 65),(R u65 Z66 65)⟩,Z972,(R Z1813 u100 100),Z2791⟩,⟨⟨Z377,(R Z3950 u106 106),Z377,Z377⟩,(R u85 Z1159 85),(R u36 Z2028 36),(R u121 Z2943 121)⟩,⟨⟨(R u28 Z573 28),Z4027,(R u28 Z573 28),(R u28 Z573 28)⟩,(R u28 (R u27 Z1347 27) 28),(R u46 Z2340 46),Z3320⟩,⟨⟨Z787,Z4129,Z787,Z787⟩,(R u63 Z1557 63),(R Z2616 u59 59),Z3660⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1028,(R u101 Z1892 101),(R u63 Z2823 63)⟩,⟨⟨(R u65 Z437 65),Z3968,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1201,(R u57 Z2074 57),(R u108 Z3090 108)⟩,⟨⟨(R Z640 u5 5),Z4046,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u28 Z1406 28),(R u63 Z2388 63),Z3408⟩,⟨⟨Z809,Z4148,Z809,Z809⟩,(R u28 Z1617 28),(R u36 Z2650 36),Z3718⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3911,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1068 85),(R u101 Z1938 101),Z2882⟩,⟨⟨Z477,Z3988,Z477,Z477⟩,Z1228,(R (R Z2195 u44 44) u59 59),Z3188⟩,⟨⟨(R u46 Z678 46),(R Z4082 u106 106),(R u46 Z678 46),(R u46 Z678 46)⟩,(R u85 Z1488 85),(R u46 Z2437 46),Z3495⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1666 1) 37),Z2674,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,Z927,(R u36 Z1771 36),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z298 u69 69),Z3935,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1128,(R u101 Z1999 101),(R u121 Z2931 121)⟩,⟨⟨Z534,Z4011,Z534,Z534⟩,(R Z1313 u58 58),(R u46 (R u37 Z2278 37) 46),Z3306⟩,⟨⟨Z772,(R Z4115 u106 106),Z772,Z772⟩,Z1537,Z2580,Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R u65 Z70 65),(R u65 Z70 65)⟩,Z989,(R u36 Z1822 36),Z2796⟩,⟨⟨Z400,Z3954,Z400,Z400⟩,(R u85 Z1169 85),Z2045,(R u121 Z2974 121)⟩,⟨⟨(R u108 Z595 108),Z4031,(R u108 Z595 108),(R u108 Z595 108)⟩,(R u27 Z1358 27),(R u46 Z2344 46),Z3327⟩,⟨⟨Z792,Z4134,Z792,Z792⟩,(R u63 Z1563 63),Z2630,Z3666⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3897,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1039 u92 92),(R u101 Z1898 101),Z2838⟩,⟨⟨(R u65 Z449 65),Z3973,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1214,(R u121 Z2106 121),Z3105⟩,⟨⟨Z647,Z4066,Z647,Z647⟩,(R u28 Z1410 28),(R u63 Z2394 63),Z3425⟩,⟨⟨Z814,Z4152,Z814,Z814⟩,Z1640,Z2654,Z3724⟩⟩,⟨⟨⟨Z178,Z3916,Z178,Z178⟩,Z1076,(R u37 Z1959 37),Z2896⟩,⟨⟨Z486,Z3992,Z486,Z486⟩,Z1232,(R u108 Z2202 108),(R Z3207 u110 110)⟩,⟨⟨(R u46 Z690 46),Z4086,(R u46 Z690 46),(R u46 Z690 46)⟩,Z1500,(R u108 Z2467 108),Z3517⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1692 65) 101),Z2680,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3791,(R u1 Z11 1),(R u1 Z11 1)⟩,Z902,(R u36 Z1723 36),Z2691⟩,⟨⟨(R Z190 u100 100),Z3922,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1083 21),(R u37 Z1971 37),Z2909⟩,⟨⟨Z499,Z3999,Z499,Z499⟩,(R u57 (R u27 Z1251 27) 57),(R u108 Z2255 108),(R u63 Z3231 63)⟩,⟨⟨(R Z719 u110 110),Z4091,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1514,(R Z2485 u110 110),Z3551⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3837,(R u1 Z43 1),(R u1 Z43 1)⟩,Z936,Z1785,Z2767⟩,⟨⟨Z343,Z3941,Z343,Z343⟩,(R u21 Z1140 21),(R u36 Z2017 36),(R u121 Z2936 121)⟩,⟨⟨Z547,Z4019,Z547,Z547⟩,(R Z1337 u92 92),(R Z2325 u110 110),(R Z3311 u127 127)⟩,⟨⟨Z777,(R Z4120 u106 106),Z777,Z777⟩,Z1542,Z2592,Z3645⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3878,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u28 Z1007 28),(R (R u36 Z1842 36) u44 44),Z2804⟩,⟨⟨Z405,Z3959,Z405,Z405⟩,Z1189,(R Z2058 u100 100),(R u121 Z3027 121)⟩,⟨⟨(R u108 Z609 108),(R Z4039 u106 106),(R u108 Z609 108),(R u108 Z609 108)⟩,(R u28 (R u27 Z1398 27) 28),(R u46 Z2349 46),Z3335⟩,⟨⟨Z798,Z4139,Z798,Z798⟩,Z1582,Z2643,Z3707⟩⟩,⟨⟨⟨Z141,Z3903,Z141,Z141⟩,(R u21 (R Z1059 u5 5) 21),(R u46 (R u37 Z1910 37) 46),(R Z2858 u127 127)⟩,⟨⟨Z463,Z3978,Z463,Z463⟩,Z1220,(R u46 Z2135 46),(R u121 Z3137 121)⟩,⟨⟨Z656,Z4072,Z656,Z656⟩,Z1447,Z2415,Z3449⟩,⟨⟨Z819,Z4158,Z819,Z819⟩,(R Z1653 u92 92),(R u36 Z2659 36),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R u65 Z21 65),(R u65 Z21 65)⟩,Z920,(R u36 Z1728 36),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z287,Z3927,Z287,Z287⟩,(R u85 Z1106 85),(R u101 Z1985 101),(R u57 Z2924 57)⟩,⟨⟨Z512,Z4003,Z512,Z512⟩,(R Z1282 u91 91),(R u108 (R (R Z2270 u100 100) u106 106) 108),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z724,Z4095,Z724,Z724⟩,Z1521,(R u121 Z2516 121),Z3574⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R u65 Z63 65),(R u65 Z63 65)⟩,Z959,Z1810,Z2777⟩,⟨⟨(R Z350 u69 69),Z3946,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1156 85),(R u36 Z2023 36),(R u121 Z2940 121)⟩,⟨⟨(R Z562 u91 91),Z4024,(R Z562 u91 91),(R Z562 u91 91)⟩,(R u28 (R u27 Z1342 27) 28),(R u46 Z2335 46),Z3317⟩,⟨⟨Z783,Z4125,Z783,Z783⟩,Z1546,Z2601,Z3654⟩⟩,⟨⟨⟨Z113,Z3882,Z113,Z113⟩,Z1022,(R u101 Z1889 101),Z2813⟩,⟨⟨(R u1 Z417 1),Z3964,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1197,Z2064,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z621,Z4043,Z621,Z621⟩,(R u28 (R u27 Z1402 27) 28),Z2383,Z3380⟩,⟨⟨Z806,Z4144,Z806,Z806⟩,Z1606,Z2647,Z3713⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3908,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1064 85),(R u101 Z1934 101),Z2865⟩,⟨⟨Z472,Z3983,Z472,Z472⟩,Z1225,(R (R Z2191 u44 44) u59 59),Z3158⟩,⟨⟨(R Z669 u69 69),Z4076,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1475 85),(R Z2429 u127 127),Z3475⟩,⟨⟨Z830,Z4165,Z830,Z830⟩,(R Z1657 u92 92),(R u36 Z2664 36),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R u65 Z26 65),(R u65 Z26 65)⟩,Z924,(R (R Z1762 u100 100) u106 106),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z293,Z3932,Z293,Z293⟩,(R u85 Z1110 85),(R u101 Z1996 101),(R u57 Z2928 57)⟩,⟨⟨Z530,Z4008,Z530,Z530⟩,(R u28 Z1299 28),(R u108 (R Z2274 u100 100) 108),Z3303⟩,⟨⟨Z762,Z4099,Z762,Z762⟩,Z1532,(R Z2565 u58 58),Z3591⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R u65 Z67 65),(R u65 Z67 65)⟩,Z981,(R Z1814 u100 100),Z2792⟩,⟨⟨Z379,Z3951,Z379,Z379⟩,(R u85 Z1166 85),(R u36 Z2029 36),(R u121 Z2944 121)⟩,⟨⟨(R u28 Z577 28),Z4028,(R u28 Z577 28),(R u28 Z577 28)⟩,(R u28 (R u27 Z1349 27) 28),(R u46 Z2341 46),Z3321⟩,⟨⟨Z789,Z4130,Z789,Z789⟩,(R u27 Z1559 27),(R Z2618 u59 59),Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1031,(R u101 Z1894 101),(R u63 Z2824 63)⟩,⟨⟨(R u65 Z440 65),(R Z3970 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1202,(R u57 Z2076 57),(R u108 Z3092 108)⟩,⟨⟨(R Z642 u5 5),Z4047,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u28 Z1407 28),Z2389,Z3410⟩,⟨⟨Z810,Z4149,Z810,Z810⟩,(R Z1630 u64 64),Z2651,Z3719⟩⟩,⟨⟨⟨Z172,Z3913,Z172,Z172⟩,(R u85 Z1069 85),(R u101 Z1941 101),(R Z2884 u64 64)⟩,⟨⟨Z478,Z3989,Z478,Z478⟩,Z1229,(R Z2196 u59 59),Z3199⟩,⟨⟨(R u46 Z681 46),Z4083,(R u46 Z681 46),(R u46 Z681 46)⟩,(R u85 Z1490 85),(R u46 Z2439 46),Z3496⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1672 1) 37),Z2675,Z3776⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3830,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z929,(R u36 Z1773 36),Z2753⟩,⟨⟨Z300,Z3936,Z300,Z300⟩,Z1129,(R u101 Z2000 101),(R u121 Z2932 121)⟩,⟨⟨Z539,Z4012,Z539,Z539⟩,Z1320,(R u46 (R u37 Z2284 37) 46),Z3307⟩,⟨⟨Z773,(R Z4116 u106 106),Z773,Z773⟩,Z1538,Z2588,Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,Z990,(R u36 Z1830 36),Z2797⟩,⟨⟨Z401,Z3955,Z401,Z401⟩,(R u85 Z1170 85),Z2046,(R u121 Z2976 121)⟩,⟨⟨(R u108 Z598 108),Z4032,(R u108 Z598 108),(R u108 Z598 108)⟩,(R (R u27 Z1367 27) u59 59),(R u46 Z2345 46),Z3328⟩,⟨⟨Z793,Z4135,Z793,Z793⟩,(R u63 (R u27 Z1566 27) 63),Z2636,Z3668⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3898,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1040 u92 92),(R u101 Z1901 101),Z2839⟩,⟨⟨(R u65 Z450 65),Z3974,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1215,(R u121 Z2109 121),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z648,(R Z4068 u106 106),Z648,Z648⟩,(R u28 Z1412 28),(R u63 Z2399 63),Z3432⟩,⟨⟨Z815,Z4154,Z815,Z815⟩,Z1641,(R u36 Z2655 36),Z3746⟩⟩,⟨⟨⟨Z179,Z3918,Z179,Z179⟩,(R u21 Z1077 21),(R u37 Z1960 37),Z2900⟩,⟨⟨Z488,(R Z3995 u106 106),Z488,Z488⟩,Z1235,(R u108 Z2203 108),(R Z3208 u110 110)⟩,⟨⟨(R u46 Z691 46),Z4087,(R u46 Z691 46),(R u46 Z691 46)⟩,Z1503,(R u108 Z2468 108),Z3521⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1698 65) 101),Z2682,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3810,(R u1 Z16 1),(R u1 Z16 1)⟩,Z903,(R u36 Z1724 36),(R Z2694 u100 100)⟩,⟨⟨Z247,Z3923,Z247,Z247⟩,(R u21 Z1085 21),(R u37 Z1972 37),Z2910⟩,⟨⟨Z502,Z4000,Z502,Z502⟩,(R u121 Z1268 121),(R u108 Z2256 108),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R Z720 u110 110),Z4092,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1515,Z2488,Z3563⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3840,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u27 Z945 27),Z1791,Z2768⟩,⟨⟨Z344,Z3942,Z344,Z344⟩,(R u21 Z1142 21),(R u36 Z2018 36),(R u121 Z2937 121)⟩,⟨⟨Z551,Z4020,Z551,Z551⟩,(R Z1338 u92 92),(R u46 Z2330 46),(R Z3312 u127 127)⟩,⟨⟨Z778,(R Z4121 u106 106),Z778,Z778⟩,Z1543,Z2593,Z3651⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1016,(R (R u36 Z1843 36) u44 44),Z2806⟩,⟨⟨Z406,Z3961,Z406,Z406⟩,Z1191,(R Z2059 u100 100),(R u121 Z3028 121)⟩,⟨⟨(R Z612 u92 92),Z4040,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u28 (R u27 Z1399 27) 28),(R u46 Z2353 46),Z3339⟩,⟨⟨Z799,Z4141,Z799,Z799⟩,Z1587,Z2644,Z3708⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3904,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1060 85),(R u37 Z1911 37),Z2859⟩,⟨⟨Z466,Z3979,Z466,Z466⟩,Z1221,(R (R Z2141 u44 44) u58 58),(R u121 Z3138 121)⟩,⟨⟨Z657,Z4073,Z657,Z657⟩,(R u21 Z1449 21),Z2417,Z3462⟩,⟨⟨Z820,Z4159,Z820,Z820⟩,(R Z1654 u92 92),(R u36 Z2661 36),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,Z921,Z1729,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z288,(R Z3929 u106 106),Z288,Z288⟩,(R u85 Z1107 85),(R u101 Z1987 101),(R u57 Z2925 57)⟩,⟨⟨(R u27 Z518 27),Z4004,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1288,(R u108 (R (R Z2271 u100 100) u106 106) 108),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z745,Z4096,Z745,Z745⟩,Z1527,Z2541,Z3578⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R u65 Z64 65),(R u65 Z64 65)⟩,Z968,Z1811,Z2778⟩,⟨⟨(R Z352 u69 69),Z3947,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1157 85),Z2025,(R u121 Z2941 121)⟩,⟨⟨(R Z564 u91 91),Z4025,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u28 (R u27 Z1344 27) 28),(R u46 Z2336 46),Z3318⟩,⟨⟨Z784,Z4126,Z784,Z784⟩,Z1550,Z2607,Z3656⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1025,(R u101 Z1890 101),(R u63 Z2814 63)⟩,⟨⟨Z429,Z3966,Z429,Z429⟩,Z1199,(R u57 Z2067 57),(R u108 Z3084 108)⟩,⟨⟨Z622,Z4044,Z622,Z622⟩,(R u28 (R u27 Z1403 27) 28),(R u63 Z2385 63),Z3395⟩,⟨⟨Z807,Z4145,Z807,Z807⟩,Z1608,Z2648,Z3715⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3909,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1065 85),(R u101 Z1935 101),(R Z2880 u64 64)⟩,⟨⟨Z474,Z3984,Z474,Z474⟩,Z1226,(R (R Z2193 u44 44) u59 59),(R u46 Z3166 46)⟩,⟨⟨(R Z670 u69 69),Z4077,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1481 85),(R Z2432 u127 127),Z3488⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1658 u92 92),(R u36 Z2666 36),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3827,(R u65 Z27 65),(R u65 Z27 65)⟩,Z925,Z1765,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z296 u69 69),Z3933,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1111 85),(R u101 Z1997 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u27 Z531 27),Z4009,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u28 Z1302 28),(R u108 (R (R Z2275 u100 100) u106 106) 108),Z3304⟩,⟨⟨Z765,Z4100,Z765,Z765⟩,Z1533,(R Z2566 u58 58),Z3598⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z983 u91 91),(R u36 Z1819 36),Z2793⟩,⟨⟨Z385,Z3952,Z385,Z385⟩,(R u85 Z1167 85),(R u36 Z2030 36),(R u121 Z2945 121)⟩,⟨⟨(R u28 Z579 28),Z4029,(R u28 Z579 28),(R u28 Z579 28)⟩,(R u27 Z1352 27),(R u46 Z2342 46),Z3322⟩,⟨⟨Z790,Z4131,Z790,Z790⟩,(R u63 (R u27 Z1560 27) 63),(R Z2619 u59 59),Z3663⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3895,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1036 u92 92),(R u101 Z1895 101),(R u63 Z2826 63)⟩,⟨⟨(R u65 Z441 65),Z3971,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1203,(R u57 Z2080 57),(R u108 Z3095 108)⟩,⟨⟨(R Z643 u5 5),Z4048,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u28 Z1408 28),(R u63 Z2390 63),Z3412⟩,⟨⟨Z811,Z4150,Z811,Z811⟩,Z1634,Z2652,Z3721⟩⟩,⟨⟨⟨Z173,Z3914,Z173,Z173⟩,(R u85 Z1073 85),(R Z1957 u110 110),(R Z2885 u64 64)⟩,⟨⟨Z479,Z3990,Z479,Z479⟩,Z1230,(R u108 Z2198 108),(R Z3205 u110 110)⟩,⟨⟨(R u46 Z684 46),Z4084,(R u46 Z684 46),(R u46 Z684 46)⟩,(R u85 Z1493 85),(R (R Z2460 u44 44) u64 64),Z3501⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1677 1) 37),Z2677,Z3778⟩⟩⟩,⟨⟨⟨⟨Z35,Z3831,Z35,Z35⟩,Z930,(R u36 Z1774 36),Z2764⟩,⟨⟨Z331,Z3937,Z331,Z331⟩,(R u21 Z1130 21),Z2009,(R u121 Z2933 121)⟩,⟨⟨Z542,Z4013,Z542,Z542⟩,Z1331,(R u101 Z2317 101),Z3308⟩,⟨⟨Z774,(R Z4117 u106 106),Z774,Z774⟩,Z1539,Z2589,Z3616⟩⟩,⟨⟨⟨Z87,Z3875,Z87,Z87⟩,Z992,(R u36 Z1837 36),Z2799⟩,⟨⟨Z402,Z3956,Z402,Z402⟩,(R u85 Z1171 85),Z2051,(R u121 Z2977 121)⟩,⟨⟨(R u108 Z600 108),Z4035,(R u108 Z600 108),(R u108 Z600 108)⟩,(R u28 (R u27 Z1395 27) 28),(R u46 Z2346 46),Z3330⟩,⟨⟨Z795,Z4136,Z795,Z795⟩,(R u63 Z1569 63),Z2639,Z3670⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3899,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1041 u92 92),(R u101 (R Z1904 u69 69) 101),Z2851⟩,⟨⟨Z455,Z3975,Z455,Z455⟩,Z1216,(R Z2112 u106 106),(R u57 Z3112 57)⟩,⟨⟨Z650,Z4069,Z650,Z650⟩,(R u28 Z1413 28),(R u63 Z2401 63),Z3433⟩,⟨⟨Z816,Z4155,Z816,Z816⟩,Z1646,Z2656,Z3752⟩⟩,⟨⟨⟨Z181,Z3919,Z181,Z181⟩,(R u21 Z1078 21),(R u37 Z1962 37),Z2906⟩,⟨⟨Z491,(R Z3996 u106 106),Z491,Z491⟩,(R u57 (R u27 Z1239 27) 57),(R u108 Z2205 108),(R Z3209 u110 110)⟩,⟨⟨Z698,Z4088,Z698,Z698⟩,Z1504,(R u108 Z2478 108),Z3524⟩,⟨Z883,(R u101 (R u65 Z1703 65) 101),Z2684,Z3786⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
