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
private def s2693023 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 434201) (lf 9298240007368015970476) (lf 136351522422836)) (node (lf 7674638256168252850312) (lf 1630403) (lf 25636487230) (lf 16107044971)) (node (lf 53328528777241) (lf 123709085556881) (lf 3457383) (lf 53328528777241)) (node (lf 1532067) (lf 17248821471) (lf 10603487262) (lf 1532067))) (node (node (lf 11074117765) (lf 16845889723) (lf 132507192107185) (lf 14362001475)) (node (lf 1677910035) (lf 1035945575865442498) (lf 1157561459784024256) (lf 1677910035)) (node (lf 106113677893785) (lf 14967038151) (lf 85771570872336) (lf 106113677893785)) (node (lf 11745419407) (lf 1612345848116068390) (lf 12080021539) (lf 11745419407))) (node (node (lf 2751602697) (lf 139101174472861) (lf 991333) (lf 15033172052)) (node (lf 10805780629) (lf 1794243) (lf 3359031) (lf 10805780629)) (node (lf 125906229469349) (lf 68725987057749) (lf 10200834072) (lf 125906229469349)) (node (lf 106114751766697) (lf 7584161893) (lf 1925155) (lf 106114751766697))) (node (node (lf 1171471) (lf 1581121) (lf 140754200477928) (lf 15033262176)) (node (lf 122608365609119) (lf 6376005711) (lf 3359063) (lf 122608365609119)) (node (lf 3288670247) (lf 53332690001951) (lf 138548666662936) (lf 3288670247)) (node (lf 12550824083) (lf 893035) (lf 11275165736) (lf 12550824083)))) (node (node (node (lf 1204359) (lf 991297) (lf 7584211023) (lf 12885590080)) (node (lf 14161191059) (lf 6778691653) (lf 141304224751857) (lf 16912449643)) (node (lf 35736342700049) (lf 1080987069898670224) (lf 3457393) (lf 35736342700049)) (node (lf 11879686285) (lf 15504023779) (lf 105563719991326) (lf 11879686285))) (node (node (lf 13221798021) (lf 1548349) (lf 8892402629997261095088) (lf 15301640259)) (node (lf 5838725143) (lf 1477224662940811272) (lf 3350935) (lf 5838725143)) (node (lf 123708011454617) (lf 16711950551) (lf 98965710602256) (lf 123708011454617)) (node (lf 16040452239) (lf 131407143297191) (lf 1597475) (lf 16040452239))) (node (node (lf 92919001325703) (lf 139100905906333) (lf 1024085) (lf 16107044948)) (node (lf 87421711769747) (lf 7315529805) (lf 3375425) (lf 87421711769747)) (node (lf 125906229436549) (lf 139103053766813) (lf 105563317338136) (lf 125906229436549)) (node (lf 132504104607917) (lf 8121032745) (lf 16644333688) (lf 132504104607917))) (node (node (lf 96217938927759) (lf 141300197744817) (lf 2072701) (lf 138553498501216)) (node (lf 8191210140627843104918) (lf 16040714439) (lf 3539287) (lf 8191210140627843104918)) (node (lf 1044931881915957412) (lf 6376054815) (lf 92369446043676) (lf 1044931881915957412)) (node (lf 103915996881045) (lf 2056427) (lf 138549740404776) (lf 103915996881045)))) (node (node (node (lf 1597587) (lf 3557105689) (lf 132507191861423) (lf 126456722931776)) (node (lf 46731190542357) (lf 1630279) (lf 141304224686273) (lf 138555109113976)) (node (lf 88521357631641) (lf 1531274456545656852) (lf 3391869) (lf 88521357631641)) (node (lf 15906349229) (lf 1062977070778040516) (lf 123155906297886) (lf 15906349229))) (node (node (lf 13355786375) (lf 103916399665309) (lf 2023651) (lf 1925187)) (node (lf 87421443301511) (lf 12175328519692063703106) (lf 3383707) (lf 87421443301511)) (node (lf 1351843) (lf 16644833494) (lf 9664364560) (lf 1351843)) (node (lf 62126769446953) (lf 9076843046387410583718) (lf 14362001443) (lf 62126769446953))) (node (node (lf 92919001391241) (lf 4362592287) (lf 696373) (lf 125358687682646)) (node (lf 981886983952621714) (lf 15906513101) (lf 3408201) (lf 981886983952621714)) (node (lf 1368103) (lf 1008927827197264028) (lf 117657945423896) (lf 1368103)) (node (lf 132504104607889) (lf 136905372803303) (lf 105564391079976) (lf 132504104607889))) (node (node (lf 113811198828687) (lf 1153027620231151792) (lf 141304224522429) (lf 131956697071716)) (node (lf 1318945) (lf 8781650092566125265038) (lf 3440993) (lf 1318945)) (node (lf 10994736881380318609442) (lf 1008928926708908190) (lf 10469670940) (lf 10994736881380318609442)) (node (lf 846776247694688404) (lf 110016824868412175078228012) (lf 12080283700) (lf 846776247694688404)))) (node (node (node (lf 10000343173) (lf 12819341499) (lf 13577312605488510992464) (lf 136352327729216)) (node (lf 99516071190661) (lf 56630687948871) (lf 141303956119745) (lf 99516071190661)) (node (lf 123705863954585) (lf 188022327394326) (lf 3441023) (lf 123705863954585)) (node (lf 12819243183) (lf 1062977070777794724) (lf 136350046027806) (lf 12819243183))) (node (node (lf 13356032135) (lf 106115557138589) (lf 1859763) (lf 16644595832)) (node (lf 1253401) (lf 1925325) (lf 3522841) (lf 1253401)) (node (lf 99517413531813) (lf 14832853147) (lf 136349106503696) (lf 99517413531813)) (node (lf 97318524493969) (lf 7047274597) (lf 15301640227) (lf 97318524493969))) (node (node (lf 95118293082253) (lf 106115691405471) (lf 2039929) (lf 136353804124246)) (node (lf 8117414157133615890572) (lf 13758931085) (lf 3244363) (lf 8117414157133615890572)) (node (lf 127004935774343) (lf 53332690034775) (lf 10201423896) (lf 127004935774343)) (node (lf 8855301943827497320592) (lf 132506789388457) (lf 117659019165736) (lf 8855301943827497320592))) (node (node (lf 82209907429036952849055752) (lf 1153027620096835744) (lf 1153060609606779068) (lf 15772467302)) (node (lf 35736342749209) (lf 7583965201) (lf 3539297) (lf 35736342749209)) (node (lf 1925293) (lf 12986944728738600452128) (lf 126454307012636) (lf 1925293)) (node (lf 319511) (lf 139104396091565) (lf 126455917625396) (lf 319511))))) (node (node (node (node (lf 1106053) (lf 991285) (lf 9298226494919463764140) (lf 138550545711156)) (node (lf 7674638256168252833928) (lf 1859779) (lf 25636356158) (lf 16108052592)) (node (lf 35736342732817) (lf 132506252353681) (lf 3506535) (lf 35736342732817)) (node (lf 1053944579064430754) (lf 15101305041) (lf 10940039198) (lf 1053944579064430754))) (node (node (lf 13221601413) (lf 12550824091) (lf 141303419347121) (lf 14362894422)) (node (lf 1677910023) (lf 963883583311200390) (lf 3227907) (lf 1677910023)) (node (lf 106113677893777) (lf 16577716439) (lf 86871082516496) (lf 106113677893777)) (node (lf 16040452263) (lf 13208364209916567142438) (lf 12080930868) (lf 16040452263))) (node (node (lf 2751668233) (lf 103915996946589) (lf 991317) (lf 15301640276)) (node (lf 10268876937) (lf 1925339) (lf 3506487) (lf 10268876937)) (node (lf 125905424130181) (lf 53332555767837) (lf 10939990040) (lf 125905424130181)) (node (lf 97318390276241) (lf 7047258153) (lf 16107044899) (lf 97318390276241))) (node (node (lf 9961593105864873598982) (lf 4362592289) (lf 16980599003) (lf 15772418144)) (node (lf 105014032031887) (lf 14027448519) (lf 3424599) (lf 105014032031887)) (node (lf 97318121824421) (lf 6510338127) (lf 86871887822876) (lf 97318121824421)) (node (lf 1482805) (lf 1941739) (lf 15771959336) (lf 1482805)))) (node (node (node (lf 1335431) (lf 335897) (lf 7584210991) (lf 117660629778496)) (node (lf 7748434236364146507923) (lf 5704818693) (lf 141304224751841) (lf 16913358972)) (node (lf 53328528744465) (lf 1080987069898653840) (lf 3482023) (lf 53328528744465)) (node (lf 15906250925) (lf 1876069) (lf 13087522846) (lf 15906250925))) (node (node (lf 1105927) (lf 106115557187765) (lf 9445818464106941382832) (lf 15302418532)) (node (lf 5838659591) (lf 1477237857080344584) (lf 3416479) (lf 5838659591)) (node (lf 123708011454609) (lf 15101255833) (lf 105562780467216) (lf 123708011454609)) (node (lf 8781505959783715618958) (lf 9076870068535266394310) (lf 1335363) (lf 8781505959783715618958))) (node (node (lf 84122371432581) (lf 9298023808194401632412) (lf 1024053) (lf 16643981396)) (node (lf 120407194837147) (lf 7315497029) (lf 3547567) (lf 120407194837147)) (node (lf 6641602578041397330052) (lf 139103322218701) (lf 10201096216) (lf 6641602578041397330052)) (node (lf 106114751733905) (lf 132506789404901) (lf 16912449571) (lf 106114751733905))) (node (node (lf 113810124972175) (lf 141300197728433) (lf 1711436585126035516) (lf 126459138850916)) (node (lf 8191210140627843104910) (lf 13893165199) (lf 3318163) (lf 8191210140627843104910)) (node (lf 1044928033423917192) (lf 122610245099679) (lf 98966515908636) (lf 1044928033423917192)) (node (lf 103366241173668) (lf 1941613) (lf 105565196386356) (lf 103366241173668)))) (node (node (node (lf 873787397950718084) (lf 8120606745) (lf 131407143362735) (lf 12885778496)) (node (lf 99516071190675) (lf 6912925767) (lf 141304224555201) (lf 99516071190675)) (node (lf 106113677910173) (lf 1761367) (lf 3416479) (lf 106113677910173)) (node (lf 8707709976289488437388) (lf 1062977070778040484) (lf 125354929586206) (lf 8707709976289488437388))) (node (node (lf 11208351879) (lf 139100906021045) (lf 2023603) (lf 16107044931)) (node (lf 118208171548823) (lf 1695949) (lf 3326223) (lf 118208171548823)) (node (lf 1368227) (lf 15034138776) (lf 117657408552976) (lf 1368227)) (node (lf 62125695639569) (lf 9076870068535266164902) (lf 14362632278) (lf 62125695639569))) (node (node (lf 684626317392527492) (lf 516155) (lf 16712130791) (lf 126458199326806)) (node (lf 121506572181645) (lf 14027432077) (lf 3424585) (lf 121506572181645)) (node (lf 6912548903) (lf 1135030266232520860) (lf 123155503644696) (lf 6912548903)) (node (lf 7084346957107568115856) (lf 132506789404841) (lf 11274838056) (lf 7084346957107568115856))) (node (node (lf 927837190414786694) (lf 1153027620231151776) (lf 139104127525053) (lf 136354743648356)) (node (lf 18144022470681) (lf 1712209) (lf 3473761) (lf 18144022470681)) (node (lf 1433773) (lf 1843297) (lf 117658213859356) (lf 1433773)) (node (lf 103366241058964) (lf 139104396091621) (lf 117659824472116) (lf 103366241058964)))) (node (node (node (lf 11074084997) (lf 12685107355) (lf 13577312605488510992432) (lf 138551351017536)) (node (lf 99516339626117) (lf 98531217821735768159698950) (lf 141303419248833) (lf 99516339626117)) (node (lf 106113677910161) (lf 1540282755446259734) (lf 3473791) (lf 106113677910161)) (node (lf 11879702671) (lf 1892455) (lf 138549069316126) (lf 11879702671))) (node (node (lf 7305658333200028598407) (lf 139101174472885) (lf 1728691) (lf 16912449603)) (node (lf 10330320810210796666888) (lf 1695939) (lf 3522847) (lf 10330320810210796666888)) (node (lf 95119098552453) (lf 14967070875) (lf 138548129792016) (lf 95119098552453)) (node (lf 132503030849705) (lf 7584161895) (lf 15302156388) (lf 132503030849705))) (node (node (lf 112710479126669) (lf 106115691307167) (lf 17249018103) (lf 138552827412566)) (node (lf 1302559) (lf 15906611405) (lf 3293515) (lf 1302559)) (node (lf 783718705347707014) (lf 6510338139) (lf 15771828248) (lf 783718705347707014)) (node (lf 8855301943827497287824) (lf 136904835899561) (lf 123156577386536) (lf 8855301943827497287824))) (node (node (lf 6493974569610265067656) (lf 565315) (lf 1139548160517701820) (lf 131956831289446)) (node (lf 53328528793625) (lf 62128917192721) (lf 3359079) (lf 53328528793625)) (node (lf 1433763) (lf 1585320401457250336) (lf 131951865233436) (lf 1433763)) (node (lf 170428463366166) (lf 139104127590605) (lf 12080472116) (lf 170428463366166))))) (node (node (node (node (lf 1335429) (lf 532521) (lf 1957999) (lf 12885450816)) (node (lf 10134659219) (lf 1613893) (lf 210014103650366) (lf 16643981419)) (node (lf 53328528777233) (lf 1080987069898670284) (lf 3342701) (lf 53328528777233)) (node (lf 11879686309) (lf 15101304993) (lf 92369580261406) (lf 11879686309))) (node (node (lf 11074183301) (lf 16845856923) (lf 9445818464107210014928) (lf 15033172035)) (node (lf 5838675991) (lf 1035941177349128326) (lf 3252619) (lf 5838675991)) (node (lf 123708011454621) (lf 14430036119) (lf 10939924496) (lf 123708011454621)) (node (lf 12819226767) (lf 128108608413863) (lf 12885426211) (lf 12819226767))) (node (node (lf 84122371432583) (lf 139100905971885) (lf 991285) (lf 15435874388)) (node (lf 10805780617) (lf 1053962173398220994) (lf 3522871) (lf 10805780617)) (node (lf 99517413499013) (lf 68725987057693) (lf 92369177608216) (lf 99517413499013)) (node (lf 132503030833321) (lf 8121098345) (lf 16107462768) (lf 132503030833321))) (node (node (lf 87420906365063) (lf 11806208975238779502624) (lf 16980598971) (lf 131956428636256)) (node (lf 7010483411371519295630) (lf 14966989007) (lf 3473751) (lf 7010483411371519295630)) (node (lf 92919941079177) (lf 6510338079) (lf 10469269532) (lf 92919941079177)) (node (lf 103915996995733) (lf 1958123) (lf 131952670539816) (lf 103915996995733)))) (node (node (node (lf 1597575) (lf 991273) (lf 132507192058063) (lf 123158187999296)) (node (lf 1220629) (lf 125907840311429) (lf 141304224751809) (lf 136355548954736)) (node (lf 53330676293657) (lf 14698602707) (lf 3506545) (lf 53330676293657)) (node (lf 11611185293) (lf 130307497681061) (lf 10603888670) (lf 11611185293))) (node (node (lf 9597689991) (lf 106115557187741) (lf 9445818463007429755056) (lf 15435874371)) (node (lf 87421443301523) (lf 1477237857751449608) (lf 3449251) (lf 87421443301523)) (node (lf 1335331) (lf 16711868569) (lf 9664225296) (lf 1335331)) (node (lf 1450033) (lf 9076870068535266394278) (lf 688163) (lf 1450033))) (node (node (lf 92918464454789) (lf 1564735) (lf 827477) (lf 16912449620)) (node (lf 102815008776339) (lf 14027432133) (lf 3342663) (lf 102815008776339)) (node (lf 8412490009117514285188) (lf 139103322218653) (lf 13087473688) (lf 8412490009117514285188)) (node (lf 132504104607913) (lf 136904835916005) (lf 16912769148) (lf 132504104607913))) (node (node (lf 96217938911367) (lf 141300197728417) (lf 141304224768189) (lf 15301697636)) (node (lf 8191210140627843072142) (lf 16040845519) (lf 3375457) (lf 8191210140627843072142)) (node (lf 1044931881915957384) (lf 122609976598687) (lf 105563585773596) (lf 1044931881915957384)) (node (lf 103366241173652) (lf 68727060930637) (lf 12080144436) (lf 103366241173652)))) (node (node (node (lf 1089541) (lf 8120705065) (lf 1080995317913600174) (lf 15772155968)) (node (lf 99516339626131) (lf 5839052807) (lf 141303956250849) (lf 99516339626131)) (node (lf 88521357598865) (lf 188022797295686) (lf 3359103) (lf 88521357598865)) (node (lf 1433647) (lf 1044961022799544484) (lf 126454441230366) (lf 1433647))) (node (node (lf 13355835527) (lf 139100906021021) (lf 2056419) (lf 16107724912)) (node (lf 118207768879239) (lf 1679555) (lf 3522833) (lf 118207768879239)) (node (lf 1466531) (lf 16644833432) (lf 123154966773776) (lf 1466531)) (node (lf 62126769446929) (lf 9076870067985174806694) (lf 15033172003) (lf 62126769446929))) (node (node (lf 756688309476966532) (lf 516143) (lf 16712130775) (lf 15772336214)) (node (lf 6936696433977169445004) (lf 14832738501) (lf 3457353) (lf 6936696433977169445004)) (node (lf 96218610196615) (lf 1135030266232406172) (lf 125354526933016) (lf 96218610196615)) (node (lf 8855301943827497320616) (lf 136904835915945) (lf 13087604776) (lf 8855301943827497320616))) (node (node (lf 1187857) (lf 9445602264933595480224) (lf 1153060609606910172) (lf 138553766936676)) (node (lf 18144022470673) (lf 7584096337) (lf 3490145) (lf 18144022470673)) (node (lf 1417379) (lf 1585320401457348688) (lf 123155772080156) (lf 1417379)) (node (lf 516135) (lf 132507057823949) (lf 123157382692916) (lf 516135)))) (node (node (node (lf 13221568645) (lf 12819325107) (lf 13577312605488242360368) (lf 688195)) (node (lf 702645114753925252) (lf 127008023109831) (lf 1157563659344281824) (lf 702645114753925252)) (node (lf 123708011454623) (lf 14967038163) (lf 3506559) (lf 123708011454623)) (node (lf 16040468655) (lf 1612349146718330950) (lf 11274616867) (lf 16040468655))) (node (node (lf 1122313) (lf 106115557073053) (lf 1126035161941164210) (lf 16913031292)) (node (lf 10268893333) (lf 1794255) (lf 3309867) (lf 10268893333)) (node (lf 125905692598437) (lf 9224371956933029675162) (lf 85772107743256) (lf 125905692598437)) (node (lf 106114751783057) (lf 62129454243881) (lf 15435874339) (lf 106114751783057))) (node (node (lf 918828891648401540) (lf 105565935583406) (lf 16712130793) (lf 125359358771296)) (node (lf 86441664369572614550765582) (lf 14832738445) (lf 3342667) (lf 86441664369572614550765582)) (node (lf 1035923583015338118) (lf 53332690001999) (lf 131951596797976) (lf 1035923583015338118)) (node (lf 12550840499) (lf 136905372803241) (lf 125355600674856) (lf 12550840499))) (node (node (lf 7674566190327676371080) (lf 581699) (lf 1153060608667254972) (lf 136354877866086)) (node (lf 53328528793617) (lf 132506252353743) (lf 3408231) (lf 53328528793617)) (node (lf 1532079) (lf 1585320401323032608) (lf 136349911810076) (lf 1532079)) (node (lf 532533) (lf 139104127590573) (lf 15772057652) (lf 532533))))) (node (node (node (node (lf 1597573) (lf 532505) (lf 7584211047) (lf 13087801408)) (node (lf 10403094675) (lf 5704884293) (lf 210014103650366) (lf 16644923512)) (node (lf 53330676293661) (lf 1008921229322190992) (lf 3375473) (lf 53330676293661)) (node (lf 12685025453) (lf 15101206689) (lf 98966650126366) (lf 12685025453))) (node (node (lf 13221666949) (lf 9224227824150620029082) (lf 9445818464107210014896) (lf 15033983072)) (node (lf 5838659603) (lf 1477237857751449668) (lf 3326211) (lf 5838659603)) (node (lf 106113677861009) (lf 9076798001593970114710) (lf 92368640737296) (lf 106113677861009)) (node (lf 16040583343) (lf 127008828350631) (lf 12886237248) (lf 16040583343))) (node (node (lf 92918464454791) (lf 139100905971869) (lf 1024101) (lf 1925204)) (node (lf 720660063086346376) (lf 1679437) (lf 3350935) (lf 720660063086346376)) (node (lf 125906229502117) (lf 139103322218715) (lf 98966247473176) (lf 125906229502117)) (node (lf 106114751766673) (lf 7584161833) (lf 16643981347) (lf 106114751766673))) (node (node (lf 113809185431687) (lf 141300197744829) (lf 16846119099) (lf 136354475212896)) (node (lf 8191075032088930599054) (lf 14966972615) (lf 3490135) (lf 8191075032088930599054)) (node (lf 792726454291169416) (lf 6376087639) (lf 10940022812) (lf 792726454291169416)) (node (lf 99517816152213) (lf 1925347) (lf 136350717116456) (lf 99517816152213)))) (node (node (node (lf 1335443) (lf 991257) (lf 132507192058031) (lf 125357211287616)) (node (lf 46730922074131) (lf 112163408068740) (lf 141304224686305) (lf 138554572243056)) (node (lf 53330676293649) (lf 14430134419) (lf 3449251) (lf 53330676293649)) (node (lf 15906218149) (lf 130307766132901) (lf 117658348077086) (lf 15906218149))) (node (node (lf 11208302727) (lf 139101174472891) (lf 2056439) (lf 15436636262)) (node (lf 118207768879251) (lf 1477237857751433224) (lf 3547567) (lf 118207768879251)) (node (lf 319523) (lf 16711950489) (lf 13087408144) (lf 319523)) (node (lf 35737416572945) (lf 8781695141208057757862) (lf 1335380) (lf 35737416572945))) (node (node (lf 92919001325701) (lf 532543) (lf 827445) (lf 123159664394326)) (node (lf 981886983818403986) (lf 14832771277) (lf 3375433) (lf 981886983818403986)) (node (lf 8412526040113556504708) (lf 139103053652125) (lf 10201235480) (lf 8412526040113556504708)) (node (lf 132503030800529) (lf 128108608659625) (lf 98967321215016) (lf 132503030800529))) (node (node (lf 113810124955783) (lf 869299194305052832) (lf 141304224653501) (lf 15772450916)) (node (lf 8191210140077751713934) (lf 16040714383) (lf 3408225) (lf 8191210140077751713934)) (node (lf 1044931881915941000) (lf 1008928926708973774) (lf 13087506460) (lf 1044931881915941000)) (node (lf 99517749035156) (lf 68727060930605) (lf 13087703092) (lf 99517749035156)))) (node (node (node (lf 9463472261) (lf 8120705049) (lf 1974385) (lf 131954281152576)) (node (lf 99516339658901) (lf 6912794631) (lf 141303956250817) (lf 99516339658901)) (node (lf 106113677910169) (lf 188022797295638) (lf 3383707) (lf 106113677910169)) (node (lf 11879702695) (lf 1062975421309026468) (lf 131951999451166) (lf 11879702695))) (node (node (lf 13355901063) (lf 106115557138605) (lf 2056371) (lf 16643981379)) (node (lf 118208171532435) (lf 1794253) (lf 3375385) (lf 118208171532435)) (node (lf 1859747) (lf 14967087323) (lf 125353990062096) (lf 1859747)) (node (lf 106114751783081) (lf 1908841) (lf 15033720928) (lf 106114751783081))) (node (node (lf 24740957921293) (lf 516127) (lf 16577781975) (lf 131955757547606)) (node (lf 8117414157133615939732) (lf 15906480325) (lf 3490121) (lf 8117414157133615939732)) (node (lf 127005338443943) (lf 1826911) (lf 126454038577176) (lf 127005338443943)) (node (lf 8855234388183685070992) (lf 136905372803301) (lf 11274977320) (lf 8855234388183685070992))) (node (node (lf 82209907429036952849072136) (lf 1153027620231053472) (lf 1153060609606910140) (lf 15435915366)) (node (lf 53328528793629) (lf 6510223377) (lf 3514795) (lf 53328528793629)) (node (lf 1532077) (lf 1585320401457348640) (lf 125354795368476) (lf 1532077)) (node (lf 516119) (lf 132507057823917) (lf 125356405981236) (lf 516119)))) (node (node (node (lf 10000375941) (lf 12819325083) (lf 13577312604388730732592) (lf 1597524)) (node (lf 1237015) (lf 127008023044231) (lf 1157563658807279808) (lf 1237015)) (node (lf 88521223381137) (lf 14430134471) (lf 83572547584016) (lf 88521223381137)) (node (lf 12819226791) (lf 1612349146718330918) (lf 11275624488) (lf 12819226791))) (node (node (lf 1677860873) (lf 139101174472877) (lf 1024121) (lf 14362001492)) (node (lf 10805780631) (lf 1925327) (lf 3326251) (lf 10805780631)) (node (lf 99517145063557) (lf 1810525) (lf 86871619387416) (lf 99517145063557)) (node (lf 132504104607919) (lf 7047274537) (lf 15436374118) (lf 132504104607919))) (node (node (lf 918828892453707908) (lf 105015844126878) (lf 17249018089) (lf 126458870415456)) (node (lf 105014166282391) (lf 15906480269) (lf 3391829) (lf 105014166282391)) (node (lf 1384489) (lf 6510338135) (lf 136349643374616) (lf 1384489)) (node (lf 12148170899) (lf 1117024664621465828) (lf 126455112319016) (lf 12148170899))) (node (node (lf 7674638247921714299016) (lf 1614019) (lf 25636487262) (lf 138553901154406)) (node (lf 53330676293663) (lf 123709085573265) (lf 3424615) (lf 53330676293663)) (node (lf 1925295) (lf 15101321437) (lf 138548935098396) (lf 1925295)) (node (lf 434217) (lf 8855504637150434525356) (lf 131953475846196) (lf 434217))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc52349c2930629 0x7ca14cc29906ba 0x1a5604d81450486 0x1a5e04d813f03e5) (w 0x7b234cc2570905 0x145c270469b8472 0x130234fc4cf0d3b 0xd9434c44c18a2e)) (q (w 0x144628985108d43 0x1202039c1a900e5 0x26400946a3880e 0x145c28a46a58126) (w 0x2b405880128d4f 0x180c1f985f68d53 0x122c30646ab8bfe 0x126430d46ad891a))) (q (q (w 0x11d2357c6ad0cd2 0x96c0c146b1885e 0x45c2c846b384b2 0x145c27646b58252) (w 0xdec35cc5150d6f 0x140428584e48d77 0x1afe28984de8d7b 0xc5435bc6b709c1)) (q (w 0x13d627b84f48d83 0x137c25584ef06f9 0x7de0fb84828957 0x60a361c24f0905) (w 0x73413c46c58382 0x1b2616f847a8d8f 0x11f2365c5170a0d 0x10dc23b46cd87e6)))) (q (q (q (w 0x1b460a081ea8d9f 0x136a369c4ed06f5 0x5c415884bd09d6 0x136e0ef81ec897b) (w 0x11e2275c1cd04e1 0x12a425f46d58476 0x91c23c417182e2 0x1b5e2328182897f)) (q (w 0x1b661bc86b90d31 0x1b6e2b880970be1 0x4a36ec1850305 0x7b236fc5c90c72) (w 0x4a430446e1848e 0x4a430546e38c82 0x4cc0b546e58c9e 0x145c27d46e78262))) (q (q (w 0x1bae1f984248dd3 0x12fa28ac6cb0a29 0x126c21544bf869a 0x12c427d839c8d97) (w 0x4e40b746ed880e 0x138418b46ef8382 0x1bce27686f18962 0x162c00946f586f6)) (q (w 0x2cc05a80af0b06 0x188c354858e815f 0x1bd2057c0af0b66 0x90413c458386be) (w 0x4141bc458b8242 0x1bde0ff85d88deb 0x9ba37cc4030851 0x100237dc19f032e))))) (q (q (q (q (w 0xcec1b746fd85ae 0xdbe07680e505ce 0xc52233c4670879 0x3fc29f46ff86be) (w 0x1c0e28784e28e03 0x1c1e18a87058a32 0x13c4384c50f09a5 0xdec386c2ad0e17)) (q (w 0x1002387c10f0082 0x1c461c88395031e 0x10040c5818f02dd 0x8cc12281828e27) (w 0x1c5e10285448e2b 0x12c625884e10dfd 0x137e26f851309a1 0xdcc289c3130665))) (q (q (w 0x1c6e22685548e33 0x7640b1818b0726 0x151a0b1c19703b6 0x60c0ee81d983fa) (w 0x15242ad81330386 0x114c231843d091a 0x70e0cb83a7061a 0x4cc0cb816302b6)) (q (w 0x12342a783a50072 0xe9c38c85510912 0x4ec026816e83b7 0x77c0ee80130306) (w 0x15140ab81fd0a8e 0xe40998281040a 0x7ca38ec55b074a 0x4ec122816f0032)))) (q (q (q (w 0x77c0ee80130306 0x4ee2ad81fd0a8e 0x14f238fc13302ae 0xcfc1a1833d0196) (w 0x14fc25684f106fa 0x1c3c156836509a6 0x43c38f85450082 0xa440ed871d0a3e)) (q (w 0x15242a783a50072 0x12242ae82f5091a 0xc342298463087a 0xa042ad829d058a) (w 0x32e1d387190aa2 0x55c09d81c302c5 0x10f406583c70a8a 0xa04162830d08c6))) (q (q (w 0xe9401c813308a6 0xa742a7855b074e 0x12342a487190aa2 0x60a065c4890aba) (w 0xfec1c9413b83ba 0x70e232843c82c7 0x4f4009818303c2 0xfec1c88393051a)) (q (w 0x114c14081570e36 0x153c2ad80390266 0xc7c38b83a5074e 0x152438c85510196) (w 0x9240c140cb891a 0x1ae424141db846a 0x39c10f825c846b 0x12a4253424981da)))))) (q (q (q (q (q (w 0x62c21186fc84bb 0x5041c9816f072a 0x108e2248560851b 0x4cc0ad44a78a9e) (w 0x32e06584a68953 0x1474253c4f506e9 0x139a256c6a106ca 0x1bf626184d389ee)) (q (w 0x4c26dc09509b5 0xc84151470f8d2e 0x32c17380390502 0x1c5e22984608197) (w 0x32e065871d874a 0x14aa360c6c106ed 0xbd41be471f8102 0x1c8e27b84d68e43))) (q (q (w 0x1aca25cc4af0971 0x44c13c8277047a 0x1c9e17d837a8e4b 0x2394c2010be1) (w 0xaa2251c4a50946 0x3b2252c31109be 0xc1c21244df8226 0x10ac1688402860f)) (q (w 0xd942c74403884e 0xc34233472b86be 0x119e14485dc861b 0x4a257c4af0989) (w 0x55c0c144c583be 0xbd41e382ac8e5b 0x7416b828e8e5f 0x5041468393072a)))) (q (q (q (w 0x1cce385837c8e63 0xaaa39ac2f5054d 0x136415842ab8086 0x1cde11c870e89b3) (w 0x60a39cc22b0305 0x1312121c2430462 0x13160f981ed027e 0x13cc284c50b0a11)) (q (w 0x1cf61be841f0e77 0xf041be870b054d 0xa9a385c2f50512 0x174239fc2890782) (w 0x32c3a0c20b040e 0x1d1638e848d0e87 0x60a3a3c2070c2d 0x70e09c81df0386))) (q (q (w 0x1d2610382010bd5 0x77c0e183e90879 0x114c14080130e92 0x55c1d380390266) (w 0x70c09f87488387 0x1c74246831f0e8a 0x122423041c38196 0x1d2e24684608e8b)) (q (w 0x32c23084890e8d 0x1d1e22983a50e96 0x1d360f5846d0879 0xd0c1ca870b0c1d) (w 0x1a54262856d004e 0xa0430a8183048a 0xe409982070522 0x15b434a81828e9f))))) (q (q (q (q (w 0x1d3c08681010c2a 0x1d340ef81dd0026 0x1a5601c81330502 0x1d2226ac50b09a9) (w 0x55c1d3831f0d2a 0x70c22983a50e96 0xc420e1c0cb0e8e 0x70c230431f8956)) (q (w 0x1d2c3a183a508a6 0xe4a0e1c3a508a6 0x4042b644ab87fa 0x125c2304695821a) (w 0x1a3c103861b0e87 0x1c2a3a3c3a508a6 0x15fc33a83430202 0x17a423087370e62))) (q (q (w 0x804105861b0c06 0x114c1488281040e 0xe9c1d280390266 0x11240e187470d16) (w 0xd0c1bb41c38196 0x12c625884ec8e17 0x70e0e183730665 0x182239bc35f0d81)) (q (w 0x1c742468747840e 0x13123a6c0cb0386 0x1d3e09981570e2a 0x1be23a8c2070c29) (w 0x77c009849f0292 0x1be623081ed03e6 0x4cc0ab82430e1d 0x55c10585d68e1f)))) (q (q (q (w 0x190a3a9c1c30196 0x191c3988755888e 0x4cc140815b0c9a 0x1c741d283a70072) (w 0x1ca43a981c30e9a 0xdea065c0cb0386 0xd7c0e1c31b0d6e 0x1ca61af85d88d6f)) (q (w 0xf402080f10e3d 0x133c276872f06f6 0xd7c17a84e10a2e 0x1bea01ec6170dfe) (w 0x1cc42bf815b0472 0xdec33a834301e2 0x133c276873f06ea 0xd7c37f84e10a2e))) (q (q (w 0xbd432681330c36 0xdec13184828e3f 0x145c28784ed0a32 0xd7c37f84e109c6) (w 0x12342ff85eb05ea 0xa4430185f30912 0xe94229832d08c2 0x8142c244e38196)) (q (w 0x3c407f836f0e5f 0xbd40e1473186e6 0x70e10280a90bca 0xdcc148836f0e5e) (w 0x15a23a6c73106be 0x161408887370686 0x1d3410281c30bae 0x1cc61af82910e62))))))) (q (q (q (q (q (q (w 0xcfc1bb826303f5 0x91c0f9802101b2 0x3ac35480ad019e 0x1aa604f813302a2) (w 0x1aa439780ff0385 0x145c27b84ed0986 0x2fc18d84e109ce 0xa441af8731013e)) (q (w 0x5f417582e7057a 0x1a9415184a9033e 0x2fe01c82810266 0xa4405f803d0ba1) (w 0x123424482eb05c6 0xcb415184a9032e 0x182a01ec0390502 0x70e2ec80bf840a))) (q (q (w 0x1184246874f007a 0x114c19682a3057e 0x4cc27186a5074a 0xf614080cb0072) (w 0xd0c270c1070e6d 0x17a4387857f0d53 0xa8c15f8291040a 0x193427180390502)) (q (w 0x32c196803d0cb6 0x1c7c24b868e8e1f 0xe9c148870f0c36 0xa0415182bf08c2) (w 0xf432d84e30072 0x32c1d28453065a 0xe9e1a1857e807b 0x32a271c0f10e6d)))) (q (q (q (w 0x7f401e470f865a 0x1cbe244842a8e3f 0x118424684510c11 0xf41d284530e3e) (w 0xf4228864c8e3f 0x1c7e225803d8e3e 0x88e11282230879 0x10f60fd86fd0631)) (q (w 0x3b407580ad019d 0x1bf622485f081d7 0x1ce238fc71f007a 0x112401e4731846e) (w 0x1adc054858c8e73 0x56c37d80f1022e 0x4cc3528291098a 0x163235bc2810072))) (q (q (w 0x15c41a284ad01d6 0x8e4115826d04ce 0x125c32482f50d6e 0xf439c863f0c12) (w 0xa8c17582e7057a 0x1c3c14080cb0e3e 0x8142eb40eb8072 0xd14270426d82ae)) (q (w 0x4cc13682430ae2 0xa8c15f803d0522 0x18fc07580390502 0x1be2136c71f0e1e) (w 0x4c0ad8145032e 0x13140f981ed03be 0x8142ec41458266 0x514224826c82b7))))) (q (q (q (q (w 0xacc17180eb04c2 0x1a9438782a3057e 0x11a438f80cb0266 0xe41d283a906e6) (w 0x1c7401e84530502 0xe5416b8392807b 0xda412884828197 0x95c054843c81d7)) (q (w 0x94614e8332828b 0x9e4138811d04bd 0x5340c2817302ee 0x1cc2136c1ed004a) (w 0xb8e13b8273037a 0xe9623b838f03d5 0x11dc21b818503d5 0x51c35944c58316))) (q (q (w 0x13860f5827304da 0x107235bc40708fd 0x143c28c45158a2a 0x121e38284868df3) (w 0xf44387c49508c1 0xe241d8471d88a6 0xc5a38fc453079a 0x1a2c398473986d2)) (q (w 0x13dc281474d8476 0x8b411e81828e9f 0x1d4e226860e847b 0x1d5e1d186bd0631) (w 0x7aa26bc74f09ad 0x1d3e0bb81dd029a 0x1052136c26d03d5 0xd9c25e475985d2)))) (q (q (q (w 0xb241f7825304aa 0x106c240847f05c2 0x143c2838519083a 0xe8c27d84ff0a2e) (w 0xe7a12ac40702a6 0xda434c42c982a2 0x82c197854885c3 0x106e12a856086cf)) (q (w 0x14fc08e84e10476 0x57c20387570152 0x156c2ac854b0a86 0x9da27dc1530a82) (w 0x8dc39886b3037e 0x14fa287c11d09c2 0x13ec2ae850f028a 0x10cc0a981ff0a8e))) (q (q (w 0x156c2a1849902be 0xca42a88293077e 0x13ee24c8461065e 0x1572287c4070739) (w 0x1cc42b081bf04aa 0x47413b82730476 0x152c2a180a90a7e 0x9562a0855b0ab2)) (q (w 0x139c27b85030741 0x126412a83190a2f 0x9560a98293076e 0x62c2ae84770835) (w 0x138413c84370392 0x14fc08e86b3046e 0x954126843d0152 0xa4c0a981ff0a8e)))))) (q (q (q (q (q (w 0x12640af83290aa2 0x152c2a184fb076e 0x9562a0855b0ab2 0x13fa136c23b04d9) (w 0x142c280441b8df2 0x82c197825489c3 0x54c1d0425586ce 0x13ee197855686cf)) (q (w 0x7ca12ac20b04aa 0x65c13b44ff812e 0x8dc39886b30a03 0x9e40e386b28a17) (w 0x1a40d546f984e6 0x1cc428586b3037a 0x7b20d5c6f9046e 0x62c13c450b886e))) (q (q (w 0x11e416d838507fe 0x1c6c2a7475b88ee 0x114c23083cd0ebb 0x95419785490932) (w 0xd3404e42558416 0xc004849308f2 0x1d8638283168ebf 0x6600c801b03e5)) (q (w 0x157a3b1c4050755 0x1d9612a820b041a 0x1a443b3c4490c95 0x1dae11d820d0ed3) (w 0x19323b6c20d0d0d 0x1dc621f876f8886 0x1a423b9c4930ed1 0x62c23b87758892)))) (q (q (q (w 0x7740c1877304f2 0x192c3438731086e 0x130c0fd47778252 0x130e18b84e709ee) (w 0x1912273c3f308ed 0x1f227bc649080e 0x17c0eb82c500ce 0xfec1f983470706)) (q (w 0x12fe24984be8ef3 0xb8236ec1990db9 0x1dee05483690ec2 0xec23bbc25b0eed) (w 0x124c3ba477d8062 0x11e43bc84768eff 0x66426286dd0442 0x8ec136827903d6))) (q (q (w 0x192c09484490d22 0x1a940618099012e 0x1ddc12f426d8c72 0x7740f282790332) (w 0x1dcc094815f04da 0x7cc0ee86dc84db 0x1dac31cc27903da 0x4a4106877304da)) (q (w 0x8ec3ba426d8eda 0x1dfc325812904e6 0x954106826d0c96 0x10e40f5425584c2) (w 0x1a96054873884db 0x239cc43903dd 0xa4c21e400184ba 0x1dce054859684bb))))) (q (q (q (q (w 0x9e23bac77b0b31 0xcbc325877f0ed6 0x83412a81ad0252 0x814106861884ab) (w 0x1dde14983a08ed7 0x95612a832f0ed5 0x1de628f81b30ab9 0x1d5e20382930ead)) (q (w 0x157a3bfc7410a91 0x1acc13b47818416 0x1dec29f4783823a 0x6b42ad82370f06) (w 0x1e1624c83290aa2 0x2a438e825d0aad 0x474095853f0ef2 0x1e141388279049a))) (q (q (w 0x126419481ad0aa2 0x8343bf87810416 0x9540af876502c2 0x24001809c82c3) (w 0x586102816084ab 0x584106832f0b91 0x1d9410585428ecb 0x8bc0c1416182c2)) (q (w 0xa443b14765847e 0x1dfe1c483aa8ec7 0x12ea3c0c1b30c2d 0x83430044bb8996) (w 0x1e160b0832f03fe 0x1e143c3c20b0a8d 0x11da0b0c1ff02c2 0x7b431c843707c6)))) (q (q (q (w 0x11e231cc23b04e6 0x5323c2c4c50dae 0x1ca0c6c021031a 0x4c40c6407385de) (w 0xa8614082a0831b 0xa8a152c2810549 0x9fc14742818502 0x576099815c851f)) (q (w 0xffa151c3e50829 0xf8c20043ff87c6 0x536098814c8803 0x53a0a5c1310295) (w 0x4c436e414f8262 0x1b761f28758882b 0xfc234dc0970d35 0x10cc0f643f187c2))) (q (q (w 0xa6e13e829a8eb3 0x13123c4c3b90eed 0xf8c38944c5848a 0x1d3e0c0874e8e27) (w 0x1d5a37cc11b0df1 0x46c0d547578776 0x1d6e249875a8357 0x12d2158c4dd0561)) (q (w 0x131c25944b58996 0xaee15d80128967 0x4a13fc27f0025 0xa0c00944c78b52) (w 0xad615a80128507 0x4a160c2c10025 0x18ac00944cb8baa 0x16a630f801289bb)))))))) (q (q (q (q (q (q (q (w 0x4a2eac6070025 0x18d400946078c7a 0x188e31180128c3f 0x4a315c62f0025) (w 0x189c009454d8a9a 0x17be2f780128c4f 0x4a297c52f0025 0x4416240138ade)) (q (w 0x1e00382c48023 0x131a006c00d0589 0x4dc14142c5825a 0x131e2cf84ca8507) (w 0x16a2265c5bb09b9 0x169c2ea44dd8b5e 0x16a62e686068adf 0x188a2eac5c50c3d))) (q (q (w 0x16fc31546078b66 0x15362a1854c8c3f 0x17ba311c5b70c4d 0x149429745ef8b46) (w 0x4e2b380128a4b 0x1b7a146c3db0519 0x1a1c003800d0022 0x7741fb824a8a5f)) (q (w 0x1ce40f981ef0726 0x7ba2b3c3d90282 0x190a313c14103be 0x17e2220c4430882) (w 0x101c2fc462b8526 0xcfc1bc462f8bfe 0x18e25980628c6b 0x12ce0cc81a500f5)))) (q (q (q (w 0x77431ec02503d5 0x6640c1874f8e9e 0x18e413c8273098a 0x7cc0c680d88f17) (w 0x1e3e17a82ae8f1b 0xffa157c733055d 0x7ac16dc2db031e 0x10bc219847708f2)) (q (w 0x11e40c586d68e67 0x8ec3c5418b88fa 0x940c7814c8daf 0x11e421b81eb03da) (w 0x1d3c0f6402588fa 0x6f40c1474f83ba 0x284251478b838e 0x1e4612b858c8143))) (q (q (w 0x77c18780b70115 0xdda045c0950192 0xd9424240b78d72 0xdac29740c984ae) (w 0x442b7430f86da 0x2821b5c007001a 0x23c25140a18146 0x1cf617a873c8147)) (q (w 0x4cc1f281a30e29 0x8ec11c857e8f27 0x5361fc814c8f2b 0x1c008800d0995) (w 0x8ec2e6874c87f3 0xdae30a836a8e9b 0x44003800d0c0d 0x1c341be47978caa))))) (q (q (q (q (w 0xd3c1a4852e8e1b 0x1e662328476869f 0x136205bc0b70905 0x1cc23cdc36306b6) (w 0x1be40d582e3034e 0x6fc0c141ab8236 0x4c40f541c98392 0xb6c23b479d826a)) (q (w 0x6ac29842db886e 0x1e7e2d786470b1a 0x12a20e8c1d104f1 0x12a61d883ab0346) (w 0x7b20d7c1af0f01 0x1ae423f463d8c7a 0x18f40a681ea8f03 0x536217843308ee))) (q (q (w 0x1e8613e827b054d 0xd4e1aa82b706a5 0xd5608582f706f5 0x1b8621980970dc1) (w 0x7b2385c1070e15 0x7f42e847a3812e 0x1e9e0fe85ce8f4b 0x7c16e80d300bd)) (q (w 0x34e03e80810312 0x60c1f9822108ed 0x9e40cc84c503ae 0x6262cf85e30476) (w 0x11d23d4c4930c71 0xbfc06947ab87e6 0x624006804500ce 0x24c04c8273098e)))) (q (q (q (w 0x178c3d4823b0dae 0xd2c1a384930b3e 0xbfe19785e680cf 0x19e03385cf0406) (w 0x9cc13c81990f09 0x179c10185cf0476 0x167c2f18067065e 0x142420c40678926)) (q (w 0x174410482fe8f5b 0xbfa033c06705ff 0x179a033c0670252 0x11242f442ff8412) (w 0x1df2033c0670f5f 0x19c2eb477d805e 0x1bce379837680cf 0x131a3d8c76508ed))) (q (q (w 0x7dc18b47b3808a 0x107a0fbc69d0d4e 0x101c242441f85f6 0x107439d837c8f6b) (w 0x5360a687328f6f 0xfde1fb81470725 0xcb43dcc4430bcd 0x19c2ed87290bae)) (q (w 0x1ee63dc85d68f77 0x1bca0fbc1f709d9 0xf142f247bd81ee 0x1f0622485d68f7f) (w 0x1f1611d87c38bd2 0x1f1e2e784510bad 0x49c0e847c98f8a 0xbdc17a85270bca)))))) (q (q (q (q (q (w 0x6260c4827283a3 0x1a9c08b86990b09 0x120a3e5c37509da 0x1a9c3e58273049a) (w 0x176c0e8837509da 0x7463e487bb00ce 0x1f0c3ddc48d0f71 0xd042eb41d183a2)) (q (w 0x1f2c3dd85e88f97 0xd0c34d85688f77 0xcfc23c85d7086e 0x1f2e3e585e88f9b) (w 0x176c0e887bb0f9a 0x7463e387c900ce 0xf343ddc44d0bb9 0x1c0c34985df0f8f))) (q (q (w 0x10bc23084830a32 0x114c3e384608f93 0x13b434e86930bbe 0x114c1e884608f8f) (w 0x17941f987ba8f9b 0xcfc3e3837505ea 0x1f223e3c47708f2 0x17642eb87c7049e)) (q (w 0x174403385db065a 0x7442e882ff03a2 0xbfc19687288f8f 0x174403385db0f8e) (w 0xbfc2e847c783a2 0x12c29347c983a2 0x1f3e078810f018e 0xf61d5803d0759)))) (q (q (q (w 0x25c3e787b3018d 0x41c08785690a4e 0x1d8c2ef47b381e2 0x1a9c3498315090a) (w 0x1ecc1bd84ed0d3a 0x1d8e127843903be 0x24c3d981f706f5 0x19c2ed876303da)) (q (w 0x7442e881fd0b9e 0x101c1d685de8ec7 0x7ec2428151080a 0x134c21c84af0a3a) (w 0x2f418b81ed09d2 0x93c2e78763013e 0xbd40e885d103fa 0x121a257c0670bb6))) (q (q (w 0x1b4a243c693080e 0x1a4c243869d04c6 0x12bc2f2426385ea 0x116c24485d90e52) (w 0x1f1c3e4832d08be 0x1e92257c0670bb6 0x1ca434946d383a2 0x11342ee83890bbe)) (q (w 0x41c1be84ed0d3a 0x173c12385690686 0x174418984af0da6 0x19c2ed82f503a2) (w 0x1e9618987288ec7 0x68c1d882910dfd 0x177c22983cd007a 0x13b434e87a50d26))))) (q (q (q (q (w 0x41c2e7837d0e2a 0x167c2f1834308a2 0x15a412387a68f4b 0xc4c19884af0f4a) (w 0x176c17a81d10ba2 0x1d8e3dd876300ce 0x1cda3d2c3d70f75 0x118422985df0526)) (q (w 0x15a41a181070f4a 0x122436985cf048e 0x176c19887630bca 0x12bc0e885d100ce) (w 0xbfa033c5d70626 0x174403385d9065a 0xe241c9406783a2 0xbfe1eb846083a3))) (q (q (w 0xe42033c0670f85 0xfac257c3cd0712 0x1d8e20d839e8da7 0x1d023d2c48905fd) (w 0x1e9e033854504c2 0x8b6116878b0e49 0xf23d9c20f0bcd 0x1f1e22983cd0712)) (q (w 0x1ec23e4c4070bbe 0x1e94213842f037e 0x101c2f283f307ae 0x12342cf85e3080a) (w 0x11823e7c47f0f63 0x177c3e8c453079a 0x175a3e7c48d0f9e 0x1f3c2ee87d3889a)))) (q (q (q (w 0x17a43d385d10f72 0xddc27686a70f82 0x1f3e10085ce8f83 0x1f561b980670665) (w 0x1f5e18d86bd0739 0x11f427983eb0f59 0x1ec417a824106f6 0x177c2f285e90ad2)) (q (w 0xf341eb83410686 0xcfc23085d7076e 0x12343e547ad88aa 0x10143e447ad8f5a) (w 0x1f043d687d48f63 0x17443dc87d30bba 0x1ac43d247ad8f4e 0x111c2ee46b187e6))) (q (q (w 0x174424685e90f83 0xdd23e4c7b90f4e 0x1ec41a0878105ea 0x17a42f287c90bae) (w 0x1e9c2e8848d092e 0x8b437c47818f72 0x149c08085690f02 0x1eb407d85850216)) (q (w 0x178c2cf80670a8a 0x1512116c7a70ba2 0x1eea3c0c0670e82 0x1e0411b81eb028e) (w 0x119c25247a78bae 0xa9417b803f0f8e 0xbac148852700e6 0x3bc19383430236))))))) (q (q (q (q (q (q (w 0x21c044856901d2 0x23422a8085012a 0x8ec3d740738bae 0x1acc03984c70c7a) (w 0xd5c2cf85e30f4e 0x8b439483650b0a 0x19c2a285d70f02 0x28401f80ba80e7)) (q (w 0x1e2c13740858f36 0x12343d740878236 0x25625c80848113 0x1cf427c82af0596) (w 0x179439082f7007e 0x9c41db81ad037e 0x21c293808908c2 0x16742f186b30306))) (q (q (w 0x1e042cf85e10ba6 0x8b41b2858508aa 0x252050c0670a8a 0xdf415784f9050e) (w 0x11841db82f7007e 0x17842e9859d0112 0x151422a8781045a 0xcf4003408980ce)) (q (w 0x38c03582d106a6 0x1ec041848d0326 0x46c0d581c7010e 0xd0c05080890a4e) (w 0x26c00f85690202 0x79c2638019002a 0x10ec0ee81df03ca 0x2342eb8073086e)))) (q (q (q (w 0x19c2a2859f0bc6 0xd942c2835706e6 0x563c0822d0e52 0x167c0d5848d0f85) (w 0x8b41b285850bc6 0x94c24040198f02 0xfbc1f687b1097a 0x1a9c223846b0bba)) (q (w 0xdf427784ed0a22 0x1cc42b48195068a 0x16742f182290472 0xd6c2cf85e10ba6) (w 0x7e3c0822d06c6 0x77c26381490f81 0xbec00f81ed03e6 0x123424b85e90bca))) (q (q (w 0x149c08580150f02 0x5603385450032 0x1e5401281130311 0xd041a185e90ad2) (w 0xa5c251401f867e 0x2141e6808f0bbe 0xa1c25c85dd0f36 0xabc27c828b0512)) (q (w 0xfc00f837d0e1a 0x11841db85d705ee 0x64293810b002a 0x1ca41b284550b0a) (w 0x15142f085d30b3a 0x563c0822d00ce 0x1e5424686f9003d 0x178c1a083430bd2))))) (q (q (q (q (w 0x28c04240198b3e 0xa2c14384b90f36 0xfc1be82af09f2 0xedc293810b05ee) (w 0x178c24684610356 0x167c2f085d30b3a 0x1ca422a80150056 0x161400c80670a8a)) (q (w 0x1ebc3c0822d06ca 0x19c2a287cf0bae 0x5603385450f66 0x9e200cc69d0631) (w 0x5dc262825f023a 0x24405d401f82e6 0x4942938569007e 0x19c2a280f10256))) (q (q (w 0x372035c0150bb6 0x15403e80f300c2 0x1d7c31e805f0ad2 0x8741a58383069a) (w 0x6643c587850442 0x1ea436b82790312 0x13a425c84bb00d6 0x1acc2c28369062e)) (q (w 0x167c2f1824d003e 0xca42ec80a50f8a 0x151400a85db0932 0xda4378401f80ce) (w 0x4740358585096e 0x1eba02ac0150bb6 0x29402a8273003e 0x17643e280670a8a)))) (q (q (q (w 0x542ed84990652 0x175c03385450f66 0x6426782ac802b 0x151400a87ce8033) (w 0x19c2a2874100ce 0x7e0528318802b 0xc0c154803f0a59 0x15613d827d05e6)) (q (w 0x9e4139821f0829 0x82c196854a80c3 0x1ae080837c80cf 0xc42039c2070c09) (w 0x187203ec0910686 0x21631d80838892 0x17b2043c4050f8d 0xd7c385408983fa))) (q (q (w 0x24624686d4811f 0x188204ac4510bd9 0xd843de409b8dfe 0x110c30e40a18152) (w 0x7ca05dc6370147 0x9f41b340dd8282 0x18603081f281c7 0x18a2074c3fb08f5)) (q (w 0x1afc03e40ef889a 0x38e1df80e280fb 0x152a079c2ab0ba5 0x9f439a410b8416) (w 0x113430e412584f6 0xfcc1c941898c52 0x58c1478394832b 0x7961dd850e838f)))))) (q (q (q (q (q (w 0x14b431981cf0855 0xbcc17b82f5080a 0x9ec13e82a7073a 0x18141af86c283cf) (w 0x9f437f8705092e 0x8b6024816c843b 0x9da144c6b304dd 0x1e6214bc169033e)) (q (w 0xe241ca42a987e6 0xab637684ce8557 0x60c21a81850955 0x67438a82a908ee) (w 0xfcc1eb8425085a 0x122c31885ab00aa 0x114c0f2862c80ab 0xf6c079418584fa))) (q (q (w 0x18cc0c28461076e 0x122c226862900aa 0x138422885ed010a 0x152c00f84e509aa) (w 0xca419786210c3a 0x9ec13e80a30c6e 0x154092862480ab 0x26a042c4d5076e)) (q (w 0x214272827d00ce 0x1e82033c0550c4a 0xbd41db827d055a 0xf5431680550c4a) (w 0x1182033c0670ba6 0x21603386e9030a 0x1e841dd87170c59 0x189417a8085099e)))) (q (q (q (w 0x1072033c06700aa 0x135c1ce40858362 0x9f420383bb0f42 0x28e12784808137) (w 0x28c20287c70311 0x18143d084cf0d4e 0xbd404d862d091a 0x189403380830c76)) (q (w 0x9c0f940f380aa 0xe4c0b1828f08de 0x1212092c141072a 0x49404441858d76) (w 0xf042e986290712 0x18b407983b7078e 0x123430282f50136 0x15431280830c76))) (q (q (w 0x874230406780ce 0x19c319832d0c42 0x3ba041c0550c4a 0x19c319808307ae) (w 0x50404a40838c3a 0xee431483f30726 0x38c31d85d303ce 0x139426a84e10892)) (q (w 0x114c22e862d0dfe 0x187410e80830862 0x189413e832d0c42 0x20e033863300aa) (w 0x15604180550a25 0x1ca044c0830215 0x174c1ee8461092e 0x15431084550112))))) (q (q (q (q (w 0x19c31980830a96 0x48404b80d680ab 0x1ce0ac816a80cf 0x189a02ac0550175) (w 0xadc1b840838126 0x2561e887448113 0x137204dc0cd044d 0x191c00680070022)) (q (w 0x24c04c84dc8177 0x35e0ce82a2819b 0x38e0a081dd03d5 0x5b2077c1b70d89) (w 0x52a079c1570376 0x434380410b8052 0x34008854c8297 0x33a0c4c55b000e))) (q (q (w 0x5c0b340cf843e 0x33c07340178042 0x33e24686388043 0x39e17b80fd06f5) (w 0xa4c3c486bd0635 0x4bc3bb41b186ca 0x24c04c82c483cb 0x87610485a483cf)) (q (w 0x87e1a583ff08ed 0x1d6a113c4930439 0x9cc363822101c6 0x8ec094827901de) (w 0x8342ce82090b4a 0xcbc2e385c1025a 0x88619785c7044e 0x1504245820f0b8d)))) (q (q (q (w 0x83c2a042278442 0x93412e427b8442 0x16f41c280a504e6 0x115422986d50b62) (w 0x4bc11d8461085e 0x171c11382210a82 0x81c2d2422784f6 0x89e1108541044e)) (q (w 0x88412ec20b0a81 0x140c269801e84fb 0x16f42d887890526 0xf6c1ea83290b72) (w 0x171c113827d0b3a 0x4bc110854104f6 0x88405c85128443 0x9ee22685b8844f))) (q (q (w 0x115423085ad07b6 0x16b2113c2270b62 0xbd428187230e7e 0x16f42e187890526) (w 0xf6c1ea83dd0b72 0x16c411085b5025e 0x9f61138541065a 0xeec0a081950b85)) (q (w 0x13843c481e50b72 0xd7c149831509ca 0x118421884530b7a 0x150419685b104fa) (w 0x8842da812f044e 0x794105859c83cb 0x9f608b8272844f 0x9e413984c50d65))))))))) (q (q (q (q (q (q (q (q (w 0x8ec2e0812d022e 0xab412b8580855b 0x7942ce82050b4a 0xd8426182270a82) (w 0x169415685810152 0x4bc1138541040a 0x7942ce82210b6a 0x1674196825c844f)) (q (w 0x79611385b103ca 0x89e2e384430b59 0x4e409d41e583ca 0x170409681f303da) (w 0x4b60ab815903ce 0x4ee0f2848d044d 0x4bc35184070ec5 0x1c7c0ce86dc825f))) (q (q (w 0x16b422685b90f8e 0x8142a0859d025a 0x16f411085b5040e 0x884250824f025e) (w 0x4ec2d2841703ca 0x16b40a0827a83cf 0x16741ea812d02d2 0x16f410382050a82)) (q (w 0x884250824f025e 0x79c2d2841703ca 0x7dc047412d8276 0xcb42d685b106be) (w 0x159425082070a82 0x4ec2d2812d048e 0x105c0f282210b6a 0x124410e85c6825b)))) (q (q (q (w 0x79409685c30912 0x4be04c81f2825b 0xe540b1846f051e 0x16e41c481410726) (w 0x12242e183b70782 0xeec2de413b83ca 0x167424485c30276 0x81c10285c70a82)) (q (w 0x4ee09681e50412 0x12342e183c50b8d 0x16920f2c1e50922 0x4b609681e50276) (w 0x7409dc2d7051d 0x172c22485ac83cb 0xd7c23f412d825a 0x7de08b828883cf))) (q (q (w 0xa0210ec22b01c5 0x89e1d6822185d2 0xdd212ec049018d 0x11442d0427b86be) (w 0xa3a096c5ad025a 0x90427340298052 0xf6229803c8513 0x3ca156c4890d61)) (q (w 0x8e403340f387a6 0xa5e0db829680cf 0xc22092c3db0249 0xeca157c30b0566) (w 0x121a162c3af0862 0xd7c13142cb86be 0xbae217846084c7 0x1822184c3dd0e89))))) (q (q (q (q (w 0xc2e1eb860f089a 0xa218dc2d708f9 0xab41c8839305aa 0x1134307833d87e6) (w 0xc2c23084310c12 0xa4c1ce430b8912 0xd6e33783f8869b 0x158a1b1c2930631)) (q (w 0x14821b3c523020a 0x3f61b380f701fa 0x12121b3c6bb0d6d 0x4b400043718a2a) (w 0xe0e09684a28003 0x19aa096c12d02e1 0x153a0b8c3d507b6 0x19221cec63f065a))) (q (q (w 0x14ea1d7c64d0912 0xbd41b843b385ee 0xfb617a841c878b 0x188a1f7c35f0909) (w 0x198c0088007001a 0x600082b087f3 0x5a2158c2d50635 0x1cb200dc16d0036)) (q (w 0xa7c1d8431b8266 0x136214fc45702b2 0x21aec35d06b2 0x82c0c44001850e) (w 0xd6e223835a8857 0x10b615f82b90586 0xafc15c832d0855 0x8040c4442b8586)))) (q (q (q (w 0x11ae02e80d488cf 0x12061f183e908ed 0xae41c880290725 0x178a014c3e707c6) (w 0xe41d544878eda 0xe61f383e5075a 0x1a1a251c4430d0d 0xa041da44a5887e)) (q (w 0x12de2268646876b 0x191a251c4a30c8d 0x110c32344b98892 0x12f610685e28977) (w 0xcb41fc82cb0ca9 0xb0c15f82b9065e 0x82c2f144c3849a 0x135e10085fc899f))) (q (q (w 0x136624383d70051 0x178c3b6845f0051 0x129c28644e98cde 0xfe41af83ed05ea) (w 0xcfc16182bf0572 0x11d420383bd02c2 0xd42253c3e907c6 0x11d425387970652)) (q (w 0x12e434584810482 0xafc15c83e9035a 0x1a0c2f183e30586 0x19bc24384e909b2) (w 0x129e2468480890f 0x1e5c25e842b0d0d 0x178c16182bf0572 0x1e2435e86928857)))))) (q (q (q (q (q (w 0xae40b083f906be 0x178c0a982c3057e 0x1a2c3a68480897b 0x12f424344d982fe) (w 0x9041a8442b8856 0xae41978350890f 0xf8c23a84bd8586 0x1234253824107d2)) (q (w 0x119c34584bb0d0e 0x1a1c24684d90bfa 0xb0c15f868b0976 0xf6c01444678572) (w 0xb0c15f82b906b6 0xd6e2158467094a 0xd6c33c83d5099d 0xa0419486628857))) (q (q (w 0x10ac1d58039007a 0x114c1f382bf07ca 0x1a1a215c35b0cf2 0xae40c4842b041e) (w 0xfe2215c2c3057e 0x11d21fcc32f007a 0x121c233c3e307d2 0x10b4345848d094e)) (q (w 0xf341ea85e302c2 0xf9425d868707f2 0xf9c16182bf0572 0xd6e215835b0cf2) (w 0x42e1c9810b0721 0x1852215c1610029 0x1092243c35b0412 0xf433184950606)))) (q (q (q (w 0xc0e1f383e307ca 0xc0c252c2090d0d 0x5fc0bc81d303aa 0x12920e9c35b0c2a) (w 0x5e40ea81d307a2 0x5e61ad861502fe 0xf9c1f2803d0949 0x1a1a0bfc35b0c2a)) (q (w 0x5fc1ea83cf0882 0xa020bfc66302f2 0xf5401c83ab0652 0xf94243868708a6) (w 0x5fc0bc83e7057e 0x2ce05980c68073 0x112434187450d15 0xcb4323865504c6))) (q (q (w 0xd6c30a80390cf2 0x5fe103855a82f3 0x1a1c1ad861502f2 0x73c1834179890e) (w 0x116c32a82630d06 0xf941b9817908aa 0x18541f182bf0572 0x1a1c01c867906b6)) (q (w 0xcbc0bf4039890e 0xd6c30a80390cc6 0x1a2a01cc4870d0e 0x25c125417988ce) (w 0x18520e9c1eb03de 0xd6c2f181d5840a 0x5e201cc03904c7 0x19ba0bcc33f0682))))) (q (q (q (q (w 0xc1e1ed8303896e 0x7aa01cc03904c6 0xe425242638866 0x1a4a01cc35b0c2a) (w 0x138c13b435b8d3a 0x195426181790526 0xcb433c86630c8e 0xafc15c83f9065e)) (q (w 0x109c34183e70586 0x5e61f183e50072 0x195401e82cb0cf1 0xf9c197832d0cc6) (w 0xf9401c84270d06 0x136426b42b987c6 0x5e60bc855b0972 0x93c10382b90ab5))) (q (q (w 0x1a2a0bcc1790c2a 0xae60bc848d0972 0x1a4c337869f0e7d 0x191c01482f50526) (w 0xf9c1f2803d0cf2 0x19541af84890d06 0x5e42458663065a 0xd7c17a83668053)) (q (w 0x1854014817e857f 0x1a9c36140298572 0xd041ba817f89da 0xbcc34586150c8e) (w 0xdcc014849f0852 0xf9401c82b902f2 0xcb432a835f07c6 0xa419786628053)))) (q (q (q (w 0x156c15c87508053 0x1c0c34940298052 0xe61af81e70a32 0x17f425e82110ab5) (w 0x136424084750482 0x178c1f183e90d16 0x10b20bcc02907aa 0x5e60bc8029079a)) (q (w 0x5e215cc20b0ab5 0xc0a0bcc02908be 0xb0e341802907ae 0x17f2181c3070051) (w 0xf6c33784d9089e 0xf6c33784470052 0xe432a43078052 0x5e433c8407065a))) (q (q (w 0xc1c21586630586 0x5e618385e30572 0xa60bc845f0051 0x178a0bcc2f504f5) (w 0xa40ea427b8606 0x1c1c35b402984f6 0xa425141d58526 0x25c11c878c8053)) (q (w 0x8ec249827884f7 0x9ee090827a8573 0x120a161c1290571 0xa242ff425384a6) (w 0x54c1d142898ad6 0x60e01481828607 0x1c92183c0290d65 0xa414643678052))))))) (q (q (q (q (q (q (w 0xf8e0148402851b 0x90a0edc02903b5 0xa438842438052 0xf9e014873087cb) (w 0x105211ec0290479 0xa437c43e98052 0x100e014878287f3 0x1c5220ac0290ec9)) (q (w 0xa417144298052 0x1e014800685c7 0x62a216c0290dad 0xa43c5418b8052) (w 0x36014800c889f 0x6aa008c0290021 0xa40e441ab8052 0x18601480608393))) (q (q (w 0x7da077c02901dd 0xa418d41f78052 0x154c08e853e8053 0x1e74216411d8d6a) (w 0x21620380848637 0x1c008800d0c3d 0x4d409881ee88b7 0x1206024815c88cf)) (q (w 0x87a243c0ef04ed 0x3bc0c5821d08ca 0xae436381b7098a 0x84076421f8476) (w 0xaaa010c0b100de 0xa5418c406f879e 0x16402d83fe852b 0xa5202cc0d908f6)))) (q (q (q (w 0x454290405b8156 0x47c29140ab8222 0x1ba055c0ab0ac6 0x50402c406f8282) (w 0x91c0f681f3086e 0x47e189833080b3 0xee0aa806d0075 0x13c29b80830a49)) (q (w 0x5214ac04900a2 0x10dc364420d841a 0x7b402c813900ba 0x16634b81f301b2) (w 0x1b5202ec493043d 0x31a06cc23b0a16 0xc1a10fc0490162 0x9f613e82790382))) (q (q (w 0x17218cc0ef0805 0x2a42c343ff8f3a 0x614580008947 0x1296214819902cd) (w 0x564253c3cf02d5 0xaae0a082aa896f 0x89e1ea82270761 0x129220ec73b0839)) (q (w 0x106c1d141e983d2 0x1c5a1d1c4070d46 0x13841a6441b87aa 0x12961b1840709ca) (w 0x1adc23f80870bf1 0x4f609e84aa810f 0x11fe05680b10dbd 0x5ba207c40f0759))))) (q (q (q (q (w 0x2842cc44b98376 0x5c180805e8977 0x6e40ab808100f6 0x5e214824500d2) (w 0x24c04c80210dbd 0x91602486de80d3 0x3ae1b4876101d5 0x14e414a81b902cd)) (q (w 0x1b7a14ac6730282 0xc0610f80c7009e 0x19f225ec2070c31 0xa5400b81510eae) (w 0x4642e484290a72 0xfcc1ec8392802f 0x130e12384fe852b 0x3b2267c3fd0305))) (q (q (w 0xec0f482a105ce 0xee214815500da 0x1b40b3819901d9 0xff41c0818302aa) (w 0x14ba0f4c47b08f2 0xd1c1a5837f00d2 0x38c0f5843703d2 0x1b7c02484b70076)) (q (w 0x172408c83010132 0xee0a084c30106 0xa3a034c4ab0305 0x4a402e411985aa) (w 0x544253867c83d3 0x130434e81fb06c6 0x40c0da82650992 0x8a414a868d002e)))) (q (q (q (w 0x26402781f30e72 0xc4c01d809f08fe 0x19cc0a084c30afa 0x17240f48619049e) (w 0x166405480ea802f 0x17240f48619002e 0x38c1368068802f 0x5ac0b781970852)) (q (w 0x605380008077 0x5e18980170661 0x1a62af823b0979 0x77c04e84bf0979) (w 0x1a40f981eb086e 0x19cc0a084490d22 0x19f2075c55f089a 0xe5434683cf094a))) (q (q (w 0x7cc1368027052a 0x157c052814100d2 0x1a4407581038886 0x110c22686730892) (w 0x3bc091826e81d7 0x120c30c8539049a 0x147404e820706aa 0x1a7426981df09da)) (q (w 0xc5c07181f303d6 0x17241af80690206 0x110c2af80a50282 0x1a4400b80eb0cce) (w 0x110c22686730892 0x1a61ee84b8802f 0x38e02780490b51 0x90c0c181dd0f45)))))) (q (q (q (q (q (w 0x40e10f859281d7 0x118412584970801 0x10cc0ee819105ae 0x1ce40f783950726) (w 0x48e0a083db01ba 0x7ca0fdc13b0725 0xd72114c0970486 0xa1c14580a70706)) (q (w 0x134c1888363062a 0xe8427e85030d7e 0xac25b867f0526 0xd0c04680990b52) (w 0x19a4114857f0246 0x5ac1978151032e 0x50404180e302de 0x11342e6867507b6))) (q (q (w 0x29e00b80550892 0x55c0b58049044d 0x77407782788247 0x12343ce81eb0182) (w 0xd64000424b8476 0x1a4c14c8363054e 0x19aa000c05b0526 0x1c2400081710246)) (q (w 0xdf427684f10d3a 0x19c41a1810705ea 0x183c19783090cba 0x7bc11d84290866) (w 0x16ec18981f30e72 0x19aa02dc4c30aee 0x2039c17100e6 0x13b4278869d0e12)))) (q (q (q (w 0x183c17a810706fa 0xd0c184824b0ce2 0x130c2bb832f0cba 0x264265804900e6) (w 0x41c30740018126 0x4131823b0e6e 0x19741a180730526 0x2642658049065e)) (q (w 0x11342bb805b0126 0x8b2000c0550986 0x10e41d68227033a 0x91c07587a302ae) (w 0x1561ea81390262 0xafc12b80f10205 0x77c33584cb0596 0xc4c12387a300aa))) (q (q (w 0x19c4197865d027e 0x12c40bc40558612 0x5e2075c67100b7 0x1234307835f02fe) (w 0x3ac149817108c2 0x3ae18486710686 0x3ac2bb809700a9 0x197202ac32f0cba)) (q (w 0x183c2bb832f0d52 0xa4c3ac823b048e 0x6aa075c4530cd6 0x19c430785370912) (w 0x16c08381050b26 0xd7c1a186c10142 0x25c2bb832f0cba 0x114c335829301d6))))) (q (q (q (q (w 0x4098844d00aa 0xe4a000c0a7002e 0x16e0f9873908de 0xee0a086e70075) (w 0x71a075c163051d 0xec02780490506 0x41ed81410106 0x19d2000c0a7002e)) (q (w 0x1aba053c44d0892 0x81c3074103840e 0x58e1ee870e8247 0x19fc1ea81030e2d) (w 0x5c610386108207 0x48a0e3c0910245 0x10bc0e3838500ba 0x16ec20386710612))) (q (q (w 0xd34245841b0cd6 0x19ac1b184e509c2 0xccc052848b0836 0xc4c053844d0aaa) (w 0xe4a02ec001002e 0xaac20d828d03ca 0x71e0a083db0712 0x64416b81630801)) (q (w 0x7cc1ca83930866 0x5041ed873903de 0xe4c013813a8323 0x146c351413b872a) (w 0x15241a6824f09c2 0x7962ab855d080e 0x81c0fa86a30c2d 0x134c270851d0742)))) (q (q (q (w 0x5c4149801f09ca 0x58c230849903ca 0xf6c0c8813b0862 0x7ba0b1c1c70282) (w 0x5c621884330276 0x1184199848b02c5 0x1741ed814102e2 0x600080170626)) (q (w 0x10a43c9819d02d1 0x5e39c81f3007a 0x7cc0ee81390305 0x58e121805d83da) (w 0x24624682eb0121 0x17d20c8c2070c19 0x112430141c7865e 0x11342fb41e58002))) (q (q (w 0x1aac203834c844f 0x92e1c582850722 0xd3420286eb0c5d 0x10c412582a705e6) (w 0x138411383db08c2 0x151c00f84e509aa 0x106c2fc862b065e 0x18040f284690916)) (q (w 0x89a00fc4430002 0x50c08c424b8002 0x1e9421882950722 0x11a42ff86ab055a) (w 0x14a208cc3db0716 0x9241e28115036a 0x17ac17682ef049e 0x55c202848d0546)))))))) (q (q (q (q (q (q (q (w 0x1c7c3e3841b0b0e 0xa44315809f0152 0x46420b86ff062e 0x6d61af84430c02) (w 0x6d4269851d010d 0x110c300811906be 0x17d40f285470496 0x1bca0dac001003e)) (q (w 0xab4144833f0202 0x17fa132c48d082e 0x14742178265010e 0xc5c24684d308c2) (w 0x92c1ed835f0e92 0x7c2fa81b5014a 0x4221860103ca 0x7e14783e48003))) (q (q (w 0xf6c0a0817108c1 0x13c0248282810f 0x20c1ec803b052a 0x9b409d41b58282) (w 0x113433541e581ba 0x99606087588497 0xc24185823b0d8e 0x9bc226867084df)) (q (w 0xff4183426f810e 0x2143c47704e6 0x65c0ae428983fa 0xa2e2288000832f) (w 0x6214ac44d0ce5 0xa1436940198526 0xd7c0ea42998832 0xa9e1ed84608543)))) (q (q (q (w 0x5a2155c4fb0cbd 0x1552156c1310266 0xb2e32e82bf865e 0x121a16ac2010001) (w 0x9f411f822f060e 0x43c39342e7822e 0x2b4058856e85d7 0x2a43b080c8815b)) (q (w 0xcbc30640b186be 0xc460ff80148603 0x6640c5434d8516 0x197c3e8865c86ab) (w 0xbb4177824886b3 0xdbc38f42498826 0xa8c0d181a70352 0xbbe0b0855285db))) (q (q (w 0xd761e883d70cd5 0x3641bfc3850665 0xe062a185470c72 0x3640f982db03d9) (w 0x11341ae40d9844e 0x5140a985dc85b7 0x10b408b844d0b26 0xb6c149822708ce)) (q (w 0x1b3a06cc46101b2 0x5160f981ed071e 0x17e42fa82a10bfd 0x1e941e6814505b7) (w 0x366197846101b2 0xf342ff82a10bf1 0x8ec2fa82270f4a 0x118419780d9028b))))) (q (q (q (q (w 0x71e15081c681b3 0x17e4113838b0d56 0x10bc234875908ee 0x42a1aec0d908a6) (w 0xcbc2fa82a10d56 0x71c2ff410b8716 0x17e4113810b07ae 0x114c1ae823f0476)) (q (w 0xc4c1c080d90862 0xe1401240d988d2 0xc1a0e3c23b085a 0x47415c8273098a) (w 0xdcc11d85430a7e 0x139427083028573 0xa4c15c8369062a 0xf342ae8557080e))) (q (q (w 0x118419981c70f4a 0x71e2a285430626 0xccc3ab80a90571 0x155c27381530aba) (w 0x71c2178453029a 0xc4c2a285470476 0xae618d8226838f 0x60c23281dd0749)) (q (w 0xf3416d879d098a 0x9e40cc82b90f4a 0x3040a2846104e6 0x89a0a2c461065e) (w 0xa1c251414d829a 0xb6c0a981290eae 0x173c2d185f90d56 0x139c1c5847708d2)))) (q (q (q (w 0x15e405085948573 0x54c21e42db86b2 0x1d5a181c5e50ee6 0x176c2c881530152) (w 0xb6c14983030542 0x3041438273049a 0xae43ce8097065e 0xcfc0a6838b09ce)) (q (w 0x514229842f08f2 0x89c22e810a829b 0x53411f823b0bf2 0x71c0a2843108a6) (w 0xd34145846901b2 0x18441e6875281b3 0x118418586170542 0xc02085c32f0c1a))) (q (q (w 0x42c22986110542 0x3642a4830b0c2e 0x42e12482ec81b3 0x17420a2c2210951) (w 0x36424685eb03fe 0x14241f641c78516 0x6be29584f3035e 0x2f4056814900b5)) (q (w 0xc4c05885890216 0xf34246848b0912 0x2b635687c7080a 0x16241bd8115035d) (w 0x101405680b101e2 0x185c17a87530f8e 0xd7c24685d10912 0xa8430840ad8d5a)))))) (q (q (q (q (q (w 0x122430b81c7015a 0x1ab4145848d0a92 0x84400a40ad81b2 0x3661058014817b) (w 0x1a02056c0ad0516 0xf343d286770542 0x6be226866c822b 0x184c2468461022a)) (q (w 0xa9c0d74115815a 0x123408a86610856 0x53208ac0ad0c26 0x98c226866d0282) (w 0x17ec11d843303da 0x17820a6c48d08a2 0x1134336820b0282 0x8ec0a682630ab2))) (q (q (w 0x184c08a84510bf6 0xedc3a540ad815a 0x4ec00b4115815a 0x183c30881410712) (w 0xf1c1e083bb0ba2 0x169c1db830b0c2e 0x53422885ea829b 0x118208ac115015a)) (q (w 0x2b41db81150d5a 0x21c22885f8822b 0xcf433d83c70bbe 0x114c21883b70cd6) (w 0xcf42f2414d891a 0x71e1db85dd0776 0xeec13784510bed 0xeec22881188423)))) (q (q (q (w 0x71c38c8211010e 0x10c4056814d077e 0x466226848d022a 0xcf42ae832f0cc9) (w 0x46415582cb0776 0x10c405683b7089a 0x92a08cc11508a6 0x5361c5811508a6)) (q (w 0x244399837f0d8d 0xee40a641c78476 0x82c2ef414d815a 0x17e411d81eb0282) (w 0x19ac22984330402 0x57c05e421188a6 0x8861008118817b 0x71e24681c70bed))) (q (q (w 0x1b42124c3bb0bfd 0x71c19e82490476 0x2b41db8313002a 0x88405c84330862) (w 0x4640a682110416 0xeec30b4119822a 0xee430783b7067a 0x114c3088431015a)) (q (w 0x179a056c1150232 0x2b4221828b03fe 0x4660b08666822b 0x53609080970c71) (w 0x9e426283070975 0x71e11d85c904e6 0x71c05081170b31 0xd0c2e4814d0afa))))) (q (q (q (q (w 0x1804050c14d0afa 0x2b42e4855f022a 0x172405041158886 0x179c08a81188143) (w 0x45605684430516 0xc4c08a84930661 0x10ac3334115815a 0x19cc1e0868c8233)) (q (w 0x524158828e829b 0xe241f983930722 0xf0c1e386730d1a 0x28433341c7876e) (w 0x71c2f381e90143 0x4ea0e3c23b0b92 0x19cc1c480dd0282 0xedc1e383c10bce))) (q (q (w 0x1a3424881c68423 0x1144300823b0422 0x454056855f0cfa 0x1b9c077816c822b) (w 0x3bc0148168838f 0xe2410e8141027a 0x4562218114827b 0x2b408a84430d09)) (q (w 0x72416180a0822b 0x462050c5c90552 0x57c050868d0542 0x1a32050c44d0ce6) (w 0xee41dd8673036a 0x180405085e70002 0x157c342811508a2 0x114430040a1815a)))) (q (q (q (w 0x28605680a10476 0x124c34682a10ccd 0x45405680a10922 0x45610080a18886) (w 0xab208cc20b0141 0x454300415f839a 0x456050820f015a 0x792108c2a90391)) (q (w 0x8ec1db82950282 0x4642f3828b022a 0x28410780ad0d0a 0x2b422186188143) (w 0x2b610280a18142 0x109208ac34908f1 0x2b400a41198822 0x7461e581d0815b))) (q (q (w 0x1f1a0f2c465099d 0x79423e410b8216 0x3420edc1db08f2 0x6a41da41e58676) (w 0x58a036c07100da 0x1e7402e407188ce 0x26004802080bb 0xcf2010c11704f9)) (q (w 0xf3c09e416387ae 0x1b60d0806c827b 0xffa02cc24700b1 0xaf400441a18476) (w 0x5e1ea80168013 0x58a04ac4530129 0x15da0b1c7a50862 0x282110c65d0d52))))))) (q (q (q (q (q (w 0x7f40504249840e 0x6be0d782888497 0x6ba137c48b0665 0x17da0d7c3b707b6) (w 0x2840b1827d83fa 0xa1c0fe85fe850f 0x132a143c44d0142 0x2ac085407380e6)) (q (w 0xc5c175808f013e 0x146428e870309ea 0x101405884850b0e 0x9f40fe85f90f8e) (w 0x93c130831306be 0x7f42fa408f882e 0xccc14383bb011e 0x23e22680a10626))) (q (q (w 0x23c14484510bf5 0x282047c0ad0142 0x924047832f03b2 0x16c061826e811f) (w 0x16e01d8141010e 0x26404980c300e5 0x19ac2298055002e 0x1b8418440178b76)) (q (w 0xa4c1dd82210ce2 0x19b41448333002e 0xc4c02d844d0cba 0x155200bc0a1035e) (w 0x5c197844d040e 0x2b40d7808f00b6 0x180200bc3130142 0x47a02ac0170496)))) (q (q (q (w 0x6d414a405b802e 0x1bc02780ea80e7 0x19f40a0803b0712 0x1a341e083bb0ce6) (w 0x157c14583b700e6 0x1a1402d82070856 0x5e02a80a1002e 0x156083810d0a79)) (q (w 0x1efa02dc2050029 0x82405040738792 0x10741bd4017802e 0x9d40de818a811f) (w 0x9cc1aa8278813f 0x6c0c7814e8143 0x6640c140ab82d2 0x30e246841a815b))) (q (q (w 0x912075c2410141 0x67c20a410b809e 0x97a0c5c27704f2 0x139a0b9c17302ee) (w 0x8ec0f5418f886a 0x7aa0d7c131026a 0x8ec36a8141086e 0x7660df8414837b)) (q (w 0xe42110c23b0049 0x91618282d1059a 0x168a124c72b0905 0x8242a4424b835e) (w 0x1224248861884bf 0x9f6206877e84df 0xa1e33484950d1d 0x722144c10f06f5))))) (q (q (q (q (w 0x67c280428b8456 0xaa6103860a833f 0x17ca155c0410a61 0x14c2156c5f1002e) (w 0x14c0b6403f807e 0x5c2d740538036 0x5c05d42b98b66 0x11142f840bb8f2e)) (q (w 0x8bc04d42cb8886 0x5f40eb42cd88ca 0x14141f8417782ee 0x74389412d825a) (w 0x75e00b864082fb 0x734077821d07bd 0xec2168c16702d6 0xae216dc133026e))) (q (q (w 0x5d40e942b98652 0x6060c08131026a 0x7bc0c080170199 0x16cc098800b026a) (w 0x7f42b740cd865a 0x2c2e480cd0bde 0x3362a1800f000a 0x15ba09ac3f303a1)) (q (w 0x2c00281818412 0x16ba066c0cd001e 0x111c26541d388a2 0x173422485ae85d7) (w 0x74e06681d30496 0x32e09b81310195 0xbb613082070199 0x32e1c980cb0801)))) (w 0x4dc01e86dd05b5 0x32a0bdc45302f6 0x32e09b813102ea 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6235476935654773530676),(3,119860593524869),(4,67103020661321796974485639),(6,119860593524871),(8,119860593524883),(9,702641815212294172),(10,1376296),(11,16979255381),(12,3837386685927330594824),(13,1044931881915957381),(15,76171182117838041390874756),(16,77378373745318368619258009),(18,77380587534779238151790760),(20,1040433780048076967),(28,60480052535383),(29,9335097462316812542088),(30,9187550532977523703905),(31,79170474549257),(41,70124191552762044587573382),(42,702645111263600673),(44,626470203544961933733667250324),(45,1376321),(46,846776247426293908),(48,77378373745324965554774164),(49,15089787958356128948230),(51,8117436686676624883865),(52,9187564012436163166344),(53,12986944727638283100185),(54,74357461319992923332534415),(55,1040457421158785193),(56,815247201408360596),(57,131952670613609),(62,15385021453371428806681),(65,1031423831812808851),(66,111225344837137533896237097),(67,1153058409173917865),(68,1008928925903593630),(69,968373436358566035),(71,279807698175895012607363776544),(72,9335174025162362724533),(74,139104932995303),(77,75564874335441879278280851),(79,5192923322692747408753945948192913),(80,77380587498735597725696160),(81,25636487233),(83,16913301589),(85,71637415128336662732808358),(86,860289795288826018),(87,689133764974657566),(88,60479649800223),(89,7932820615056929751176),(91,436900847075967008),(93,1139530566855147724),(94,3557105689),(95,117660629778473),(97,1139547610426122409),(100,210014103674911),(101,1135039063063830691),(102,12886237208),(103,76473745438468247414636692),(105,66800826099900788803485832),(107,131957436039345),(108,1376281),(110,1031427680908943508),(113,9297920205609078169724),(115,1585320401456848913),(116,9335178527112722751676),(117,77380587498735595980849309),(119,869296994543542434),(121,1085494515534733448),(126,711654512695975969),(129,76171513875446858955620377),(133,9150346253019401756792),(138,9445872513898667016349),(140,77380144848956864553672879),(142,869283245211238424),(143,16644833367),(145,125357211287577),(146,77682819084263437972709545),(150,307042076882518952194490089516),(151,846776246755074181),(154,1139543212379906212),(157,1044961022799282325),(158,76473081517817778801025186),(162,609138741206458775317888958598),(165,711652310518341665),(166,1117024664285020265),(167,1026919682631049348),(173,117659019165761),(174,126455515504774),(175,1085495066498506915),(176,1843241),(177,139104932995301),(184,1112516666678747300),(185,12819210398),(187,1080966726785761424),(188,1585329197751697495),(189,9187559540176777928801),(190,623994324093810174514926264453),(191,23690199105),(192,864771401797632121),(193,102266259734690),(194,4058720597062372016160),(196,981897982155882520),(197,77380587377129060528570528),(198,125355601207437),(199,9445872508951536099516),(200,123158187999257),(202,9335137996365948010660),(203,126455716831366),(207,1153027619224346784),(208,9335065917328211648672),(213,9445602259984048185489),(215,139101174407331),(216,31133566534276585739247638),(218,9335137994713458876569),(222,77380587539282838114705577),(225,117660630450262),(227,8560158547195238596744),(228,1085473625552068770),(232,1085497268072390820),(233,1335320),(234,62129319952471),(235,139103254085719),(236,9335137974922786513058),(237,77380587539282836839481501),(242,1004404982089474194),(243,210014103674967),(244,76472859994752709825937561),(251,58337607564905675761115289),(253,8560320698773935521924),(262,1376377),(264,633901773564567400001813487778),(270,1031430430090764457),(271,6235720160275651002503),(272,77380587534779238487335080),(273,1108009767241474203),(275,125356405858356),(276,6678505071188846551193),(278,8560081976655523029127),(282,23690199102),(286,869298643609600157),(289,851279847053607069),(290,72544109497576526230200526),(292,1720492716003696702),(293,139101174259764),(296,1040454673118060696),(297,25636356155),(298,85772108734599),(302,6235720156976914792583),(303,105563317805080),(305,135802303979684),(306,1112492474201546905),(310,124807187701924),(311,1157564208629350464),(317,68916889154720540321357977),(318,74357830281905344760897734),(319,887298196832829572),(320,117661570228358),(321,124804368744580),(323,9482761497890326970464),(324,12986944728737795022865),(325,8892199942172083364002),(326,636377351706831180215142916232),(327,13691822212),(330,136354743648341),(331,77379812613877415105822880),(332,7464543298107294035887320063410245),(333,12027736550504854511622),(335,8560329705974398263431),(336,62129319977047),(337,131957436039342),(338,126457663250566),(339,1153058410315161769),(340,117660629778457),(341,79170474680329),(342,139102583685172),(343,131956429430928),(344,1153060606586691772),(346,923326993851793540),(348,139104932864163),(349,932334193106534532),(351,1121521666641133592),(352,986377388634980484),(353,9335065917328211706009),(354,1071984270166769830),(356,1612380483202383975),(357,1474681),(358,76471679389624492671361171),(360,5030607092461034819025519951233160),(362,6235476935654773530649),(368,25636298783),(369,77378373754332164943773841),(371,77380587377125211902304409),(373,1026900988382969981),(374,1335361),(375,83569326497816),(383,1153058410315260133),(387,869299742987010207),(388,1139547611433148585),(389,1139547611097202752),(390,9076816018191838306482),(391,9150589481488032718968),(392,1376309),(396,633893309312749000191349375135),(399,29319845709414273399390228),(423,9335169515514481582200),(425,138553499295900),(429,227056064118871),(433,188023401275414),(435,9445602257235269116061),(437,981897982156210240),(439,554661822473859659052858130574),(440,34156213156235533949059120),(462,136894969708568),(465,4169432591649152155686),(467,9297861642867715055701),(471,1157562001754292308),(473,1134986279256858705),(497,633901471333153050184327233708),(498,76171182117838041390874820),(499,869298644079460514),(500,105015844151461),(503,1720435537305329726),(507,8892375604550803300525),(508,9445602263832338882705),(513,77379554359460933129224351),(519,74357830281905344559308966),(522,1139516821281816738),(527,111225344855152483302244369),(529,138548666343448),(532,1139514621721690274),(533,1843368),(544,1867897),(551,869296994543485073),(557,1035947774888738918),(565,4138077076589425978151056727736452),(576,8486285993161497190537),(596,74357498236005667501834374),(598,53332488618015),(599,1121526065091354820),(601,7047444454062500708488),(602,3547409),(606,136352327729177),(609,1139510222534189209),(610,1153060604975915181),(611,756685010740740136),(613,1026900988382969956),(617,3514711),(621,103366241001619),(622,80273342496852),(623,67102504287595721995239566),(629,9445818439365111021737),(634,3514721),(635,131956831281236),(644,3481969),(649,15033630807),(651,1544791853705510950),(663,1117012568181407864),(678,684627416702812184),(691,623994626029937016361509421204),(695,864771401797632064),(705,436896997979717654),(709,9445872482559699689625),(724,1134987379439861884),(746,1080944183911415920),(771,963850593599782998),(794,12987503176741796053024),(796,77380587377131808972079252),(798,103366241173637),(841,188023401332823),(842,864776896871931929),(843,846776247090651269),(844,25636356127),(845,869294245831483545),(846,3383639),(848,25636380703),(849,210014305050686),(850,22951944223),(851,3383679),(859,210014305050718),(860,3137889),(864,3579091739247999762464),(867,9445818439364976648352),(869,72846562326919316090921136),(870,9445872508951536042172),(874,9445872513898734166197),(876,3579091739247529689119),(877,689132662241525788),(878,131957435981998),(879,1116972980930379896),(880,1139546507558756505),(881,725163659089313856),(882,7895931627206777421888),(884,3383655),(887,8560158544446727987336),(890,106389051217826614903808017),(891,117659019165749),(893,869298093920936096),(894,12080619572),(897,3449175),(900,3449161),(902,31435650392705809076453384),(909,125354526810136),(910,136905372786913),(912,1585329197751697440),(917,117658348167263),(919,76473745654672370307825840),(924,124806717800596),(928,12886278169),(929,1121531563320606913),(931,12885590041),(933,1139547611433074881),(935,1026924081684324520),(937,125357211164736),(938,15301845076),(939,508963388580478998),(940,135802303979668),(942,15302066200),(947,16644022392),(948,16913465464),(949,16644571177),(951,16912449657),(952,2064505),(954,136350046027863),(956,8855121781692070961176),(957,712735),(958,9076843046387410083975),(963,98966247473193),(967,12101573076292473487368),(968,10603888703),(969,1139542110049312935),(970,869298644079050780),(975,9445602259978812637200),(980,76472859994752709356159124),(981,9445872513900143747292),(986,1720437186975481918),(987,279807698175895011507852148768),(995,1121527164602982497),(998,140754200436967),(1000,140754200355045),(1003,33249297426092078395867158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2693023,get4 s2693023 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2693023 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5d636f844309b9 0x150a16dc2a70b3d 0x5ec2df4301865a 0x5ee20b83b70776) (w 0xac624682410561 0xc0e263820b03a5 0x132a18bc20f0dbd 0x2c002800f089a)) (q (w 0x10c16d431b8b5e 0xb6e180848d08aa 0x3c19dc4430dbd 0xcf62d7800b000a) (w 0x32c02183db0b3d 0x131a16dc2db0602 0x32c0e983db0086 0xcf416d85b3002e))) (q (q (w 0x2c002800f082e 0xc6c2d782ed0b4e 0x32c1ed83028087 0xcec0058005001e) (w 0x140078417002e 0xb6e18d85af0016 0xc0e1ed820b098d 0xc0409b8131072a)) (q (w 0xb6c303833d0636 0x4de005800f000a 0xac4268807d0025 0x16bc142828f0f1e) (w 0xbb42d383010086 0xb6c303833d02f6 0x4dc005800f000a 0x4c18180ca8027)))) (q (q (q (w 0xb6c303833d0602 0x1400784170636 0x92c2d340138016 0x1732021c2170426) (w 0x4c2db82b9088e 0x2c002800f0996 0x4c15c85b6826f 0x32c1ed842a82f7)) (q (w 0x4dc00985b702f6 0x10c36f4013882e 0x16bc009833a8087 0x4e002800f0016) (w 0x624065c32d02e9 0xb0415d82b5040e 0x115418b41378026 0xa8a0bac0cb0a9a))) (q (q (w 0x5ee1d883ab0346 0xa9c265844d09b9 0x32c2a6820f0a5e 0xb0415a82bb02ea) (w 0x82c2a641758026 0x5d60ba84c70196 0x105c22f83e505d5 0x12342d4827f0506)) (q (w 0xb0415d813706d6 0xc5c0ba8013056a 0x9e2065c0cb0a9a 0x16a209bc27307d2) (w 0x32c26e80bb0892 0x4c16082b50576 0x32e1e3868c8177 0x12e02580450c0d))))) (q (q (q (q (w 0x5d6024804f0c0d 0x62621b846d03d9 0xbfa109c29d04f9 0xce40684217892e) (w 0x9fe0e6816884fb 0xa0e30183130559 0x17cc103832d0a8d 0x1a9c351429d8506)) (q (w 0xac61be84ed055b 0xa9c11342b585ea 0x17c414e85eb091a 0xa0c2f984550c06) (w 0x17cc1968786844f 0x89e11385cf0506 0xb5c0be42838dfa 0x50e0a18393072a))) (q (q (w 0x5f60df84150421 0x1b62108c4570425 0xbec37a421386ca 0x5f6248817c853b) (w 0xae61b280fb06f5 0x842044c2b30111 0xf3c14f42118796 0x69c151429f8712)) (q (w 0x8c16c828e8577 0x8640c380ac8047 0x4c09a85c4815b 0x2ec2ea41878262) (w 0x4e00985c48433 0x1542011c023072d 0x179a147c54f002e 0x1962039c0730196)))) (q (q (q (w 0x12ba065c64b002e 0x90a160c2df05b2 0x3742b383ad02ae 0xe240a0813b02e2) (w 0x136c26e42d787a6 0x44404b8697043e 0x7b40ef80ba8223 0x4a05dc1f30292)) (q (w 0x6bc067415f82be 0x6be0d781e8819f 0x87a09ec1870279 0x9641664187822e) (w 0x4ce099818a83d3 0x62096c3e10259 0xa413f40198776 0xe241fb8141043a))) (q (q (w 0x1bc0a081fa8317 0x10840b741fb8712 0x7ec16b8393003a 0x62c1c4806f0282) (w 0x87e1ee87428317 0x6161b282570309 0x96632880170c85 0x186413fc4430c11)) (q (w 0x2e43bd811c859b 0x1a241dd82d4823b 0x15842f483730206 0x40e32d864d065e) (w 0x19d404382010c05 0x19fc16a85610772 0x40c34782870e3a 0x1a24326832f0ac2)))))) (q (q (q (q (q (w 0xca432d85e906e6 0x1ba4164410382c2 0x8740778168850f 0x110c34842c98282) (w 0x17a216bc10305ab 0x81430d42d98786 0xb7e105856085b7 0x125c3e883bf0cfd)) (q (w 0xb6433a82050c36 0xf1c2f482d50d1e 0xdc1b742d98bd2 0xba403681a70502) (w 0xc00f40378dba 0xe240bd84a90566 0xb5c1af866880db 0xb1420283ee8503))) (q (q (w 0x1a7435383150522 0xb541e882d70cd2 0x125c16d42818502 0x19fc16a85e90f9a) (w 0xb1610285e88523 0xda16dc44d0ce9 0x1b42cd8037822e 0xc4c162861b0162)) (q (w 0xe241e6829108a6 0xb5416d87c7080a 0xb7c16b86690cfe 0x41c05b40b18bd2) (w 0xb5c33480970afe 0x1a4a148c097074e 0x54c16c82930a2e 0x19a41af85e90162)))) (q (q (q (w 0x1f4433a40b185ae 0xb161dd83c10cfe 0x21c16cc3b90ce9 0x87c24b84530cfe) (w 0x114400082d5044e 0x7ea16fc6890162 0x19fc33a83890286 0x1a3c1db83bb0782)) (q (w 0x416a822705be 0xb7e34480b108a2 0x114400082c505a9 0x127c34786890162) (w 0x19fa162c2d705be 0x5941dc84ed0502 0x7bc33a810f06f6 0x77c041853b0766))) (q (q (w 0x158407180510126 0x1a240008207049e 0xb141af82df0c36 0xb5422880b1044e) (w 0xa42071c2d70cd2 0x81c2b0824f06be 0x19a416a8451044e 0x59616f861b05ae)) (q (w 0x3cc0a082d90cfd 0x159c16d406980d2 0x38c0b2806900e2 0x89c00082df058a) (w 0x1a2416a80b108a2 0x1dbc196869080d3 0x1c632680690cb6 0x1aa071c2dd01a9))))) (q (q (q (q (w 0x1802035c2f5068a 0x572079c2830596 0xc1c124415d805e 0x9e413984c5049a) (w 0x116419841658476 0xc141728008844f 0x114040807b05a6 0x24c0f6400980ca)) (q (w 0x25c004407b83be 0x1ec0258607018e 0x125c08b826904ce 0x36c05785b30356) (w 0x926224863e815f 0x16cc171848d00e2 0xb4c02f4267824e 0x2b40d284b30102))) (q (q (w 0x2da02fc3e7046e 0x18fc1a1824d0e56 0x264057858f01ee 0x20604b85730c9e) (w 0x126413c81cb0855 0x25c2d9805f0102 0x24c02581270132 0x1234139404b84ce)) (q (w 0xa2c13b405f8476 0x722040c49704e6 0x684057c17d0e9e 0x5f6094823b0586) (w 0x2ba0d2c4430c7d 0x92057c1cd0476 0x93405b40258d9a 0x99e39580f10397)))) (q (q (q (w 0x5f43278279022e 0xcfc2d980af04e2 0x9611d8491004a 0x19620bec2650611) (w 0x18fc0be82658886 0x12440578279004a 0x99a012c5b30476 0x1c413086e5068a)) (q (w 0x840908573004a 0x5f62d984eb0d8e 0x69c0e380c504ed 0xf7404383e30346) (w 0x10fc32c40c5839a 0x16cc1f38237018a 0x94038817d0456 0x5f60d28658818b))) (q (q (w 0x69607b8257016d 0x31431f849704c9 0x69e1f380f2818b 0x3ca0e3c21d01e5) (w 0x51c0f9421d8476 0x99612d830707ce 0x99e1c483cb07ed 0x1932140c3430c99)) (q (w 0x9e2141c65b00d2 0x192211dc23b015e 0x1c42b0428b802e 0xd041a285708523) (w 0x75e0eb864e8587 0x7ea151c4970545 0xa643c742c5879a 0xf420282f5078e))))))) (q (q (q (q (q (q (w 0x1c2428483cd0712 0x19a201ec5190a36 0x5c2b941038206 0x111c2aa42998ae2) (w 0xb56224875485a7 0x114c16bc3d10e85 0x49400e828c85b3 0x114c23081fb00de)) (q (w 0xb1200ec3cd0712 0x1be1ea83890286 0x98406682d50316 0x7f407983d508d2) (w 0xbd40bf837a824b 0x91c088417f86be 0x62e0fe80f28223 0x41c2c682990222))) (q (q (w 0x19041ce817f01fe 0x254197832d0c92 0x3fe092854f0c9a 0xb52088c44b01e5) (w 0x1934229821f00de 0x30c32681110186 0xa0a07fc0ff0c12 0x44607f80c30892)) (q (w 0x5d2092c44901fd 0x194201dc03b0106 0x5c01d8175889a 0xa0c00b860b0316) (w 0x44407f83d5024a 0xec14784228077 0x7438d403b81fe 0x62c01d832d01fe)))) (q (q (q (w 0x30c16985608223 0x3b2092c1110a92 0xea40d480530236 0xaec29f83250642) (w 0x12b40bd82a301ae 0x1f1c0a1801f0566 0x4941c4829f054e 0xf54229855d05ea)) (q (w 0x3fc19485530682 0x4442a480c30ac2 0x4442a482d90076 0x3ca01dc03b065a) (w 0xec21540538622 0x75a07fc4490c82 0xa3a088c32f065a 0x40c08885530652))) (q (q (w 0x5c2c640ff81fe 0x5c22480b08207 0xec196860b0c12 0x4961b281a48163) (w 0xcfc188822101e5 0x50e24687d10076 0x1a94081811702c9 0x5e4276869d0d4e)) (q (w 0x14c246832d01fe 0x16bc04a86490286 0x2c401d839d0c9a 0x5c3e8817480a7) (w 0xcb40298283091a 0xdc2c740538162 0xf343e3806d095a 0xbd422686510712))))) (q (q (q (q (w 0xdcc22982d90cae 0x18fc1a0803b08d2 0x14a01bc0ff065a 0x1fc155409585aa) (w 0x192401e80d7048a 0xba401a82c10bae 0x1b400f844903ce 0x10140a280030efa)) (q (w 0xe241e687c7042e 0xec2298037012a 0x2c419680ff06e6 0x153c001c05308d2) (w 0xd400b8422806b 0x11341ce40358006 0x12343e84037806a 0xc01b85550a92))) (q (q (w 0x3fc1b98352807b 0xaec0d484de80a7 0xc9419086dd0a7e 0x114c03684ad04a2) (w 0x157417a83730076 0xcfc07f87c7079a 0xdc2aa803d00a6 0xc01a85510a92)) (q (w 0xf6228854e806b 0x108a029c00301e6 0xd42a780530122 0x152401b8555079a) (w 0x152422982d70006 0x7b407940038006 0xde1968258806b 0xe01d805b0005)))) (q (q (q (w 0x5c305403b81b2 0x113432040538c12 0x190c223864c80b7 0x1fe16a867480db) (w 0x30c03780a700d9 0xee01d80f305b2 0x81c304801d0ea5 0xec001874101e6)) (q (w 0x3ca001c0030402 0x101c0c2401d8472 0x1b631e80f28077 0x1be13b81d904e5) (w 0x3ca04ac09701e5 0x4f4106409783be 0x3ca053c2cb0882 0x1a6c07940b18272))) (q (q (w 0x35e0f580f28187 0x3ca06cc1ef01e5 0x8dc07940ff8456 0x50e0f880f28273) (w 0x3ca0a2c1f301e5 0x26407940938126 0x4fe09f80f28133 0x3ca0b2c1dd01e5)) (q (w 0x8cc079417b8462 0x5060a080f282ff 0x3ca0a3c14701e5 0x78c0a741498292) (w 0x62e12380f2829f 0x3ca0d2c6ef01e5 0x131407941a98486 0x77621480f283b3)))))) (q (q (q (q (q (w 0x3ca0efc2e301e5 0x1ce407941e784da 0x22e04580f283d7 0x3ca0f6c63901e5) (w 0x1e4c07941ef8f2a 0x7ce3cf80f283e3 0x3ca0d5c1ab01e5 0x18407940dd81ba)) (q (w 0x7ee36a80f280c3 0x3ca067c0cf01e5 0x20c079406780ce 0x8863ac80f28107) (w 0x3ca115c26301e5 0x684079423184f6 0x8ce3d480f28343 0x3ca02cc05901e5))) (q (q (w 0x24407941af835e 0x8a611480f28123 0x3ca0b8c17101e5 0x21c07942378986) (w 0x6d60da80f2810f 0x3ca09ec13d01e5 0x1b84079405d80ba 0x6f60de80f28473)) (q (w 0x3ca055c1e30155 0x62407941e385a2 0x2ee05d80f28313 0x3ca121c2c901e5) (w 0x8ec079412f825e 0x20604080f28477 0x3ca012c02501e5 0x314079404b8096)))) (q (q (q (w 0x91613280f2818b 0x3ca02fc05f01e5 0x1ec07940af815e 0x3ce13380f280f7) (w 0x91e32580030c89 0x682128c7750cb1 0xa3a131c42b0406 0x9961318129041e)) (q (w 0x996132843f0505 0x194a133c6e9073d 0x50a136c247002e 0x14ba0a1c16502f6) (w 0x183a0bdc337059e 0x83c12f427b8412 0xa36107854e84bf 0x1b8c131429f848e))) (q (q (w 0x9841238373053e 0x1014055842684c7 0x6c2055c7d702a2 0x115410f41b18152) (w 0x1a600b8068853f 0x5a2151c20f0c31 0x1962153c16f0902 0x58c0ba42ab865e)) (q (w 0x93c15a42bb8cb2 0xad60018653020e 0x15cc11b814102e9 0x195c32c82b50583) (w 0xad6155864f0576 0x193c15a83430581 0x196c30581fd0556 0x196405c839d0492))))) (q (q (q (q (w 0x2e4224839c8493 0xa5c15342b58cb2 0x15cc09080ea852f 0x3ae2d9833f0686) (w 0x3261ba86b90191 0x163c075872b080e 0xe74173865705ea 0xad432d848d0612)) (q (w 0xc32980b90b66 0x92432c82ab0c9e 0x3dc31a847481d7 0x162c20c857307d6) (w 0x14740d6850909ea 0xbd43da83710a36 0xc32983bb080e 0xaac327872b085e))) (q (q (w 0x1234173858f04ae 0x196407585b30492 0xa5c00d814e81d7 0xf740b181730266) (w 0x195c062806f039a 0x16cc24682e701d6 0x6e32c82490006 0x6e00d82b50cb5)) (q (w 0x84c06282fb0cad 0xe72037c3450896 0x3ac32b816302ea 0x14cc2c7806f0cb6) (w 0x48409381170ae6 0x2e4124801b01e2 0x6e155864f0cb2 0x6c2ec81ff0049)))) (q (q (q (w 0xbec0d9837080df 0x2fa062c3bd080e 0x193c062865700de 0x194c00d85d90556) (w 0x70a037c6590006 0x95c0378533024e 0xaac32783650036 0xbdc1bc406f8cb6)) (q (w 0x49c2b98533068a 0x36c39580f10242 0x1bc350851d09ea 0x6c0e182ab0c9e) (w 0x2fe00d815a80df 0x1bc2c781170c16 0x62c04a803480df 0x6640bb8182818b))) (q (q (w 0x874025827903b2 0x33c246805f004a 0x182c037801b0b66 0x196a012c659017e) (w 0x9631f80250892 0x6e012801b0ded 0x99411340258412 0x12e012860b0036)) (q (w 0x1be238811903b9 0x31a05fc2f70511 0x1a2067c045016a 0xca42af40eb8892) (w 0x32a08cc203051e 0x80c08c832b0222 0x19ca08cc20106e6 0xc22d41338652)))))))) (q (q (q (q (q (q (q (w 0x6bc215414f8a5e 0xbe400c415b8232 0xf741c280908033 0x64324820f0196) (w 0x6840958531007e 0x98c052820b002a 0x56c2a781190c7e 0xca4107864a8033)) (q (w 0x660ad854f0032 0x25c01fc21d0069 0x4ae09f81448123 0xe140de84430529) (w 0x46419484930342 0x10aa0b9c42b0032 0x9940658493010e 0x962043c1730232))) (q (q (w 0x640b98087089a 0x4661038550810f 0x5c04382090c11 0x71c014824282e7) (w 0xf3c0d28029879e 0xb0c140857e82eb 0x14c400b853282ef 0x116400d8118802f)) (q (w 0x154404382a88233 0xd420ccc4590036 0xcca0d0c2b3057a 0x66622c801b0332) (w 0x46e227811b04ed 0x199a0d6c16f0029 0x6be320832d0886 0x6f6025832b0096)))) (q (q (q (w 0x1c20e1c01d0289 0x84e10e81ff887e 0x52113c4390069 0x2540e142438282) (w 0x24c04b80d88387 0x2413480ec8493 0x45c059425980ca 0x8ee248823a8167)) (q (w 0x98e2bd81250b2d 0x96205dc0cf0175 0x24c0484259824e 0x4be0a4812e8123) (w 0x88c06b838d08f5 0xc741918165044a 0x964134844f01ca 0x86405a800900ca))) (q (q (w 0x8ec048821d025e 0x1102004c24b024e 0x83421f8071036a 0x48403080668293) (w 0x12740bb8095003a 0x162030c33f06e6 0x2d412e4059812a 0x24410e812b0432)) (q (w 0x110409e84f6836b 0x163417a80f7030a 0x61622186490ae2 0x6940b3815907bd) (w 0x12400981f70162 0x48408b818482b3 0x61604a818482cf 0x64a0d2c1c70881))))) (q (q (q (q (w 0x2c41fe81e70046 0x87400981f702b2 0x8c0d280ee8047 0x6d404c8219030a) (w 0x1164009809102ce 0x12c106814903fe 0xa543254149837a 0x12c0a4832d02b3)) (q (w 0x840cf81a682cf 0x78c0928599022e 0x1274085857d02ea 0x20c0a081c3065a) (w 0x4c1b9846902ce 0x8602581bd0292 0x8c2cc80f70075 0x3bc0e182190afa))) (q (q (w 0x71c0a0812f0cfa 0x24410e8013027a 0x192c14a868d05ea 0x5240108071065a) (w 0x162010c04b037a 0x192c1a1857d0242 0x182011c33f065a 0x12c0108023065a)) (q (w 0x492010c1bd0292 0x42c0b740238686 0xa54041814107b2 0x840e6829f0c96) (w 0x1662010c1490096 0x162c08b857d0046 0x98413780af0476 0x79423540598b92)))) (q (q (q (w 0x59401883270112 0x2ec06381470876 0x2540e18239018a 0x2d41b980230afa) (w 0x1a3409780910dbe 0xc62cc864b00b2 0xc409080230af9 0x4b2011c64b0b32)) (q (w 0x23c03c840b00ae 0x6cc0828041083e 0x5ec069403185ea 0x1140d5800900ca) (w 0x94c0188539019e 0x13cc25a86a70a12 0xdd416384f909da 0xdcc1ab836d061e))) (q (q (w 0x45c23486730b92 0x6aa004c57d05ea 0x18c266403184b2 0x102c25a829b00ee) (w 0x1c3427c8409080e 0x414020837d0f6e 0x2401885390366 0x17241b9857d0686)) (q (w 0xbd406d80b50056 0x6f40a4804b0d1a 0xc3c1a780e88013 0x62401680ed06da) (w 0x25412280b303da 0x8c08b80730012 0x24436f80b500b2 0x17240108015037a)))))) (q (q (q (q (q (w 0x12c3258673025e 0x5941f440098292 0x30c010c27904e6 0x1c2011c1210386) (w 0x524004802b8ece 0x2410e802a8013 0x113432540098292 0x12c19681490012)) (q (w 0xb615685068013 0x22018c21d0ed1 0x10dc01a4041823e 0x35413e8230808b) (w 0x19041b0858c80af 0x3dc17a858280b3 0x40c14585710152 0x186004831303ae))) (q (q (w 0x18e12382a10c81 0x1c4004806900c1 0x15ec1a2826280c3 0x1a642cc40658cca) (w 0xc170859480e7 0xb0c0bc407380e6 0xa84039851d09ea 0x197a039c00906be)) (q (w 0x1644001836903aa 0x19400480730cce 0x196220806180c2 0x18403280dd0419) (w 0x1bec22f822c80c3 0x4ac02e80ef0432 0x8c09081450262 0x17601a816500f6)))) (q (q (q (w 0x4840a2818d00ad 0x344071806680af 0x4bc22f801f056e 0x1ec0b2805d00ae) (w 0x484113849d006a 0xcc200fc0610046 0x184011801f091a 0x94200fc0090626)) (q (w 0x24011c313087e 0x4c41198071065e 0x7e00f8129028a 0x86407780970135) (w 0x4ac0c3830703ee 0x51409880450162 0x91a00fc42b003e 0x18c32440458542))) (q (q (w 0x7c02080eb08b2 0x125c010401f8012 0x241898331006a 0x492010c01f028a) (w 0x15e2cc857d068a 0x9b408181530361 0xc18980370222 0x2da01bc01508b2)) (q (w 0x47402ec72b02ee 0x724138824d006e 0x87c10b849702ca 0x48408b8041006a) (w 0x24189802101e2 0x7c0a281310442 0x4dc0b280348043 0x7c01081290936))))) (q (q (q (q (w 0x110c128401f828a 0x10fc32540218626 0xeec014867c806b 0x1a143468001029a) (w 0x126400980350886 0x1c409c80090936 0x6215801f043a 0x4e401085c90631)) (q (w 0x86004844301fe 0x16bc07784030045 0x3fc09c80090042 0xcbc00f821d00e2) (w 0x14d2000c42b0002 0x3f42c8857501ea 0x1adc21f82468043 0xd7c14e84ed0d4e))) (q (q (w 0x242b885310586 0x190410e8071003a 0x87403880010892 0x3dc02e4023803e) (w 0x1904014c57103e6 0x6ac0ef824d0892 0x4c0118075024e 0x740048313082e)) (q (w 0x400f821d00e2 0x93418980288027 0x16bc0d581df0c82 0x7c10e801d0012) (w 0x8e09380750002 0x874014c44900e1 0x22011c023003e 0x6fc324403581d6)))) (q (q (q (w 0x16bc0d3830704ee 0x7c09c8117006a 0x84c00f40138026 0x11243c8805c806f) (w 0x3ac32040418626 0x4c010804100bb 0x1c400e80090046 0x4e000801f043a)) (q (w 0x1c4010c4490c81 0xe41234023843a 0xc004844909ee 0x8740388013092e) (w 0x8c00f80370062 0x7fa000c001003e 0x32c015401382b6 0xcbc00483130026))) (q (q (w 0x39c1ad84ec8027 0x45c093858d0a62 0x192421f80710476 0x74c32582a106be) (w 0x2400986410172 0x74c060823a803f 0x202011c0010172 0x7cc08b81050396)) (q (w 0x8c0bb81250b1a 0xa841af8649092e 0x1b6c05c81d3012a 0x7c00480130c82) (w 0x600480eb0002 0x7fa004c0490029 0x43228247014e 0x4e2258001806a))))))) (q (q (q (q (q (q (w 0x4c034832d0035 0xcb4141401f88b2 0xcb4150801a8047 0x1904015c459048e) (w 0xc600f80230032 0x16405480ab0361 0xb9c1ee81cd0b1a 0x58c32183b90622)) (q (w 0x190401886490526 0x8c24682470032 0x1164000832d0036 0x4c00f80b903a6) (w 0x660b580148027 0x52c2c880f90aa5 0x19040eb8028803f 0x147c08685348047))) (q (q (w 0x42408785528053 0x33410385a68063 0x10c1ee815e806b 0xe605c81d2806f) (w 0x52020c0bd0495 0xe42a68041006e 0xd62d480350432 0x5201bc2070add)) (q (w 0x3c01a40398612 0x1060f081e8806b 0x1ba014c0310051 0xf7400a403188e6) (w 0x1260e080148087 0x5202cc1c50029 0x6dc00a40618162 0x1960e6801480c7)))) (q (q (q (w 0x52033c3db0029 0xf3c00a406f87b2 0x1ce1e9801480e3 0x5203ac1cf0029) (w 0x6e400a40778376 0x146028801480f3 0x52027c04f0029 0x11c00a404d809a)) (q (w 0x1ee09f8014808f 0x52040c1550029 0x5a400a408382ae 0x560b680148113) (w 0x23e10180010301 0x137419680eb0c0d 0x1372047c08f0dbe 0x1d0c01b409181d6))) (q (q (w 0x23c2a682190086 0x1b7c048860708aa 0x83c047854d0416 0x45201bc08f0a9a) (w 0x1842047c4630482 0x24600185570026 0x16602c80770305 0x51204bc20f0ccd)) (q (w 0x6203dc09900f6 0xe8a04cc1ad032e 0xc4c011409b8776 0x29c1038552814f) (w 0x140058034814f 0x60c03081ac806b 0x103a017c081005e 0xda054c0730106))))) (q (q (q (q (w 0x1e003800d0022 0x1822006c34b068e 0x63c0ca4011810e 0xd403782430062) (w 0x90c1cc403188d2 0xbc044403580de 0x6b40278036805f 0x8a40a18077005e)) (q (w 0x90c124806f012a 0x140058036812b 0x1dc0d64005801e 0x60c0b280d88017) (w 0x3cc12180a90276 0x3e03980050712 0x4ea039c16501ad 0x59418640ab83ce))) (q (q (w 0x11c0268218815f 0x13617a8084808f 0x1182042c3bb0aad 0xc9417840b180ce) (w 0x674157836d01da 0x9d404f80070336 0x44c23e825b07f6 0x14120808f03b6)) (q (w 0xf6100803c800f 0xcb4047c4510c95 0x140c1403d807a 0x2ce0028306813f) (w 0x6a205bc00506cd 0x140d340bb800a 0x30e002823c817b 0x772063c00507f1)))) (q (q (q (w 0x1405040cd800a 0x2b600280ac8143 0x252067c0050235 0x1402c4095800a) (w 0x16002802e80b3 0x9ca017c3650191 0x1c6c1ce40c98166 0x44c02480c881a3)) (q (w 0x5740d640c9816e 0x18c06140d38112 0x27a05bc0b70192 0x3ac32540498092) (w 0x1b02064c6590187 0x186206ac107068a 0x182206dc691010e 0x185a06ec54f0026))) (q (q (w 0x6c2a840e3810e 0x3a6224854e81cf 0x372076c1990cb5 0x4c29f40ef8402) (w 0x3bc04740138b12 0x1eac21a8194811f 0x23e0fe808e81df 0x39a07ac32f0a9d)) (q (w 0xf410080f781d6 0x33a01ec203011e 0x31c117823f0166 0x31e043860a811f) (w 0x196a008c0110c99 0x18c02440c7818e 0x33e04385608093 0x1902063c0c70c9d)))))) (q (q (q (q (q (w 0x19436540118022 0x9601280c681f3 0x3f610480eb0c11 0xb6026824f0059) (w 0x3ba026c03d015d 0xf4121848f00de 0x21e04384bc815f 0xf410e822b0e95)) (q (w 0x3fe025855081df 0x157c081c4430a9d 0x1dc00280370126 0x7ac066817f004e) (w 0xfcc0ca803503ce 0x1601e806f0486 0x304072877100ad 0x35c06c80ad0436))) (q (q (w 0x6402c803302ca 0x90c00480b5035a 0x9e01e809500de 0xce01b804f0131) (w 0x9240b8800f004e 0x3e01e806f0486 0x3c013c2090abd 0x1607f80050522)) (q (w 0x2040668073013d 0x240d6801903b2 0x20c066400f807a 0xcc027807b0032) (w 0xf4124800f006e 0xd0c08382b0801f 0x1a342be824f05ea 0x1c4104867d0c96)))) (q (q (q (w 0x90c1488237001e 0xdcc13080050942 0x10fc3b34005807a 0x1dac0138005001f) (w 0x413f400584c2 0xcd200cc005007a 0x186200cc01906e6 0x64013c55f0002)) (q (w 0x332002c03d000a 0xcc0f380090016 0x9240378135032a 0x30a004c03d0486) (w 0x3f2005c0050412 0x153a00cc03d0002 0x9c002801901d6 0x512002c03d0016))) (q (q (w 0x3ec01d400b8156 0x1405c83348033 0x1a4025400586e6 0x58c2ae8649065a) (w 0xce00280278522 0xd7c04a80d50ae1 0x91c06e82050526 0xf4196804b08b2)) (q (w 0xcb4025803301d6 0xce01980e9000a 0xd6075832d01cd 0x1164019855d0c92) (w 0x58c3264033800a 0x12e185861a806f 0x3b422a8743040e 0xcc1eb803700d2))))) (q (q (q (q (w 0x11541994037800a 0x1124304404f8e86 0x2e41eb804f00af 0xdc1038373000a) (w 0x82c05840378066 0x1a3c1038617091a 0x192403480ed08aa 0xdc32480330892)) (q (w 0xac2a74033800a 0x2a015c0050066 0x23418f400b807a 0x14f40f582850686) (w 0x11bc0c583930732 0xcb405882f50016 0x1154148824300ce 0xf422c806901ce))) (q (q (w 0x140158033040a 0x115410280b0806f 0xdcc24f80eb01ce 0x11a4130841708b2) (w 0x14019802b006e 0x90c033800a806f 0x116401a400b807a 0x6b201ac02b000a)) (q (w 0xccc03c808b008e 0x90c033800b0176 0x154014802d007a 0xd42ab8085003e) (w 0x140018373006e 0x14f200fc033082e 0x1edc19f8343000e 0x2c4009808f0ef2)))) (q (q (q (w 0xa4424684070076 0xc042841706e6 0x1154048854905ea 0x2cc00940078892) (w 0x9e419f81d9005e 0x87402f84070142 0x15240488291091a 0x3c42248013807a)) (q (w 0xd407b82f5000e 0x1422c802b003e 0x7e10380078066 0x13ba014c06901d9) (w 0xe64390828500fa 0x22414384ec8057 0x2f42b8806300d6 0x13dc00583bb003a))) (q (q (w 0x90c03380ef0c9a 0x116412384170006 0xb6304820b007a 0xf400e818b093d) (w 0xd0c237802a803b 0x7434a856d093e 0x13b2015c373082e 0x4041dd872104ce)) (q (w 0x112401e840703de 0x9ac0bb808902a2 0xdcc00e802b01de 0x2c4005802d082e) (w 0xf4033824302e2 0x3bc224867e803b 0x90c033801d0c22 0xcc00f802d0006))))))))) (q (q (q (q (q (q (w 0x82c01e8007000a 0x8243254005800e 0x430480f5000f 0xf4002854f0c82) (w 0x3417e8030803b 0x242a9848f015e 0x35a004c03d000a 0xf40a2400d807a)) (q (w 0xae01e8164803f 0x7c2016c03d0439 0xf4036402f807a 0xce01e81fa8063) (w 0x3ca01ac03d02e1 0xf40624037807a 0x15601e8242808f 0xfa000c03d0001))) (q (q (w 0xf4030403f807a 0x1a3410480e2807b 0x1401380090cca 0xcb43b540098522) (w 0x1a40028001004a 0x141778009003a 0x2600e84490012 0x7624a80350161)) (q (w 0x642012c20f0011 0x141eb84550e86 0x1433280250cce 0x1405340278012) (w 0x164027860c80b3 0x199c1eb80270c9e 0x2e40028665004a 0x81c00440278012)))) (q (q (q (w 0xfd4026814e809f 0x115c05481d1013e 0x19f41c480370422 0x15400e403780aa) (w 0x68c044401d80de 0x13603280f901a6 0x34c0268387033d 0x126c032839b0112)) (q (w 0x1bc0128619006e 0x9c194804f00aa 0x322012c0090416 0x94107820b003a) (w 0xd200ec009004e 0x82c058805500ce 0x110c34686170932 0x9c00e82070c92))) (q (q (w 0x140d740098012 0x81c00ec0050aa6 0xb40058096804b 0x7400280250c1a) (w 0x7400286690416 0x2c00280208017 0x1401183328017 0xcac2af40058016)) (q (w 0x40c19580048017 0x7600283290016 0x21c3484021841e 0x141948021003a) (w 0xca4010864b0892 0x5cc065401d800a 0x8400782828043 0x3e002801d02fa))))) (q (q (q (q (w 0xd8a010c2a901fd 0x26c28c81f90e06 0x101c149824f0146 0x1a8a011c5570a92) (w 0xd8c0fa84d30a3a 0x81c05286110eae 0x2c424c80210046 0xc0338035065e)) (q (w 0x740b08055001e 0x153a002c009000a 0x39a004c6090002 0x1c304400f8412) (w 0x7610382a2800f 0x141048295000d 0xc404e4007859a 0x40158041007e))) (q (q (w 0x419a4021805a 0xcb40684007800e 0x140914023800a 0x1c0118747089a) (w 0x182c08c80068047 0x10c3a140258046 0xae00282d4804f 0x1403f40318c9a)) (q (w 0x1922018c031089a 0xd60028671089a 0x14fc00980f10075 0x1400c85928027) (w 0x113400c858c806f 0x41308013006e 0xae2009c2f508d2 0x16541b28257046a)))) (q (q (q (w 0x98400180130122 0x684152401385ea 0x10ec12a8033064e 0xf4006801f086e) (w 0x9e405980df01c2 0x2dc010804904e2 0xb422a80010006 0x16c32e4003891a)) (q (w 0xc401a80030026 0x940038455004e 0x41994003800a 0x1d72001c003004a) (w 0x82c01180050002 0x82c2a8400d8006 0x1164001800d0036 0x9ec3394003800e))) (q (q (w 0x8240294007800a 0x1a400183130c96 0x1c22380030522 0xbc23c4007803a) (w 0xcfc179872f002a 0xddc1bd807500a2 0xa6405f8107002e 0x153c1ad804709da)) (q (w 0x81c021842f0866 0x182432483af0072 0x11641af8283048e 0xc18980070052) (w 0x854061400d8056 0x4e00682cd0006 0x185a006c2050019 0x4e009800d0096)))))) (q (q (q (w 0x36009800d00ad 0x3400180010a25 0xc0758044801b 0x1e006800708b2) (w 0x11400080690519 0x1c006800300d2 0xe001805d0056 0x1e00182090015)) (q (w 0x22005c32b04bd 0x1c00740098886 0x1c1948002800f 0x4ca003c207001e) (w 0x2c001400d800a 0x410780ce8017 0x36a000c00b0006 0xc00380010652))) (q (q (w 0x2610780088003 0x111c006400b800e 0x600180010016 0x43288447018d) (w 0x140018373000e 0x1e10480088003 0xc03480f50c95 0x562004c0070002)) (q (w 0xa003c005000e 0x242238005057e 0x42002c207000e 0x4001837300d2) (w 0x50056 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  intro h27 h28 h36 h58 h63 h64 h91 h106 h108
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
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
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693023 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u28 (R u27 Z1397 27) 28),Z2803,Z4047⟩,⟨Z404,(R u101 (R u65 Z1698 65) 101),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4154⟩,⟨Z790,Z2052,Z3789,Z790⟩,⟨(R u85 Z1069 85),(R u108 Z2467 108),Z3961,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1488 85),Z2889,Z4083⟩,⟨(R u27 Z515 27),(R Z1812 u100 100),(R Z3315 u127 127),(R u27 Z515 27)⟩,⟨Z815,(R u108 Z2201 108),Z3896,Z815⟩,⟨(R u85 Z1167 85),(R (R Z2618 u49 49) u59 59),Z3983,(R u85 Z1167 85)⟩⟩,⟨⟨(R u36 Z160 36),Z1542,(R u58 (R u57 Z2948 57) 58),(R Z4115 u106 106)⟩,⟨(R u108 Z604 108),(R u101 Z1898 101),Z3572,(R u108 Z604 108)⟩,⟨Z924,Z2341,Z3920,Z924⟩,⟨Z1219,(R u36 Z2659 36),Z4006,Z1219⟩⟩,⟨⟨Z300,Z1606,(R (R Z3100 u92 92) u122 122),Z4135⟩,⟨Z760,(R u37 Z1960 37),Z3716,Z760⟩,⟨(R u28 Z994 28),Z2389,Z3938,(R u28 Z994 28)⟩,⟨(R u121 Z1280 121),(R u37 (R u21 Z2710 21) 37),Z4028,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u28 (R u27 Z1401 27) 28),(R u63 Z2814 63),(R Z4068 u106 106)⟩,⟨(R u65 Z441 65),(R u36 Z1726 36),Z3301,Z4158⟩,⟨Z794,(R Z2062 u100 100),Z3829,Z794⟩,⟨(R u85 Z1105 85),(R u121 Z2516 121),Z3966,(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1500,Z2908,Z4087⟩,⟨(R u27 Z531 27),(R (R u36 Z1840 36) u44 44),Z3328,(R u27 Z531 27)⟩,⟨Z822,(R u108 Z2255 108),Z3901,Z822⟩,⟨(R u85 Z1171 85),Z2639,Z3990,(R u85 Z1171 85)⟩⟩,⟨⟨Z175,Z1546,(R u58 (R u57 Z2952 57) 58),(R Z4120 u106 106)⟩,⟨Z645,(R u37 Z1908 37),Z3614,Z645⟩,⟨Z929,Z2365,Z3925,Z929⟩,⟨Z1223,(R u36 Z2667 36),Z4012,Z1223⟩⟩,⟨⟨Z334,Z1641,Z3158,Z4139⟩,⟨Z773,(R u101 Z1996 101),Z3724,Z773⟩,⟨(R Z1037 u92 92),(R u63 Z2401 63),Z3943,(R Z1037 u92 92)⟩,⟨Z1331,(R u101 (R u85 Z2746 85) 101),Z4032,Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u28 Z1408 28),Z2842,Z4072⟩,⟨Z472,Z1765,Z3305,Z4165⟩,⟨Z804,(R (R Z2139 u41 41) u44 44),Z3874,Z804⟩,⟨(R u85 Z1111 85),(R Z2588 u122 122),Z3972,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1532,(R u121 Z2936 121),Z4092⟩,⟨Z543,(R u37 (R Z1888 u5 5) 37),Z3341,Z543⟩,⟨(R u85 (R u65 Z862 65) 85),(R u108 (R (R Z2270 u100 100) u106 106) 108),(R Z3907 u106 106),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1200,Z2644,Z3997,Z1200⟩⟩,⟨⟨Z184,(R u63 Z1563 63),(R u58 (R u57 Z2956 57) 58),Z4125⟩,⟨(R Z670 u69 69),(R u101 Z1934 101),Z3653,(R Z670 u69 69)⟩,⟨Z936,(R Z2377 u106 106),Z3930,Z936⟩,⟨Z1228,Z2678,Z4019,Z1228⟩⟩,⟨⟨Z346,(R Z1654 u92 92),Z3200,Z4144⟩,⟨Z777,Z2009,Z3760,Z777⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2432 u127 127),(R Z3950 u106 106),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1339 u122 122),Z2778,(R Z4039 u106 106),(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1475 85),(R Z2880 u64 64),Z4076⟩,⟨Z499,Z1782,Z3309,Z499⟩,⟨Z810,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3883,Z810⟩,⟨(R u85 Z1157 85),(R Z2593 u122 122),Z3978,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1538,(R u121 Z2943 121),Z4098⟩,⟨Z565,(R u101 Z1892 101),Z3439,Z565⟩,⟨Z920,(R u101 Z2311 101),Z3915,Z920⟩,⟨Z1214,(R u36 Z2650 36),Z4001,Z1214⟩⟩,⟨⟨Z287,Z1582,Z3052,Z4130⟩,⟨Z723,(R u101 Z1938 101),Z3665,Z723⟩,⟨Z972,Z2383,Z3934,Z972⟩,⟨Z1232,Z2686,Z4024,Z1232⟩⟩,⟨⟨Z379,(R Z1658 u92 92),(R Z3207 u122 122),Z4149⟩,⟨Z783,(R u36 Z2030 36),Z3764,Z783⟩,⟨(R u85 Z1064 85),(R Z2459 u64 64),Z3954,(R u85 Z1064 85)⟩,⟨(R u28 (R u27 Z1349 27) 28),Z2794,Z4043,(R u28 (R u27 Z1349 27) 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u28 (R u27 Z1398 27) 28),Z2804,Z4048⟩,⟨Z405,(R u101 (R u65 Z1704 65) 101),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4155⟩,⟨Z791,Z2057,Z3791,Z791⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u108 Z2472 108),Z3962,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1490 85),Z2900,Z4084⟩,⟨(R u27 Z520 27),(R Z1813 u100 100),Z3321,(R u27 Z520 27)⟩,⟨Z817,(R u108 Z2202 108),Z3897,Z817⟩,⟨(R u85 Z1168 85),(R Z2619 u59 59),Z3984,(R u85 Z1168 85)⟩⟩,⟨⟨(R u36 Z161 36),Z1543,(R u58 (R u57 Z2949 57) 58),(R Z4116 u106 106)⟩,⟨(R u108 Z606 108),(R u101 Z1901 101),Z3578,(R u108 Z606 108)⟩,⟨Z925,Z2342,Z3921,Z925⟩,⟨Z1220,(R u36 Z2663 36),Z4009,Z1220⟩⟩,⟨⟨(R Z326 u5 5),(R u28 Z1612 28),(R u121 Z3137 121),Z4136⟩,⟨Z764,(R u101 Z1985 101),Z3719,Z764⟩,⟨Z1016,(R u63 Z2390 63),Z3940,Z1016⟩,⟨Z1288,(R u101 (R u85 Z2736 85) 101),Z4029,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u28 (R u27 Z1402 27) 28),(R u63 Z2815 63),Z4069⟩,⟨Z455,(R u36 Z1727 36),Z3302,Z4159⟩,⟨Z795,(R Z2063 u100 100),Z3830,Z795⟩,⟨(R u85 Z1106 85),Z2541,Z3968,(R u85 Z1106 85)⟩⟩,⟨⟨Z88,Z1527,Z2910,Z4088⟩,⟨(R u27 Z532 27),(R (R u36 Z1842 36) u44 44),Z3331,(R u27 Z532 27)⟩,⟨Z823,(R u108 Z2256 108),Z3903,Z823⟩,⟨Z1180,Z2641,Z3991,Z1180⟩⟩,⟨⟨Z178,Z1550,(R u58 (R u57 Z2953 57) 58),(R Z4121 u106 106)⟩,⟨Z648,(R u37 Z1911 37),Z3620,Z648⟩,⟨Z930,Z2369,Z3926,Z930⟩,⟨Z1225,Z2674,Z4013,Z1225⟩⟩,⟨⟨Z335,Z1647,(R (R Z3182 u61 61) u64 64),Z4141⟩,⟨Z774,(R u101 Z1997 101),Z3756,Z774⟩,⟨(R Z1039 u92 92),Z2421,Z3944,(R Z1039 u92 92)⟩,⟨(R (R Z1336 u92 92) u122 122),Z2753,Z4035,(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u28 Z1410 28),Z2851,Z4073⟩,⟨Z488,(R u36 Z1773 36),Z3306,Z488⟩,⟨Z806,Z2170,Z3875,Z806⟩,⟨Z1128,(R Z2589 u122 122),Z3973,Z1128⟩⟩,⟨⟨(R u65 Z126 65),Z1533,(R u121 Z2938 121),Z4095⟩,⟨Z545,(R u101 Z1889 101),Z3390,Z545⟩,⟨(R u85 (R u65 Z868 65) 85),(R u108 (R (R Z2271 u100 100) u106 106) 108),Z3908,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1201,Z2645,Z3998,Z1201⟩⟩,⟨⟨(R Z189 u100 100),(R u63 (R u27 Z1566 27) 63),(R u121 Z3027 121),Z4126⟩,⟨Z715,(R u101 Z1935 101),Z3654,Z715⟩,⟨(R u27 Z945 27),(R Z2378 u106 106),Z3931,(R u27 Z945 27)⟩,⟨Z1229,Z2680,Z4020,Z1229⟩⟩,⟨⟨(R Z349 u69 69),(R Z1655 u92 92),Z3204,Z4145⟩,⟨Z778,Z2011,Z3761,Z778⟩,⟨(R u85 Z1060 85),Z2435,Z3951,(R u85 Z1060 85)⟩,⟨(R (R Z1340 u92 92) u122 122),Z2790,Z4040,(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1481 85),(R Z2881 u64 64),Z4077⟩,⟨Z502,Z1791,Z3310,Z502⟩,⟨Z811,(R (R Z2195 u44 44) u59 59),Z3884,Z811⟩,⟨(R u85 Z1158 85),Z2594,Z3979,(R u85 Z1158 85)⟩⟩,⟨⟨Z139,Z1539,(R u121 Z2944 121),Z4099⟩,⟨(R Z587 u44 44),(R u101 Z1894 101),Z3467,(R Z587 u44 44)⟩,⟨Z921,(R u101 Z2317 101),Z3916,Z921⟩,⟨Z1215,(R u36 Z2653 36),Z4002,Z1215⟩⟩,⟨⟨Z288,Z1587,(R u108 Z3084 108),Z4131⟩,⟨Z724,(R u101 Z1939 101),Z3668,Z724⟩,⟨(R Z983 u91 91),(R u63 Z2385 63),Z3935,(R Z983 u91 91)⟩,⟨Z1233,Z2688,Z4025,Z1233⟩⟩,⟨⟨Z400,(R u37 (R u1 Z1666 1) 37),(R Z3209 u122 122),Z4150⟩,⟨Z784,Z2031,Z3784,Z784⟩,⟨(R u85 Z1065 85),(R (R Z2460 u44 44) u64 64),Z3957,(R u85 Z1065 85)⟩,⟨(R (R u27 (R Z1367 u25 25) 27) u59 59),Z2796,Z4044,(R (R u27 (R Z1367 u25 25) 27) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u28 (R u27 Z1399 27) 28),Z2806,Z4065⟩,⟨(R u65 Z434 65),Z1712,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4156⟩,⟨Z792,(R Z2058 u100 100),Z3817,Z792⟩,⟨(R u85 Z1103 85),(R u108 Z2474 108),Z3963,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1493 85),Z2906,Z4085⟩,⟨(R u27 Z522 27),(R Z1814 u100 100),Z3322,(R u27 Z522 27)⟩,⟨Z819,(R u108 Z2205 108),Z3899,Z819⟩,⟨(R u85 Z1169 85),Z2630,Z3987,(R u85 Z1169 85)⟩⟩,⟨⟨Z172,Z1544,(R u58 (R u57 Z2950 57) 58),(R Z4117 u106 106)⟩,⟨(R u108 Z609 108),(R u101 (R Z1904 u69 69) 101),Z3579,(R u108 Z609 108)⟩,⟨Z926,Z2345,Z3922,Z926⟩,⟨Z1221,(R u36 Z2664 36),Z4010,Z1221⟩⟩,⟨⟨Z331,(R Z1630 u64 64),(R u121 Z3138 121),Z4137⟩,⟨Z771,(R u101 Z1986 101),Z3721,Z771⟩,⟨Z1018,(R u63 Z2392 63),Z3941,Z1018⟩,⟨Z1320,(R u101 (R u85 Z2742 85) 101),Z4030,Z1320⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u28 (R u27 Z1403 27) 28),Z2838,Z4070⟩,⟨Z459,Z1757,Z3303,Z4162⟩,⟨Z796,(R u121 Z2102 121),Z3831,Z796⟩,⟨(R u85 Z1108 85),Z2574,(R Z3970 u106 106),(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z115 65),Z1529,Z2911,Z4089⟩,⟨Z539,(R (R u36 Z1843 36) u44 44),Z3333,Z539⟩,⟨Z830,(R u108 Z2259 108),Z3904,Z830⟩,⟨Z1182,Z2642,(R Z3995 u106 106),Z1182⟩⟩,⟨⟨Z179,Z1553,(R u58 (R u57 Z2954 57) 58),(R Z4122 u106 106)⟩,⟨Z656,(R u101 Z1932 101),Z3651,Z656⟩,⟨Z932,Z2371,Z3927,Z932⟩,⟨Z1226,Z2675,Z4014,Z1226⟩⟩,⟨⟨Z343,Z1648,Z3188,Z4142⟩,⟨Z775,(R u101 Z1998 101),Z3758,Z775⟩,⟨(R Z1040 u92 92),Z2426,Z3946,(R Z1040 u92 92)⟩,⟨(R (R Z1337 u92 92) u122 122),Z2767,Z4036,(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨Z35,(R u28 Z1412 28),(R Z2856 u127 127),Z4074⟩,⟨Z491,(R u36 Z1774 36),Z3307,Z491⟩,⟨Z808,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3880,Z808⟩,⟨Z1129,(R Z2591 u122 122),Z3974,Z1129⟩⟩,⟨⟨(R u65 Z127 65),Z1536,(R u121 Z2939 121),Z4096⟩,⟨Z547,(R u101 Z1890 101),Z3399,Z547⟩,⟨(R u85 (R u65 Z873 65) 85),(R u108 (R (R Z2275 u100 100) u106 106) 108),Z3909,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1202,Z2646,Z3999,Z1202⟩⟩,⟨⟨(R Z191 u100 100),(R u63 (R u27 Z1571 27) 63),(R u121 Z3028 121),Z4128⟩,⟨Z718,(R u101 Z1936 101),Z3656,Z718⟩,⟨Z968,(R Z2381 u106 106),Z3932,Z968⟩,⟨Z1230,Z2682,Z4021,Z1230⟩⟩,⟨⟨Z353,Z1656,(R Z3205 u122 122),Z4146⟩,⟨Z779,(R u36 Z2028 36),Z3762,Z779⟩,⟨(R u85 Z1061 85),(R (R Z2456 u44 44) u64 64),Z3952,(R u85 Z1061 85)⟩,⟨(R u28 (R u27 Z1346 27) 28),Z2791,Z4041,(R u28 (R u27 Z1346 27) 28)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1484 85),(R Z2884 u64 64),(R Z4081 u106 106)⟩,⟨(R Z507 u106 106),Z1808,(R Z3311 u127 127),(R Z507 u106 106)⟩,⟨Z813,(R u108 Z2197 108),Z3885,Z813⟩,⟨(R u85 Z1159 85),(R (R Z2615 u49 49) u59 59),Z3981,(R u85 Z1159 85)⟩⟩,⟨⟨Z141,Z1540,(R (R u121 Z2945 121) u122 122),Z4100⟩,⟨(R u108 Z595 108),(R u101 Z1895 101),Z3524,(R u108 Z595 108)⟩,⟨Z922,Z2325,Z3918,Z922⟩,⟨Z1216,Z2654,Z4003,Z1216⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1601 u91 91) u127 127),(R u108 Z3086 108),Z4133⟩,⟨Z749,(R u101 Z1940 101),Z3670,Z749⟩,⟨(R Z988 u91 91),Z2387,Z3936,(R Z988 u91 91)⟩,⟨(R u121 Z1268 121),Z2691,Z4026,(R u121 Z1268 121)⟩⟩,⟨⟨Z401,(R u37 (R u1 Z1672 1) 37),(R Z3210 u122 122),Z4151⟩,⟨Z786,Z2045,Z3786,Z786⟩,⟨(R u85 Z1066 85),(R (R Z2461 u44 44) u64 64),Z3958,(R u85 Z1066 85)⟩,⟨(R u28 (R u27 Z1395 27) 28),Z2797,Z4045,(R u28 (R u27 Z1395 27) 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u28 (R u27 Z1400 27) 28),(R u63 Z2811 63),Z4066⟩,⟨(R u65 Z437 65),(R u36 Z1723 36),(R u63 (R (R Z3237 u59 59) u61 61) 63),Z4157⟩,⟨Z793,(R Z2059 u100 100),Z3826,Z793⟩,⟨(R u85 Z1104 85),(R u108 Z2479 108),Z3964,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1496,Z2907,Z4086⟩,⟨(R u27 Z528 27),(R (R u36 Z1839 36) u44 44),Z3327,(R u27 Z528 27)⟩,⟨Z820,Z2222,Z3900,Z820⟩,⟨(R u85 Z1170 85),Z2636,Z3988,(R u85 Z1170 85)⟩⟩,⟨⟨Z173,Z1545,(R u58 (R u57 Z2951 57) 58),(R Z4119 u106 106)⟩,⟨(R Z612 u92 92),Z1905,Z3613,(R Z612 u92 92)⟩,⟨Z927,Z2358,Z3923,Z927⟩,⟨Z1222,(R u36 Z2666 36),Z4011,Z1222⟩⟩,⟨⟨Z333,Z1636,(R u121 Z3150 121),Z4138⟩,⟨Z772,(R u101 Z1995 101),Z3722,Z772⟩,⟨(R Z1036 u92 92),(R u63 Z2394 63),Z3942,(R Z1036 u92 92)⟩,⟨Z1322,(R u101 (R u85 Z2745 85) 101),Z4031,Z1322⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u28 (R u27 Z1404 27) 28),Z2839,Z4071⟩,⟨Z463,(R (R Z1760 u100 100) u106 106),Z3304,Z4163⟩,⟨Z797,(R u121 Z2106 121),Z3861,Z797⟩,⟨(R u85 Z1109 85),Z2580,Z3971,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1530,(R u121 Z2935 121),Z4090⟩,⟨Z542,(R (R u36 Z1844 36) u44 44),Z3339,Z542⟩,⟨(R u21 (R u1 Z842 1) 21),(R u108 Z2268 108),Z3905,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1199,Z2643,(R Z3996 u106 106),Z1199⟩⟩,⟨⟨Z181,(R u63 (R u27 Z1560 27) 63),(R u58 (R u57 Z2955 57) 58),Z4124⟩,⟨(R Z669 u69 69),(R u101 Z1933 101),Z3652,(R Z669 u69 69)⟩,⟨Z934,Z2375,(R Z3929 u106 106),Z934⟩,⟨Z1227,Z2677,Z4017,Z1227⟩⟩,⟨⟨Z344,(R Z1653 u92 92),Z3199,Z4143⟩,⟨Z776,(R u101 Z2000 101),Z3759,Z776⟩,⟨(R Z1041 u92 92),(R Z2429 u127 127),Z3948,(R Z1041 u92 92)⟩,⟨(R (R Z1338 u92 92) u122 122),Z2768,Z4037,(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u28 Z1413 28),Z2859,Z4075⟩,⟨Z497,(R u36 Z1775 36),Z3308,Z497⟩,⟨Z809,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3881,Z809⟩,⟨(R u85 Z1156 85),(R Z2592 u122 122),Z3977,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1537,(R u121 Z2941 121),Z4097⟩,⟨Z551,(R u101 Z1891 101),Z3432,Z551⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z2304 101),Z3910,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1213,Z2647,Z4000,Z1213⟩⟩,⟨⟨Z261,(R u63 (R u27 Z1572 27) 63),(R u121 Z3039 121),Z4129⟩,⟨Z720,(R u101 Z1937 101),Z3658,Z720⟩,⟨Z969,Z2382,Z3933,Z969⟩,⟨Z1231,Z2684,(R Z4023 u106 106),Z1231⟩⟩,⟨⟨Z378,(R Z1657 u92 92),(R Z3206 u122 122),Z4148⟩,⟨Z781,(R u36 Z2029 36),Z3763,Z781⟩,⟨(R u85 Z1062 85),(R (R Z2458 u44 44) u64 64),Z3953,(R u85 Z1062 85)⟩,⟨(R u28 (R u27 Z1347 27) 28),Z2792,Z4042,(R u28 (R u27 Z1347 27) 28)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u85 Z1487 85),(R Z2885 u64 64),(R Z4082 u106 106)⟩,⟨Z512,Z1811,(R Z3314 u127 127),Z512⟩,⟨Z814,(R u108 Z2198 108),Z3895,Z814⟩,⟨(R u85 Z1166 85),(R (R Z2616 u49 49) u59 59),Z3982,(R u85 Z1166 85)⟩⟩,⟨⟨(R u36 Z159 36),Z1541,(R u58 (R u57 Z2947 57) 58),(R Z4114 u106 106)⟩,⟨(R u108 Z598 108),(R u101 Z1896 101),Z3525,(R u108 Z598 108)⟩,⟨Z923,Z2329,Z3919,Z923⟩,⟨Z1217,(R u36 Z2657 36),Z4004,Z1217⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1605 u91 91) u127 127),(R u108 Z3095 108),Z4134⟩,⟨Z756,(R u101 Z1941 101),Z3708,Z756⟩,⟨Z989,(R u63 Z2388 63),Z3937,Z989⟩,⟨(R u121 Z1271 121),(R Z2694 u100 100),Z4027,(R u121 Z1271 121)⟩⟩,⟨⟨Z402,(R u101 (R u65 Z1692 65) 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4152⟩,⟨Z787,Z2046,Z3787,Z787⟩,⟨(R u85 Z1068 85),(R u108 Z2462 108),Z3959,(R u85 Z1068 85)⟩,⟨(R u28 (R u27 Z1396 27) 28),Z2802,Z4046,(R u28 (R u27 Z1396 27) 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
