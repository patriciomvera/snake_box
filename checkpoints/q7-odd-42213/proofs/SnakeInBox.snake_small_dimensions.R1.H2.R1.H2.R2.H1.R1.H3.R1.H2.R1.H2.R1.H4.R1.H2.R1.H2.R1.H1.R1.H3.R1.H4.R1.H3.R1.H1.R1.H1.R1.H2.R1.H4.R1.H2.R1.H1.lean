import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2752633 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3506487) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88858040197222780681601030) (lf 16912449643) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 15503777927) (lf 197919140249640)) (node (node (lf 95118293082253) (lf 3309933) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 15101206735) (lf 17248919785)) (node (node (lf 30238650327047) (lf 13087522846) (lf 30238650327047) (lf 30238650327047)) (lf 11437260579116744491030) (lf 14967070875) (lf 141303956283625)) (node (node (lf 122606218076303) (lf 12214362166) (lf 122606218076303) (lf 122606218076303)) (lf 4228341815) (lf 140202699612319) (lf 17249018081))) (node (node (node (lf 4630683653) (lf 3227975) (lf 4630683653) (lf 4630683653)) (lf 10920940892388331929636) (lf 745549) (lf 15638241449)) (node (node (lf 113811198828687) (lf 3375485) (lf 113811198828687) (lf 113811198828687)) (lf 16040452263) (lf 6107603027) (lf 1007667)) (node (node (lf 17044376608787) (lf 1597475) (lf 17044376608787) (lf 17044376608787)) (lf 136901614297269) (lf 51132995575837) (lf 17114833147)) (node (node (lf 88521357631633) (lf 15033172035) (lf 88521357631633) (lf 88521357631633)) (lf 140200551866527) (lf 123710025212113) (lf 3178761))) (node (node (node (lf 4764917767) (lf 3490135) (lf 4764917767) (lf 4764917767)) (lf 8560118005452542083208) (lf 7315497029) (lf 68726792429613)) (node (node (lf 10403094675) (lf 9664225296) (lf 10403094675) (lf 10403094675)) (lf 11879686289) (lf 12544200348022960848916) (lf 1859795)) (node (node (lf 981886983952621714) (lf 2031779) (lf 981886983952621714) (lf 981886983952621714)) (lf 12819325107) (lf 121510330736797) (lf 139104127525053)) (node (node (lf 1466531) (lf 126458065109076) (lf 1466531) (lf 1466531)) (lf 565315) (lf 1876069) (lf 3359007))) (node (node (node (lf 11342520455) (lf 3375461) (lf 11342520455) (lf 11342520455)) (lf 3288703013) (lf 7449731143) (lf 13503516619794991923246)) (node (node (lf 14295408787) (lf 13087506460) (lf 14295408787) (lf 14295408787)) (lf 1482805) (lf 135254360342726) (lf 8523800663)) (node (node (lf 121506572181645) (lf 16644374568) (lf 121506572181645) (lf 121506572181645)) (lf 8389107757) (lf 69825364451415) (lf 140203773386943)) (node (node (lf 125905424130181) (lf 15772418144) (lf 125905424130181) (lf 125905424130181)) (lf 15369674949) (lf 108203214782563847118798886) (lf 3244331)))) (node (node (node (node (lf 1597573) (lf 3277117) (lf 1597573) (lf 1597573)) (node (lf 100616656707719) (lf 16913465468) (lf 100616656707719) (lf 100616656707719)) (lf 8486466157489704943750) (lf 128108608659625)) (node (node (lf 112711552966797) (lf 3244399) (lf 112711552966797) (lf 112711552966797)) (lf 4228259887) (lf 14027448465) (lf 17248690353)) (node (node (lf 10256777031044682629126) (lf 125354929586206) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11437512784544503480342) (lf 1810525) (lf 9445854497302812360888)) (node (node (lf 999903581619609742) (lf 123157516910646) (lf 999903581619609742) (lf 999903581619609742)) (lf 4228309023) (lf 140202699514015) (lf 3195139))) (node (node (node (lf 11074117765) (lf 3244363) (lf 11074117765) (lf 11074117765)) (lf 97318121824421) (lf 1679555) (lf 16712016041)) (node (node (lf 44531361882121) (lf 3506557) (lf 44531361882121) (lf 44531361882121)) (lf 1450033) (lf 14430150867) (lf 2023669)) (node (node (lf 10404369013426501148690) (lf 14228414548) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12416622761) (lf 139103322218715) (lf 17114816699)) (node (node (lf 123705863954577) (lf 15435874371) (lf 123705863954577) (lf 123705863954577)) (lf 140200551768223) (lf 141302345490593) (lf 3244303))) (node (node (node (lf 11208351879) (lf 3227993) (lf 11208351879) (lf 11208351879)) (lf 10994736881380318609442) (lf 14832771277) (lf 15906676941)) (node (node (lf 1220629) (lf 125353990062096) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 1098999269653364884) (lf 16980582645)) (node (node (lf 33537051025429) (lf 17046986878) (lf 33537051025429) (lf 33537051025429)) (lf 16845856923) (lf 9298167940976811278492) (lf 9445872513899808129212)) (node (node (lf 55528357437477) (lf 138552693194836) (lf 55528357437477) (lf 55528357437477)) (lf 1614019) (lf 13134568226422340206628) (lf 3195173))) (node (node (node (lf 1122437) (lf 3506533) (lf 1122437) (lf 1122437)) (lf 4094009381) (lf 14966989007) (lf 16040911023)) (node (node (lf 10537312389) (lf 125354795368476) (lf 10537312389) (lf 10537312389)) (lf 1387141674136010772) (lf 23086153812) (lf 7986667575)) (node (node (lf 8117414157133615939732) (lf 12080144436) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 95509714816837451367415836) (lf 69825364353055) (lf 9445881521099197104318)) (node (node (lf 8412526040113757855906) (lf 126459138850916) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 125907840311429) (lf 128108608413863) (lf 3211569)))) (node (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (lf 127005875298439) (lf 15637995657) (lf 16712016103)) (node (node (lf 43432789811215) (lf 3359091) (lf 43432789811215) (lf 43432789811215)) (lf 7449600047) (lf 15101206733) (lf 1153052362329948336)) (node (node (lf 12416458889) (lf 138549069316126) (lf 12416458889) (lf 12416458889)) (lf 855785096552530086) (lf 68725718605853) (lf 1153058410180968632)) (node (node (lf 2214846493) (lf 15772074038) (lf 2214846493) (lf 2214846493)) (lf 8523341855) (lf 9371954918370892693662) (lf 3293443))) (node (node (node (lf 13221798021) (lf 3342673) (lf 13221798021) (lf 13221798021)) (lf 101716168335497) (lf 1925327) (lf 876643)) (node (node (lf 7674638247921714299016) (lf 3408255) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288703017) (lf 14430134419) (lf 2007219)) (node (node (lf 102814874558611) (lf 15033720928) (lf 102814874558611) (lf 102814874558611)) (lf 1116994424628740264) (lf 139103053766813) (lf 1711436586065690716)) (node (node (lf 1008894837821505680) (lf 2031811) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4228358193) (lf 1153045214564941984) (lf 3162395))) (node (node (node (lf 1122313) (lf 3391835) (lf 1122313) (lf 1122313)) (lf 1925293) (lf 13758931085) (lf 15906480301)) (node (node (lf 29139004465157) (lf 139647641436176) (lf 29139004465157) (lf 29139004465157)) (lf 3691405331) (lf 5839151127) (lf 16980549861)) (node (node (lf 85837127663781805736280084) (lf 13087604776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4094124061) (lf 53332690034775) (lf 14093884496544902529118)) (node (node (lf 55528894341157) (lf 126458199326806) (lf 55528894341157) (lf 55528894341157)) (lf 1613893) (lf 130307497435301) (lf 3309863))) (node (node (node (lf 11342585993) (lf 3424615) (lf 11342585993) (lf 11342585993)) (lf 11879686309) (lf 16040845519) (lf 140203773452495)) (node (node (lf 14295408773) (lf 138548935098396) (lf 14295408773) (lf 14295408773)) (lf 103915996881045) (lf 6376104027) (lf 16712130743)) (node (node (lf 34636696870935) (lf 123157382692916) (lf 34636696870935) (lf 34636696870935)) (lf 103915996946589) (lf 123710025162959) (lf 17249067261)) (node (node (lf 1368103) (lf 139653278580836) (lf 1368103) (lf 1368103)) (lf 56630687948871) (lf 9076870068535266394278) (lf 3424565)))) (node (node (node (node (lf 1409359877) (lf 3178821) (lf 1409359877) (lf 1409359877)) (lf 8486322024707295297670) (lf 114362498449544) (lf 1908965)) (node (node (lf 113809185431687) (lf 3252619) (lf 113809185431687) (lf 113809185431687)) (lf 11879702671) (lf 1712273) (lf 974931)) (node (node (lf 12349243528) (lf 12080021539) (lf 12349243528) (lf 12349243528)) (lf 1107989974287311014) (lf 68725987057741) (lf 8389615675)) (node (node (lf 2214830097) (lf 14227767363) (lf 2214830097) (lf 2214830097)) (lf 69823216672799) (lf 53332690051105) (lf 3449251))) (node (node (node (lf 4764803079) (lf 3490133) (lf 4764803079) (lf 4764803079)) (lf 128104447385737) (lf 1679437) (lf 1925347)) (node (node (lf 1204243) (lf 86871082516496) (lf 1204243) (lf 1204243)) (lf 11215841098488869093392) (lf 5704933397) (lf 2023603)) (node (node (lf 120409073901723) (lf 15436374118) (lf 120409073901723) (lf 120409073901723)) (lf 8254873627) (lf 139103322218701) (lf 1711436585126035516)) (node (node (lf 417827) (lf 17047249022) (lf 417827) (lf 417827)) (lf 1441185969645944864) (lf 6913040483) (lf 3391773))) (node (node (node (lf 9731907719) (lf 3490145) (lf 9731907719) (lf 9731907719)) (lf 1532067) (lf 8707854109071898083468) (lf 1957999)) (node (node (lf 10182836931262867980292) (lf 92369446043676) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12148170899) (lf 103367511432038389123694614) (lf 16443547829)) (node (node (lf 121506572230805) (lf 125355600674856) (lf 121506572230805) (lf 121506572230805)) (lf 4094074925) (lf 69825498701911) (lf 14093884494345342271550)) (node (node (lf 95119098552453) (lf 139652339056726) (lf 95119098552453) (lf 95119098552453)) (lf 11953940561512599404548) (lf 9003056068993060733092) (lf 3457321))) (node (node (node (lf 24740957921293) (lf 3260777) (lf 24740957921293) (lf 24740957921293)) (lf 12684992677) (lf 1712209) (lf 16040927441)) (node (node (lf 117110136283269) (lf 92369580261406) (lf 117110136283269) (lf 117110136283269)) (lf 9002839869819446395028) (lf 14967087323) (lf 16577781975)) (node (node (lf 86441664369572614550765582) (lf 15772057652) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 851282596235411612) (lf 123710025097375) (lf 17249067233)) (node (node (lf 56628540153895) (lf 138553901154406) (lf 56628540153895) (lf 56628540153895)) (lf 15503843527) (lf 1908841) (lf 3359031))))) (node (node (node (node (node (lf 1106053) (lf 3522871) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 16913358972) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 127008023109831) (lf 15638257893)) (node (node (lf 112710479126669) (lf 3342701) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 1712335) (lf 17248919761)) (node (node (lf 47830836371463) (lf 116558836432926) (lf 47830836371463) (lf 47830836371463)) (lf 11437512784544503578662) (lf 14698569883) (lf 141303956283577)) (node (node (lf 855771900802187406) (lf 13087719478) (lf 855771900802187406) (lf 855771900802187406)) (lf 4228341791) (lf 140202699579599) (lf 1157564759124410592))) (node (node (node (lf 10000343173) (lf 3342663) (lf 10000343173) (lf 10000343173)) (lf 10920940888539839889416) (lf 745551) (lf 2040041)) (node (node (lf 927837190414786694) (lf 3391869) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226767) (lf 5704933395) (lf 811059)) (node (node (lf 32437673631771) (lf 1335363) (lf 32437673631771) (lf 32437673631771)) (lf 12416639145) (lf 68725718556701) (lf 16980599003)) (node (node (lf 123705863954589) (lf 15033983072) (lf 123705863954589) (lf 123705863954589)) (lf 105015642808479) (lf 141302345490653) (lf 3211529))) (node (node (node (lf 9597689991) (lf 3539287) (lf 9597689991) (lf 9597689991)) (lf 8560118009301034123400) (lf 5167947789) (lf 13429720636300764741676)) (node (node (lf 14161191059) (lf 116557896908816) (lf 14161191059) (lf 14161191059)) (lf 11879653521) (lf 121510330671253) (lf 1859763)) (node (node (lf 1286173) (lf 16912449571) (lf 1286173) (lf 1286173)) (lf 12819325083) (lf 139103053717661) (lf 9445872513900345131228)) (node (node (lf 1859747) (lf 14227955796) (lf 1859747) (lf 1859747)) (lf 581699) (lf 59930430971941) (lf 3408159))) (node (node (node (lf 9731907717) (lf 3391845) (lf 9731907717) (lf 9731907717)) (lf 4094042157) (lf 7449862223) (lf 13503584176538449985582)) (node (node (lf 99516339626131) (lf 116558702215196) (lf 99516339626131) (lf 99516339626131)) (lf 1387141674136125476) (lf 135254830145734) (lf 8523800631)) (node (node (lf 121508719730829) (lf 138549740404776) (lf 121508719730829) (lf 121508719730829)) (lf 8389107741) (lf 69825364451359) (lf 9445881521099734106334)) (node (node (lf 125906229502117) (lf 16644833376) (lf 125906229502117) (lf 125906229502117)) (lf 14295801989) (lf 108203214755541699262988326) (lf 3260715)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 17047683198) (lf 127005875314855) (lf 127005875314855)) (lf 14027382981) (lf 16712016103)) (node (node (lf 918828891648401540) (lf 3285391) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449485359) (lf 15101206733) (lf 1153052362330144976)) (node (node (lf 10805747849) (lf 126454441230366) (lf 10805747849) (lf 10805747849)) (lf 93696104730988573316399126) (lf 53332555817045) (lf 1153058410315284664)) (node (node (lf 999903581552459918) (lf 125356540198966) (lf 999903581552459918) (lf 999903581552459918)) (lf 8523341879) (lf 9371954918371161194702) (lf 3227907))) (node (node (node (lf 13221601413) (lf 3293515) (lf 13221601413) (lf 13221601413)) (lf 101716705222823) (lf 1794253) (lf 1925227)) (node (node (lf 114908697043081) (lf 3539325) (lf 114908697043081) (lf 114908697043081)) (lf 3288719401) (lf 14698586323) (lf 2056437)) (node (node (lf 87421711769747) (lf 14362001443) (lf 87421711769747) (lf 87421711769747)) (lf 136901614280873) (lf 123709890977949) (lf 16846119099)) (node (node (lf 10805813393) (lf 15436636262) (lf 10805813393) (lf 10805813393)) (lf 860289795624386718) (lf 141302345474209) (lf 3178773))) (node (node (node (lf 13355835527) (lf 3277145) (lf 13355835527) (lf 13355835527)) (lf 1433773) (lf 15906513101) (lf 15906676909)) (node (node (lf 29139004465171) (lf 15771762704) (lf 29139004465171) (lf 29139004465171)) (lf 3959857203) (lf 1098995421161226388) (lf 16712114405)) (node (node (lf 51129237069845) (lf 98967321215016) (lf 51129237069845) (lf 51129237069845)) (lf 9224227824150620029082) (lf 9298154428528259072156) (lf 9335178535360133824700)) (node (node (lf 29139809902597) (lf 139652204838996) (lf 29139809902597) (lf 29139809902597)) (lf 1630403) (lf 13134550210374361710628) (lf 3260709))) (node (node (node (lf 11342520453) (lf 3539301) (lf 11342520453) (lf 11342520453)) (lf 7315234853) (lf 16040730831) (lf 17114718415)) (node (node (lf 12147990677) (lf 126454307012636) (lf 12147990677) (lf 12147990677)) (lf 103915996995749) (lf 23086235734) (lf 17114800375)) (node (node (lf 8117414155484147122316) (lf 13087703092) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103916399665309) (lf 123710025195735) (lf 9445881518900173848766)) (node (node (lf 8412490009117514285188) (lf 15772450916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125908377182341) (lf 127008828350631) (lf 3227955)))) (node (node (node (node (lf 1597587) (lf 3506497) (lf 1597587) (lf 1597587)) (lf 6715398561535624495238) (lf 15638077637) (lf 136904835915945)) (node (node (lf 43432789794823) (lf 3391859) (lf 43432789794823) (lf 43432789794823)) (lf 7449468943) (lf 14027432081) (lf 1153052362061512880)) (node (node (lf 101165808386184) (lf 139648580960286) (lf 101165808386184) (lf 101165808386184)) (lf 9076653869361651925158) (lf 53332555767885) (lf 2056315)) (node (node (lf 53328528793629) (lf 16644489270) (lf 53328528793629) (lf 53328528793629)) (lf 69823216705591) (lf 9371950412022486253726) (lf 3326211))) (node (node (node (lf 7231862348606289805445) (lf 3375445) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128105521160359) (lf 1794243) (lf 1007723)) (node (node (lf 7674638256168252850316) (lf 3441023) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 26941055115281) (lf 14698569875) (lf 2056439)) (node (node (lf 120407060603027) (lf 15301640227) (lf 120407060603027) (lf 120407060603027)) (lf 4228358203) (lf 123709890928845) (lf 1711436586065690684)) (node (node (lf 1335331) (lf 16912449603) (lf 1335331) (lf 1335331)) (lf 1441185969645944864) (lf 9445746397716005126304) (lf 3277083))) (node (node (node (lf 22541129293831) (lf 3318163) (lf 22541129293831) (lf 22541129293831)) (lf 1433763) (lf 15906611405) (lf 139104127590605)) (node (node (lf 46731190509573) (lf 86871887822876) (lf 46731190509573) (lf 46731190509573)) (lf 92484965266054652776169490) (lf 6376054855) (lf 16980549845)) (node (node (lf 85837127663781805736280076) (lf 116559507521576) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 8389107771) (lf 69825498701915) (lf 14093884496544902529086)) (node (node (lf 55528894275589) (lf 15772336214) (lf 55528894275589) (lf 55528894275589)) (lf 55531042086981) (lf 9003074085041039229124) (lf 3375401))) (node (node (node (lf 1384585) (lf 3457383) (lf 1384585) (lf 1384585)) (lf 12685025453) (lf 14966972559) (lf 140203773452463)) (node (node (lf 14295670933) (lf 139648446742556) (lf 14295670933) (lf 14295670933)) (lf 6936804533563976614036) (lf 6376087579) (lf 17114783975)) (node (node (lf 86441664234464075638292494) (lf 125356405981236) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 139100905971885) (lf 140202833862871) (lf 141304359002337)) (node (node (lf 30239724216359) (lf 15435915366) (lf 30239724216359) (lf 30239724216359)) (lf 12027664488512300269574) (lf 8781695141208057757862) (lf 3473717)))) (node (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (lf 1384489) (lf 127556637982856) (lf 15638241449)) (node (node (lf 96217938927759) (lf 3449251) (lf 96217938927759) (lf 96217938927759)) (lf 16040468655) (lf 15101206673) (lf 974899)) (node (node (lf 12349341832) (lf 12080930868) (lf 12349341832) (lf 12349341832)) (lf 1107989974220161190) (lf 53332555702301) (lf 8523833435)) (node (node (lf 6509830173) (lf 14228676692) (lf 6509830173) (lf 6509830173)) (lf 69823216607263) (lf 6510338081) (lf 3514795))) (node (node (node (lf 1543626759) (lf 3359063) (lf 1543626759) (lf 1543626759)) (lf 6789194545579406164104) (lf 5436448837) (lf 2056427)) (node (node (lf 1543675923) (lf 92368640737296) (lf 1543675923) (lf 1543675923)) (lf 11879702697) (lf 6241820741) (lf 2056419)) (node (node (lf 981871590655615122) (lf 1925155) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124558541550665754) (lf 123709890863261) (lf 141304224653533)) (node (node (lf 811043) (lf 117661971955796) (lf 811043) (lf 811043)) (lf 175926021586976) (lf 106993846205060452603936802) (lf 3440925))) (node (node (node (lf 9731907719) (lf 3514795) (lf 9731907719) (lf 9731907719)) (lf 1925307) (lf 1695823) (lf 69826438291535)) (node (node (lf 10182981046450943836164) (lf 98966515908636) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12550856883) (lf 1108007568553951430) (lf 16443416757)) (node (node (lf 103914386186381) (lf 126455112319016) (lf 103914386186381) (lf 103914386186381)) (lf 4094074909) (lf 53332690001951) (lf 115457101795695841518534718)) (node (node (lf 125905692598437) (lf 125359358771296) (lf 125905692598437) (lf 125905692598437)) (lf 14295867589) (lf 9003074085041038983332) (lf 3522857))) (node (node (node (lf 42333143965709) (lf 3309929) (lf 42333143965709) (lf 42333143965709)) (lf 11611185293) (lf 53331750412305) (lf 17248936145)) (node (node (lf 7822230220957683957892) (lf 98966650126366) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 9002857884217955877012) (lf 16846135515) (lf 16577781943)) (node (node (lf 105014166282395) (lf 16644472884) (lf 105014166282395) (lf 105014166282395)) (lf 1135011022429913260) (lf 140202833862815) (lf 17249050873)) (node (node (lf 56627600613383) (lf 139653412798566) (lf 56627600613383) (lf 56627600613383)) (lf 13893165191) (lf 57731273498665) (lf 3408183))))) (node (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 17046683755) (lf 100617059377319) (lf 100617059377319)) (lf 118211393151111) (lf 136904835916005)) (node (node (lf 112711552868493) (lf 3162479) (lf 112711552868493) (lf 112711552868493)) (lf 1433647) (lf 14027448465) (lf 17248919729)) (node (node (lf 47832447049751) (lf 117658348077086) (lf 47832447049751) (lf 47832447049751)) (lf 11437512784544503578646) (lf 16846119067) (lf 141303956185273)) (node (node (lf 999887088878043278) (lf 116560447045686) (lf 999887088878043278) (lf 999887088878043278)) (lf 8523341883) (lf 122609976598687) (lf 3162371))) (node (node (node (lf 11074084997) (lf 3162443) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331929608) (lf 12175328519692063703106) (lf 16712016041)) (node (node (lf 927837191354310790) (lf 3416479) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040583343) (lf 6107619411) (lf 679987)) (node (node (lf 50029859676187) (lf 1597603) (lf 50029859676187) (lf 50029859676187)) (lf 136901614297257) (lf 68725718491165) (lf 16980598971)) (node (node (lf 10805829777) (lf 15301640259) (lf 10805829777) (lf 10805829777)) (lf 140200551833775) (lf 123710025212065) (lf 3293453))) (node (node (node (lf 11208302727) (lf 3178841) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034107016) (lf 7315628109) (lf 13429788191944845393964)) (node (node (lf 14161240211) (lf 117657408552976) (lf 14161240211) (lf 14161240211)) (lf 797232803100295312) (lf 1098999269653364932) (lf 1728691)) (node (node (lf 18143888236565) (lf 16912769148) (lf 18143888236565) (lf 18143888236565)) (lf 16845889723) (lf 139103053652125) (lf 9445872513900345131196)) (node (node (lf 1351717) (lf 15772319828) (lf 1351717) (lf 1351717)) (lf 680003) (lf 59930162274341) (lf 3490079))) (node (node (node (lf 9731907717) (lf 3424613) (lf 9731907717) (lf 9731907717)) (lf 3288702989) (lf 7449731087) (lf 17114718439)) (node (node (lf 117108525670547) (lf 117658213859356) (lf 117108525670547) (lf 117108525670547)) (lf 1387141674136125460) (lf 1108007568553951430) (lf 7986798679)) (node (node (lf 6936696433977169445004) (lf 139649252048936) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570810925) (lf 69825364418639) (lf 9445881521099734106302)) (node (node (lf 125906229436549) (lf 138553498501216) (lf 125906229436549) (lf 125906229436549)) (lf 15369543813) (lf 108203214782563847118569510) (lf 3309867)))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 1335431) (lf 1335431)) (node (lf 127004935774343) (lf 139654889193596) (lf 127004935774343) (lf 127004935774343)) (lf 15637995717) (lf 1908967)) (node (node (lf 918828892453707908) (lf 3342703) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228243495) (lf 1712333) (lf 1153052362330144944)) (node (node (lf 12416458901) (lf 15771877406) (lf 12416458901) (lf 12416458901)) (lf 105015777091751) (lf 68725987057755) (lf 1121531563521933496)) (node (node (lf 1318945) (lf 126456051843126) (lf 1318945) (lf 1318945)) (lf 4228243487) (lf 9371954918371161194654) (lf 3252619))) (node (node (node (lf 11074183301) (lf 3342667) (lf 11074183301) (lf 11074183301)) (lf 97318121824393) (lf 1695939) (lf 893035)) (node (node (lf 6493974569610265067656) (lf 3359103) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941189333009) (lf 14295916691) (lf 2007267)) (node (node (lf 102815008792731) (lf 14362632278) (lf 102815008792731) (lf 102815008792731)) (lf 16711622837) (lf 139103053766869) (lf 9372081034554964132026)) (node (node (lf 15100813469) (lf 1925187) (lf 15100813469) (lf 15100813469)) (lf 1144019321196298414) (lf 1153045214564942032) (lf 3211543))) (node (node (node (lf 13356032135) (lf 3293529) (lf 13356032135) (lf 13356032135)) (lf 1417379) (lf 14832738501) (lf 16980484301)) (node (node (lf 46731190509587) (lf 16644177936) (lf 46731190509587) (lf 46731190509587)) (lf 3557187603) (lf 1098999269653250196) (lf 16712114389)) (node (node (lf 51129505521685) (lf 100066832859176) (lf 51129505521685) (lf 51129505521685)) (lf 1548349) (lf 9298167940976408625308) (lf 9445872510601273245884)) (node (node (lf 55528894308389) (lf 123159664394326) (lf 55528894308389) (lf 55528894308389)) (lf 1728707) (lf 13134568224772871192612) (lf 3309861))) (node (node (node (lf 11342585993) (lf 3359079) (lf 11342585993) (lf 11342585993)) (lf 7315365933) (lf 14966972615) (lf 17114718383)) (node (node (lf 14295474325) (lf 15771861020) (lf 14295474325) (lf 14295474325)) (lf 103916265447589) (lf 23086235732) (lf 16712130791)) (node (node (lf 8117414157133615890572) (lf 116560312827956) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100906021045) (lf 140202833862875) (lf 9408965512754617893054)) (node (node (lf 8412526037914533249156) (lf 16644866148) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8412670172895966150788) (lf 131407143297191) (lf 3375413)))) (node (node (node (node (lf 873787397950718084) (lf 3522881) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486322024707362447522) (lf 15638077577) (lf 15638257833)) (node (node (lf 9961593105863934074886) (lf 3424627) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879702695) (lf 1843409) (lf 1153051262549885104)) (node (node (lf 10738630792) (lf 11274616867) (lf 10738630792) (lf 10738630792)) (lf 1107989974287311026) (lf 68725987057749) (lf 8523849851)) (node (node (lf 2214846481) (lf 138550679928886) (lf 2214846481) (lf 2214846481)) (lf 69823216705567) (lf 1843297) (lf 3350935))) (node (node (node (lf 1105927) (lf 3391829) (lf 1105927) (lf 1105927)) (lf 97318121808009) (lf 1925339) (lf 1941739)) (node (node (lf 7674638256168252850312) (lf 3539327) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288702993) (lf 8043744303020015894674) (lf 2023651)) (node (node (lf 120409073885339) (lf 15302156388) (lf 120409073885339) (lf 120409073885339)) (lf 4094124083) (lf 139103322218709) (lf 1711436586065559612)) (node (node (lf 303139) (lf 16913031292) (lf 303139) (lf 303139)) (lf 175926021685296) (lf 1153045214564843680) (lf 3293467))) (node (node (node (lf 22541129293829) (lf 3375457) (lf 22541129293829) (lf 22541129293829)) (lf 1532079) (lf 14832738445) (lf 139104127590573)) (node (node (lf 46732801187861) (lf 10469269532) (lf 46732801187861) (lf 46732801187861)) (lf 12282405043) (lf 6376054807) (lf 16980549813)) (node (node (lf 85837127663781805736230924) (lf 117659019165736) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570860085) (lf 53332690034719) (lf 14093884496544902398014)) (node (node (lf 88255274378863047984037892) (lf 16644751446) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55531042021381) (lf 9003074085041039229092) (lf 3408169))) (node (node (node (lf 1155085) (lf 3539303) (lf 1155085) (lf 1155085)) (lf 11879686285) (lf 16040714383) (lf 9372022478413690945710)) (node (node (lf 117108525670533) (lf 10603487262) (lf 117108525670533) (lf 117108525670533)) (lf 9002857885867424759972) (lf 8255135771) (lf 17114783959)) (node (node (lf 86441664369572614550798358) (lf 126455917625396) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100905971869) (lf 123710025162911) (lf 17249067257)) (node (node (lf 56628003282983) (lf 15772467302) (lf 56628003282983) (lf 56628003282983)) (lf 12027736546106338197510) (lf 9076843046387410583718) (lf 3506485)))) (node (node (node (node (lf 4630618117) (lf 3293509) (lf 4630618117) (lf 4630618117)) (lf 26940786663461) (lf 127557309087880) (lf 16712016101)) (node (node (lf 113810124972175) (lf 3187075) (lf 113810124972175) (lf 113810124972175)) (lf 12819226791) (lf 1728595) (lf 1007715)) (node (node (lf 101165808386184) (lf 12214255651) (lf 101165808386184) (lf 101165808386184)) (lf 101717107974313) (lf 68725987057693) (lf 8523833403)) (node (node (lf 6509830161) (lf 14362001475) (lf 6509830161) (lf 6509830161)) (lf 105015911309471) (lf 6510321697) (lf 3547567))) (node (node (node (lf 4764852231) (lf 3408215) (lf 4764852231) (lf 4764852231)) (lf 8560118009301034123428) (lf 7315529805) (lf 1941613)) (node (node (lf 1812111379) (lf 98965710602256) (lf 1812111379) (lf 1812111379)) (lf 11879702673) (lf 6241820693) (lf 2056403)) (node (node (lf 981886983952629915) (lf 1925283) (lf 981886983952629915) (lf 981886983952629915)) (lf 12819341499) (lf 139103322218653) (lf 141304224653501)) (node (node (lf 1351843) (lf 123159530176596) (lf 1351843) (lf 1351843)) (lf 175925887369248) (lf 15504023779) (lf 3490077))) (node (node (node (lf 11342520455) (lf 3539297) (lf 11342520455) (lf 11342520455)) (lf 1053944579064430754) (lf 5436465223) (lf 69826438291503)) (node (node (lf 10537312403) (lf 100066027552796) (lf 10537312403) (lf 10537312403)) (lf 12282388627) (lf 122060220809414) (lf 2023543)) (node (node (lf 121508719730843) (lf 11275165736) (lf 121508719730843) (lf 121508719730843)) (lf 8389107765) (lf 69825498701903) (lf 141304358887615)) (node (node (lf 99517145063557) (lf 126458870415456) (lf 99517145063557) (lf 99517145063557)) (lf 15369609413) (lf 1892455) (lf 3162411))) (node (node (node (lf 9887797121270329483268) (lf 3342697) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15906218149) (lf 53331750395921) (lf 17248936113)) (node (node (lf 30238650327059) (lf 100066161770526) (lf 30238650327059) (lf 30238650327059)) (lf 9002857885867424645268) (lf 14832853147) (lf 16577650871)) (node (node (lf 122608365609119) (lf 138550545711156) (lf 122608365609119) (lf 122608365609119)) (lf 1135011022429847708) (lf 140202699612375) (lf 141304224751841)) (node (node (lf 56628540203047) (lf 2031723) (lf 56628540203047) (lf 56628540203047)) (lf 15503909063) (lf 197919140266084) (lf 3424567))))) (node (node (node (node (node (lf 1335429) (lf 3522875) (lf 1335429) (lf 1335429)) (node (lf 96218610196615) (lf 17047576702) (lf 96218610196615) (lf 96218610196615)) (lf 127008023044231) (lf 15638257893)) (node (node (lf 112710479093893) (lf 3211631) (lf 112710479093893) (lf 112710479093893)) (lf 3288719399) (lf 15101206735) (lf 17248886961)) (node (node (lf 47832446984199) (lf 123155906297886) (lf 47832446984199) (lf 47832446984199)) (lf 11437512780695877238806) (lf 9224371956933029675162) (lf 1153058410315284712)) (node (node (lf 999903581619609754) (lf 117659958689846) (lf 999903581619609754) (lf 999903581619609754)) (lf 4228309039) (lf 140202699579551) (lf 3187075))) (node (node (node (lf 13221568645) (lf 3195211) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331913224) (lf 1695949) (lf 1908905)) (node (node (lf 44533509398543) (lf 3441021) (lf 44533509398543) (lf 44533509398543)) (lf 16040452239) (lf 6107586579) (lf 13651140118577370775602)) (node (node (lf 10404369013426366930962) (lf 14227767331) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 16711622839) (lf 123709890978005) (lf 17114816731)) (node (node (lf 15100813471) (lf 15302418532) (lf 15100813471) (lf 15100813471)) (lf 140200551833759) (lf 123710025113761) (lf 3326221))) (node (node (node (lf 13355786375) (lf 3211609) (lf 13355786375) (lf 13355786375)) (lf 385069) (lf 14027432133) (lf 16980484325)) (node (node (lf 945853788618653843) (lf 123154966773776) (lf 945853788618653843) (lf 945853788618653843)) (lf 1466419) (lf 990909030104334484) (lf 9224480056518695862450)) (node (node (lf 51129505521691) (lf 17046683683) (lf 51129505521691) (lf 51129505521691)) (lf 12550824091) (lf 9298167940976811344028) (lf 9445872513900345000124)) (node (node (lf 29140078370853) (lf 16644735060) (lf 29140078370853) (lf 29140078370853)) (lf 811075) (lf 13134568226422340206660) (lf 3178789))) (node (node (node (lf 11342520453) (lf 3457381) (lf 11342520453) (lf 11342520453)) (lf 7315267629) (lf 14027448519) (lf 16040911055)) (node (node (lf 117110136283283) (lf 123155772080156) (lf 117110136283283) (lf 117110136283283)) (lf 1387137825643986964) (lf 6510272597) (lf 7986798647)) (node (node (lf 8117288054694580748428) (lf 100067638165556) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570810909) (lf 69825364418591) (lf 9445881521099733975230)) (node (node (lf 6641602578041397330052) (lf 139653010145376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125908377247941) (lf 108203214782563297027211302) (lf 3326251)))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 1597575) (lf 1597575)) (lf 127005875364007) (lf 13356277897) (lf 15638257833)) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (lf 7449468967) (lf 14027432081) (lf 1071986469257216176)) (node (node (lf 12416360585) (lf 16644292638) (lf 12416360585) (lf 12416360585)) (lf 105015642841255) (lf 68725718605909) (lf 1153058410315186360)) (node (node (lf 18144022470673) (lf 12214689846) (lf 18144022470673) (lf 18144022470673)) (lf 8523341871) (lf 9371954918371161129118) (lf 3260675))) (node (node (node (lf 13221666949) (lf 3178833) (lf 13221666949) (lf 13221666949)) (lf 128104984289447) (lf 1794255) (lf 909419)) (node (node (lf 7674566190327676371080) (lf 3383707) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288719377) (lf 14698602707) (lf 2007251)) (node (node (lf 120407194837147) (lf 15033172003) (lf 120407194837147) (lf 120407194837147)) (lf 16711622825) (lf 121510733455517) (lf 2072701)) (node (node (lf 15100813457) (lf 2031683) (lf 15100813457) (lf 15100813457)) (lf 1144019321196232862) (lf 1013431976714698912) (lf 3277079))) (node (node (node (lf 891803995215036551) (lf 3342681) (lf 891803995215036551) (lf 891803995215036551)) (lf 1532077) (lf 15906480325) (lf 16980484269)) (node (node (lf 46732801122323) (lf 138548129792016) (lf 46732801122323) (lf 46732801122323)) (lf 3959873587) (lf 1761367) (lf 16712114357)) (node (node (lf 51131384569877) (lf 11274838056) (lf 51131384569877) (lf 51131384569877)) (lf 4094124085) (lf 1826911) (lf 2089087)) (node (node (lf 55528088969221) (lf 125358687682646) (lf 55528088969221) (lf 55528088969221)) (lf 1859779) (lf 128108474179749) (lf 3211559))) (node (node (node (lf 1187977) (lf 3408231) (lf 1187977) (lf 1187977)) (lf 7315234829) (lf 16040714439) (lf 16040714415)) (node (node (lf 12147925125) (lf 16644276252) (lf 12147925125) (lf 12147925125)) (lf 101716973625493) (lf 1794139) (lf 16712130775)) (node (node (lf 1302559) (lf 117659824472116) (lf 1302559) (lf 1302559)) (lf 139100906021021) (lf 123710025195679) (lf 141304359002361)) (node (node (lf 8412526040113556504708) (lf 138553766936676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1630279) (lf 9076870068535266394310) (lf 3391797)))) (node (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (lf 8486285992611741450374) (lf 127557309087940) (lf 16712016101)) (node (node (lf 87420906365063) (lf 3539315) (lf 87420906365063) (lf 87420906365063)) (lf 12819243183) (lf 15101206673) (lf 1007735)) (node (node (lf 12349341844) (lf 11275624488) (lf 12349341844) (lf 12349341844)) (lf 1107986675685277862) (lf 53332555767837) (lf 8389615707)) (node (node (lf 6509830175) (lf 139650191573046) (lf 6509830175) (lf 6509830175)) (lf 69823216672815) (lf 6510338141) (lf 3416479))) (node (node (node (lf 1543577607) (lf 3424597) (lf 1543577607) (lf 1543577607)) (lf 101716168319113) (lf 1053962173398220994) (lf 1958123)) (node (node (lf 7674638256168252833928) (lf 85771570872336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288670225) (lf 1744981) (lf 2023635)) (node (node (lf 120407194820755) (lf 15435874339) (lf 120407194820755) (lf 120407194820755)) (lf 4228341787) (lf 123709890928797) (lf 14020088513050138345532)) (node (node (lf 319523) (lf 17046683715) (lf 319523) (lf 319523)) (lf 175926021685280) (lf 1153045214430625952) (lf 3326235))) (node (node (node (lf 1188959098322862084) (lf 3408225) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1925295) (lf 15906480269) (lf 9298226494919463764140)) (node (node (lf 46732801122309) (lf 10940022812) (lf 46732801122309) (lf 46732801122309)) (lf 12550840499) (lf 5839052823) (lf 16443547861)) (node (node (lf 103914654638235) (lf 123156577386536) (lf 103914654638235) (lf 103914654638235)) (lf 68723570860061) (lf 53332690001999) (lf 14093884496544365527102)) (node (node (lf 99517413531813) (lf 138552827412566) (lf 99517413531813) (lf 99517413531813)) (lf 11953868503918561476612) (lf 8707908163813707907236) (lf 3424553))) (node (node (node (lf 15944059559941) (lf 3178857) (lf 15944059559941) (lf 15944059559941)) (lf 15906250925) (lf 8781650092566125265038) (lf 17248936173)) (node (node (lf 117110136348821) (lf 10940039198) (lf 117110136348821) (lf 117110136348821)) (lf 9002857885867424759956) (lf 104576584825608357357961242) (lf 17114783927)) (node (node (lf 86441664369572614550798350) (lf 12080472116) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139100905906333) (lf 140202833862863) (lf 141304358969569)) (node (node (lf 30239321546759) (lf 16644882534) (lf 30239321546759) (lf 30239321546759)) (lf 14430101703) (lf 9076870068535266164902) (lf 3522869)))) (node (node (node (node (lf 2483200005) (lf 3342661) (lf 2483200005) (lf 2483200005)) (lf 10920688686960707141640) (lf 127557309071496) (lf 136904835899561)) (node (node (lf 113810124955783) (lf 3219847) (lf 113810124955783) (lf 113810124955783)) (lf 11745419407) (lf 5839167571) (lf 1007699)) (node (node (lf 1269787) (lf 12215148598) (lf 1269787) (lf 1269787)) (lf 12416639157) (lf 68725718556749) (lf 8255135803)) (node (node (lf 10805829789) (lf 14362894422) (lf 10805829789) (lf 10805829789)) (lf 140200551866551) (lf 12986944728738600452128) (lf 3383707))) (node (node (node (lf 2617434119) (lf 3424599) (lf 2617434119) (lf 2617434119)) (lf 8560081976655523119240) (lf 5436448781) (lf 68726792429645)) (node (node (lf 3422740499) (lf 100065222246416) (lf 3422740499) (lf 3422740499)) (lf 11879686313) (lf 5704818709) (lf 2056371)) (node (node (lf 981886983818403986) (lf 2031651) (lf 981886983818403986) (lf 981886983818403986)) (lf 12685107355) (lf 139103053717709) (lf 141304224522429)) (node (node (lf 1368227) (lf 125358553464916) (lf 1368227) (lf 1368227)) (lf 1597507) (lf 8634112179769926238370) (lf 3522845))) (node (node (node (lf 1122439) (lf 3195235) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 7449747535) (lf 69826438094895)) (node (node (lf 12147925139) (lf 10469531676) (lf 12147925139) (lf 12147925139)) (lf 12550824083) (lf 135254830145746) (lf 8523800679)) (node (node (lf 121508719763613) (lf 15771959336) (lf 121508719763613) (lf 121508719763613)) (lf 4094009373) (lf 69825498701855) (lf 141304358756543)) (node (node (lf 125906229469349) (lf 15033262176) (lf 125906229469349) (lf 125906229469349)) (lf 13758931077) (lf 108203214782563847118798918) (lf 3195179))) (node (node (node (lf 86321394720901) (lf 3178861) (lf 86321394720901) (lf 86321394720901)) (lf 12684992653) (lf 1513254010252525584) (lf 16040730801)) (node (node (lf 47832446984211) (lf 10603749406) (lf 47832446984211) (lf 47832446984211)) (lf 1499191) (lf 14967070931) (lf 136905775456441)) (node (node (lf 105014032031887) (lf 139650057355316) (lf 105014032031887) (lf 105014032031887)) (lf 1564735) (lf 122610245099679) (lf 17249050849)) (node (node (lf 56628540137479) (lf 2031851) (lf 56628540137479) (lf 56628540137479)) (lf 14430036103) (lf 197919140266024) (lf 3473719))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x283e0c88389076d 0xd6c3a5854311dd 0x1ae418c4a11869a 0x1ac417e43118622) (w 0xb5418a42f385e6 0xc6638a875485fb 0x1d52509c6e30732 0x5234cc6990d3e)) (q (w 0x218a50ac05f00d2 0x11440454863914a 0x1d343558748942f 0x1bd42c184da8e93) (w 0x2866457883a8e9b 0x284a50dc8af0ff1 0x22944514a1d8abe 0x5aa510c857143f))) (q (q (w 0x176a228c451089a 0xc0a2ebc5d70d5a 0x754124839703e6 0x1e1c3c687c70fc2) (w 0x1b8c00087850f16 0x288e15380a28bb7 0x289635c86c30be1 0x10dc04680990161)) (q (w 0x1adc35e87628133 0x5b419f8140944f 0x1a841824a2982ce 0x22cc4008a2b8eaa) (w 0x20fc42087990f36 0x15e42b78436907f 0x133435784c6945b 0x133635e84c8898f)))) (q (q (q (w 0xc12517c6d30e86 0x1d0a518c1050592 0x28d63698a338e42 0x28de16f82dd0759) (w 0x22b251cc6f509bd 0x28f64508a3b915e 0x1b842b387350eaa 0x38c0b24a3f8e2a)) (q (w 0x1adc2714a418256 0x290e1fb84dd89ba 0xf8c2654a458ae2 0x28ca524c0f9148f) (w 0x26fa519c6c90ede 0x2822525c9c90c8e 0x1d0a526c6cf0daa 0x69c08d4a4f8d66))) (q (q (w 0x294e2dc85de94a3 0x13223dcc8a50f71 0x1b243884a5581e6 0x25f43be832f0c52) (w 0x295e4bd89711296 0x20ce41d88af1065 0x1c4252cc8a5101d 0x1aa43874a5b8c46)) (q (w 0x227c41347118e22 0x29763908746904f 0x297e45688af10a9 0x22463cf88910d4d) (w 0x2582530c6cd0e0d 0x1c1a531c329065a 0x226c3f84a658ede 0x29a61ff804e94cf))))) (q (q (q (q (w 0x1c42535ca1b0fd9 0xe9c18a4a6d8c52 0x229441a4a6f8dee 0x174a539c85714e3) (w 0x174a53ac3e10c8e 0x1e7c3f64a778c42 0x1be410585f494f3 0xff42fa4a7b87fa)) (q (w 0x216642d885894fb 0xecc53fca590fdd 0x13d419c81289503 0x13d642b859e8673) (w 0x2a0e3cb87ef05cd 0x1c2a542c3fd09c1 0x226c41b4a878d92 0x1eee0aa84c10f76))) (q (q (w 0x131241bc57509bd 0xcbc4bd4a8987b6 0x1d12531ca631296 0xffc2714a8b8e42) (w 0x2952271c6f50b0e 0xffc26e4a558db6 0x2a3e1c58754951b 0x2032548c5731519)) (q (w 0x1dcc52e4a93915e 0x2a5e24a841c952b 0xba254cca1b1019 0x2a6e1d9881114ce) (w 0x236254ec6230e21 0x238a54fc8ef065e 0xbda550c8db01e6 0x1eb40844aa38d72)))) (q (q (q (w 0x2a961ed84c68f5b 0xc0a553c19f0309 0x12542db4aa98ff2 0x1bac37789d89557) (w 0x2abe079894a955b 0x1b244be4ab192a6 0x161c26e4ab38d9e 0x2ade378870c956b)) (q (w 0x2ae64bd80f3138d 0x1ef255dc6470e91 0x1b4c4e3479b8f36 0x3cc4e547bd8d92) (w 0x214c4154abd92fe 0x2afe12484250fca 0x1c32560c6ef0e15 0xffc00a4ac38c52))) (q (q (w 0x9243ca87e6958b 0x2b1e34c84c08fcf 0x1c34564c6af09c1 0x1322565c6ef07fe) (w 0x1bdc18a4acd8952 0x2b460268240959f 0x172a569c2090621 0x1b543a34ad58d46)) (q (w 0x1b845054ad786ea 0x2b6e2c38a3895b3 0x297e2cf8a5f1425 0x25b256ec19f0229) (w 0x2a8655080eb01da 0x2b7e2a186d30991 0x1072570c19f11f1 0x972571c41b088e)))))) (q (q (q (q (q (w 0x22943f74ae584e2 0x25044d8801495cf 0x179e36f85e69363 0x2ba6191832f1325) (w 0x1d1a575c3271299 0x19343a44aed8d5e 0x1fd2578c54515df 0x1382579c83910b6)) (q (w 0x3942634af587fe 0x5257bc3db0a82 0xdd417b4af985ba 0xe7e1cf825c95f7) (w 0xeec57eca931159 0x20e642d883895ff 0x1382562c3cb1589 0x16a43a34b018d8a))) (q (q (w 0x6b40cf89068b53 0x6f40df82409607 0x2c1e31e8748960b 0x452584c56b1519) (w 0x15d426e4b0b835a 0x2c3e457886c961b 0x1c6c3aa4b1190c2 0x2c56323868a9627)) (q (w 0x2c5e35b86c5062d 0x141a588cb110bc5 0x14e42d64b198e46 0x2c7637b83169637) (w 0x1c2a3f2c7e50491 0x15ec2da4b1f8dd6 0xcbc4f14b21834e 0x13f42d84b2392ae)))) (q (q (q (w 0x18541068242964b 0x2ca62378674964f 0xc5a595c44f0d15 0x82c37d840115f2) (w 0x13e4226843695f3 0x2cb62da85b708da 0x141a597c6b10e85 0x1a52598c4b30266)) (q (w 0x52599c64f057e 0x55247bc8f71202 0x1bf418b49018a3a 0x6fc0e0891f166b) (w 0xb5436a8afa966f 0x2ce60bd80c695f7 0x229a59dca99076d 0x226c4534b3d94ce))) (q (q (w 0x2d0659e8734967f 0x1dd44ec4b4385d2 0x2d1e1db838b168b 0xb943f78797101e) (w 0x82c4c38b498592 0x2d3628e87349697 0x1dec4ec89d70e2a 0x1fc43cc88a70eea)) (q (w 0x2d2c4aa81cd05d2 0x2d3e27d86c69697 0x131a5a8c5411549 0x28541ed841f0892) (w 0x2d4e25584ad086e 0x10dc29686570d1d 0x13241ed83e10816 0x2d4e1e58b530996))))) (q (q (q (q (w 0x2d4c07880e10029 0xd6c5a54b538796 0x176447289cf0336 0x25bc017802d01d2) (w 0xb925aac0c9065a 0xd6c5078b5794fe 0x3740c188e5120a 0x4345aa80150182)) (q (w 0x25bc4c382c90192 0x84c14e829f065a 0x2d560df832f064e 0x2c41de82b71189) (w 0x103c205808d101e 0x1fbc2ec83dd0f2e 0x3545a582e5139e 0x17a4472819b06b6))) (q (q (w 0x452205c3fd0bd6 0x6744628b4b80de 0x69450b4b59831a 0x2cc40b581690b22) (w 0x1dbc39d87230e7a 0x10dc39c813313ae 0x17642ea83dd0c7a 0x228c17181cd139e)) (q (w 0x2d1c40787970fde 0x16541e58b49097a 0x145ac82c913a6 0xd743bd89d68e7b) (w 0x140f3840b0e7a 0xa7c4c382c912aa 0xa545a989bb16aa 0xcbc19382130496)))) (q (q (q (w 0x6fc2f683f913a6 0x1c34383832d12de 0x17a42f583fd0dda 0x273a205c3cb009a) (w 0x7140e6863d0baa 0x1fbc45182e30e72 0xd745a3880f0f2e 0xb243bd89d70a2a)) (q (w 0x239403f80ac8e7b 0x6340ce819b118a 0x102c50a80150e7a 0xa7c14a8b531376) (w 0x261c109896f0496 0xcbc193832d12aa 0x1bb41e5870d0e0e 0x17b42f4804d037e))) (q (q (w 0xff44e983f90bd6 0x1c5445387348817 0x1d943f889d90f32 0xb2414e835d05c6) (w 0x25544c38213039a 0x6fc19783270e06 0x273c367896f0d56 0x1b244eb85150d96)) (q (w 0x2d122f5c6cd1376 0xef239ec7350e2a 0x47450bc2a9031a 0x7344aa8073048a) (w 0xb9417180c9038a 0x1a3c24c88c4968b 0x4725a3c2a9056e 0xef410f818d00a2))))))) (q (q (q (q (q (q (w 0x12fc2e6863d168e 0x25540e682e90192 0x1a8c16489870416 0x1fc443281f1168a) (w 0x1e5c3cc87d5101e 0xd7439e88a3114e 0x273c28a85eb0e22 0x1b2c4eb896f1376)) (q (w 0x102c36486cf0d9a 0x17a402686ed07fa 0x28f4547440b8bda 0x22822f5c7150dc6) (w 0x167439a473d9436 0x22bc40688a1076e 0xe2c37183030ff2 0x1cf418147998e2a))) (q (q (w 0x1c541c586e30e6a 0x1fc6196896c8e7b 0x1fe6193832d12cd 0xc0a5a2c3271309) (w 0x2cec1814b478716 0x228a5a4c6e30716 0x2d661db8b5594b2 0x272c5adc35d0f31)) (q (w 0xa743b28b5d8592 0x1aac36482131392 0x2d143f88327065e 0x7c40df87110e0e) (w 0x2d763ba8b5c96bf 0x1b3c4b6898503e2 0x3a408e4b6189ce 0x45c06e8a1496c7)))) (q (q (q (w 0xadc4614a158236 0xdfc03780c91536 0x66c18a811b022e 0x28561ae8a1511c6) (w 0x1d545b2c7751395 0x1a6c35087350b2e 0x22b43f788a305c6 0x2034407879f0f2e)) (q (w 0x226c4084b67876e 0xdfc18a4b698fae 0x28540c68b6716d7 0x82c4a981cd06ba) (w 0x1c0c4b689bf16c2 0xf2c35886cf0d96 0x102c2738b5f037e 0x1bb402685e90bda))) (q (q (w 0x2d145ae87f0942b 0x7c44e48a150e1a 0x17b420584e716be 0x1dec376804d0bd2) (w 0x17a402686ed16be 0x102e20584e70bda 0x200c26c879d1085 0x6fc1fc8b529087)) (q (w 0xa542f685e9009a 0xcbc109824b04ae 0x1c3402681bf064e 0x17a4376840b0d9a) (w 0x28561f085d88817 0x2d4e39a879d1155 0x14745aecb4105c5 0x66c5a44b5f86ce))))) (q (q (q (q (w 0x209c4434b6186b6 0xeea413c661084a 0x1d8a5b3c1970722 0x226c3fe4b6d8e42) (w 0x1d5418187fd9166 0x2dc644c878a96df 0x9725b9c0010fc2 0x226c3eb4b7586e6)) (q (w 0x2dd61b68b748faf 0x10940008b711051 0x1e5c451873496e3 0x2de616482e296ef) (w 0x2aa25bdc8991051 0x14c4283479f8f3e 0x1b8c5a34aa9825e 0x2dfe351830296fb))) (q (q (w 0x1b8c5c0c2c90605 0xdbc1bb825c9707 0x2e160e685ca86df 0x6240c283430759) (w 0x1e4e3ca8792970f 0x9123cac2d9018d 0xcac0ef85d50d0a 0xe7413c825c9713)) (q (w 0xb5417e82f905ee 0x2e3616d86c69717 0x882420c85b1081 0xb6c12e4b8f839a) (w 0x2e0e1c58b829723 0x1b1a5c9c38b16dd 0xe645b74b958e46 0x2e5e38a86e30abe)))) (q (q (q (w 0xb925ccc8a10e69 0x2d6439a4b9b86ba 0x2e7e53f83b6973b 0x9dc3454ba185ca) (w 0x1aac3834ba38d26 0x1ba45184ba58eca 0x1a2c5d186569463 0xa541158212974f)) (q (w 0x2eae394825c9753 0x25d6cb550e65 0x174a3c5c78d0f16 0x112c32b478d8d96) (w 0x61a5d7c68d0d26 0x1f9c4464bb1825a 0x2ed623c868e9767 0x1f6a5dbc2d505e9))) (q (q (w 0x1e7440147db8f3a 0x1e763ce87f69007 0x9223fbcb730491 0x20a421247e18fc2) (w 0xdc41b5825c9053 0x2ee65aa873896e7 0x2eee3ba877b1419 0xbda5dec02d05ed)) (q (w 0x29ac5a34bbf84f2 0xc845db4bc18dc6 0x2f1619082fc9787 0x1d525e3c6550ba9) (w 0x2d1e5a38bc98d42 0x1e163c387850001 0x27ba3c3c12b030d 0x2f2e3658ab3039a)))))) (q (q (q (q (q (w 0x1f625e6c80f0779 0x18ec5d547d9911e 0x2f3e1b183b69757 0x2f4637483890611) (w 0x2ea25e9c7210ec9 0x296441a4ba9837e 0xc2434d8300906b 0xc2628b88dc8603)) (q (w 0xa4433083851765 0x20ea52cc7510eaa 0xb24183483b9526 0x32428484c89527) (w 0x2d4e5a988149767 0x2f5638a838b1739 0xc525ebc35d0e65 0x2e025ecc6b10e06))) (q (q (w 0x153c26f4bdb9676 0x2f7e095816897bb 0xb945f0c6a10e69 0x1e5c3f788a317c7) (w 0x1ec644e87b08f2f 0x25923f7c2c10165 0x1b1a451c9550ab2 0x31a5f2c4ad05ba)) (q (w 0xb740728be78256 0x1fd45f14be9895a 0x18c0574beb9152 0x4ac09883ae97db) (w 0x2fc6366870c97df 0x1f4a5c9c6e31725 0x1dec3494bf3915e 0x2fde2a184c897eb)))) (q (q (q (w 0x258a5fcc2b7119d 0x3545ab4bfb865e 0x2ff6197871096af 0x45a5ffc19f022d) (w 0xe245c04c01831a 0x30165cf82e29807 0x2fc2603c3910ea9 0x12a426f4c09865e)) (q (w 0xd241a386c69817 0xd2603f8bec868f 0x9cc5f6c33f06f5 0xa7c0514c0d82ce) (w 0x3046039811c981f 0xadc1de4c13865e 0x305e367870c982b 0x9e41be4c19865a))) (q (q (w 0x156438a8a8e9837 0x92c5d74c1d8dc2 0x2ea436486cb0426 0x1c443838327065e) (w 0x84a5d7c1bf140e 0xa743878327065e 0x1340df8baf174a 0x2e9653582e48e1f)) (q (w 0x2ebe1dd8a990601 0x1bb42f485ed0e1d 0x1b3c19087088bd3 0x307e2ba85ae8e1f) (w 0x102c610c78113cd 0xf442634c238bd2 0x309e3768c18984b 0x882614c6cb0e19))))) (q (q (q (q (w 0x1dd46114c2b8fb6 0x12a426545e98bd2 0x30b645788609847 0x301a617c19f1825) (w 0xc9c18a4c078ace 0xb9c35185c89863 0x1a4c225868c9867 0x30de14f80a4986b)) (q (w 0x1d1435f827105e9 0x26c05a4c3984ee 0x48c0928abe9877 0x30b661688ac987b) (w 0x1c2a61fc89b1165 0x93c1d74c418d9a 0x16f42fa4c438496 0x2192622c6ed0c0a))) (q (q (w 0x311e3998b3f967e 0x2ef616a8bbd1785 0x2f0e257856b09b5 0x1bf4624c4b109c1) (w 0x31362bd87669897 0x93c16b81eb05e9 0x31460268316989f 0x314e32d865d157d)) (q (w 0x1c3262ac5bd0be1 0xa7410b4c578c22 0x316e022811a98b3 0xc5c18a8c5118b1) (w 0x9417c4c5989c2 0x284a62ec0ef023a 0x1a841854c5f8ace 0x223c45987ff0eb6)))) (q (q (q (w 0x318643888731136 0x14e4631c48b0b6d 0x318663085e098cb 0x1722432c89b10c9) (w 0x19040e48737167e 0x22b653c88ac8e6f 0x1d1253cc01d00f9 0x30fc4384b3f8c7a)) (q (w 0x25e451688fa987f 0x223c4394a2d92d6 0x319e24385b490e7 0x16d262ccb3718b1) (w 0x16da634c4870ae2 0x14ac2d84c6b8a76 0x2fcc4364c6d8ad6 0x2d8e0348b6290db))) (q (q (w 0x2fce2a7837f0631 0x275c50685671221 0x2bce57984c098df 0x45a433c88f10cd) (w 0x30a2447c11b0046 0x1c42638c6ed0c0a 0x31d63c08c738c16 0xbe417b833d1835)) (q (w 0x31de1f785e29837 0x1d1263cc12d0695 0xa5c5724c7b8c8e 0x31f602385f495cb) (w 0xbd263fc0f30995 0xbe2640c6ad0d86 0x2641c6ad0d86 0x1e461e47938f26)))))))) (q (q (q (q (q (q (q (w 0x30f60c7815102aa 0x1372642c1f913ed 0x15cc26e4c878ad6 0x322e04d81889913) (w 0x28fa646c33d075d 0xe941cf4a3f8722 0x323e12a837c873f 0x324636c81e505f1)) (q (w 0xe943b282a10625 0xc5a649c6f70e42 0x325616a82fd053a 0x97264bc80f0771) (w 0x32663598725192a 0xbf264dc5b90bc1 0x32546464c9d8df6 0x100420e4c8d85fa))) (q (q (w 0x2efe5df82f8993f 0xc42650c5731471 0xee2651c1f106fe 0x148c51f4835906a) (w 0x2d4c1dc4ca586c6 0x32a62d5811c994f 0xee440ac8171029 0xe7c17e4cab916a)) (q (w 0x32545c58c8c995b 0x32b25c5c2d505ee 0x1c5439a4cad8dee 0xb546498b74995f) (w 0x132c1f081ea9963 0x183420e4cb385f2 0x226c4384cb5892a 0x2cde17f8b3690e3)))) (q (q (q (w 0x174a65bc5350991 0x16c265cc64907ba 0x16f42f74cbb8a9e 0x32fe01384ca997b) (w 0xe4438a8cab180d 0x1c543a94cc18dc2 0x33162008cb49987 0x2372603c715180d)) (q (w 0x2eaa663c99506c6 0x33263b587670cda 0xf642128b7b1035 0x301c1c88afe87b3) (w 0x2dee16a8a6e95ff 0x332e48881051329 0x2eac12e83a10ecd 0x1da4359876a999b))) (q (q (w 0x242c082898c8ed3 0x333e2b383188ed7 0x3346014827b03d5 0x30da23ac4751445) (w 0x1246074a238092 0x30de0de8cd0981f 0x1cb210ac1bf0429 0x18dc33a472d8c76)) (q (w 0x10261e584088ceb 0x12d22dfc3cf0b7d 0xf241f644b5879a 0x84e0df821287db) (w 0x85a10cc1bf0431 0x18d432b4217837e 0x7ae0de81ea8caf 0x7b20f3c1bd03cd))))) (q (q (q (q (w 0x6f40f741ed837a 0x7a60de81e883df 0x2f12594c6371651 0x1bbc5304bc58de2) (w 0x2f2e3648bca99a3 0x2fc2387c6f10e1d 0xc7c5bd4cd38dde 0x2b960de8ae496f7)) (q (w 0x191266ac7811539 0x18b432146458c5a 0x8060db82008c87 0xb4a101c1b70405) (w 0xf0c1f942d38372 0xfd61e183f487e7 0xf5a331c62f0cc5 0x18bc33043d78782))) (q (q (w 0x16ee31885ba8cc3 0x2c9a0eac1b503a9 0x1b5c50a4b2780c2 0x2f1e3688bc6942b) (w 0x30c25dec3211779 0x6ac1a44c318de2 0x2f663788bd88693 0x31fa66bc6ed18ad)) (q (w 0x1b8c5474c7f8db6 0x2f460828bd0951f 0x30e2603c6e1180d 0x1b846674c3986e6) (w 0x20fe371883e999f 0x313a596c3c91659 0x1b4c5084c4f84b2 0x2be61e58af89423)))) (q (q (q (w 0x2bfa5b7c6e316dd 0x18bc6294aff8dc2 0x2e263678b8898a7 0x3162630c6e718c1) (w 0x3c04c4c5985fe 0x176e0da85da8133 0x23c8c7910001 0x1e3c00047898f12)) (q (w 0x1e3e3ee82488003 0x9223eec7df0491 0x1fac16942498fc6 0x1f7e402833a85a7) (w 0x109219dc8070675 0x20ac21247e3904a 0x109641684248fd7 0x16ea27bc85109ed))) (q (q (w 0x224c35345bb90be 0x201e44a86a6900b 0x1f02353c8970d4d 0x22bc3ef47c1915e) (w 0x13de45284f68fbf 0x201a402c8a51009 0x216c3e248079136 0x1efe40b87be8f8b)) (q (w 0x221219dc8170675 0x22743c74817913a 0x1f8e44e87e28f1f 0x1e223e4c89f0f91) (w 0x227c3ee4789913e 0x16ee44f85ba8fbb 0x208240dc8991035 0x226442448219132)))))) (q (q (q (q (q (w 0xb4e44c82d2904b 0x21e23e5c88b0f95 0x222c000482b9116 0x92644582488003) (w 0x1ed23d2c8530f49 0x214c40e47b590a6 0x20b6429884c903b 0x1faa3c8c8530f21)) (q (w 0x202c3db47eb90a6 0x1e9e40587a68f6f 0x52216c42d0029 0xf2400a43cd879a) (w 0x202e49080148793 0x521dfc3bf0029 0xf3c00a43cb8796 0x10a62148014879f))) (q (q (w 0x52219c4330029 0x269c00a484992a2 0x21464cd8014909b 0x52429c9b50029) (w 0x267c00a485b9372 0x21e64c1801490bf 0x52442c9ab0029 0x25ac00a488b9346)) (q (w 0x5647080149127 0x10da009c013086d 0x2421b4895924a 0x3e00784368013) (w 0x16fa21bc93d1129 0x6cc40545bf8386 0xefe49183be9017 0x2ef21e7c1c3079d)))) (q (q (q (w 0x6ec2dd48958d9e 0x212648b88488b77 0x2142426c9351099 0x251442948519252) (w 0x216e4a4885a90a7 0x21e242fc92d10bd 0x24e44424879923e 0x222e498888a910b)) (q (w 0x52449c91b1125 0x1b5461c401591ae 0x226630f8b88912f 0x26244dc6fd18b1) (w 0x73461940998006 0x3c00483cc913b 0x12b4513866b113f 0x28c454c83b2914b))) (q (q (w 0x2b5417148af8712 0x15dc44f48d7839a 0x12ac31a864d114a 0x14d42648a2f095a) (w 0x17c662489f8da6 0xd6c1ae88f0914b 0xb3416587f691c3 0xba417281cb1243)) (q (w 0x18641f0841e924b 0x7aa4b5c49512a3 0x260e17c8bbf004a 0x235e573886311ad) (w 0x2400780131361 0xf9420f499b93fe 0xc124cfc619092a 0x17d24d1c389020a))))) (q (q (q (q (w 0x26ae10589a78df6 0x26d632484910d15 0x7ba4dcc2810e8d 0x1854593824104e2) (w 0xe645184ad5841a 0x2efc1be82f6964f 0x2b3a394c6bf0e52 0x3c44244b89873e)) (q (w 0x189c20e4bbd81c2 0x110455f4c33892a 0x17242e5862d04ce 0x1d9c15283aa9873) (w 0x265a62cc72116da 0xbe2662c3910712 0x336636a82d503ba 0x236a394c6ab0e51))) (q (q (w 0x16b266dc35d06c6 0x1dc3dd4cdd890e 0xd6c4574cdf87aa 0xb245d28a30915f) (w 0x2a3a670c389174b 0xb417a4ce38e3a 0x313e62782d719cb 0x2dc2673c81907ad)) (q (w 0x1fda5b8c4a30942 0x1d9a0fac1f503f6 0x9f40f54ce98e42 0x1afc17a82f7005a) (w 0x882675c7490e8e 0x313c17b4ced83e2 0x154c5894c4f85ae 0x33be35e84e09627)))) (q (q (q (w 0x882678c1f91935 0x2aa2679c1b7036a 0x2aa6391857f095e 0xb6467ac4b1018d) (w 0x38e071812b19ef 0x33a267cc2d10609 0x15f44cd4cfb8dea 0x33fe392874699fb)) (q (w 0xda61b482491011 0x16e4404c1f90bc5 0x340e1fd84189a03 0x1b542a180f70991) (w 0x341e1fb874c9a0b 0x1322684c53f1511 0x15fc4cd4d0b81f2 0x1bf426f8d0d8b0a))) (q (q (w 0x216a687c4a91a12 0x34465038009001e 0x28aa1cac3950ea9 0x21544018a2b9476) (w 0x1ccc500485590ba 0x1cc2689c62d0c66 0x161426e4d158c66 0x346638c87349a2f)) (q (w 0x1bd43b6435786ae 0x292636d8a489a37 0x3476144828b0ea5 0x18b43f1887f0c89) (w 0x1be41fe84da9a3f 0x348e13386449a43 0x841eb8793103d 0x1dc45b6481f8782))))))) (q (q (q (q (q (q (w 0x18c631885c89a4b 0x2dd2693c77119f5 0x34a60df86370542 0x201268ac62d1a29) (w 0x98c39c42d385a6 0x34661a98d189a57 0x326a696c0410bc5 0x34b2697c28b050e)) (q (w 0x10ec1eb4d2d807e 0x34ce21e8d229a63 0x1a4a69ac37f0605 0x16e42e34d378cca) (w 0x108c210847e9a73 0xbec35f87468843 0x348c3f388828847 0x18bc3a84d3b8c5a))) (q (q (w 0x1b5421146338c66 0x34f636d89c88847 0x183469fc3fd0bdd 0x18b43184d418cca) (w 0x350e1c283b68c63 0x88a6a2c0310791 0x3c4264d47803e 0x34aa6a4c0090026)) (q (w 0x19943b64d2b84ce 0x34f636a8d3c9a97 0x35126a6c2110635 0x153c26e4d45837a) (w 0x35461c683ba9a9f 0x1f423f87a71061 0x1c743a9407d887e 0x132c2268548887f)))) (q (q (q (w 0x1e9e3358b6c88ff 0xdcc418c64f1515 0x1dc452e4d538daa 0xf2a6aac6d514bb) (w 0x22043214d578026 0x22343304d598fd6 0x183433285f0911b 0x350e1a98d429ab7)) (q (w 0x357615582b10fc9 0x357e334820f0be1 0x217a6b0c7711aa5 0x274c0098009001e) (w 0x139436085ee9ac7 0x139630683fd0cca 0x35961dd8b690449 0x137a272c6f909c9))) (q (q (w 0x2efc6594d678dfa 0x292436d82d901ce 0x35ae37e8af49ad3 0xffc25486f509c1) (w 0x35be40a83b69adb 0x1d5a6b8c811076d 0x2bf43abc7590d2e 0x14c44cd47598776)) (q (w 0x1c943a54d738a8a 0x33c461f87569aeb 0x1f140bc4d778dc6 0x35ee68684dc9af3) (w 0x28aa642c60d1909 0x1b9c6784a2b9436 0x35fe43682249afb 0x266a6c0ca3b0ea9))))) (q (q (q (q (w 0x11842f14d838e46 0x1b9c2dc85fb19e2 0x12a4690446183f2 0x18341fe841c99e3) (w 0x120c246899a9a43 0x31de5878c769b0b 0x1d125accb59195d 0xa946664d878e4a)) (q (w 0x33366a98cfb16da 0x33ee488855f1419 0x1b3c5db889503d5 0x2f146468c430642) (w 0x32360078d44912b 0x19943b186bb0be1 0x17ba6a9c60b0eea 0x199420587630d76))) (q (q (w 0x354e3ba860b1aa6 0x2e726c4c80310e9 0xeda5cec51d06c6 0x154c3f54bad975a) (w 0x1e7c3e945538aba 0x281c0098d109b17 0x363637187529a23 0x363e4e585871205)) (q (w 0x2d1e50d8a3b168d 0x1d5a6c8c77519a1 0x28ec18c4d93916a 0x7e46bf85e29b2b) (w 0x35fe2fd85b90dce 0x26526cbc76f1515 0xffc6ab4d998a2a 0x1b9c4044d5787ee)))) (q (q (q (w 0x203450d83049b37 0x28ae3718a2a9b3b 0x292242ac6e310a9 0xf7c20f4d9f8952) (w 0x368e5dc83bc9b43 0x136a6d2c3fd09b9 0x106a6d3c3f70b0a 0x28aa6d4cae307da)) (q (w 0xa841094a2b8716 0x10726d5c5f50bde 0x16fa6d6c05b0932 0x9c20b45bf8c72) (w 0xfb420b4daf883a 0x28ac40683ba9b63 0x7e45d74db38716 0x36de0fc8d649b6b))) (q (q (w 0x1062672cce505ed 0x36e603283df091e 0xf3259fc34d167d 0xfb420c4dbb8962) (w 0x1d426dec3cd008a 0x19ac5d34dbf8e2a 0x370e041816c9b83 0x3716326853f1469)) (q (w 0x371e15e809b0165 0x372607b8b7305ed 0x372e2af83910eb1 0x373637587750e0d) (w 0xeea6a8c2af1aa1 0x7f41814dcf9a5e 0xc1a6e8c6e7070e 0x7c41214dd383fe)))))) (q (q (q (q (q (w 0x375e2be84da9bab 0x3766332860d0bdd 0x17c26a0c6f51a81 0x1d3c2f785e98bd2) (w 0x10ac2a34ddb8dd6 0xf840f545478a9a 0x377623e859e8a9b 0xbda6efc08d016d)) (q (w 0x10542db4de181d6 0x15e46334de38e22 0x61415180a29bcb 0x28e217856f030e) (w 0x2a1a6f3c8051161 0x23c05a4a878efa 0x37ae3bb8b1e9bd3 0x132a6f6c46d0811))) (q (q (w 0x1bdc5e94def8d9a 0x16a62d285a89be3 0x2a1a6f9c77f0e85 0x191c3a14df58de2) (w 0x37e641c84c09bef 0x18f42eb4dfb90d2 0x31f60228c7c9bfb 0x1a526ffc6490bad)) (q (w 0x1b2c6f54e018c92 0x2886510859e9c07 0x381618b80450231 0x22c2703c4a91ad5) (w 0xc645bbc71516ee 0x1c2a704c51d06ce 0x1382705c6c90ef6 0x1dd43884e0d962e)))) (q (q (q (w 0x384602f83cc9c1f 0x1382709c61d1851 0x69408d4e158822 0x173c0f54e1780b2) (w 0xf8c2a645cf8062 0x38665df81ea8a9b 0x1b6c17b4e1b85f2 0x192c0f185d49c3b)) (q (w 0x37407488489c3f 0x17bc20585f09c43 0x38961d18c309c47 0x1c22713c5bd0ba9) (w 0x38ae3ba8e298c2e 0x38b630285bd0f19 0x1382717c6e10631 0x15342634e318952))) (q (q (w 0x38a63bd8e289c67 0x388a71ac1f10621 0x38de37686050b7a 0x1b2c3238a4f1c51) (w 0x38e625484c49c53 0x54271dcbbf0b9d 0xf842624e3d823e 0x390624a86949c7f)) (q (w 0xef2721cc3f0ea5 0x16d2695c3611a56 0x6e41814e45892a 0x1b342644e47836e) (w 0x392e1f184c49c93 0xcb44b44e4d8d9a 0x39463148e0e9c9f 0xbcc17b82d91a89))))) (q (q (q (q (w 0x1b3427389989ca7 0x395e33687689cab 0x131a72cc4950b59 0x397607a8e5b87c6) (w 0x267a72fc4970b5d 0x12542d7499f80d2 0xd8c2918b589cc3 0x39961fc85ee9cc7)) (q (w 0x399e37986650ec5 0x2e62734c4a915b5 0xf14164835d1122 0x21c5144b99878e) (w 0x39ae37c8d3e9453 0x45408b80730661 0x19ac2bb87689cdb 0x4c00483be9cdf))) (q (q (w 0x2bce57982e49ce3 0xb92739c3e10995 0x1be42704e7581aa 0x39e613e81e69cef) (w 0x2a1273dc0730231 0xf0c4044e7d8df2 0x16243b44809878e 0x150c3a54e7f8cd6)) (q (w 0x36bc6d84e818da6 0x3a163698cb69d07 0x396a743c5351c95 0x2b0a72dc0f10a86) (w 0x18c08a4e89865e 0x2e12746c0e91d17 0x21aa747c3c70782 0x188c3834c2b9856)))) (q (q (q (w 0x1dbc37586c91d23 0x3a561fe85f69d27 0x379274bc0690229 0x1e744354e99834e) (w 0x3a761fb84e09d37 0xbda74fc1a51695 0x188c6e64ea1865a 0x22443f682e49d47)) (q (w 0x3a9e29f8acc9d4b 0x1844754c6ed0e0d 0x3ab628484c09d57 0xf041e280d515e5) (w 0x3a9e3648ea695e7 0x132a757c6c9196d 0x1322758c4c9089a 0x36741db447f88fe))) (q (q (w 0x290e2c28a429d67 0x300a75ac2b70775 0xcb44a7896903f2 0x107a75bc6e7065e) (w 0x3aee1ef8eb9891a 0x300a750c6cf1d41 0x2cee1c4835d1676 0x2a3a715c6cb1c55)) (q (w 0x1e043884ebd8e2a 0x28c437488429d7f 0x23fc4ce8389020a 0xf141e1857b0ae6) (w 0x379c75e4ec18a9e 0x26dc3718de78e2a 0xf1c1e2854f1d82 0x18743834ec38592))))))))) (q (q (q (q (q (q (q (q (w 0x18147544ec58d96 0x7941f285d89d8f 0x1ddc37587069d93 0x3b3602f811a9d97) (w 0x302a202c40509b9 0x1dec3834ecf8dde 0x12bc0074ed18d92 0x2b8c27084dd08d2)) (q (w 0x3b4e02286ef083a 0x3b5637787810e0d 0x17d276bc6470ba9 0x6b42d84ed39da6) (w 0xe240ca81749db3 0x395672a8dcc9db7 0x3b7637686111831 0x1b343658c7d1b51))) (q (q (w 0x184420087070d5a 0x3af276fc6ed0006 0xe2c1824ee18a9e 0xbb42ea4ee38592) (w 0x3b9e19687109dcb 0x3a774c54f0b59 0x200c5be4eeb8922 0x188c7734eed90ea)) (q (w 0x17ec53a89a49ddf 0x1ffc4cc88731012 0x253c0fc8b8309ce 0x26dc196832f12d2) (w 0x1c4438386b50dd6 0xb92404c6c90dd2 0x3241724a758592 0x39ce36b8e729de3)))) (q (q (q (w 0x12a4684c6d31a11 0x1b4c0768bf69de7 0x107a77ac4a917ef 0x2bb277bc3ed0906) (w 0x13f42644aed8d7a 0x100420d4ef98a06 0x37de3688df69df7 0x1d1a77ec05f0229)) (q (w 0x69c7304eff8d7a 0x3c0624885ae9cc3 0x1062592c5011649 0x131a781c48b07ba) (w 0x3c1e0798f0587c2 0x33da784c4a914a9 0xaec10c4cf781be 0x3a785c2450482))) (q (q (w 0x1322584ca451612 0x12a473e4f0d895a 0x39c60078e709e1f 0x39c26c3c6471b0d) (w 0xa5c3484e71935a 0x3c4e0398c329e23 0x2c2278ac5710809 0x2c2602f83ff1e06)) (q (w 0x39ca781c5290a0d 0x16f42ec4f17895a 0x3c6e2bc85ae9e33 0x39c263dc6d118f5) (w 0x2e6278ec56b0ae2 0x26dc4d98f1f8e2a 0x237c1b38af29e43 0x14e429d89b31e47))))) (q (q (q (q (w 0x210c5934f258a12 0x1be474a4843820a 0x1e042d64b278c2a 0x3c9e02f84089d2b) (w 0x306420f84170dde 0x1b3c1968cd70c46 0x25a41648f249e53 0x14cc22689991e52)) (q (w 0x3ca62138e951e4b 0x164a792c4271e49 0x109c2db8ac1034e 0xcb43678deb0856) (w 0x3cae7948f250f02 0xadc4cc8b570765 0xcbc086894f1d4e 0x26cc2c986c91582))) (q (q (w 0xe241ad8ec31d82 0x6b447f88c111be 0x16dc0c681a7035e 0x3cac4b482c90f02) (w 0x10ac2138f291e4a 0x3c8a460c9af1302 0x23fa5abc5090a56 0x153c2b7875b0732)) (q (w 0x201c4598b570b5a 0x39c44db86e30e2a 0xb2432c86670cca 0x25a44cc89b3174e) (w 0x1b3c36686c90d96 0x26b4376860b0e0e 0x23fa3adc3c7078a 0x15bc403c9b71086)))) (q (q (q (w 0x153c1e283c30ada 0x15e42bb88069087 0xf141e188431ce2 0x393c78e899d0a9e) (w 0x373479048078dce 0x210e28486cd0a6a 0x210c1ad8af31331 0x1b9c4d781ad11be)) (q (w 0x26044b482c90a12 0x16b42da8eef0c46 0x23043ad89a9100e 0x26bc66a8981135e) (w 0x137a3adc9af0f02 0x3841df4807895e 0x23063118c189087 0x1c323adc4950eb5))) (q (q (w 0xd7439c4af38c26 0x393e1ae82e296af 0x364a738cb0f0bc5 0x12c473e4d939006) (w 0x1bbc7698daa9d4f 0x210a760c61107fa 0x16f4760484381e2 0x230637788c09d87)) (q (w 0x1b8c38a85151731 0x37343bd89b71366 0x1d6c4d089810e0e 0x3b4e3718f1e9733) (w 0x1fea78ec775136e 0x23fc2fd8eb711ae 0xf041978adb129e 0x3b4c4db8d411352)))))) (q (q (q (q (q (w 0x269435786ad06ba 0x145478e87110d96 0x1b244d9875b1342 0x23044b486ef1732) (w 0x2b3247fc6231302 0x1a9c284879d1de2 0x1b8c38a835d1e3a 0x37343bd89b71366)) (q (w 0x23fc4cc86cd19a2 0xf1446089690592 0x23fe3118981078e 0xf1c1e285591bcd) (w 0xb24374875b1342 0x39544db4b999302 0x188c3ad89a11732 0x260a5ccc8ff133a))) (q (q (w 0x1ae47398de780e6 0xcb407981190d6e 0x1b3c27389991832 0x1d6c4d08b9912d2) (w 0x2e6647f899d0c46 0x1c1c40486ed1351 0x188c3ad89a11302 0x1dec36488ff133a)) (q (w 0x2b323adcb991366 0x2da404c6cd01da 0x2aea47fc4930106 0x120c349498186ea) (w 0x2e663b88ccc9353 0xeda666c5bd0ba5 0x3ade1bf8e558336 0x137402f84690831)))) (q (q (q (w 0x1d6e3ad89ae9da7 0x39f2778c4af1cf9 0x65c1db4f1d8d82 0x3c861938c289e3f) (w 0x174a791c665144d 0x1abc36085d91cf2 0x3ca624a841e9e4b 0x1d6c795c327135d)) (q (w 0x3c5e0708f169e5b 0x3cb44d786f11851 0x6b408b4c298eb6 0x30a630c8c289e5f) (w 0x1d0a798c6fd0635 0x1b4439086470ee2 0x1b243b7870a9e67 0x3cde3118bf09e6b))) (q (q (w 0x1d6c37884e71332 0x1b243bd87089e73 0x3cac79c89ae9e77 0x11a42c74f2b8eb6) (w 0xffc20c817d0ebe 0x12bc02f8ecd151a 0x1844744889b042e 0x1c34385829d061e)) (q (w 0x381c421430f8dfa 0x1d6c36684a90996 0x210e795899d135e 0x237c43485171bf1) (w 0xefc06480e91d1e 0xb5416e811912d2 0x13846b5889b0822 0x1d6c37e83c1078a))))) (q (q (q (q (w 0x10464a785f91e5a 0x1b1458b830f0629 0x1c3462b8e890822 0x3cb43ad86fd0b2a) (w 0x26744d78c29134a 0xc3e42189991e56 0x3242cf8a730981 0x46c08c8479031a)) (q (w 0x18a40398515083e 0x39f444d89b30a9e 0x1abc35886c909be 0x26bc4218999061e) (w 0x3cac4ce86fd1e5a 0xc3e3ad83c1078a 0x1bc4208c7810e15 0x1d6c193830f1342))) (q (q (w 0x6b46f1811a9087 0x1304284852311be 0x37d44d983c1078a 0x253a1e2c75b064e) (w 0x17e44d28e8f0c4a 0x45c0d688de934b 0xc9c1e280c901aa 0x269443488390eb6)) (q (w 0x30a418789a10e02 0x1b344cc86cf12d2 0x1cc52843c59086 0xc9c1e28ebe8e03) (w 0xc3e18789a10eb6 0xc5a1e2c073083d 0x1b6c17c48438416 0xc3c4d7486981e6)))) (q (q (q (w 0x9c0178118861f 0x1140238e0c91bf 0x10ac2c749998dfa 0x5f41f6875f134b) (w 0x46c7908cd30e22 0x137c207840d07ee 0xb742588c4b062a 0x29ce19388df0de2)) (q (w 0x109c3af817d0b1d 0x2c5c6de870b062a 0x1abc36284a9095e 0x2a34766861d0826) (w 0xefc5658d6b07fe 0xc3c49188df14e6 0x1d6c4d783270de2 0xc3c79c899c861f))) (q (q (w 0x26843ad89af064e 0x1d6c4d7832719aa 0x1bc41938bf0861f 0x104e3128bf0877f) (w 0x18747904a738de2 0xbe26dec6f11853 0x378e36c81df01be 0x4626fcc0730235)) (q (w 0x15dc3d34de79bce 0x381e13d81e68f4f 0x4ce2598133018d 0x1062747c35d076d) (w 0x113c1f6406580ca 0x3702795c4171b5e 0x37063bc8427090e 0x3c004801310a1))))))) (q (q (q (q (q (q (w 0x3bc4284f2d938a 0x101c6dd4f3981be 0x36ee37c84dd09be 0x3cf606e80e910a1) (w 0x3cea614c6fd1851 0x11bc7934f3f8dda 0xfb2793c417083e 0x10927a0c02f0986)) (q (w 0x2e327a1c44509e2 0x1bcc2fb4f458df6 0xc40f34f478cca 0x17543c682791e93) (w 0x191c55d87430d76 0xa541204f4b8ef6 0xa3c1004f4d848a 0x29b2100c5df0bc6))) (q (q (w 0xdbc6ba4f4f864a 0x35c3c94d7584ba 0xd0c09f4f51819e 0x3bae2408eea827f) (w 0x9726f8c39f1be1 0x1d0c1408f53867a 0x1e4c7a14f558e8e 0x1cd41728733003e)) (q (w 0x24841724f5785c6 0x1bd42578dd69243 0x4fe09f81849baf 0x3d66217858919d2) (w 0x2d3638a83671699 0x1ce2544c5331511 0x2b9c1b282e304d6 0x6e4727426b943e)))) (q (q (q (w 0x1b3c5c54e4f836a 0x6ce378893b0366 0x24641ae8b9f1c9d 0x247419381b3173f) (w 0x6dc0cb8391172e 0x23527adc74f0372 0x6cc0cf891916be 0x6d40dc8327022e)) (q (w 0x137c24e88048367 0x153c2ac892b0dde 0x2df41c587fb16de 0x6dc0d9891d0dc6) (w 0x1c543a781bb0372 0x250a0d9cf5b11ea 0x3240d98f5b8ef6 0x6cc3ba89468367))) (q (q (w 0x6cc3c0892e8367 0x3d6e7278f5a8367 0x8ea7aec6f11c15 0x1b3c3854f5f84e6) (w 0x10427b0c3210de2 0x104619086f10d9e 0x1b3c7b1c6230e19 0x202a7b2c3210de2)) (q (w 0x3d9449f4f679ad6 0x3dae10483169ed3 0x336618e80ef19b1 0x9127b6c2d51bcd) (w 0x6441db4f6f80e6 0x31561078c549ee3 0x3dce24d81af0169 0x2a2a6a0c5bd1a81))))) (q (q (q (q (w 0x1df454e4f758c9a 0x3de636282f89eef 0x251a5e3c1e3178d 0x6e40db8b7d163e) (w 0x19943798bd2963f 0x3df6777893e9ef7 0x24fa69fc5bd1a7d 0x1d4a7becf7d0ef6)) (q (w 0x1bbc60b4f7f8ffa 0x1e045604c17865a 0x3e0e0288a969f03 0x21a27c2c32d19a9) (w 0x1d427c3cbf10d72 0x2e4a7c4c7150ab2 0x3da448e81b9036e 0x15647be89430e2a))) (q (q (w 0x3e1449788c11256 0x188c1968bf09727 0x2e4e5c989470dd6 0x24ac5c984e7124d) (w 0x24fc7c2892f1182 0x35a62568d689727 0x2e4c48c8ae71c9d 0x2e4c72789189ed3)) (q (w 0x3e1635685f09efb 0x3a8a4d4c66b1351 0x251c49f8f8b8d9a 0x249c5c989191706) (w 0x6dc7b487fb123a 0x3e34193893e9f1b 0x3e3e07081189f1b 0x3e462e9844b083d)))) (q (q (q (w 0x3e4e376860b17e1 0x1c343788b831239 0x6dc75189470c46 0x3da43fd8b931232) (w 0x249c49f86cd1f1a 0x3e565c189469f1b 0x2e4c48c81b70dd6 0x24bc3bb8c4c9f2f)) (q (w 0x1fb4448871309ce 0x393c47a894706fe 0x6dc6018b831702 0x2e4c48c81bb0372) (w 0x3e5e7cb8f8d093e 0x376a7ccc4e7125d 0x1e747be4f9b8cca 0x3e5e7cb893e9efb))) (q (q (w 0x3da67cb8f690ff5 0x247449f83271539 0x1e047cc4f699ed2 0x3da67b48f8d127e) (w 0x3e3637883250e19 0xb8a583c34d160d 0x1e747238cf30762 0x2e0a1d8c8030fb6)) (q (w 0x1c8440289470ff6 0x6ec0dc81b70e26 0x2462679cb931232 0x37d2723cb931eb6) (w 0x14f43a34df5864e 0x3541a688d51eb7 0x6d40dc82e705c6 0x31327cbcb931232)))))) (q (q (q (q (q (w 0x251c1bf88f50dd6 0x286c5c18b811806 0x24746798f970fda 0x139c497877d1bea) (w 0x2e4c48c849f036e 0x3da44a1893f0d92 0x1d1c2a188d4989b 0x2b9c171834d06b6)) (q (w 0x24744a38b7d0ff6 0x6dc35986f10dd6 0x2e4c48c81b50372 0x250c62689270da6) (w 0x249c36987071ed2 0x33ce7b48943189a 0x3c82612c0c91849 0x2a0c3fd4f218de2))) (q (q (w 0x6d40dc81b716fa 0x2472541cb931232 0x251c0d98a83077e 0x3da44a18cf30ede) (w 0x21d20d9cc4d124e 0xc9c7054a838f3a 0x1bc47b4894319e7 0x3e6630e81b29f2f)) (q (w 0xec27cec6290365 0x2e4c48c81b50372 0x6cc7cb891d0bf2 0x3e521d8cf9d122a) (w 0xb8c3f68a1b1d46 0x6dc35e8745069a 0x24743bd86d30372 0x249c7b489431f2e)))) (q (q (q (w 0x21ac2e4863d189a 0x17e40da81bb0762 0x24565c989190366 0x1bfc0868f59128d) (w 0x2e4c48c8b1f1706 0x23d404f81b70ef6 0x3c50d8307020a 0x14b4173880b0fda)) (q (w 0x32407880e10a7e 0x24545fb8def098a 0xec443585cb07a2 0x6d449d81b9036e) (w 0x313449386d30376 0x3da44a18f97123a 0x2e4c48c81b30bf2 0x6cc7cc89328367))) (q (q (w 0x14d477f8cb68367 0x11a42db41bb8da6 0x1bfe1c883b68763 0x31520d9c1b3127d) (w 0x1ab46ed480b8df6 0x1dd430586650e12 0x24ce7be88aa922b 0x1b844a38915127d)) (q (w 0x6cc36e86e5126e 0x1ba448e893f064e 0x182c7cd41b38366 0x24ee5c98b9e926f) (w 0xe2448e83270e21 0xdfc3b3858711ea 0x6cc49586ef1276 0x24ee36489430d56))))) (q (q (q (q (w 0x1abc0d98ca11255 0x65c56d88f4963f 0x24ac58f892f1276 0x188c3ba86af0366) (w 0x390450b85b691eb 0x18f449784951277 0x32bc39985090a2a 0x2b9c3ce880f1156)) (q (w 0xd7436689271c9e 0x1c543118b931232 0x1b244a188f5128e 0x14544998734942f) (w 0x1c5450b8781125e 0x250c1ae88f5128e 0x246436686c9124e 0x1bbc74848f59726))) (q (q (w 0x24ce47a81b31256 0x285e38a88ab0e69 0x251c3ce835d0a2a 0x1dd47238943125e) (w 0x2464499877b0f02 0x3947b349339726 0x32bc2848acd1c96 0x2d7c48e88ab11aa)) (q (w 0x393c38a87990f3a 0x250c497894706ba 0x6dc3bd87810eea 0x12a447a81b50372) (w 0x6cc4958933124e 0x33420dacb931232 0x24cc49381b50c46 0x226a0d9c1b31256)))) (q (q (q (w 0x19d20dac6af0d62 0x6de346869508d6 0x14f40dcc1ad1555 0x235632787489137) (w 0x23d632684910d29 0x24660d7849b0b69 0x16ea0d9c1b3127d 0x11347a043c7878e)) (q (w 0x24763648d968b77 0x3dea493c6cd1599 0x3cc79c492b8ee2 0x24ce3758f34925f) (w 0x354a48ac6f31229 0x1bb4711493f8de6 0x251e36b8e3e9287 0x38c2566c6d11b0d))) (q (q (w 0x1dec7144b1f8dfa 0x2e7e36d8d0a9727 0x3cfa539c32314e5 0x18b47a14c4d8c22) (w 0x32de1948de298ab 0x268a668c32d1f0d 0x64445749a38dd2 0x1ca63908728915f)) (q (w 0x3832685c0111ad1 0x6546a84d538dfa 0x35a62188dc09aa3 0x227a687c6d31a1d) (w 0xc56a489f8ef2 0x2e760cd8b9c95ab 0x33aa6c3c6db1b91 0x65c6e54ceb8daa)))))))) (q (q (q (q (q (q (q (w 0x37063658f4a9b2f 0x35da66fc0d319bd 0x1bcc6a54d778bf6 0x225619088949a97) (w 0x16362c6842f0b21 0x16462f986b50bed 0x32da2f9c6eb1c55 0x17ec6be45f785b2)) (q (w 0x35f63708f88996f 0x3702030c06115a9 0x1bd45cc4ad58c2e 0x225637888949733) (w 0x370620d802f1b51 0x37264b080711199 0x372e28585130849 0x26025c2c5b91709))) (q (q (w 0x4c64649818a7a 0x3dc2668ad6991b 0x1fda6edc6d30a86 0xa2419980bb1a5a) (w 0xc1c11082e705c6 0x200c3ed879d1702 0x6cc0fc86e70592 0x88413182e28fef)) (q (w 0xb243ed879d0fee 0x362c110426383f2 0x1b9c2fd8d2f0522 0x1e423fbccb703f2) (w 0xc1c0108d2d0176 0x218c50d82e70b96 0xb243ea87d315ce 0x1b9c2dc82ff0eb6)))) (q (q (q (w 0x6cc0fc85fb039a 0x98c00c82e69a5f 0xbfc3ad82c90f3a 0x1c5c25186a684c7) (w 0x1104691879107ae 0x172c2e48c390036 0x88401c826310d6 0x207443f8d2f0446)) (q (w 0xbfc3ad87e50f1e 0x7e42fd85e308c2 0xb243fb85b90dce 0x6cc65b862f039a) (w 0x1c7c25386a68947 0xf5c5b886a6894f 0x20a468f881b0e32 0x339a3fbc1b30882))) (q (q (w 0x129c35387850942 0x99c25187f70e3e 0x21ac2e585c90882 0x118417f875b04c6) (w 0xe41108cb70c5e 0x7e42fd85e30446 0x98e0d985b90dce 0x2db2230c1d305cd)) (q (w 0xc9438444a78ee6 0xb0434a46a78de2 0x68c0a047098c9e 0x7ac0b5816d000a) (w 0x14c456b4141986e 0x16fc363471f8e46 0x31fc71d88688fef 0x3cc38586b70d72))))) (q (q (q (q (w 0x125c2db481b865a 0x1a9e31286a696e3 0x30de1738e9b0b95 0x27da5bfcb7f0bc1) (w 0x27ac6a44ce78dca 0x193c1b987489a47 0x35262b989189a5f 0x902194c3291bc1)) (q (w 0x3ea6c5c05d0412 0xc1a6f0c00b0006 0x3626f1c0ff05a2 0x3660d987850f56) (w 0x21a2706c0df022d 0x386607986db1c32 0x388e2af855b13b1 0x388c48285591225))) (q (q (w 0x264c37489d49c47 0x1aa419188429c53 0xb245ad4e2b8d62 0xec61d885b096b7) (w 0x1cd271dc76f16d9 0x36741da4e3f86c2 0x36761c586e30592 0x5a4151827f1ea5)) (q (w 0x61e0c38aa702ce 0xc14181803f0211 0xa8e02684dc8213 0x2f0a723c04709b9) (w 0xc025e1c6f907fa 0x192727c399020a 0x15843a8406587c6 0x208c1fa45618e36)))) (q (q (q (w 0x3b463778ed08e37 0x30f252cc1b314b1 0x6cc6294c3d8366 0x24960d9892498a7) (w 0x30e20fac1b303e9 0x6cc3c24c398366 0x60d980008f0b 0x1e4a3c4c1b30f11)) (q (w 0x6cc3c547938366 0x1e460d987908f17 0x1f9a3f2c1b30fc9 0x6cc3f047e78366) (w 0x1e3e0d9878e8fc3 0x9223eec1b30fb9 0x6cc55f42498366 0x35760d98d5c957f))) (q (q (w 0x207a1b4c1b306d1 0x6cc69d481f8366 0x24860d989209a77 0x3d4277fc1b31ead) (w 0x1a6c5e441b38366 0x3cd63778e0a9793 0x3ce602e82090485 0x1c3479fc6ed1319)) (q (w 0x250c4fc4f419f1a 0x3d0e7a086ad0d92 0x1a9a7a5c77b1391 0x3a44d846a78ef6) (w 0x46c0d88f5181ba 0x65c5d04f538232 0x3d5e1c8855f1792 0x362c12282c31ea5)))))) (q (q (q (q (q (w 0x714313859502de 0x7c431382409ea7 0x7147a989931706 0xe441db880d1436) (w 0x14246ba4f53832e 0x70c08a859f0362 0x191c46685d508fa 0x1b4421282c30576)) (q (w 0x189c4f6865b047e 0x1f4412f81d10406 0x1e2c3c887930fc2 0x2ec08081f1051e) (w 0x3d4c5748a2b1706 0x5bc4ff8a0900e6 0xc643ab862f0b2a 0x157c3aa871d1626))) (q (q (w 0x7c0e2821b0192 0x204c42c880d1436 0x65c1c88f57076e 0x1f441014d75861e) (w 0xec0bb4f538f22 0x6cc0938f5982ea 0x35d453382e29ecf 0x35c41c8855f1792)) (q (w 0x163a533c391032e 0x181c69f4d7189f2 0x355c28080c69a7f 0x137c2708d6b0796) (w 0x1b0c0e186c107ca 0x186432385d50bae 0x34fc4fb8c530872 0x1bf436889ff0cb2)))) (q (q (q (w 0x1b0430c8a149aeb 0x3da627389c71ce6 0x28ac05d81010bb5 0x3da44ea8d751326) (w 0x7340e38a0913da 0x18bc5e4830f12c2 0x1c7458983190eae 0x3241c8855f0eaa)) (q (w 0x7c0e2880d1436 0xedc4078ae705c6 0x157c5e4819714ce 0x3e32533cf570722) (w 0x2fec6694d758c52 0x268c5c189d703f2 0x27e430b8f21132a 0x1d5c32c8bc91c6e))) (q (q (w 0x1f927b4c55f0722 0x4041478f7b8f22 0x157c5158b830176 0x26527beca1b0c5e) (w 0x7344b18f7d14e6 0x1d5c7b489ef03a2 0x286c00f855f0722 0x3e1e1978e7a9ed3)) (q (w 0x3e2606481cd12c6 0x26544b181c71ef9 0x27bc3658dbd1d12 0x139c4eb86ef1f12) (w 0xe443ab8f691392 0x3b427b4c01f0abe 0x25644aa8f7d8c3a 0x3e563bd8a6c9f13))))) (q (q (q (q (w 0x3e267c48f97865e 0x13a4300882b1095 0x2ec05e81749f33 0x49c3d887aa817b) (w 0x13647c447b181b6 0x1e140e881c7007a 0x1c7431786990f1e 0xa4c05e801f0eaa)) (q (w 0xe443ab819702f2 0x11f404a4f9b8abe 0xf43c587a91052 0x3e6c42284e909b2) (w 0x11943d8814b0b3e 0x1a640ba81790526 0x2f450c801f0c5e 0x2c4c3e08f69032e))) (q (q (w 0xc643aa871d0eae 0x80201ec3910abe 0x19840e881c70c02 0x256444862f0fc2) (w 0x8060ea85fd0449 0x171a2fec8770f8e 0x17f434cc1cd0bfe 0x91c32e828b051e)) (q (w 0x10f423e8057012a 0x18bc22f8d311052 0x25643b88190f42 0x52c414846502ed) (w 0x1f4404a859f0a36 0x135c081878b0f22 0x1d5c3178bc91346 0x1d5438e869d1626)))) (q (q (q (w 0x65c05e87ab01b6 0x13a400f83910abe 0x1a641004095908a 0x806123865d0516) (w 0x7440e38f991a59 0x20ac10087e10cc2 0x211c42588250f92 0x1f8c21e843b09d2)) (q (w 0x1ec40a5859f08be 0xfc01b803b02ee 0x25440b87850206 0x7c34e862f007a) (w 0x286c0cb80bd161e 0x1c743ab8b130f82 0xee1c8855f0eaa 0xf60e881c71f11))) (q (q (w 0xa4c100803702f1 0x1f2c4158249051e 0x18bc7ac81270f66 0xa3c02b8200806f) (w 0x1f843e6887b0f46 0xdc3c587910f12 0x157c21e847d007a 0x1edc7b340378c5e)) (q (w 0x167c22f8037084a 0x139c25e84bf01aa 0x1a743178f690076 0x2c4c3aa871d003e) (w 0x1f0405e87570632 0xc3c1c8855f032e 0x204c43187d710b2 0xedc406880f1022))))))) (q (q (q (q (q (q (w 0x299c7ab8391032e 0x157c5e48197180a 0x184c7c640378722 0x734602403b9c56) (w 0x82c593403d92c2 0x264c69f89ed007a 0x3d0201ec9d513ee 0x184c4a186ad065e)) (q (w 0x167c1548bb4812b 0x195c40a88590772 0x1cd421588ab1152 0x145426f8c430b1e) (w 0x1abc3648bd907ee 0x3d3c7448dc11e86 0x1cc08c86291b7a 0x274419284131382))) (q (q (w 0x1a5c2ca8095131a 0x1b8436f86e3007a 0x1d5c32c80370dba 0xe440cb855f1792) (w 0x27a204ac74f02de 0x256c4c681cd1b7a 0x273c0e68954817b 0x184478e8942824f)) (q (w 0x301405e8e37024e 0x1b7c371803d012a 0x196401b86dd0dc2 0x157c1c887571792) (w 0x18a47b74037832e 0x25633a868e807b 0xdc05ecd6f1169 0x1a3a01bc1970722)))) (q (q (q (w 0x1e820bbc27d04e2 0x1e443e642018f0a 0x1bac71d41d583aa 0xa4e36486a68493) (w 0x27ea212c61f1e41 0x178221dc6eb0dda 0x119658783070d46 0x19741cb8f7f1701)) (q (w 0x12c46b3439783fa 0x1a660e682e68bfb 0x3252353c6bf165d 0x7c0ea47a1863e) (w 0x25fa0eac2e305ca 0x1cd4350871505ca 0x92c12a83788f47 0x1ec618e8bb68f53))) (q (q (w 0x1be410684070be9 0x36605d80d88f67 0xc543dbc2051721 0x1f1e19286f10622) (w 0x1ede18887b71711 0x2b9c29180d517c5 0xc7c64847c9943e 0x2a6450747cb81de)) (q (w 0x39d23e6c389060a 0x1bec42147d186b6 0xf8c07884c68fc7 0x20a441083f4902f) (w 0x20660fc8b8087eb 0x18d41f086d70ba5 0x158c62948218c72 0x384a2b1c7530632))))) (q (q (q (q (w 0x1874388482b8dde 0xe4c13684a29087 0x1b7c164881905c6 0x1f4c5878a1b15ce) (w 0x7343ea88630b92 0x17221c9c5fb0b72 0x292470c48479856 0x21de1c982209097)) (q (w 0x1c6a444c6f30ec9 0x3a04476471b8f26 0x7142ea4a679406 0x17547a485d2964f) (w 0x18e431a8251165f 0x2ed607081169723 0x250c1158c7513c1 0x18e431b86130be2))) (q (q (w 0x1a2a5f1c9ff0dda 0x250c4f087810936 0x27fc5f182c50c16 0x18d412b863704a2) (w 0x65c6d94be38c72 0xf2a615c559020a 0xf2a060c02f0182 0x6ac08a80e901ba)) (q (w 0xd6c1ae8a669923 0x299e31a863b069a 0x9a6134826d0b91 0x9b637586c914c9) (w 0x29964ff832f1c1d 0x32561a783590fcd 0xdf2696ca7f0769 0x47417b873f02be)))) (q (q (q (w 0x33440798a55046a 0x1b34388825b04a2 0xcbc5f886b90d6e 0x3af42b28efe846b) (w 0xb244d6862b0e2a 0x18ac3bd8a028c57 0x41c51d8ae7143e 0x3674406880f01fe)) (q (w 0x8d44bc8a67076a 0x3e344e989910716 0x1c4415486cd19a6 0x6cc62a4235865e) (w 0x32bc0ff865b0367 0x1d4c54782e50e66 0x28ec5738a1f1702 0xed4406880f1436))) (q (q (w 0x1c5436f838b0592 0x1ac418b462b86ba 0xcbc3788f8d14cf 0x34c63158a0298ab) (w 0xbd417c80eb06f9 0x35be3c089e086fb 0x281c11a89c509ce 0x1bbc4e9871114ca)) (q (w 0x27fc19586cf0e1a 0x26443bd8d309b3b 0x8d462a8711138a 0x27d415489ad065e) (w 0x27fc5328a0717c6 0x32ca11acd9d12f2 0x274c27389c501e6 0x1adc35c86ef13c2)))))) (q (q (q (q (q (w 0x24f4388870d0f02 0x1e340188b9104a2 0x1b2c31c86350baa 0x24f63658b91065a) (w 0x17ec0fc81cd10ed 0x21dc196897890ef 0x27d44af893d13d6 0x31fa4d6c2a917c6)) (q (w 0x139c4e28cd10a9a 0x1adc37789e113a6 0x26b4388870d0f02 0x27ac43b89790d9e) (w 0x2f8c4fa82a9127a 0x10722a6c95f04a2 0x299c386493d80de 0x15344c883270de2))) (q (q (w 0x1e4c411454d846a 0x15344ff43f387e6 0x1e4e1f7893c8a9b 0x15a3c4c7890f59) (w 0x126434540578402 0x281c4ff87750403 0x94411a82c50a9a 0x8d631a82570c6e)) (q (w 0x8d42a6c62313fd 0x1aa435c82f4846b 0x208e02684088f5b 0x8b6022822d042d) (w 0x85c10a804d163d 0x27ae02684e0935b 0x274c2738cd11389 0x2996367870d0dde)))) (q (q (q (w 0x8ac117871113fd 0x299e4ff8781046a 0x8a45338a6513c1 0x27fc11a822f0456) (w 0x280c48e8a068453 0xeec1a6835d0716 0x27fc1548635077a 0x23b40cf8c5a923b)) (q (w 0x86411589c50fa2 0x203c57382ff04ae 0x27d43738c03121a 0xb244068a1b17c6) (w 0x8a44bc823503e2 0x2df450386eb17e2 0x27fc0f8880d1436 0xb2411a822b045e))) (q (q (w 0x316a476c22912f2 0x864476891d031a 0x8ac5f1825705fe 0x8a61148979046a) (w 0xeba476c18d0235 0x2f6426f875f02fa 0x96c7c6811b0d5e 0x8bc12b8be3045a)) (q (w 0x264437882350456 0x46212dc9ff0452 0x2fc412b822d1b82 0x96c204822b0de2) (w 0x10942188be30412 0x8a44c88235045e 0x8bc4ff871113fe 0x2432114c2350456))))) (q (q (q (q (w 0x281c4f080371c2e 0x85c16287750f02 0xc9c79d8a0306ba 0x8a410a86f104a2) (w 0x27fc5f1823504ae 0x8542a683270e22 0x2f8c11a82570452 0xc84560422d93fe)) (q (w 0x18ec16a86c7096a 0x1b3c10a86f10c72 0x2c4ff822d12f2 0x8d412b8229042e) (w 0x8be25b843517c6 0xc8411786870e19 0x1bc411689790d9e 0x8d412b8229042a))) (q (q (w 0xefa116c9ff17c6 0x8a410a89ff0d0e 0x27145f1823504ae 0x1bc4383422f845a) (w 0x8d412b8229042a 0x8b44e286cd17c6 0x27fc311822f13fe 0x2e3c4368c9a8453)) (q (w 0x18dc114868c845b 0x1bbc386422f8c6a 0x9463bd822e846b 0x304212bc775045d) (w 0x3a8423f8e1902be 0x3cc4108a4914aa 0x1c344e286b70d72 0x1b3c11a89d309ce)))) (q (q (q (w 0x96e2ca8251086a 0x257c17181c50479 0x22d40f881f90f3a 0x8a475e82c916b6) (w 0x2adc4c843af86ba 0x8d44e98559075e 0x250c4fa82511406 0x95c50386390c6e)) (q (w 0x167a11ac25b12f2 0x137c465854f033a 0x216427389d30932 0x271428a8caf1152) (w 0x8d435486af0d9a 0x18dc114868f08f2 0x944501835d0c6a 0x96c4bc8257140e))) (q (q (w 0x2d6c3ba8a068453 0x26444af897903f2 0x8a4193832f065a 0x18e431b894313ea) (w 0x35bc1288a03045e 0x14346294229845e 0x37bc0768548845f 0x188c1144235898a)) (q (w 0x94662d82168453 0xb8a12bc34d0769 0xe2c6db425b839a 0x10c616582e2875f) (w 0x10d62ae865b0ea1 0x178a286c78f10fd 0xf542e5454d83ea 0xe1421f4635839e)))))))))) (q (q (q (q (q (q (w 0x1f840fb878a887f 0xe3c1c287e48c6f 0x18ee06e8bde8c73 0x2b72013c027098d) (w 0x1a742f0468d80b2 0x21b6083878a9043 0x232e1da821d1701 0xa3614682910bc1)) (q (w 0x1eba148c0f10231 0x3a7a000c1090002 0x11ec55f410981da 0xb745f347af9aa2) (w 0x24760ce8eb4921b 0x17524afc04b0309 0x35c3c549798da2 0x8a611489fe9323))) (q (q (w 0x26024e2c6410e65 0xd6c17449818efe 0x74417449d3839a 0xd844e249e186b2) (w 0x27d63bf8aaa938b 0x214a4ffc2cf0fc9 0x186434a4a0380be 0xc7c57d4a078c8e)) (q (w 0xc7c58e4a6581d6 0x2ade3908df694cf 0x17d2560c2291931 0x646a34afb8422) (w 0x2e4616a8a66963f 0x1f825f1c60d1e8d 0x1c741ca42ad855a 0x125430c8416872b)))) (q (q (q (w 0xb240e385da98ab 0x6541d945db839a 0x326e37b831a9933 0x147e28f850f1051) (w 0x175a156c2b30559 0x88a159c6470c32 0x1f84156828700ae 0x10c202bc30f0f16)) (q (w 0xe343f042ad86aa 0x15c11043558706 0xeca02bc30f03ea 0x1a8439841498292) (w 0x32ce0d388d28863 0x381a5f7cbef018d 0xd641da40298052 0x222633288889a63))) (q (q (w 0x1a2a2f2c1f90bc9 0x19cc2534d4788de 0x180c2e94d518de6 0x33e607f8cf89adf) (w 0x79a6cec01b0445 0x5341db46558caa 0x16f46b7414f829e 0x976114825c9adf)) (q (w 0x2cb204cc2290131 0x8a41b74b2d8452 0x2dce1148b7286df 0x2b925d3c229174d) (w 0x8a41cf4ae58452 0x2dd61148b74873f 0x32c25c5c2291715 0x8a46564cb18452))))) (q (q (q (q (w 0x2e261148b88995b 0x3a004c2290011 0x8a4009400f8452 0x2e661148b988027) (w 0x355a6c3c2291b0d 0x8a45844d578452 0x36ce1148f549613 0x37c26dbc2291d81)) (q (w 0x8a47614df18452 0x383e1148eea9c0f 0x32320c3c229030d 0x8a43e34c8d8452) (w 0x8a611487b68f8f 0x1ede38c82cf1121 0x1f92448c0091125 0x4c43c4e19870e))) (q (q (w 0x4c4294e2b8012 0x120470780091c77 0x3442760c48b1d03 0x2212761c48b0902) (w 0x3bae0048013001e 0x3bfe03986271e51 0x125479485bb0b59 0x3c4484f3b8c4e)) (q (w 0x192c2eb48918026 0x1d9a7a0c61b03b6 0x1bdc1d38a6f0d7e 0x2400988488d7f) (w 0x395e1d48e569e87 0x16e42e44f4796ea 0xea61d4825c9eab 0x3d5e35c82d718b1)))) (q (q (q (w 0x4fe04f813f0311 0xb8a551c6a91545 0x182478c4f598d42 0x240078e3a8c13) (w 0x75413083b49c77 0xd643f241d585c6 0xd8c46c4261869e 0x3d9e0d68c109e33)) (q (w 0xbe27accf590e69 0x172a7b4c1c1037a 0x32cc47345cb8b72 0x69445b4cb39606) (w 0x6ac45c4f6f833e 0x23627b7cf6f11a6 0x3d1c6aa4ae195c2 0x189c1214d558ee2))) (q (q (w 0x8245334f478586 0x374074888a94cf 0xaec15f825c9f13 0x1b640ef87b09f33) (w 0xe8c1ce825c8f63 0x1cc79d8e7a9f37 0x3e7e16489a29f3b 0x1024236846f0ec5)) (q (w 0x8a61cf82289f43 0x1a427d1c29b16e9 0xdb45ba8f990cda 0x19343a187450892) (w 0x523a2c6d50e42 0x3e660048013001e 0x247a0c3c12b030d 0x2c760e081bf163a)))))) (q (w 0xb8a27bc71709ed 0x1f8a7d2c35903a2 0x6bc45b4fa785ba 0x3c7a14fa9835a) (w 0x38aa7d5cc651e87 0x145c4794e2b801e 0x1f8c36189aa9f5b 0xfaf8c2a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421969742839352174943318742096617521856516),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(19,990909025943101573),(20,98967322140813),(27,572010483016966175),(29,136904701305001),(30,1121497474097553572),(43,402911936814960922834865905627892243546116),(48,8523422683936004055175),(50,959381083127947397),(62,2988723844902211919876),(74,628944875140655635248625090734),(76,4422080338314117699579800034803847),(81,68010157747890537750462598),(94,210560637960224),(96,7342691439533838475398),(108,19949194611138482535448580),(113,968373436358566035),(132,117108659953809),(147,8412679160296561352741),(153,986386185466314899),(159,549711271537550549223010877575),(160,310374907631947240924395466014091417723028),(164,96716353181625850207100949),(167,1441203012210237461),(187,1071984268623061157),(195,549711874340253389903805710483),(217,2211017883516157902312198535028742),(218,9039940542241825022120),(219,77380624464302782478155950),(220,140752589652125),(221,9445872500154369015956),(234,435612606965043339685143058709363996901382),(243,810742502202318980),(244,1026919682631073957),(245,1026915284316102788),(246,1026919682362613892),(247,1026919682631049348),(250,2150190453584585897409895756611588),(256,1153052362330144913),(257,10847144907794660253702),(265,819750800968704134),(266,1035927981531660455),(267,1035923583082487942),(268,1035927981531652230),(276,9408668240540165546146),(278,2393596711475411687838498813190182),(279,21104030009139818081447655068085469228),(282,5111783788012525185950839473799364),(292,1148557009912447198),(296,8486331031906617188512),(299,175934544527408),(301,11363649245956354228265),(302,102266259734690),(304,1819512527668027438),(305,59488956659663841706005026728650768388),(308,13134550210374361653293),(309,15385147558008279416877),(310,140204713124072),(326,108203214755541699262930991),(328,117110337503365),(329,139104932520105),(337,122060220457095),(342,1387177408666705956),(345,139103590449316),(361,69294061698994426101511834217891659794),(377,846777897163456660),(382,1107989974287311029),(384,1396149973036613654),(388,6715317457704702353462),(391,67),(392,104465954168998),(396,14093884498194169839678),(404,9002857884217955917981),(412,1270082716897075218),(413,130870721258093759498174490),(419,9076897086833086128283),(420,936835043887792261),(426,1783483730783207455),(427,1711436584052023325),(436,307041168527758110209454997532),(439,1139514621251829917),(446,623995531137845708197954158756),(457,89767428043307229095829545),(458,14093884494344268242975),(459,38387896309799845997486127),(463,1148522920622260386),(468,9408699767386824523935),(471,314468205850073573737623715848),(472,1153045214430617760),(479,136904768659639),(482,127557309071529),(483,216060880781411),(484,887298196832829572),(485,896305396087570564),(486,950348591616016516),(487,124804368744580),(491,1459212463857246212),(492,262473514794756239832709087236),(502,1026937276964839556),(505,25994783133581884581265412),(506,262474119257666047147430658054),(514,122060220784775),(516,1035945575865442438),(517,1121523314164293729),(520,136904298651829),(521,1121531561441165481),(528,184724061036560),(529,77380587498732848476881044),(530,136904567087273),(532,923326993851793540),(534,932334193106534532),(536,1711436585126035507),(537,986377388634980484),(538,115457101795695841048797263),(539,119860593524899),(541,136905774579814),(543,1720444884563640379),(552,7564052382712138514580),(560,11363649242107861958661),(562,8377402724799867251619418779992086),(570,131401304367238),(575,623995532539951397781544075412),(593,886396201694690895436865437737),(595,9408979023553500029150),(602,981902380739747986),(611,120960574849172),(614,1130537661654278292),(622,14899929286),(625,140202162249863),(626,140203236507863),(634,15348127970173423058976),(635,126035128804232467466305562),(646,1643872141999194156),(655,119688268305299409180672066),(675,1135030266232471708),(678,32702415023542671729326757736682564768141433520132),(681,122408425186410819356295234),(688,14093884494345342246999),(689,4259615217133407037068699517697311712884391967),(710,1144037465621446814),(712,1071984270166769830),(724,76473782561664169179316385),(733,125359158239381),(735,15436906723),(741,13134550211474074664996),(743,1049447026616762533),(747,1062977070777794724),(749,3456788386828252150479121295447848218536230916),(754,886400735498763035595321565225),(755,108203546823956623799140390),(756,616568497283720817802066059390),(757,1715941285405900855),(761,140204444524728),(763,125906229469331),(766,122060220588179),(772,9003051565391419875492),(789,314474552710761668426156384304),(792,1603340298196131876),(793,1720444884563615838),(794,107598235323386772274356229),(795,17613609726801645310645872814238875652),(796,1819524075560099884),(797,8117414157133750182035),(801,1639370194458083372),(802,1639378441399271468),(810,76473302878739515617616004),(811,1135037413527748780),(816,1648378493358686254),(817,1648386740299874350),(826,1144045712428351662),(838,716158662347989127),(844,11363649242107862130708),(851,1153060608667254963),(863,9445881505702410117279),(895,1441221703773716511),(896,123707407540383),(900,9445872504002324045969),(903,1153058409375260853),(904,140754200363192),(909,30830486412040401280090116),(911,1153060607526084765),(916,9408969982265559056532),(918,1144052860663316666),(923,2535603289261842429467074712936489),(926,38388006873147058443141158),(930,77380661434337276867190946),(932,1153060608667254972),(934,1148536116574019782),(939,1720444884026638398),(940,4685968442362444513312),(941,1491011),(948,1153061708313116862),(949,8486322015906839584791),(962,1751936540138848260),(963,8191210140627843129491),(964,25994340227052891329839108),(965,1787965337157812228),(966,9187541525778134745284),(967,1751958533056086060),(968,1823994134176776196),(969,127557308653639),(970,945855437886095507),(971,15385147558008749203476),(972,38388006895665056579993638),(973,3514653),(974,3547445),(975,15237542063728671211558),(976,135252212621487),(977,940927526516756041472816939028),(978,3318029),(979,9445881522749001441487),(980,103915929854108),(982,1112492474403037348),(983,435579043897361968613270922093486078681105),(984,1031427681043259561),(985,8560329705974398263431),(986,3318043),(987,124826203092707527279206455),(988,3416349),(989,1866192158128120523177374324523020),(990,16980549716),(991,3547421),(992,3383583),(994,3514655),(995,9187334333253415149730),(996,15385147554160458506269),(997,1031424932129947781),(998,35665525535645875176710166),(1000,1387155418031472669),(1003,3449129),(1004,3481897),(1005,3547433),(1006,1769972931565568044),(1007,124826092160020613624643610),(1008,1783483730447679532),(1009,1040432681274720425),(1010,1819512527466643500),(1011,1842030525603495980),(1013,14942340130748496445506),(1015,7674624745369370738828),(1016,1121512867863625780),(1019,75566940623003356736667826),(1020,136901613240372),(1022,3137847),(1025,3547447),(1026,15385134061506068627506),(1027,135254830178519),(1028,1121517267924459677),(1029,8781695141208258961583),(1034,3547457),(1035,14765695109),(1036,93696104915640006664953897),(1037,77380440032891391016607912),(1038,3318085),(1039,3099395315889445421062),(1040,108203399286036679835312166),(1041,1035945575865442471),(1042,3252569),(1043,274854729019115366590001463342),(1044,14610298737421724516418),(1045,136904567349432),(1046,3318105),(1048,9445881522748866920621),(1049,2810197),(1050,1535761561820725280),(1051,1108009217821393055),(1052,3514709),(1053,2810177),(1055,12655038443398636167190),(1056,3514711),(1057,140754200338616),(1059,267426484283635801780595769380),(1060,756685010740740136),(1061,68916630976866352192962728),(1062,1026900988382969956),(1064,954843394345042004),(1065,1134987379439861884),(1066,13023973324872827199510),(1068,3514721),(1069,1143994578694602878),(1071,963850593599782998),(1073,3416421),(1074,3449189),(1075,3481957),(1076,959367887847833764),(1078,119989097627488584571437060),(1080,3449191),(1081,3481959),(1083,38387195256937462955900969),(1084,819735405523927094),(1090,1035908187637710950),(1092,1153061709118496958),(1093,1008886589873487968),(1094,1837529677708247086),(1095,12349341829),(1096,981897982156111924),(1097,810728206269186100),(1098,76775977050998992453042334),(1099,9445872477612233072813),(1100,77682671420237203461447816),(1101,140754468741277),(1102,881506399244266231986032812052),(1103,9408979012006949699732),(1105,9371909852130196578344),(1106,15503990919),(1110,3137845),(1111,3209981195945246973981),(1120,16711868597),(1125,6491138631658490816576476275875877),(1130,1153060607593250989),(1131,126034354072493372836585513),(1135,13221953669),(1136,138548934582325),(1142,12349145121),(1146,9445872504003465158832),(1147,711649014467035166),(1151,7563957791726800871560),(1152,703187724824897537175839735820),(1158,7748456757111532191891),(1162,140204444541112),(1164,140752589668497),(1166,1441205211233591313),(1168,51177427936563469212387987540404125700),(1170,51177427936563469212387987541813526534),(1171,1121517267924459668),(1173,140204712976574),(1175,99515802632276),(1177,140204713124024),(1179,140204444541154),(1181,792359005103006873816902795324),(1182,127557309087889),(1183,1148554809681100897),(1185,9187550532977523703905),(1187,125908847075538),(1192,125908377272456),(1199,8191250673024489439367),(1205,125909182619784),(1212,9335115478367811158180),(1216,1139536614907093149),(1217,604183654732200676539210301577),(1224,119989023840511190087385094),(1228,968375087236456583),(1229,136354073264332),(1231,15369773189),(1233,1396163716932059167),(1234,9371954918370355814558),(1235,8560329705973257527462),(1236,1153061707910340784),(1237,8560329705973257527465),(1238,8486470664935945076903),(1240,136349240836228),(1242,9445804950009323200717),(1244,77380587633871627382128813),(1250,1711436586065633325),(1257,11363649242107258052628),(1264,1387164214124453908),(1269,1108003719927357575),(1274,139103322210464),(1279,14905446623357811671084),(1281,1134987379641188476),(1283,1153060608197394608),(1287,1441184869798633501),(1288,76473782579684614330622005),(1289,14093884498192558907423),(1290,1044961022799683748),(1291,1945624866401779772),(1292,3383639),(1293,3383607),(1294,14093884498192760234015),(1295,3416445),(1296,14056855885013754445856),(1297,113260906135695),(1298,1071984270166614182),(1299,1153061708313116883),(1300,4462669916623847844076646281920645),(1301,1860056471401062422),(1302,8302039248048467902494),(1303,9445872506202152935572),(1304,11437373172956055117855),(1305,1148557009912430812),(1306,9445881522748330311893),(1307,1144019320726470803),(1308,140202632470738),(1309,3383679),(1310,3137917),(1311,4686035995259021262879),(1312,56826191963905616159858828),(1313,14430101663),(1314,15101255887),(1315,1098995421160833157),(1316,117112082702469),(1317,1067469668241670228),(1318,16443154556),(1319,9445872512251077689564),(1320,123707407458440),(1321,108203214782563847118823494),(1322,120960574963893),(1323,810716109090488360),(1324,7748194942241507995822901554692140),(1325,140754200461496),(1326,1148557009576755388),(1327,2576175533993503016825790451154975),(1328,1153058410315186389),(1329,12415565864),(1330,139100503318685),(1331,9408663735841429201031),(1332,968365188880334983),(1333,2548021),(1334,140754199969961),(1335,1148519072331612319),(1336,3416405),(1337,136903493345449),(1338,1387141674270367764),(1339,9003074083391570215081),(1340,9887797135016103903245),(1341,8560329705974398378153),(1342,9076843046387410722982),(1343,2629941),(1344,1391646373744869408),(1345,2941237),(1346,135255434125522),(1347,1139547611433017528),(1348,1099002018432434381),(1349,9445881522748867313852),(1350,14899929223),(1351,1720444884831944759),(1352,140202833797255),(1353,11437512780696078565398),(1354,9408979022453115945148),(1355,127558449938568),(1356,2629943),(1357,18740564052032768300023828),(1358,17181909176),(1359,101715294879772),(1360,81919253839900),(1361,1112492474403037332),(1362,120960574922900),(1363,999886538988011662),(1364,1139531116677685405),(1365,140752589652128),(1366,136905774579798),(1367,959359089606295592),(1368,756686656652083240),(1369,136905640345652),(1370,140202162569375),(1371,1153061709319807196),(1372,136349441753140),(1373,1153060608197492924),(1374,1143996227424780340),(1375,262470492037476332793191841836),(1376,76473819184913246393303202),(1377,1121531563521540265),(1378,968383332164452484),(1379,7748722306208515335563014614532116),(1380,135256373649606),(1381,1121523864993988743),(1382,1153060608197230779),(1383,1148522370933645490),(1384,70125040170545079710187655),(1385,855785096552456327),(1386,9335174023513095176360),(1387,9445872513898734067869),(1388,139654620700759),(1389,140202162667679),(1390,87421711712392),(1391,1139527817807241364),(1392,756693250768879644),(1393,127557107761288),(1394,105015844151461),(1395,3416373),(1396,12416524342),(1397,1121498023315554344),(1398,1153060607593439420),(1399,1153060607593390268),(1400,1153060606586618013),(1401,9187586568371612090537),(1402,135254360342663),(1403,117111746961555),(1404,69822808715649119333662852),(1405,74357498236005667501957255),(1406,3137857),(1407,4686035992507624718367),(1408,135254360244403),(1409,88521222914078),(1410,1044936279962443912),(1411,1153060607592603709),(1412,125909182636167),(1413,123705595429000),(1414,123709488152735),(1415,3383655),(1416,107900983300638041969311782),(1417,14093884494344469831742),(1418,9445872507302470000848),(1419,116010826260646),(1420,9335052421375286984858),(1421,9445872500154973159629),(1422,140200081907766),(1423,10920940888539839766533),(1424,1153061707440586911),(1425,123157718237224),(1426,1153045214363123867),(1427,9003074085041039228965),(1428,1144045712428294318),(1429,9445804950007913750725),(1430,9445746390018014355616),(1431,604186074354943536044875022504),(1432,9224371956933029240979),(1433,9445872504002324045993),(1434,968375087236792486),(1435,118209849516195),(1436,63475652987733443750297747),(1437,37783285542285676277661727),(1438,3121461),(1439,9445872513900344090685),(1440,1391681012522254396),(1441,37783433282875301464145940),(1442,1121512867863625782),(1443,124826276879681621751947302),(1444,4685743240939793858592),(1445,10738630801),(1446,14020097521897922011165),(1447,74357940935342691024781490),(1448,117111746961556),(1449,1445724208050700348),(1450,3121473),(1451,1711436585126035509),(1452,4686035995257343541280),(1453,4686035998005652791334),(1454,37783433282875301464260644),(1455,37783433305389451108974621),(1456,38386973688841895869202461),(1457,101165808459909),(1458,1157562007659987028),(1459,1441221706256875551),(1460,2629929),(1461,1107986675685277759),(1462,9445881522749001547998),(1463,38387896201690914952200230),(1464,1153045214430232721),(1465,851279847053607069),(1466,1139514621721690274),(1467,1724948484660625468),(1468,1387141674270367780),(1469,140200014946463),(1470,1396185707164614694),(1471,7261870196599025378302320429162534),(1472,11437512784544503603238),(1473,1396185707164639270),(1474,107598235332395619655786537),(1475,76774980719648480066527374),(1476,9408668240540568223906),(1477,628947897897719350262158868628),(1478,75566940623001156505264311),(1479,89464348029142593159110694),(1480,140200014946470),(1481,1139547610292125880),(1482,76473634987712128990462130),(1483,38388006895662307465281567),(1484,77078356052851233844904095),(1485,1387177408264028180),(1486,563017030140674077),(1487,990909030104211589),(1488,2287666510258040471572),(1489,1153052362061512877),(1490,26296424243129542303277076),(1491,77380550686333686760734924),(1492,833265998501306502),(1493,1148555905367113890),(1494,4612235516959716245536),(1495,2287643989510319243286),(1496,8191210155471317229725),(1497,1098995421160382485),(1498,117110337699987),(1499,9002857885867559002276),(1500,1445724207111176252),(1501,141303955308668),(1502,959359089606967336),(1503,9002839869819446468756),(1504,1391682107537244198),(1505,127008694296791),(1506,136901949841589),(1507,9335097462319832539309),(1508,1720444882952634419),(1509,1121531005711491109),(1510,228702445502496),(1511,1441220604396306461),(1512,1396163716931960863),(1513,9445881522749001547966),(1514,4686035995257209282592),(1515,1711436586065690677),(1516,1157562009875103927),(1517,35665599345142918407307296),(1518,135254360342623),(1519,66497856775239681491239059),(1520,1711436584052031539),(1521,140203236311206),(1522,75566940623001156706558099),(1523,7748434239113395339411),(1524,959367336615452819),(1525,15790975927630359339028),(1526,1135011022027194523),(1527,628937015609960920239196766355),(1528,1121531562716471480),(1529,14094316880042885357686),(1530,9335174028461703037104),(1531,139102516822173),(1532,1134986279256465449),(1533,1135044007711178792),(1534,140754200363177),(1535,101165741351060),(1536,12349243425),(1537,11437512780696078565407),(1538,2287666510258040504352),(1539,1720444885033213983),(1540,1121531562716471465),(1541,135254830145749),(1542,5111711970865893116038532394287244),(1543,113260906021007),(1544,101166412464276),(1545,136900540366996),(1546,1441184868859117585),(1547,136904768676021),(1548,136905708339381),(1549,623995531322313148935049543828),(1550,14093884498192760496183),(1551,8302025743298779676831),(1552,1157564758922084448),(1553,1098996520874180756),(1554,120960573808661),(1555,136904768807093),(1556,136904567349431),(1557,4685909891718528237599),(1558,3137893),(1559,1121489226619396244),(1560,136901949841586),(1561,123708347064456),(1562,1153052362061488304),(1563,257522057164172478927826354196),(1564,484579372508127609298420768501293839138852),(1565,62870636662092569238446216),(1566,3166850113202627131669033295454382120826470417),(1567,3137895),(1568,1153058410315030712),(1569,139650795937950),(1570,1121523316177813670),(1571,1607853794636169276),(1572,135254360244371),(1573,118210789040275),(1574,139104932913336),(1575,73752887558569537844977832),(1576,9076694401758298259591),(1577,314470321470415540720478142508),(1578,125909182496964),(1579,1121531563521925304),(1580,633902378470275642221879804062),(1581,101166278246535),(1582,9002839869819446362245),(1583,14093884498192089145375),(1584,21103725755664602793293956060455157782),(1585,1153045214430601376),(1586,1153060607928934560),(1587,1153045214564835488),(1588,1153045214095073440),(1589,9445746390018416705693),(1590,9445746396066401747101),(1591,9372081014208897974367),(1592,136904701681848),(1593,140754200355000),(1594,136904701649080),(1595,124828933210833736237334566),(1596,75564874335441879278280861),(1597,1153060609606852796),(1598,9076843046387410083975),(1599,117112082825397),(1600,1022420481855627428),(1601,1022418282630906004),(1602,1117020804383842343),(1603,123709756727494),(1604,140202833797318),(1605,8191210148874247463057),(1606,981897982156251301),(1607,1135011021691650204),(1608,7342533810797430243462),(1609,77380661434325732129390767),(1610,1842030525804879918),(1611,1873531533873512480),(1612,11806195463339580317713),(1613,1148522370866495654),(1614,1040435979876753589),(1615,1044962121102721159),(1616,140202833797330),(1617,101167351193639),(1618,4686035992510107738141),(1619,37783433282876401445634080),(1620,9482639885311252005000),(1621,1724912746170286112),(1622,9408668240540769550498),(1623,1711437685778513980),(1624,633902378470018916152197423266),(1625,88517128732700),(1626,127008694124680),(1627,13208364209366676987945),(1628,1099005867797004493),(1629,1153045214430232671),(1630,9076870068535266418886),(1631,9002970490149545255045),(1632,38388006850629059836379167),(1633,14093884498194169970750),(1634,139650191056927),(1635,1135007172124975158),(1636,77380661402821425928437922),(1637,9297978755151536250903),(1638,9003074085041173471428),(1639,14093884498192089202719),(1640,1121523864859746468),(1641,1121523864994226360),(1642,16711950520),(1643,136905574113464),(1644,1139511323186765957),(1645,98966516506685),(1646,1153045214564942031),(1647,2048751176628746425861783922286597),(1648,3210003715043230998548),(1649,1720444882952609847),(1650,9002857885867424759941),(1651,136354877857879),(1652,9445881522749001416894),(1653,633901773084911518939671339176),(1654,10921224649951651635236),(1655,138005219827910),(1656,127008492937429),(1657,139104933036215),(1658,968371786755506323),(1659,118209647952019),(1660,11437512798288868728851),(1661,9372080983420290474079),(1662,9408956492909435797708),(1663,9445872510600199241915),(1664,886400735277397602011667947561),(1665,936862535100989575),(1666,1139527817807437981),(1667,140202162667727),(1668,139102516822221),(1669,959367887847751827),(1670,1117015317564457119),(1671,9335169512216416673951),(1672,1144034165945630846),(1673,208924121587772),(1674,208915598762076),(1675,118211393142943),(1676,208915598639163),(1677,9408965508355497582782),(1678,14093884496544902029359),(1679,37480722203628425615786028),(1680,127008023117960),(1681,1026940575633997924),(1682,1148557009711120606),(1683,1148557008100319422),(1684,1139542110049312935),(1685,14020966716625668907040),(1686,169878707732528),(1687,1153060607593193645),(1688,1441185969176182829),(1689,1639378441399312433),(1690,11437841578103627202598),(1691,9445881511203122577584),(1692,13134568226422474448964),(1693,37480722140567033904218156),(1694,134702322122836),(1695,1108016365720871127),(1696,140203236565207),(1697,1441221708136013856),(1698,108312969494662),(1699,9445795942808659026119),(1700,1153061707440644241),(1701,1148555359436914878),(1702,9076838520244908998791),(1703,14430027871),(1704,9408979015306290380975),(1705,968382783885336742),(1706,77078356052853982623973535),(1707,8043748802220791185540),(1708,269902968788186869195566759980),(1709,1148553160413692070),(1710,1819512527466668073),(1711,9076843046387410460847),(1712,140204712566957),(1713,981902380337037398),(1714,31434358922440823179313160),(1715,122060220809399),(1716,9408974512256620175567),(1717,118211594346631),(1718,140202162692231),(1719,1099008066954502340),(1720,9371954918371362455710),(1721,1139547059999326365),(1722,136905573720233),(1723,314470019239010186554421731369),(1724,129660762420795607546511374),(1725,1117010918779699359),(1726,14093884498193632993367),(1727,31133566412661804285370376),(1728,15237582629114894598206),(1729,1139548711078707404),(1730,16644784337),(1731,64382089111547529435299997),(1732,2941239),(1733,8560118013149324804231),(1734,14093884496544365264951),(1735,8228216247351033626654),(1736,1148554809748152533),(1737,1400689310483333182),(1738,15237582630764162039870),(1739,572017632325533727),(1740,9297978721614351212598),(1741,108202698242201285109932073),(1742,89464347885020807342358533),(1743,118211795656837),(1744,1044949476517675141),(1745,4612172457768705720352),(1746,15503966423),(1747,1108003719927685279),(1748,8560316187477793636484),(1749,609136625549358428175966994566),(1750,127556637565063),(1751,127557309087877),(1752,70126110207823587592159364),(1753,633901773896676362166604251298),(1754,31132127499066211769253910),(1755,9187519004480523124904),(1756,112713230590085),(1757,1040453574143000708),(1758,16711983287),(1759,14093884498194169970782),(1760,8560316187477793742984),(1761,66498484090639526938181777),(1762,1153061709319676109),(1763,7674633752569565028492),(1764,136348636086288),(1765,123314344747336099095494722),(1766,140204444647656),(1767,7261894955399589720474234757963808),(1768,1396172513025081391),(1769,93696104915636158038458375),(1770,8560118009301033877543),(1771,140202431144134),(1772,1148553160413692102),(1773,1153060607123431581),(1774,106389051217826614702506001),(1775,4219246330294658346999938901147780),(1776,954862087519248519),(1777,11437512798288398827539),(1778,1153045213557817503),(1779,9003038029852519579796),(1780,7674638256168252801039),(1781,1148554810553540792),(1782,1035950524204638342),(1783,1121513419298078868),(1784,77380661434355418943291554),(1785,9335178535360133865692),(1786,139104932864183),(1787,1153060609606852828),(1788,12349415584),(1789,13171389646529085603860),(1790,1044961020786016365),(1791,1044961021390258340),(1792,9445777926760882086064),(1793,1148554809546907832),(1794,9076626847213796098183),(1795,9187519006129790566568),(1796,314474553264218049226603929629),(1797,139104933036216),(1798,101167217770643),(1799,123709689569415),(1800,950348591616041092),(1801,136905708314808),(1802,1108013615867904137),(1803,101165741252743),(1804,14905446627756328017964),(1805,604183654732200676539210301572),(1806,7859159753297432559764),(1807,9003056068993060610221),(1808,756691059061342248),(1809,1144031963700273247),(1810,1121496924476006559),(1811,9003074085041173471396),(1812,136353804632183),(1813,981897982156128310),(1814,1121526065091354820),(1815,14093884498192559169598),(1816,135254360367302),(1817,8117526753722108256404),(1818,104465954168871),(1819,1121527164602982497),(1820,1098999269787607236),(1821,1135026966690889852),(1822,85839452097665674579779604),(1823,1711436586065559597),(1824,1153051262550024368),(1825,13245334269154263154750),(1826,140752589668512),(1827,122060220211335),(1828,1121517267790217364),(1829,1098999269653364869),(1830,1121517267790217349),(1831,11437553330685045162015),(1832,140204444156073),(1833,73751743860435318383739014),(1834,1441205211233746973),(1835,1153061707238989983),(1836,140752589668572),(1837,139102516387973),(1838,120960574529669),(1839,1013431976714305681),(1840,123709958095007),(1841,4686035991409052614685),(1842,9076870068535266394319),(1843,1153061709118496990),(1844,140202162692255),(1845,1071984270166999255),(1846,1116992775226917012),(1847,1153061707440578750),(1848,124825944775242850415198246),(1849,125908377288852),(1850,11363577188362316300317),(1851,127008023134406),(1852,1067452079008948356),(1853,12349415572),(1854,15503909074),(1855,1153061706232479903),(1856,9298172442926567227516),(1857,8560316187478465282246),(1858,1139534415078768788),(1859,9335151503315465552005),(1860,136905708437673),(1861,87970863521925),(1862,87971467501701),(1863,1441220604396478496),(1864,140754200477940),(1865,17114833145),(1866,1121520017173348560),(1867,10738630789),(1868,140752589545631),(1869,2924853),(1870,135254360342735),(1871,10671521937),(1872,1121499673456427156),(1873,17114800372),(1874,302093036513242585241462652948),(1875,15503909011),(1876,1153058410180968679),(1877,140754200461543),(1878,12544781312374891642900),(1879,9335174021313602404500),(1880,1098995421161300116),(1881,35665599345142918205931542),(1882,1441185968370745361),(1883,1441256890629062685),(1884,127557107744904),(1885,127557107253381),(1886,1720444885033271351),(1887,136904768757944),(1888,1135030815786934396),(1889,1144038015041675390),(1890,140754200477925),(1891,1153058410180960485),(1892,9003056068993060610181),(1893,1148554810553598177),(1894,12349341831),(1895,136904097587413),(1896,139104932921559),(1897,968387732627292295),(1898,1121530463204942039),(1899,9335151507164830122148),(1900,1153045214564941981),(1901,86441664338046867067813905),(1902,16711999669),(1903,140754200354951),(1904,1720497661725876279),(1905,11437553347727475515414),(1906,604186074354943536045479108789),(1907,140754200363189),(1908,1153045214430625887),(1909,1035947774888738918),(1910,1616862088905768998),(1911,17181909173),(1912,15503941847),(1913,139102651064525),(1914,139102651064477),(1915,70126110207823037835837572),(1916,1098998719897100436),(1917,1044962120297414791),(1918,10738630791),(1919,15101100201),(1920,1013431976714674336),(1921,76473782476094126723580058),(1922,125908847075476),(1923,125908847075509),(1924,120960709206197),(1925,574473698252265855907775185030),(1926,1098999269652856979),(1927,15503909077),(1928,9445804952206936891567),(1929,15101116585),(1930,123709488226439),(1931,15369674899),(1932,756690507694317608),(1933,8302025739450421870751),(1934,15504007383),(1935,1441205211233746975),(1936,136904768790711),(1937,1153061707843354835),(1938,70126147096801536703266948),(1939,8818588628804915822788),(1940,127558449922184),(1941,8744801651410431770822),(1942,981901280825409620),(1943,123707407442068),(1944,968378385771675814),(1945,140204712960220),(1946,139104932782264),(1947,136905708183736),(1948,8560118013149794607239),(1949,77379665184065852028395656),(1950,954849442665644116),(1951,1121532109115932726),(1952,125907236135081),(1953,981897982156013608),(1954,75566866777478066511241399),(1955,828755251309977736),(1956,887308094182588581),(1957,1157562007659970644),(1958,8560118008751278293128),(1959,140754199961769),(1960,136349979156614),(1961,252559716987521837668862312452),(1962,13134568226422474448932),(1963,633902378470167533840254787742),(1964,114859316620739711664037924),(1965,77380587633871626576560285),(1966,139104932528311),(1967,57128534157826009028919432),(1968,140754199961781),(1969,136905708437688),(1970,16711606453),(1971,1013411082570801300),(1972,1098979476296196244),(1973,9076626847213796270215),(1974,9003038029852653822100),(1975,88512699531280),(1976,1441185969645805597),(1977,1013406682913554568),(1978,9445881522748867059900),(1979,139104932864184),(1980,9002961468658854166676),(1981,262463237744553761983627837444),(1982,139104932896983),(1983,11474446838078146199614),(1984,1121530462735098040),(1985,127558449938441),(1986,9076901597031260020902),(1987,16711491732),(1988,1008892638194090080),(1989,17114800341),(1990,1121530463204597929),(1991,117110337593480),(1992,73753035317191154129731720),(1993,136904701550776),(1994,139104932528297),(1995,16980582569),(1996,981897982155915292),(1997,860288145685758111),(1998,9445759910164288700585),(1999,1396163716932083743),(2000,633902378359595182179548192902),(2001,9335128965523971645602),(2002,1387164214124494893),(2003,1040432681274646675),(2004,123705862881296),(2005,633901772974222057192690024488),(2006,9371648620262064889941),(2007,1040440377923264681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752633,get4 s2752633 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752633 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ec121861b03dd 0x61e00881869f63 0x3ece5ba82970475 0x3ed62b785791121) (w 0x2ec67cd8bb104b9 0x3eba68ecd1d0769 0x9f412e4af995f2 0x3d9e0758f669f5f)) (q (w 0x36ca7dbc1a7022d 0xf7c20c4fb9874a 0x3d7c3d64fbb8916 0xbc47d947ad83ae) (w 0x3ece3bf87469ebf 0x14841e9807b0f75 0x37c53389b08a43 0x1a2412147bb81de))) (q (q (w 0x3ef63bb8a6c94cf 0x3e727adc77d1eb5 0x1ec42d48fb30b56 0x8246218f5f1582) (w 0x39ec06f89b115a6 0x29345048cd91bf2 0x1cc4a0874f194a 0x3d9c4778701121e)) (q (w 0x39ec16a87ba8b57 0x16ae4f185ab1416 0x16ac37886cf1585 0x6b408d45ab89ce) (w 0x23ec4bf8ca511b6 0x1cc52b87011f7a 0x139c2d5897b12e2 0xc744bd45ab8436)))) (q (q (q (w 0x16ae2d5831d864a 0x17c2038c0711e8d 0x14ac4cd46698cd2 0x15b429d899a8f63) (w 0x189c7a647bb8aee 0x33663bf8b709587 0x28a7a3c5791335 0x19bc3484f5f826e)) (q (w 0x3ece2c0899a9f3b 0x1cc789862715a1 0x37c568c0ef1362 0x130441984d89f7b) (w 0x3cec1e883ef0a9e 0x127c3bc8eff1e26 0x282c73d80c900e6 0x23bc2918105194a))) (q (q (w 0x38a44c985c11ece 0x278c380890f099e 0x2f84185483389ce 0x20344078a1b143e) (w 0xd8c1c481910772 0x90412281f10552 0x20cc4f681df0c42 0x1cc2678e290a46)) (q (w 0x243c0828f6711de 0x264c27389e30e02 0xbcc5618b748617 0x1362419c0731282) (w 0x3ef44194ac39432 0xc2c50484e713c6 0x11b421585929e77 0x3c4c24a85ad07da))))) (q (q (q (q (w 0x13627b3c77f1dfe 0x14e41f64fbd87de 0x1d3c7b3ceff1ece 0x3efe0ee85c1099e) (w 0x1dcc77f874507d9 0x3cec0ee8fbf1416 0xc2c50484b70b82 0x139c4f187011282)) (q (w 0x17dc56888328e03 0x282438089ed03be 0x16ac27389e30616 0x1c063128ebe8617) (w 0xbca3a2c6251e99 0x3bda419c0eb16e6 0x1342048ad1884e 0x77415d8da90486))) (q (q (w 0x3ac19482f916e6 0x862194c073160a 0xbe414a8dc1009a 0x1cc314803d0482) (w 0x1b3c74486ed0d72 0xd8c1c58ca69def 0x279c47387150a46 0x63466a89e51312)) (q (w 0x90c15480730236 0x36a45688409009a 0x22641948ef703ba 0x1ad435c86eb0dda) (w 0x18a4744807314da 0x139c36784cf096e 0xc2e18585ab1f2a 0x972194c6ed15e5)))) (q (q (q (w 0xbdc17982d703ae 0x14ec00945ab96e6 0x1c044b84af38a56 0x298c185897b09ce) (w 0x37c4d8430b8436 0x19c437984a6994f 0x3bde25d8c3c894f 0x175a3d8c53b0f61)) (q (w 0x266a79dc64907ba 0x3eca7a6c56d0aee 0x148c4734fb38b12 0x14a429c88909f7f) (w 0x34761c78d1c9f83 0x106c20f84670811 0x20543ce81d49f87 0x1f1e7cd87c69f8b))) (q (q (w 0x3f1e35486b50bb1 0x862628cc510795 0xd646294fc9852a 0x143628686429f97) (w 0x3bfa4d4c9a90811 0x3c4e24a8f13165a 0x30727e6c4871335 0x1a5251eccaf147a)) (q (w 0x15b44cd4fcf891a 0x1c0619787009fa3 0x3f4e37286e91319 0x30c27eac12f02cd) (w 0xcbc5364fd7874e 0x6f40df823c9fb3 0x3f7603682449fb7 0x266a7efc09d0169)))))) (q (q (q (q (q (w 0x266a7f0c5290a72 0x31942d88de50a52 0x3f9663289e29fc7 0x3f9e6f2856f1335) (w 0x3f8a70cc3811c31 0x3f9a7f1c9e3034e 0x278c0d38fe31fca 0x3f9e06a88f29fc7)) (q (w 0xf547f4cb0f04c5 0xe4c1738c370fda 0x3fae16481cd0b72 0x26322edc1cb0bb5) (w 0x185c4c54fed9d56 0x21843ed8fe89fdf 0x16e40e685c910d6 0x11c467448618592))) (q (q (w 0x2272674c7210eca 0x3c0a44ec2e9160e 0x1642583c56f164a 0x33544b84f038cce) (w 0x3fc633386929fd3 0x1b442e986550bb1 0x3fce02f89b08cab 0x2c1276bc6d11dad)) (q (w 0x19cc2f84b0580e6 0xf940f086088ce7 0x3fd606e885a8c13 0x1f64439863504c5) (w 0x16e43fd87ff10c6 0x243a7fbc2c9039a 0x1ec61e4ff99fc6 0xfe42c84c3d82aa)))) (q (q (q (w 0x3ff636889ec9ff7 0x3c0a503c495140d 0x120c7f84f0387f2 0x3ffe1f78f2a9fe3) (w 0x972800c64f04b9 0xaf461d50038742 0x3fce0348ff29877 0x1abc35581350a0d)) (q (w 0x39963338e64826b 0x17ec802cff71031 0x226c4c450078716 0x19b46f8500991ba) (w 0x3d52805c36f06ee 0x19bc3454f558bf6 0x403657e8bc88cdf 0x403e1c58b49076e))) (q (q (w 0x69c5558de51f81 0x2cbc13c85d4a023 0x1b4435986b518f6 0x404e30b877b0c8e) (w 0x2adc37b87a71fc1 0x2cbc13885d4956f 0x11c448c82c4a02b 0x16f463d867504e6)) (q (w 0xa6c55b90150d76 0x278c50384950d16 0x2ade30c86470da2 0x1d2a80acce1121d) (w 0xea280bc7230a62 0xb2413143a18742 0xea60e6899713f6 0x389a80ccf9b0311))))) (q (q (q (q (w 0xc9c3854e278c06 0x17ec7f5501b8de2 0x18cc61686309fd7 0x30b6193811a8c63) (w 0x216a80ec327022d 0x454034805f17ce 0x3a7c468501f833e 0x176e2ed82e2a043)) (q (w 0xde2811c1ad0b6d 0xb243e84379867a 0x97416d8c30a04b 0x14e47da50279f36) (w 0x69c3be85b70b6a 0x40a67e885b09f6b 0x360a815cd2d05d1 0x14f47f287470762))) (q (q (w 0x2f226c1c9e3035a 0x40345d0502d9476 0x1d9c6748fd0a01b 0x1d0c3d486531b66) (w 0x1c843688941152a 0x140c25a4fd18ee6 0x2f2417240c5818a 0x20344078a3b15ce)) (q (w 0x3141a544b5876a 0xb92062c2db1e8a 0x140e164838b1a5a 0x2a1a79ec0ed1e79) (w 0x1be469f4f458dde 0x1f2e16a87ca9a7f 0x3cea569c32315a5 0x18347814f3b8c32)))) (q (q (q (w 0x3b1e3658ec69e07 0x1e9a6c5c3231b15 0x17ec5c247a78ee6 0x15863708560970b) (w 0x23d26a4c7791a91 0x1ba46f148f58efe 0xf6197803c9bc7 0x226a79cc3231e71)) (q (w 0x1ba467c502f8efe 0x397e0d78e5e99f3 0x3b8a7adc6c91eb5 0xcbc6fc4ee38dc6) (w 0x40ce3c08e44a063 0x281a764c6d91d91 0x1bec6af4a078efe 0x39963068e649abf))) (q (q (w 0x34ea5ccc5871731 0x1b3440d4d3b84ce 0x206637388189037 0x1c6a06cc30f01b1) (w 0x1b9c2f2471b8786 0x10d636f84348bcb 0x16aa7afc00b1ebd 0x1dc480545ab9ed2)) (q (w 0xf061e083d8a017 0xfd21cbc6e3072d 0xb547ab43c38786 0x4fe005813e87b3) (w 0x8b21facf691715 0x17ec430422d8bf6 0x98e0e6826290c3 0x1f22319c63314b1))))))) (q (q (q (q (q (q (w 0x10bc09f47c986ce 0x61e06e8186827f 0x404252cc5fb1fed 0x1df47554b8b8efe) (w 0x2eec52d4f578d92 0x3fde0d5811c94b7 0x40460c6854f2065 0x16b265dc18d1975)) (q (w 0x255a81ac56f0a52 0x1dec777503789ce 0x1d2439290009ddf 0x46a800c36f0e8e) (w 0x1dbc7485039833e 0x40ee36489e70dd6 0xb9c26b8e710fd9 0x7e41648a59060e))) (q (q (w 0x265c2dc85fb039a 0x1b7421d896512fe 0x37d431187071d96 0x27c236ec77d0d92) (w 0x1b243838ecb2026 0x18744f84e718efa 0x1b743118e70a07b 0x1c3236ec4e72076)) (q (w 0x3aa2738c6f1064e 0x401c4ee8ea98ef6 0x1b843648e711312 0x3e2408b503b89ce) (w 0x40aa581cb031d9a 0x188c81d502b86fe 0x18743648ea8a077 0x1d1c1e88eac9d53)))) (q (q (q (w 0x1b2438386b31f8e 0xb9c1a681c50ef6 0x1fec5738a7105ca 0xb2475489dd1032) (w 0x36f430e89890716 0x255c4b8903b13b6 0x3baa754c4e7093e 0x69c6f28c65160e)) (q (w 0x1fb450d8ee30ed6 0x3fb40e682c905ce 0x37d43be86c912b6 0x1dae35b86b31eae) (w 0xf4431e8f270d15 0x219c5c28c659eaa 0x12541ad82e90fe6 0x133c4a681cd2012))) (q (q (w 0x1c1c3b58f571bea 0x3eaa756c6c90efa 0x69c81a8fab9bca 0x2a7c1ad8ce111f2) (w 0x3ab4803902f092a 0x1c4437084e70ed6 0x1dae364877d0e0e 0x21cc3458fff0bc5)) (q (w 0x2f4463087ff0cb2 0x125447d81050ace 0x2e2e1c586e11716 0x25d42fd81f90b72) (w 0x1c443b5894b0ff2 0x3d5c2e0877d096e 0x3eaa3b5c6dd1d52 0x188c3b54ead834e))))) (q (q (q (q (w 0x3eae80989e88ed7 0xb947f6ca6b1031 0x262c1ad838b0592 0x37d4817901311d2) (w 0x1df47ab87071f56 0x3d6c46c4fab8d92 0x3ab27adc34d06b6 0x2e8447c818d160e)) (q (w 0xe2c1648f5b19c2 0x1dac6fa8fab129a 0x1df438386b70d66 0x2c1e36486dd1d52) (w 0x1c1c583901312e5 0x3aa4364877d0ed6 0x98a36ec6230dba 0x178a3b5cb0f0fb2))) (q (q (w 0x1fec437830109ae 0x3bbc36e4b078dca 0x3aa60cf90308dbb 0x3d1a36ecf970db9) (w 0x395c8004ead8ade 0x125459982289e8f 0x17c20e42298ee6 0x97435d8bc69667)) (q (w 0xa6c5ba8acd18f6 0x281c32386190d16 0x78c5604bc793da 0xb5436a8c7b05ea) (w 0x3e6c6458bb09eb7 0x223c7668ca69763 0x322e18f81a71f6e 0x329e24584810011)))) (q (q (q (w 0x3eba7d5c1051ff1 0x32c417a8a8b189e 0x32b2627c31f1926 0xc7c65882f503c6) (w 0x13e4239899a9927 0x246466c80b51fca 0xadc466806f035e 0x27b40e68a9b0552)) (q (w 0xd6c0c88ab70722 0x3f8c4778993121e 0x1dfc24a902f1f56 0x32c64bd89e312c2) (w 0x32c27d7cf51022d 0x32c636e8a0b09ce 0x14e42dd8d031335 0x196c77b4d038a52))) (q (q (w 0x1ee44318a530b8e 0x18f4406880f161e 0x37cc1d98521050a 0x33ac560834d16ea) (w 0x233415b8d031a5e 0x27dc0d785b90bf6 0x26c4452805f1d9a 0x17046f380df01de)) (q (w 0x25844a089af13fa 0x64424a877f0daa 0xc7c16a902f11de 0x3e8c34542858722) (w 0x18643238a071eb6 0xc7c1428ceb93da 0x3eac7f18993121e 0x250424f877f092a)))))) (q (q (q (q (q (w 0x2b6450584e713c6 0x32c665884d70dba 0x5e403781af1bd1 0xaa415b87c1119a) (w 0x7341748a9b0fda 0x33844c98ab713da 0x12544b0897b06b6 0x243c81788ef0322)) (q (w 0x139c4f1877f1fc6 0x2b046f94ab78dba 0x106469783ed089e 0x3bc4d8805f1a06) (w 0xa146f383ef01be 0x12543bf8941096e 0x170418f82d50daa 0xecc41d84d8850b))) (q (q (w 0xa14675483b87de 0x2b644a0849f063e 0x159c1c88ab7092a 0x278c3bf8fe3121e) (w 0x32c436e8a0b09ce 0x3fc414a8212850b 0x20ea560c60d1e06 0x37cc3a38f2b069a)) (q (w 0x3f842d685930e46 0x133c452860d1582 0x125456c849f096e 0x1b5481788ef0322) (w 0x243c2b38391156e 0x139c4f1877f1fc6 0xa1465886dd1416 0x48c0908f7a9077)))) (q (q (q (w 0x178c0ba81c90072 0x21cc3e28221044a 0x200432e86350fb2 0x393c63088630ffe) (w 0x7e42dc85fb160e 0x26bc4fe883b13ee 0x6446588ad912c2 0xe442b3902f11de)) (q (w 0x278c3bf8fe3121e 0xa144c98a0b09ce 0x3f8201cc5c10dba 0x246466c80b508e6) (w 0xadc466806f035e 0xa1624a877f0552 0x2adc1428039178d 0x3f8c48785670722))) (q (q (w 0x278c4a0877f092a 0x1b74505896109ce 0x229456040399962 0x27d43d38fe09077) (w 0x2e124fac6f713c6 0x17ec52983f11dee 0x26bc4fe89f719ce 0x1e6c3b286590cca)) (q (w 0xdfc1c68b0f10ce 0x2a6c3f687f30fea 0xd6c15b852105d2 0x6b40d788ef119a) (w 0x127c37b89f5031a 0x1dcc7f1890f0e42 0x73427389e30072 0x268a4fac6dd12c2))))) (q (q (q (q (w 0xb2417387ed1436 0x25840e689f51326 0xe43b98fe3121e 0x27d636e84e713c6) (w 0xd341ad8d8311dd 0x2f1e1d89028956f 0x3f84630c57718cd 0x278c3b98fe5178e)) (q (w 0x110c09283c0978f 0x29c40aa81510982 0xecc0e5880f0f72 0x116c674837f1536) (w 0x1bdc7e885091fc2 0x27b41ad88af1326 0x27f424f897b13ea 0x6343b98fe3121e))) (q (q (w 0x233415b81ad11de 0x278c01c8bc7035e 0x72e36e896109ce 0xf0636a82d5189d) (w 0x71417a810d05f5 0x7e42dc85fb108e 0x18f47f084a713ee 0x16a45458a9507b2)) (q (w 0x233415b87730e42 0xf0a17ac6d5035e 0x13640bc81250122 0x27dc6a8854f02ea) (w 0x28645e881f703f2 0xecc40687c11436 0xbd41a68b750a42 0x264c71481050712)))) (q (q (q (w 0x127c26785c10782 0x3f8c487894113fa 0x6b4477818d0ee6 0x2f1c0d788cd056e) (w 0x258427389e30072 0x324a092c1cb0dba 0xf0e36a894105aa 0x110e3b9872118f5)) (q (w 0x1bcc2de86070ce5 0x2f440f881f913ee 0x2dd41d9880d1436 0x264c1c48443069a) (w 0x72c09289ed0786 0x6340d788cd056e 0x1dcc7f1890f178e 0x278c4a089610072))) (q (q (w 0xeda01cc6dd09ce 0x3c4c4f14125a01a 0x72e36e84e70072 0x2ba477f88df1ecd) (w 0x6b4477835b19c2 0x133c7f1890f0396 0xe427389e3096e 0x72e2e086dd12f6)) (q (w 0x72a1e1c02b07d9 0x1b7427389e30efe 0x110e1918df88397 0x1dfc7f18ab72029) (w 0x27b422189930da2 0x139c4f180390396 0x2be2221c6dd12f6 0x351c20444a78c12)))))))) (q (q (q (q (q (q (q (w 0x188461984950c8e 0x39ec6f084a70efe 0xd6c670899315d2 0x69c0d6890f11de) (w 0x72c4f686d10886 0x250425b84cf12f6 0xe403984e713c6 0xb8418541cb8dba)) (q (w 0x72e0e580390887 0x264c57486270451 0x25044bd835b19c2 0x1dcc7f1890f0072) (w 0x72c5e381ad11de 0x110c36e84e713c6 0x1bc467940398072 0x404c80389da8397))) (q (q (w 0x188c755870713ba 0x25c44ab86c90ef6 0x3bbc4f389890dc2 0x278a114c1cb09ce) (w 0x32b2114c22909ce 0x250418f82d5177e 0x139c74989e28887 0x9f40a042298452)) (q (w 0x1c7c3a484230e4a 0x1ae44c181188283 0x108e364832d150e 0x226a253c2970d25) (w 0x35446e45218efa 0x25fa304c9670b53 0x35447546739fce 0x401c5c546dd92ea)))) (q (q (q (w 0x1ba425b85fb0b72 0x354474471f83f2 0x1c7a423c9730ee7 0x1b746fa86090c46) (w 0x211c364877d1d56 0x236406a8a568dbb 0x1cbc29086730dba 0x148611485950072)) (q (w 0x8a429086231d95 0x8a406484230d92 0x404c76244238072 0x1486114877d0846) (w 0x210a36ec6eb1d89 0x1df42118521065a 0x40bc47744238452 0xe44bd852181aa))) (q (q (w 0x2b5a38fc4230452 0x1dfc1ba853d0282 0x1c7c11480390192 0x211e18f8f6c8283) (w 0x27dc30684a71255 0x203450d8bd103f2 0xadc1c483b30cda 0xbd4466834d16ea)) (q (w 0x2f1c4c9818d035e 0x27b44b089410782 0x12542ca8fe3121e 0x1b54423899285eb) (w 0x20340a481748783 0x6444008a1b0f8a 0x1364048871a8293 0x1f0450c88cd02f2))))) (q (q (q (q (w 0xecc555880d035e 0x1f8441d835f1fc2 0x7cc167878b13ee 0x393c4d181f703f2) (w 0x27f40c882850292 0xbfc2b38961135e 0xf04048c399020a 0x32417a8a0b15b2)) (q (w 0x127c2ca8fe3121e 0x334069871f0452 0xe4211814111de 0x3f8a0a0c2290efe) (w 0x52621182290b2a 0x25ec06a889b11dd 0x5d621182290072 0x19ac34882970ed1))) (q (q (w 0x3f845ba8577090e 0x1b444a08f331516 0x2dd47ad42858c8e 0x264c345831f0536) (w 0x24430c8a07092a 0x260447786471282 0x3341428ad91416 0x127c4c088ef01a6)) (q (w 0x243c0a082290072 0x1dfc21181750292 0x364c6e840918452 0x3aaa066c38b0cba) (w 0x3e5c04840d38ef6 0x278c2908a628283 0x24410d84e70072 0x35418541498282)))) (q (q (q (w 0x52460881ad11de 0x2440a084e713c6 0x3c6a01cc0390192 0x4e428340918902) (w 0x50607585aa8273 0x1b545ba8cff04b9 0x5d60d68de08293 0x2504428877b14c1)) (q (w 0x18340088007001a 0x2b9c431889c8453 0x12b45f34285839a 0xba40e9892085eb) (w 0x1df4530430b93c2 0x1cec0168e328783 0x1c1c3c6865504fa 0x3d0a211c3e1142a))) (q (q (w 0x2b7a253c52d0a7e 0x131a290c0e5095a 0x26e451a45ab805a 0xc5a32ac6d30e42) (w 0x5b238dc1c1037e 0x62238fc07f01ea 0x1f062bc873b813a 0x20ee296853f1335)) (q (w 0x3e62423c29704b9 0x226e2a1852d0a7e 0x22761e783cb1355 0x24861a8835f0fc9) (w 0x26c24c0c0e517bd 0x1e7434c49ab81ca 0x3c00983c89373 0xfae1f583e7086e)))))) (q (q (q (q (q (w 0x36a4fad00b15e1 0x36e18787850f56 0x222a3d5c3231f4d 0x2ba50cc0e101e2) (w 0xd6c3e64a35812e 0x1dfc29a8aaa94af 0x235c61282e8950f 0x22363f3888c9517)) (q (w 0x249254ac32f0651 0x1b447134925806a 0x2b5e696825a956f 0x1322574c2c904b5) (w 0x1ae44254af98956 0x206c388484b8d6e 0x2e2e06884609037 0xb3617482cd103d))) (q (q (w 0x98a40fc4ab0989 0x1f64439869901a2 0xb243fd87ff15ce 0x193c139869097bf) (w 0x30461ad88dc8c9f 0xeaa612c4690c9d 0x1a62619c24b049e 0x21ac3ed879d163e)) (q (w 0x17ec0e688611eaa 0x96a3edc1f90592 0x1bc479f48618f3a 0x1f6c59f825a989f) (w 0x404c3834b3f8592 0x206e196881a9927 0x32c60e189371271 0x33661808d89196d)))) (q (q (q (w 0x2db2675ce9b05d1 0x19ac37b8df1184a 0x33ce2b68e66984b 0x3b9267fc5891cad) (w 0x2e4c55d8ad50d76 0x2aee30b86471bee 0x325a56ac2b7115d 0x1acc1e04b93856e)) (q (w 0xf0629a86171bee 0x21d221bc4370799 0x34bc0a4486190c2 0x325e16182428293) (w 0x2cfa1ebc44107ad 0x33fc8014b3f9fda 0xaac1dd4cff9cfe 0x4542568e109a07))) (q (q (w 0x150c696c8170992 0xe3c6814d2f81da 0xaf615e825c871f 0x1062681c0c905d1) (w 0x1bc20f4d4780de 0x96c16688d69aa3 0xac41de42cd839a 0x181c20f4d8386be)) (q (w 0x123c2428f429b27 0xe6e1cd87569bd3 0x107a697c6d31a5d 0x37c61f080730c42) (w 0x1a52436c0ff10d9 0x67c6974df78552 0x12162428fde9a5f 0x216a6fcc7711e8d))))) (q (q (q (q (w 0x3c47924e33812e 0x107c02384169d37 0x3bbe1ad8f709dcb 0x1f843c8886d1ba5) (w 0x28aa6e9c3811c32 0x2277bc567020a 0x452789c483091a 0x9540a44f1b98fa)) (q (w 0x1f6c4f8414984b2 0x66c6024f2b93f6 0x67445b4f3f86b6 0x29fc12d48b78336) (w 0x3d1e0cd835b077a 0x25327adcef71019 0x2f327b3c9650716 0x22bc4c94bcd91ae))) (q (q (w 0x1f741a782e29edb 0x80c7a987cf03a6 0x33e418281071f4a 0xb24401879d1702) (w 0x1bf45648e708407 0x3dc619389148f9f 0xa427ccc4a91941 0x12a426d4fa380d2)) (q (w 0x3eae3118e709f4f 0x136a65ec6671979 0x36bc1e44fd18d5e 0x3f8e6ab84e09fbf) (w 0x5da7f2c3910ead 0x92c213848d0cea 0x244447080369fe3 0x1dd44bf4ff99776)))) (q (q (q (w 0x40061f08e2c9fff 0x66c28e8bd51ffd 0x3ffe19687f906c6 0x25f47ff878112e1) (w 0x18da801c32d11b6 0x1c645c0863783e6 0x144406d50098d2e 0xc3c3c588290a3e)) (q (w 0x20a63c088e68a23 0x18dc3c281010601 0x52c32187df10fe 0x40245eb8735088a) (w 0x203450d80cb01a2 0x30140e381cd1dde 0x2e8468982c90322 0x203c50f81910592))) (q (q (w 0x1e044f247859dde 0x1f7c0e38636a013 0x5344068c051692 0x32c164814b029e) (w 0xcec2ed414b81a2 0x5140fb88030f3a 0x32bc5ea873d1156 0x1c5416480cb0296)) (q (w 0x51c3ef8abe828b 0x2f5c2788463088a 0x22ac75e8753195e 0x1e7415582b11476) (w 0x2e8417285030fda 0x279c38a86e3028a 0x40243c089df0eea 0xb24470830f1052))))))) (q (q (q (q (q (q (w 0x1e044ab4145a006 0x13120a2c32f028a 0x30820a3c4c71d36 0x5160a2838b0eea) (w 0xc9c0a287811311 0xdc3ba8996828b 0x1e120a5c8e111fa 0x2f5448989650712)) (q (w 0x23ca0a6c19b0a3a 0x3fe40a688d3006e 0xcbc187814b0eea 0x51480188e1064e) (w 0x3af42cc8cae8297 0x1fb43ce8a3b1156 0x27244b589ee829f 0xb0412e41f793ca))) (q (q (w 0x2740c28f730686 0x6bc2438c3b0f82 0xb543d683168677 0x2b4c1048de11f36) (w 0x26f45a689c88687 0x214428380128a07 0x5f40bd86ab0d5e 0xec0ec8ff115a2)) (q (w 0x36f48188e8900e6 0xafc2a38f39007a 0x1bc43a782930c4a 0x240c49487c70286) (w 0xee1ad89bd006e 0xc540ecc6b11d11 0x294401d83250de2 0xd0c497896d11c6)))) (q (q (q (w 0x30b40cf83250232 0x764537403b9252 0xc94378803b1396 0x14a472c403b80e6) (w 0xa4e15283ac83b3 0x25ba1a1c04d0635 0x1ef21d6c96d0072 0x136a2edc9d50072)) (q (w 0x15c466e478587ee 0x175413d8b2e8f5b 0x1e162b887848f83 0x2a342fe8daf0799) (w 0x1bf424083f70f0a 0x1bf427044818ae2 0x358c01c8f2c9053 0x25ae3548a4e9253))) (q (q (w 0x3f42527c56b03b1 0x1acc6774a6f8d52 0x25ac564874295a7 0x13fc2c74ad395a6) (w 0x1f82610c4dd09c2 0xb0405b4c3b9a32 0x18142f74cdd8932 0x22f2677c6ed0b7a)) (q (w 0x1b147584e9b80de 0xb740634f2d8d62 0x1b1426d4f398962 0x1d4c42d4fd18d72) (w 0x1d4a7fcc6590cca 0x2a8417b48ad915a 0x400e170834d06c6 0x140a6c0cd811019))))) (q (q (q (q (w 0x1e744558f5d18ea 0x25b47eb89cb13a6 0x26fc3f189531eca 0xda281c32718e2) (w 0x31d44de47e386b6 0x240c7b889cb0fc6 0x84479e88e30a06 0x25b419386f1062e)) (q (w 0x1762281c0c91eca 0x1bc462b4f718c0a 0x140e19385030d62 0x403619389151395) (w 0xdfc0cf8b9d11c5 0xdc4818c31022e 0x1bc438686b106ba 0x3d944b686110a06))) (q (q (w 0x403462689c90e2a 0x140e1938c75137a 0x240c626c35d006d 0x40563ba8a9ca01b) (w 0x3d744e45029864e 0x1afc4e55035864e 0x15645b2854f0ab2 0x2d962ad8903064e)) (q (w 0x85c702817518b5 0x1ac418a8317053a 0x1bc43c087012036 0x67c1284175864e) (w 0x382448188e30076 0x272c1bf829d006e 0x1ac43ba8bd9062e 0x188c738871106ba)))) (q (q (q (w 0xc9c37886e516ca 0x26f481a89c112da 0x9467b2850302ea 0xc9c37881b51ec5) (w 0x9444dd850316cb 0xec80689ca84a3 0x5d44de82511ca2 0x3d944b68327206a)) (q (w 0x111c04a403b8a06 0x19c44e4095884e 0xc8c10582411b16 0xbc20f42518f56) (w 0x140e03582450d12 0xff40df81c30be9 0x224244ec92d0df2 0x3f7a6c5c5830afa))) (q (q (w 0x1be4753841713d6 0x1e047554f6587fa 0x176473c878c9fbf 0x301273cc6170d96) (w 0x7341ae825b029e 0x3f6a0a7c38b0592 0x2d6c4984fdb8c4a 0x224c59b8cd510f2)) (q (w 0x1c00686ef1832 0x188c76889450022 0x2d248088930a01b 0xe2c1648b5b16de) (w 0x1c54806832710f2 0x3b44449894506ba 0x1c00886231832 0xeaa806c6ef001a)))))) (q (q (q (q (q (w 0x1aac357876515b6 0x94c31187751b9a 0xc9c129c6ef04b2 0x934367837c8757) (w 0x93612c81bd0382 0x94e1d58b3704a5 0x2c14498814f1091 0x21e4426862319aa)) (q (w 0x1c0088b371056 0x7e48064259801a 0x21246db8879110a 0x1c008832f064e) (w 0x224a1bec1c3001a 0x382c4a2824d04b2 0x1964129894906fa 0x1bbc00680070022))) (q (q (w 0xaa47ed891684a7 0x20543ce83b504b6 0xb241ae8753116a 0x213444986e30716) (w 0x2cdc415824d10f2 0x4438a872f04a6 0x206212cc00d000e 0x2214371838b1efe)) (q (w 0x21246db889310f2 0x964197832d064e 0x1c00881c30e2a 0x24d212cc253001a) (w 0x1ffc4398cb71efa 0x36dc1c588851032 0xcb4193889310f2 0x1b2474488490386)))) (q (q (q (w 0x4400680070dde 0x252412c89451c16 0x373212cc2530dde 0x32da1bec6cb0c3a) (w 0x22141be884d10c2 0x21e46db82c906ba 0xcb419388491126 0x340038011065e)) (q (w 0x405474989450386 0x3d4a129c25304b2 0xa1c01f80bb003e 0x3b8c5bc82e5043a) (w 0x2054401879d076a 0xb245ad8ff9116a 0x1c00886e30716 0xd7438a8923001a))) (q (q (w 0x2de210ec9311272 0x73412cc38b1fda 0x1bc4193871a8757 0x34003801110f2) (w 0x21240a789448e37 0x3354582877b1262 0x340038011153a 0x21cc251414f8c46)) (q (w 0x9643ff82b1069e 0x21240e6881910ee 0x1c008814f065e 0x24ba12cc38b001a) (w 0xcb417c824d0072 0x6f400681c10d9e 0x1c6a0e0c253125a 0x704449894904b2))))) (q (q (q (q (w 0x9360088007001a 0x19045bc8a830945 0x40144a2838106ba 0x17ec0e686e50072) (w 0x1c00688930fb6 0x1b3474842598022 0x21e412c885110c3 0x405419783271092)) (q (w 0x24b412686eb0eea 0x1c00681c104a6 0x3f7c10e424d8022 0x214411486cd128a) (w 0x252400680070022 0x1bb430585f11962 0x24e40df81c31282 0x1c544568b78843b))) (q (q (w 0x87401c894506ba 0x53c1978849039a 0x17c4370838b0cb2 0x1bb430589490e36) (w 0x6fc12689391962 0x224c129892d0386 0x1c00689410382 0x19dc755414f8022)) (q (w 0x17540df86ed0be2 0x70c36581bd0c2e 0x7e43cc8930843b 0x21243c089490592) (w 0x3a243838dcd10f2 0x3400380111b7a 0x1754323894506ba 0x70c36581bd0c2e)))) (q (q (q (w 0x20640ff81d48453 0x200c3ce8b8319f2 0xb2439988ab102a 0x252438d838b0e2a) (w 0x87444282290dd6 0x18f4323894506ba 0x24d436586170baa 0x248c0e181bd029e)) (q (w 0x7044498253125a 0x44003800d1282 0x363238ab6800f 0x31ea0a7c60d1139) (w 0x3c020dec7210ee2 0x35c00041c18a76 0x26420e1c2c9019e 0x14cc63141d5819e))) (q (q (w 0x1fb43b587f2843b 0x14dc26342298592 0x94e29385b0849b 0x966164835d1d65) (w 0x2afa38dc6111b55 0x1bb438d476b8aae 0x1bb43098c088e37 0x8d636682348f33)) (q (w 0xc8c35886a91ed5 0x15e40d3813e90ef 0x22760ca8afe827f 0x217a456c0f10995) (w 0x3872491c0df01de 0x19c42f492f81e6 0xa346e7493980ba 0x16c51a428d8b72))))))))) (q (q (q (q (q (q (q (q (w 0x18441fc8e8280b7 0x187c1978fdc9323 0x287c7ac4a838586 0x1024237868e956f) (w 0x107c20e85d1009a 0x3a2424c882b0dda 0x784197806d1f62 0xb0c54181db03be)) (q (w 0x6c20edc61f0d96 0x137c68880dd0afe 0x1abc1fe8ff110b6 0x2b440f78acb2062) (w 0x20ac73d870d1b52 0x12dc27389d9155a 0x16540398629065e 0x784016811883c3))) (q (q (w 0xfb20f0c073065e 0xc420581ef1fe2 0x1c424c841f083a 0x18a403981e103b6) (w 0x2762038c4b7065e 0x78641581db89ce 0x17ec4cb82c9186d 0x27ec0da80c90b72)) (q (w 0x2ab41fe870d0232 0x259431184e713b2 0x287c25f87a28ba3 0xadc1de880f15ce) (w 0x107c24c88d1033a 0x25fc1ae851507a2 0x287c5f0825a897f 0x67460a47a395ce)))) (q (q (q (w 0x12fc2e88da89507 0x203c54188d100de 0x188c0f089f10f46 0x25941ae8515096e) (w 0x2b9c55b41e192fe 0xadc0ca83bc8ba3 0x1b345518f62956f 0x1adc7b14aff865a)) (q (w 0x386c582c0310996 0x2bfc175832d0d9a 0x1adc30b870c85d7 0x286c5e84aff8d9a) (w 0xbac57f8e72966f 0xcb473d42eb865a 0x25fc4e58abd05d6 0x2af62018cbc85d7))) (q (q (w 0x92c138827d036d 0x27ec21d8c56836f 0x2f862e0903c95ff 0x7b2175c2eb1415) (w 0x30562638f050062 0x18741f08f25128d 0x305660a802d03da 0x16aa549c1f91525)) (q (w 0xf8479245ab8062 0x6de30b81b698af 0x2c1636680f11609 0x7b262bcc571ce5) (w 0x2f861708b0517c2 0x2fc435a83e10f19 0x7b40f3827d17c2 0x6da582c2e1160a))))) (q (q (q (q (w 0xb840f381ed1d8e 0x2b40708e32836f 0x234403781a5022a 0x203c6018a831226) (w 0x2de43f68ae71436 0x1b9c0fc8bbb06ba 0x15fc4034be192ca 0x31ee1ae8c0498c7)) (q (w 0x6dc5f0900113f5 0x79c138827d04f6 0x265c17081c503da 0x107a0f6cb05064e) (w 0x132c25587051e26 0x1adc43080f10d9a 0xc407886cd0996 0x7b658281ed004a))) (q (q (w 0x1df429a85ab036d 0x3052138c1ed13ce 0x5145da427b85c2 0x69c13881b710b6) (w 0x149c2998d11027e 0x7b44f3827b0a6e 0x51476185b4827f 0x4fc0788025023a)) (q (w 0x149c29b8d110af2 0x244c0d3827b0a66 0x2de43f68a1b1346 0xb241388a0d06ba) (w 0x4fe0f689e7038a 0x1b344cb87812035 0x27ea0dbc1ed13ce 0x331450d88191fbe)))) (q (q (q (w 0x20dc5bc89130fda 0x2764556835d0952 0xbfc138813f141a 0x25940f689e7036e) (w 0x4fe50586cd038a 0x265c66282c918f5 0x279c489819714e6 0x41452b88f2836f)) (q (w 0xb2435b8aad17ee 0x27ec4cb86e71d12 0x244c366832f0652 0x7140db8a0d1aea) (w 0x4fc50587010d9a 0x2d7c19c8150836f 0x38645dd87b50a3a 0x1fd43cd82c9056a))) (q (q (w 0x2b9c40783b7077a 0x378a0f6c35b05d2 0xef40f682a91baa 0x203c70b88d1116e) (w 0xba43f68ae71436 0x216c07688f306b6 0x46406480e101e2 0xefc5f88997155a)) (q (w 0x5bc19781c5140a 0x18a438089e700e6 0x282c19781b714da 0x22ac5ab413f827e) (w 0x7b62548dee836f 0x4fe4e5813f05d5 0x9c62a0852f0011 0x61a13dc5b9186d)))))) (q (q (q (q (q (w 0x2fb40b64187833e 0x1a845a9416d82ce 0xd8c0cc83bc85d7 0x1c1637d8d4c8673) (w 0x9ea4d1c7811085 0x15ac403427b839a 0x29b62438e9494af 0x29ce36585bd1ee1)) (q (w 0xfaa190c3210e19 0x66c2cf4b058afe 0xb940648f8696a7 0xb241ae825b12ca) (w 0xea25dac79d13e2 0x234424c8d21036a 0x21bc00b80691506 0x1e8c0f0880f0faa))) (q (q (w 0x20ac4f88965039a 0x7864bf835d0a2a 0x39ec46f8ff50361 0x1cc4a490270236) (w 0xea47b282188753 0xb0c15f8689083e 0x904122874513d6 0x28340f0807300e2)) (q (w 0x382c54e8c190d5e 0x276455686230e1a 0x16544a484e71416 0x3c2c026841c80e3) (w 0xf403986890482 0x4fc6ba86250e22 0x272c3668aff0bba 0x128c1c08b0683c3)))) (q (q (q (w 0x96c320887515ce 0xb241ae87db176a 0x16e42fd8cd112fe 0x28544cb89f103f2) (w 0x2fc435a86f1155a 0x2bfc09f8a5b0c46 0x7844b289cb0d9a 0x8661f188ac83c3)) (q (w 0x1c603881e11415 0x2d5c0e28dfd13e1 0x17443d1840f03c3 0x12c440784e1143e) (w 0x17c468885b1506 0xea61ae806900de 0x287c2e887a303c1 0x12644688a83101e))) (q (q (w 0x14541d4835d083e 0xcb44bf8ed1141a 0x2ab4311832f12ca 0x1c427389d91416) (w 0x52c06e80c683c3 0x355c2bf850110b6 0x1b0427084df07fe 0x244a3a2c9490d86)) (q (w 0x200c4038c030afe 0x1ce420e88ab1aae 0x1d142ea863d0d06 0x1c1c4fd81f90dce) (w 0x3cec3658e0707ca 0x265c19789651292 0x3b44506835d064e 0x1d16196897f0c46))))) (q (q (q (q (w 0x2e1424c8d2113f5 0x1fcc541886711a2 0xb243d1825b101e 0x12fc1ae8327132e) (w 0x2ab44bf85150752 0x28341978965065a 0x276450586231da2 0x337225fc07109ce)) (q (w 0x300c4688913034a 0x174440787fb1506 0xa47a481f90dce 0x381c3a289fb038a) (w 0xea40f084bf13e2 0x265c506851506ba 0xc9c768896512fe 0x2ab4311832f065a))) (q (q (w 0x1c42738a0b13b2 0x43c341841e8053 0x132c2eb8a0b0e0e 0x28541f086b50d82) (w 0x272c03886190dae 0x23ca09fc029027e 0x37bc7a381e181da 0x344446884ab056e)) (q (w 0x107c2418499091a 0xcbc4b2813f13e2 0x188c1df89970592 0xcb44bf80291396) (w 0x13221d4c0711416 0x23cc07684bf8a5e 0x234425582b71e8e 0x27c424184991a22)))) (q (q (q (w 0xcbc4b286cd027e 0x188c1df89970592 0xcb44bf80291396 0x40823a2c0711416) (w 0x28347a3814d056e 0x14bc29688f311c2 0x5361648965136e 0x16e45c281f91621)) (q (w 0x53457c48ad8bf6 0x1004688885b01c2 0xfbc45689fb07f2 0xf8c1ed8745083a) (w 0x4fc4f883a907a2 0x25fc19789650d9a 0x265c3748071065a 0x272c5058623077e))) (q (q (w 0x203c54143a98052 0x2fdc506835d0ba2 0x12b42848f4711e6 0x234442d8d2d056e) (w 0x43c037805f0222 0x73416483a900d2 0xefc4b2897f132e 0xcbc19686cd0c46)) (q (w 0x272c03889491416 0xea609f89f10052 0x3ac41f1814d1fc5 0x1b345568def124e) (w 0x27c403889490662 0xea44ec84a9027e 0xbfc17080291396 0x1f646ce414d8436))))))) (q (q (q (q (q (q (w 0x1a6413d87f30452 0x7e40a685fb0192 0xa44e58f0f13f6 0x27c40e683a913b2) (w 0x282a014c2c9027e 0x1c40148997064e 0x1c41978a0a8053 0x282a014c02912ca)) (q (w 0x1c4014897f065a 0x185c3bd8c928053 0x4fe076824c80e3 0x13220a6c5370b5d) (w 0x93636d84ad01ce 0x3ff21d4c6231da1 0x17a467747458d92 0x102221dc5bd0876))) (q (q (w 0x17a600180691b26 0x144475e84630ea5 0x7c065803f1476 0x2e847598525101a) (w 0x2d245ea83b718f6 0xe2c37187150592 0x402454e451186c6 0x274a292cf770b2a)) (q (w 0x65475a48ad8192 0x27ae0378f28936f 0x1c4252dc7791a6d 0x3f3a57cc2ff0ff2) (w 0x10bc2a44aff8ca2 0xfdc0044b11884e 0x11244484bb59aae 0x13225f0c4f908d2)))) (q (q (q (w 0x12dc284851d1542 0x16dc2488a2c97db 0x2ddc75e4c158b62 0x324e3fc8b7799b6) (w 0x28b44bf853b1fd2 0x16d4590897d0a9e 0x305428484951f6a 0x28b60d3816f0b2a)) (q (w 0x393a60ac61f17f9 0x25bc6038cb18ffa 0x23ec7658ed512fe 0x252c0fc8a2d0c2e) (w 0x1b2c80d8967182a 0x25f266ecec712ea 0x1b2c60a8cdd00e2 0x14ec5144c158f02))) (q (q (w 0x3a474b4a298856 0x3af45ee896e99bb 0x324a5eeca3b1dee 0x16dc2a78c910a12) (w 0x126c0d7891900c6 0x2f7440689b7117a 0x1fe44bf83891b56 0x24dc4a588fb064e)) (q (w 0x1c043c08a2d18ea 0x1ab437680031236 0x2f767ef8ab30d5e 0x1ffc3ec8f830449) (w 0x7e44b78fa117a2 0x292677c9750bf6 0x18c7b98693054e 0xaa415b88bd0936))))) (q (q (q (q (w 0x35a447d8ca119de 0x1abc53187f9145a 0x1ddc76587110d56 0xc60a89730dd6) (w 0x32da153c72f17ba 0xca677c6df1c86 0x114c22b85b7021a 0x2e8c34581e9089e)) (q (w 0x4442db4033974e 0x2e9c345803308a6 0x1964197872f092a 0x298c3fc838b19de) (w 0x25d4153897f0e2a 0x1e0460a897317ba 0x3a1c1d640339d7e 0x1df438386b70dde))) (q (q (w 0x188c019897d1566 0x7a65dc83388067 0x148c1b1839116b1 0x2ee66208174854f) (w 0xecc0fc8b371019 0xd8c49b838912ea 0x1c444be86ad0ff2 0xadc311826d1d96)) (q (w 0x236c0c681af117a 0x12444a590230b6e 0x26da59bc7770e02 0x1a847594bdd902a) (w 0x25bc59b897e9883 0x1a2c49b8f26966f 0x1ddc3118ecb0d5a 0x2cdc5f0844d08a6)))) (q (q (q (w 0x15cc2bb88fb1122 0x2cde4bf857b0ada 0x14ec29b846d1b61 0x30545168c930b26) (w 0x14243a7854f0066 0x2cdc26784f917c2 0xce2d186230e22 0xcc4be85350759)) (q (w 0x324c54e4033899e 0x25f4284854f166e 0x15c4448853b1f82 0xcc4b785a309f2) (w 0x2dc60d78b708067 0x26da5f0c2b71139 0x153c1cc8ebd15fa 0x23ec380894b166e))) (q (q (w 0x1e045b888bd145a 0x31d45dc4afd8066 0x2bf44b387f90de2 0xea41d64afd8f02) (w 0x3a4259bcafd12fa 0x2a1c08684c90d6e 0x1df42928033166e 0xce57e8ab312fa)) (q (w 0x336240fc6cd103d 0x1d8c4ba865903f2 0x188c76586ab1cce 0xcc60a89730dd6) (w 0x4141c487011296 0x33543fc8a2d11f6 0xeb429a8e5895fb 0x2bf44bf889d12fa)))))) (q (q (q (q (q (w 0xadc51688fb099e 0x252c0198919117a 0xea44be4afd8e02 0x1a2c2298ba6966f) (w 0x196431184950b5a 0xeec4068a3b0ea6 0x252c15b86e30e2a 0x1abc26f44538e5e)) (q (w 0x114c4bf86ef1d46 0xe2457e896f166e 0x22f466a87f9032a 0x1c04516891911f6) (w 0xce3c08033182a 0x1072229c8550b3d 0xeec028880d18ee 0x120c5fa82a9075e))) (q (q (w 0xd343a3852d1122 0x236c32c819b201e 0x15646848bf71aee 0x3a444bf86b30d6e) (w 0x16e43bd8ea30c46 0xcc4b88ab30dca 0x17ec267897d075a 0x25fa1d6ca6303f2)) (q (w 0x2acc1d6838b1d46 0xfbc580831a875b 0xebe2f085df03e2 0x3b122efc77b1d21) (w 0xeb44b945e18efa 0x25d41d4807112de 0x1c63fc8ab312fa 0x1c455980d312f9)))) (q (q (q (w 0xeb63bd8a9c80e3 0x298a038c97d00e2 0x1c47ca80710436 0x124c6e3407192fa) (w 0x200c4388b7e945b 0x3aac356893695fb 0x2cde30b8eca9603 0x3aaa31bc2cf0c6d)) (q (w 0x2bf44594b7f8d9a 0x2bf63718753116a 0xd1c36385050e59 0x2ee62468e008a0b) (w 0x2af25faccab0631 0x19246b74abd8df2 0x28e66c58a38982b 0x297a63bc6f91f4d))) (q (q (w 0x289c3a64a5f8abe 0x11ae23584670e9b 0x32ae36684e712d9 0x201a66cc38b1b19) (w 0x30744b34cef8dde 0x1c437586f112fe 0x1384377897a9a6f 0xf1631383c49a9b)) (q (w 0x1d1e3a586770e8d 0x1abc3608e6b0d7a 0x35be2af8fe49aaf 0x22462bf85851121) (w 0x106a6bbcbb509b9 0x1a47084d8b9a8a 0x269621389a49b1b 0x21e1ef808708b1))))) (q (q (q (q (w 0x19ac2c186f51a49 0x2af63018abc9a4b 0x39da5d8c1a11761 0xb7418b4407880e) (w 0xffc6a64d938dfa 0x3c465f4d4d8952 0x9e0788026997f 0x224c070840f03d9)) (q (w 0x1bbc65f84e1008e 0x7b6254897b0d9a 0x2b7646d8aa115b9 0xf2a585c0ed1615) (w 0x3ac407880e11a9a 0x138448d897f1472 0x25ec25486cd0dde 0x2b746b884c89a9b))) (q (q (w 0x3cda56ec4b71542 0x1d3c56e81431926 0x153c4b88bed1a9a 0x1bbc76780331d3a) (w 0x7b44bd80710d9a 0xa3c3f241ed8952 0x1314060850695bb 0x35362978fd48183)) (q (w 0x2db26cec7711b89 0x1c843b38db3054a 0x36c6369877116db 0x2326e2c38b1239) (w 0x371e05880b50356 0x6b400280e91451 0xff430a8da89453 0x103c539461580e6)))) (q (q (q (w 0x187411882370bea 0x1faa11bc6ed0b7a 0x1cd42b28639088a 0x15846df87530e66) (w 0x1fb43ce8a3b1156 0x362a2b0c7150dc2 0x211a2facea707fa 0x356a423c33d04e6)) (q (w 0x16a539c6ad0d52 0x303c0c14d5b891e 0x4b616d812d0636 0x303e036832f192d) (w 0x325e1c683830f1d 0x2bee37d840115f5 0xc6a5a7c4b3169d 0x1bec107880b054a))) (q (q (w 0x11bc65c8012854b 0x12cc36c85bd134e 0xcf418682f69017 0x3994009433d85aa) (w 0x269e2ec85d5089e 0x1bec0628c9d05da 0x12b435e86d90b7a 0x17c2062c4b30962)) (q (w 0x30c062833d1016 0x30e36c85bd0df6 0x1e5464e82ef134d 0x1b1c1a3872b068a) (w 0xb542de86fb0186 0x37c17d40c38db2 0x9740f185d50502 0x1b6416a85bd041e)))))))) (q (q (q (q (q (q (w 0x1752062c0c30022 0xc5c12e82ef0c96 0x4436c82d5054a 0x1bec2de80c50186) (w 0x175414082fa841f 0x972140c6d903c6 0x31410782810cd2 0x16f437d80110186)) (q (w 0x16f457d401185aa 0x84476483ca8187 0x1bec2f885ef037e 0x26c2062c0110b7a) (w 0xf242e986770e1e 0x4436c85bd0186 0x1c2de8ec9018a 0x30e36c8e1e8023))) (q (q (w 0x42062c4af1729 0xdcc17d40118c0e 0xfd2107c6d903c6 0x84616a8bbf1712) (w 0xa064a9803912a9 0xa9636b83eb0ba5 0xcf64e3803913a9 0xd1e250850f09ed)) (q (w 0xdce29385331e85 0x3e4a27bc2db15c9 0xadc19c450f8ff2 0xf24306841a8cd3) (w 0xf6c75c46c78796 0xa2421e8abe9017 0x34641de83b70e72 0x10ac2c549a79a56)))) (q (q (q (w 0x1e047634ae5884e 0x10ee302843a972b 0x25e6323861912f1 0xd841da82670e65) (w 0x32762b585b484cf 0x32e629385331335 0xed45aacb55195d 0x84a695c38b06c6)) (q (w 0x1b242ed4d8b853e 0x34e36480d28bb7 0x10ea6dfc6cd2035 0x1dd4580443b8bba) (w 0x33be2bf8cee9603 0x32f2418c7711061 0x18645dc4cbd8c06 0x177e36485de9773))) (q (q (w 0x303a235c58308d5 0x1dc46124c0f8c4a 0x2aee3658aba984b 0x22323a6c5830e99) (w 0xb24131462f8c5e 0x110e36c844284c7 0x3d9204ac44f0129 0x109c4c841bf837e)) (q (w 0x9ee2fd827a911b 0x401a108cf690421 0x1b5c0a349918dce 0x140e3138502828f) (w 0x7a219dc5790675 0x1b2c21141e986c6 0x324e1968c928847 0xb3261ec18f1879))))) (q (q (q (q (w 0x1bf41d742cd95ce 0x70e18781c2875f 0x374a101c6e90405 0x34544d34dcf8dca) (w 0x2bc14c80a4934f 0x125452d4d15816e 0x30561ee8c149ba7 0x37562ca8cb30b5d)) (q (w 0x33ce3bc872719e5 0x3322099c2dd0265 0xe7a664c6f7073e 0x2cac5d34dfd800e) (w 0x2eac14a85f09657 0x11da35dc6f30d76 0x92c6474e01890e 0x382e3bc8b20991f))) (q (q (w 0xf2c1e6882910f1 0x1c5c27887349053 0x22432884589c23 0xcd4199830488b3) (w 0x16f43038a7c8667 0x20c6ad43358df2 0x356e2958ed894fb 0x5d61938c7502e9)) (q (w 0x8a400d8019186d 0x7e41c98b790446 0x660e685b90592 0x3c321c9c38b15f9) (w 0x185c76a4e1b81ca 0x387e19583289c3b 0x2acc385c32d0e15 0x2c940514ab380e2)))) (q (q (q (w 0x3bf2051cec1092e 0xb840d380a31bc2 0x94e2b782528147 0x3a02592c1a71d82) (w 0x1f32719c4490a4e 0x332c37488f111c2 0x15ac26489d701da 0x16c41d88e3b0956)) (q (w 0xcb44be82c90d9a 0x24446df89950a4a 0x233c56a89d69c87 0x6bc2d388f11d9e) (w 0x38cc2488e43035a 0x2fec6df89951222 0x1496292832d12fa 0x3b3a56ac6231da9))) (q (q (w 0x201c71d4e338ae6 0x16c42da844908d6 0x11ae2b987770dd6 0xadc721c70112c5) (w 0x1f44573880f0766 0x244446788e10712 0x6b40d381af11e2 0x38cc4e4846b031a)) (q (w 0xc9c66a446b8592 0x2acc23589951c67 0x2e82235c7770dde 0xb2473bc0d511c2) (w 0x2834377838b1566 0x16d40c688f108d6 0x39dc4784e87932a 0x39de164818d035a)))))) (q (q (q (q (q (w 0xe640c888e10249 0x3a4e1648ba09d23 0x23c40d78bf9115d 0x17c432c8cd897f3) (w 0x2c965928b209d2b 0x2c940518d5b1d81 0x2c842bd86eb1566 0x15b42998e3a8147)) (q (w 0x15ee2da85b70aee 0xdfc3ec8ced0625 0x22bc54d87f3132a 0x35415b88e113a6) (w 0x6b40d788f1119e 0x19e42da48af831a 0x37ac35587630e22 0x22bc48846798dd6))) (q (q (w 0x27bc2fc8679034e 0x380c38886b11796 0x1bac5598e431bd6 0x2a6a33cc46b13ae) (w 0x14942bd4b218332 0x6b45fc4525964a 0x2c944ca89110a4a 0x1bac5598e431b7e)) (q (w 0x22ba292c46b13ae 0x1ac45e589ef0bf2 0xc9c80d8e030e22 0x3541ad8ce1132a) (w 0x6b40d388f11222 0x272423589d71c86 0x15ee3758ab30a4a 0x238467081751329)))) (q (q (q (w 0x275c08b80c905c2 0x1bac559852508d6 0x105481148af8af6 0x15b471d88af0a76) (w 0x1c4408d86790aee 0x10562bd85251392 0x27bc52c8b0113f1 0xc9c4ca8f9f1d8a)) (q (w 0x1bac5598e43082a 0x14944e4846b13ae 0x10540518910882b 0x233c15b8b208147) (w 0x18445e5841f00de 0x286c40c89f91d56 0x238406a87d10fda 0x16dc29d844d11e2))) (q (q (w 0xb247218ec11c76 0x26541c5832d12fa 0x10560518a0d064e 0x379420a856f2065) (w 0x14cc2db4415834e 0x27241298ec11c76 0x10560d38de5082a 0x38ec2998f6102e9)) (q (w 0x16dc2da856f0af2 0x27e2235c1a7092a 0x210c63989ef1fd6 0x3540518a0d1c86) (w 0x23c429989c912fa 0x15bc2bc8e3b0a76 0x69c24a85b70b6a 0x260a235c46b132a))))) (q (q (q (q (w 0x2934429884301be 0x3174721821b00be 0x2acc52681a70d72 0x1054528846b05c2) (w 0x27e476f871a882b 0x1ab436589ef14b2 0x3b6a235c9950436 0x10b446780c7023e)) (q (w 0x164c087806f00be 0x1adc35c84f9083a 0x3914555899f092a 0x29644f78ec50c3a) (w 0xfbc2358eab13f2 0x127c47884d9035a 0xb2437189450fa2 0x1fec5738ccb18de))) (q (q (w 0x28c440088410f8a 0x390c196897d13ae 0x24440518a0d0732 0x33541938995082a) (w 0x7dc0878e7288d7 0x2c7a0fbc9c913de 0x7dc34c82630bf6 0x27e40fc88610d6e)) (q (w 0x21cc23589c916fe 0x1fec3ff8ae70fb2 0x390c2ca89d71462 0x24440518a0d0732) (w 0xc9c4ca82c9082a 0x7de66a832d12fa 0x7dc235c6cd15a9 0x6b42d28e868a4b)))) (q (q (q (w 0x27240fb8cd5064e 0x354748457b8a4a 0x15c471d853b11e2 0x15ec2da8c9d0a9e) (w 0x105448880a3141a 0x27240fb8327132a 0x3354196897d0a4a 0x233c5738b928af7)) (q (w 0x23840c681af0fa2 0x15ec81185b711e2 0x28c50683991c86 0x265416484151222) (w 0x3354196897d064e 0x3b022bdc5251392 0x25f473b85b10ad6 0xc9c4ca8399065a))) (q (w 0x24440518a0d19aa 0x14944e481f7082a 0x201c74040a38af6 0x15ec05185a10892) (w 0x51c1f70dde 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421969742839352174943318742096617521856516),(3,163),(4,119860593524869),(6,139103724937380),(7,119860593524871),(8,127008962437301),(9,119860593524883),(10,702641815212294172),(12,314468205850280745918492221481),(19,120960574365829),(20,17046683745),(25,136904298627124),(27,572010483016966175),(28,16979255381),(29,136903426236500),(30,136901010202788),(43,402911936814960922834865905627892243546116),(45,7674566198024459092103),(48,8523422683936004055175),(50,959381083127947397),(56,136901278269492),(62,2988723844902211919876),(67,8707854109071897763973),(72,1013430876330262687),(74,76775349870719781284741294),(76,4422080338314117699579800034803847),(81,1153060059783897212),(94,210560637960224),(96,340322912878049595222002457726033773895814),(97,1044961022799421613),(98,76473634987712128990503090),(102,4685936917164583174191),(105,16980582631),(108,1918587497101152796676),(109,3099179116718851145732),(113,968373436358566035),(132,117108659953809),(146,38386863039906499495460884),(147,8412679160296561352741),(150,4989982851225372839189438837006480),(153,986388934245384339),(154,9039904516195933970589),(156,75566055071195379099197599),(159,123709353918621),(160,9002839869819178000541),(162,9482761497894420971616),(163,70126147137343280272277672),(164,1153060607593242805),(165,9482761497894420988060),(166,8302034749398522790045),(167,15503482966),(182,623988277361513036796581281932),(186,1121520016501956788),(187,1071984268623061157),(195,999920074226901139),(217,2211017883516157902312198535028742),(218,9039940542241825022120),(219,1945623765749301301),(220,140752589652125),(221,9445872500154369015956),(222,140204712960188),(223,8560329699926749085863),(224,1013431975707672733),(225,51509978373950099690528759772688326662),(229,16980582583),(234,14647097636781151133702),(236,1153060607929073883),(237,1144031961552789589),(240,1144031413340717084),(243,810742502202318980),(244,4612172457767900258321),(245,1026915284316102788),(246,118211795648564),(247,1026919682631049348),(250,2150190453584585897409895756611588),(256,1153052362330144913),(257,589386673847065438610858651662851745628200),(263,9335083925129450070164),(264,9076897063741529956500),(265,819750800968704134),(266,1035927981531660455),(267,1035923583082487942),(268,134154714497157),(270,1153045213960839328),(276,93393320049403090404974596),(278,292187098531873319065309487142),(279,21104030009139818081447655068085469228),(282,623997043697225916068012851396),(283,9187519006127777194121),(292,1148557009912447198),(294,120960574726291),(296,8560329682331811217570),(297,9445746396066267529375),(299,175934544527408),(300,37783285573811974187515926),(301,11363649245956354228265),(302,102266259734690),(304,1819512527668027438),(305,886454532439467932373360123908),(307,14020966716627682312237),(308,13134550210374361653293),(309,15385147558008279416877),(310,140204713124072),(312,995412629462950021),(317,31133566403653505653219348),(320,1139528367697362984),(322,8458398706495535807934369781587988),(326,886461786547801479550077362208),(328,117110337503365),(329,1144045709810942134),(337,122060220457095),(338,71335183677961896652873934),(339,4686035991407039340573),(342,1387177408666705956),(345,139103590449316),(350,837766849014022289),(358,8458022326779394266463513256206342),(361,69294061698994426101511834217891659794),(373,1445724206037172275),(377,846777897163456660),(378,7859114703555652649107),(382,1107989974287311029),(384,1396149973036613654),(388,6715317457704702353462),(389,6247244631740855176926266120110086),(391,67),(392,104465954168998),(396,14093884498194169839678),(398,101717107875892),(400,9187586568371679191221),(404,1121530463137497257),(409,11437512783995016241174),(410,127008962699430),(412,1441220603456757777),(413,8301967167363277267080),(414,139104865665236),(417,9076694405056833142919),(419,15385147559110341468186),(420,936835043887792261),(426,1783483730783207455),(427,1711436584052023325),(436,307041168527758110209454997532),(439,1139514621251829917),(441,8302030245798761267240),(444,860291444757594268),(446,17114800357),(455,1441221702901375008),(457,38387896273771601955577894),(458,14093884494344268242975),(459,4686022490505305563183),(461,14093884489946221633567),(463,1148522920622260386),(464,1148522919883980959),(468,16980582615),(469,38387195256940211869229097),(470,16980582584),(471,7261635009754919196802422227656802),(472,1153045214430617760),(479,136904768659639),(480,9445872513349582594261),(481,1026937276964839565),(482,13960249513),(483,216060880781411),(484,887298196832829572),(485,896305396087570564),(486,950348591616016516),(487,124804368744580),(491,1459226208289464324),(492,77380661434346622716108958),(501,1031444175731146949),(502,1026937276964839556),(505,25994783133581884581265412),(506,76775866442592694123798676),(514,122060220784775),(515,127008023134343),(516,1035945575865442438),(517,1121523314164293729),(520,136904298651829),(521,1121531561441165481),(528,184724061036560),(529,5132066198220934963634023593050280),(530,136904567087273),(532,923326993851793540),(534,932334193106534532),(536,1711436585126035507),(537,986377388634980484),(538,14093884496543895789647),(539,65894242622850078675615876),(541,1121527164602982526),(543,1720444884563640379),(545,9408956496205822992532),(552,7564052382712138514580),(553,2576106208444534829790038247866390),(556,8117504253867792375965),(560,11363649242107861958661),(562,8377402724799867251619418779992086),(565,136904298914005),(570,131401304367238),(575,623995532539951397781544075412),(576,8560302678328783331490),(578,7637744768021773295752),(593,886396201694690895436865437737),(595,9335047913926496157736),(602,38386863039906499495591956),(607,9002997513400737833108),(611,120960574849172),(614,1130537661654278292),(622,14899929286),(625,140202162249863),(626,140203236507863),(634,15348127970173423058976),(635,860288146155643045),(641,9482455209137885323397),(642,628949711360505988119847649435),(646,32947139744644019507281964),(647,1121523315102892084),(648,38388006936194704312893469),(655,119688268305299409180672066),(656,139102516387987),(675,1135030266232471708),(678,32702415023542671729326757736682564768141433520132),(681,122408425186410819356295234),(688,6267579042081335271672296522612780),(689,4259615217133407037068699517697311712884391967),(710,1144037465621446814),(712,1071984270166769830),(724,6715317451105015078933),(725,120960574595205),(733,125359158239381),(735,15436906723),(741,13134550211474074664996),(743,1049447026616762533),(744,15385147558008749203492),(747,1062977070777794724),(749,16980549846),(751,16980582646),(752,1139547611433050337),(754,108202919607636518030991401),(755,108203546823956623799140390),(756,69218899316263053487014021),(757,1715941285405900855),(761,140204444524728),(762,8560329699923728597126),(763,125906229469331),(766,122060220588179),(772,6715425576530815139861),(778,8523422700980581769348),(789,314474552710761668426156384304),(791,4095636594410358423596),(792,38387748686308213263155236),(793,945824577910340329321790029868),(794,107598235323386772274356229),(795,2150098842696874520912291057254404),(796,1819524075560099884),(797,8117414157133750182035),(801,1639370194458083372),(802,1639378441399271468),(807,9445872507300859060397),(810,9445881522747256512685),(811,1135037413527748780),(816,1648378493358686254),(817,1648386740299874350),(820,1441220602986995729),(823,9445795942808659026095),(825,9371756723147742289941),(826,1144045712428351662),(838,716158662347989127),(844,11363649242107862130708),(851,1153060608667254963),(861,631425288912419899384035377314),(863,9445881505702410117279),(867,8523125425466923597956),(878,140754603155685),(895,1441221703773716511),(896,16711950505),(898,1040435979809603719),(900,9445872504002324045969),(901,1153058410315284661),(903,1153058409375260853),(904,140754200363192),(909,75264155684695099590377606),(911,66498779238544706290983045),(916,9408969982265559056532),(918,1144052860663316666),(923,2535603289261842429467074712936489),(925,8191286718314249969809),(926,38388006873147058443141158),(930,16980549732),(931,9335178535360335151292),(932,1153060608667254972),(934,9445881514500583710918),(939,1720444884026638398),(940,4685968442362444513312),(941,1491011),(948,1153061708313116862),(949,17614238573117501033245926504272347180),(953,8412417914134711410709),(962,1108009217821393103),(963,8191210140627843129491),(964,25994340227052891329839108),(965,1787965337157812228),(966,9187541525778134745284),(967,1751958533056086060),(968,1823994134176776196),(969,127557308653639),(970,945855437886095507),(971,15385147558008749203476),(972,136904701550761),(973,3514653),(974,3547445),(975,15237542063728671211558),(976,135252212621487),(977,126035128835757662777286697),(978,3318029),(979,1148557009711014095),(980,103915929854108),(981,127005875314835),(982,1153045214430683343),(983,435579043897361968613270922093486078681105),(984,1117016417478754461),(985,8560329705974398263431),(986,3318043),(987,124826203092707527279206455),(988,3416349),(989,9408956494009484419229),(990,16980549716),(991,3547421),(992,604186074354943536044874989709),(994,3514655),(995,9187302802008508219551),(996,1878069769794920477),(997,125906363785349),(998,35665525535645875176710166),(999,1121523864994103479),(1000,1387155418031472669),(1003,3449129),(1004,3481897),(1005,3984960646211910934569),(1006,1769972931565568044),(1007,124826092160020613624643610),(1008,1783483730447679532),(1009,572010482547023901),(1010,1819512527466643500),(1011,1842030525603495980),(1013,14942340130748496445506),(1015,7674624745369370738828),(1016,1121512867863625780),(1019,75566940623003356736667826),(1020,136901613240372),(1022,3137847),(1025,3547447),(1026,15385134061506068627506),(1027,135254830178519),(1028,1121517267924459677),(1029,127557644689544),(1034,3547457),(1035,14765695109),(1036,11437445230550093045801),(1037,1153058408100176040),(1038,3318085),(1039,1121517268192895172),(1040,108203399286036679835312166),(1041,1035945575865442471),(1042,3252569),(1043,274854729019115366590001463342),(1044,7932829615108083712054),(1045,136904567349432),(1046,3318105),(1048,1148557009576493229),(1049,6789217066326187851933),(1050,1535761561820725280),(1051,1108009217821393055),(1052,3514709),(1053,1139547059999383758),(1055,12655038443398636167190),(1056,3514711),(1057,140754200338616),(1059,105016045478050),(1060,756685010740740136),(1061,9113718510237896843432),(1062,1026900988382969956),(1064,954843394345042004),(1065,1134987379439861884),(1066,13023973324872827199510),(1068,3514721),(1069,1143994578694602878),(1071,963850593599782998),(1072,140754200477909),(1073,3416421),(1074,3449189),(1075,3481957),(1076,959367887847833764),(1078,14647106643980540108804),(1080,3449191),(1081,3481959),(1083,134702456709255),(1084,819735405523927094),(1090,1035908187637710950),(1092,1153061709118496958),(1093,1008886589873487968),(1094,9187519005579833639119),(1095,12349341829),(1096,8228216242956611608628),(1097,810728206269186100),(1098,76775977050998992453042334),(1099,9445872477612233072813),(1100,77682671420237203461447816),(1101,1139532216055480348),(1102,4686035992507624710161),(1103,9408979012006949699732),(1105,9371909852130196578344),(1106,15503990919),(1110,11363865441278456307741),(1115,85771571437601),(1120,16711868597),(1125,6491138631658490816576476275875877),(1130,1153060607593250989),(1131,126034354072493372836585513),(1135,13221953669),(1136,138548934582325),(1142,12349145121),(1146,1139538264174731440),(1147,711649014467035166),(1151,7563957791726800871560),(1152,703187724824897537175839735820),(1158,7748456757111532191891),(1162,140204444541112),(1164,140752589668497),(1166,1441205211233591313),(1168,1819512527667970077),(1169,963869836059918422),(1170,51178016225478991900676069276831260692),(1171,1121517267924459668),(1172,9335034403677772824780),(1173,140204712976574),(1175,959370087072440498),(1177,140204713124024),(1179,140204444541154),(1180,963863238788849750),(1181,792359005103006873816902795324),(1182,127557309087889),(1183,1148554809681100897),(1185,9187550532977523703905),(1187,125908847075538),(1192,125908377272456),(1199,8191250673024489439367),(1205,1153060609405583580),(1212,139103590695076),(1216,66498779238544706425299091),(1224,38387195256953955764576297),(1228,968375087236456583),(1229,136354073264332),(1231,15369773189),(1233,136904567431352),(1234,1144037465621373086),(1235,63144820480369490933441471402446651424),(1236,633902377695440329134866563206),(1237,9150544413602230616196),(1238,8486470664935945076903),(1240,136349240836228),(1242,9445804950009323200717),(1243,1441185968370737169),(1244,15975335260535250034708),(1250,1711436586065633325),(1257,11363649242107258052628),(1264,1387164214124453908),(1269,127558449922193),(1274,77380661434337277001351325),(1279,14905446623357811671084),(1281,1134987379641188476),(1283,139103590686896),(1287,1441184869798633501),(1288,76473782579684614330622005),(1289,14093884498192558907423),(1290,1044961022799683748),(1291,1945624866401779772),(1292,1008923424519667808),(1293,3383607),(1294,14093884498192760234015),(1295,3416445),(1296,14056855885013754445856),(1297,113260906135695),(1298,1071984270166614182),(1299,1153061708313116883),(1300,1013422626704695429),(1301,1860056471401062422),(1302,7563953288127307718796),(1303,9445872506202152935572),(1304,11437373172956055117855),(1305,1148557009912430812),(1306,62870046294216368882516103),(1307,1144019320726470803),(1308,9408807866974168580148),(1309,3383679),(1310,38388006895682650913603639),(1311,4686035995259021262879),(1312,56826191963905616159858828),(1313,14430101663),(1314,15101255887),(1315,1098995421160833157),(1316,117112082702469),(1317,1067469668241670228),(1318,16443154556),(1319,1153060607929049303),(1320,123707407458440),(1321,108203214782563847118823494),(1322,120960574963893),(1323,135255031505111),(1324,93997782959226897801060393),(1325,9408884439714115485872),(1326,1148557009576755388),(1327,314474552489432272435614580767),(1328,1153058410315186389),(1329,12415565864),(1330,139100503318685),(1331,77682044140843614239768712),(1332,968365188880334983),(1333,2548021),(1334,1121520017173348559),(1335,134705074331846),(1336,3416405),(1337,140204176105638),(1338,1387141674270367764),(1339,9003074083391570215081),(1340,9887797135016103903245),(1341,8560329705974398378153),(1342,7563885733583007129735),(1343,2629941),(1344,1391646373744869408),(1345,1441205211099373585),(1346,135255434125522),(1347,139103322153120),(1348,1099002018432434381),(1349,69292256807204661012440982612533911588),(1350,14899929223),(1351,1720444884831944759),(1352,140202833797255),(1353,93696104915636158239940630),(1354,136905574113449),(1355,127558449938568),(1356,2629943),(1357,18740564052032768300023828),(1358,17181909176),(1359,101715294879772),(1360,81919253839900),(1361,1112492474403037332),(1362,120960574922900),(1363,999886538988011662),(1364,1139531116677685405),(1365,140752589652128),(1366,136905774579798),(1367,959359089606295592),(1368,756686656652083240),(1369,1153058410314301492),(1370,140202162569375),(1371,1441184868859109393),(1372,136349441753140),(1373,9445872513349582553256),(1374,127008962699471),(1375,262470492037476332793191841836),(1376,9445773411064881676422),(1377,124825944730198056974729238),(1378,968383332164452484),(1379,7748722306208515335563014614532116),(1380,135256373649606),(1381,1121523864993988743),(1382,1153060608197230779),(1383,1148522370933645490),(1384,8560316187478397616260),(1385,9445872506202152952006),(1386,136905574064343),(1387,30527664611779644701933609),(1388,139654620700759),(1389,140202162667679),(1390,14905469169393964777511),(1391,1139527817807241364),(1392,756693250768879644),(1393,127557107761288),(1394,1144037465621446861),(1395,3416373),(1396,11363649245956488470569),(1397,1121498023315554344),(1398,1153060607593439420),(1399,1153060607593390268),(1400,1153060606586618013),(1401,1013431426018943123),(1402,135254360342663),(1403,117111746961555),(1404,1153058409375260724),(1405,1044962122311065735),(1406,314473646274736963220564008998),(1407,1153049061714428077),(1408,17114800359),(1409,1008907482137624606),(1410,69219231389185426411004063),(1411,1029997548557217048855180664870),(1412,125909182636167),(1413,123709353599112),(1414,123709488152735),(1415,3383655),(1416,1135030266232430748),(1417,14093884494344469831742),(1418,9445872507302470000848),(1419,116010826260646),(1420,9335052421375286984858),(1421,9445872500154973159629),(1422,140200081907766),(1425,123157718237224),(1427,9003074085041039228965),(1428,1144045712428294318),(1429,77380550686333686760734917),(1430,9445746390018014355616),(1431,604186074354943536044875022504),(1432,9224371956933029240979),(1433,127557309087879),(1434,968375087236792486),(1435,1148554810553573601),(1436,63475652987733443750297747),(1437,37783285542285676277661727),(1438,3121461),(1439,42540427933790799723709891247849513001),(1440,1391681012522254396),(1441,37783433282875301464145940),(1442,1121512867863625782),(1443,124826276879681621751947302),(1444,4685743240939793858592),(1445,10738630801),(1446,14020097521897922011165),(1447,74357940935342691024519315),(1448,117111746961556),(1449,12986944728738600452125),(1450,1445725307763654716),(1451,1711436585126035509),(1452,4686035995257343541280),(1453,4686035998005652791334),(1454,37783433282875301464260644),(1455,37783433305389451108974621),(1456,38386973688841895869202461),(1457,101165808459909),(1458,1121522765482352808),(1459,1441221706256875551),(1460,2629929),(1461,1107986675685277759),(1462,633902378470275654318923940002),(1463,38387896201690914952200230),(1464,140752589652113),(1465,851279847053607069),(1466,1139514621721690274),(1467,54407417838835188703658039),(1468,1387141674270367780),(1469,140200014946463),(1470,1396185707164614694),(1472,11437512784544503603238),(1473,1396185707164639270),(1474,13134545706772720951337),(1475,76774980719648480066527374),(1476,9408668240540568223906),(1477,11363649242107862032389),(1478,75566940623001156505264311),(1479,89464348029142593159110694),(1480,140200014946470),(1482,136904701681889),(1483,38388006895662307465281567),(1484,9408979006507244077215),(1485,1387177408264028180),(1486,563017030140674077),(1487,990909030104211589),(1488,2287666510258040471572),(1489,1153052362061512877),(1490,26296424243129542303277076),(1491,77380550686333686760734924),(1492,833265998501306502),(1493,1148555905367113890),(1494,4612235516959716245536),(1495,2287643989510319243286),(1496,67102135271651103913255057),(1497,1098995421160382485),(1498,981902929958592674),(1499,9002857885867559002276),(1500,140752857964720),(1501,141303955308668),(1502,959359089606967336),(1503,9002839869819446468756),(1504,1391682107537244198),(1505,127008694296791),(1506,136901949841589),(1507,1148557009844699232),(1508,1720444882952634419),(1510,257522056057331805708100116512),(1511,1441220604396306461),(1512,1396163716931960863),(1513,9445881522749001547966),(1514,4686035995257209282592),(1515,1711436586065690677),(1516,1157562009875103927),(1517,35665599345142918407307296),(1518,1950092726263603217),(1519,93997782959210404992327709),(1520,4686035992507154948113),(1521,140203236311206),(1522,75566940623001156706558099),(1523,7748434239113395339411),(1524,959367336615452819),(1525,15790975927630359339028),(1526,73752334255292427660927028),(1527,628937015609960920239196766355),(1528,1121531562716471480),(1529,14094316880042885357686),(1530,314474553264204520835401515040),(1531,139102516822173),(1533,1135044007711178792),(1534,140754200363177),(1535,101165741351060),(1536,12349243425),(1537,11437512780696078565407),(1538,2287666510258040504352),(1539,1720444885033213983),(1540,1121531562716471465),(1541,135254830145749),(1542,5111711970865893116038532394287244),(1543,136900540416145),(1544,819740898182479925),(1545,136900540366996),(1546,134155922612429),(1547,136904768676021),(1548,136905708339381),(1549,623995531322313148935049543828),(1550,14093884498192760496183),(1551,8302025743298779676831),(1552,76775866352537745550262430),(1553,1098996520874180756),(1554,9408979002109734609058),(1555,136904768807093),(1556,136904567349431),(1557,4685909891718528237599),(1558,136901479891080),(1559,1121489226619396244),(1560,136901949841586),(1561,105015575683230),(1562,1153052362061488304),(1563,257522057164172478927826354196),(1564,484579372508127609298420768501293839138852),(1565,119697676230352541267116076),(1566,386578382959305066761281567924922548912145),(1567,3137895),(1568,37178822664007408513450006),(1569,139650795937950),(1570,1121523316177813670),(1571,1607853794636169276),(1572,135254360244371),(1573,118210789040275),(1574,572025878662783007),(1575,136905774383158),(1576,609126650177158998776142250116),(1577,314470321470415540720478142508),(1578,125909182496964),(1579,70126147105799939059515524),(1580,633902378470275642221879804062),(1581,101166278246535),(1583,14093884498192089145375),(1584,1153061707440578720),(1585,135254628819103),(1586,484604630497370034430242834934598407102500),(1587,1153045214564835488),(1588,1153045214095073440),(1589,9445746390018416705693),(1590,9445746396066401747101),(1592,136904701681848),(1593,140754200355000),(1594,136904701649080),(1595,1040453574143418566),(1596,75564874335441879278280861),(1597,4611965270744698748960),(1598,9076843046387410083975),(1599,117112082825397),(1600,1022420481855627428),(1601,1022418282630906004),(1602,1117020804383842343),(1603,123709756727494),(1604,140202833797318),(1605,1117016414928412831),(1606,981897982156251301),(1607,138551150108828),(1608,7342533810797430243462),(1609,616550058139232730374935904308),(1610,1842030525804879918),(1611,1751958533391613983),(1612,11806195463339580317713),(1613,1148522370866495654),(1615,1044962121102721159),(1616,140202833797330),(1617,101167351193639),(1618,4686035992510107738141),(1619,123709689569413),(1620,9482639885311252005000),(1621,9187582029578619248692),(1622,9408668240540769550498),(1623,1711437685778513980),(1624,14130777965446639697951),(1625,88517128732700),(1626,127008694124680),(1627,13208364209366676987945),(1628,1117016417478811854),(1629,1153045214429700129),(1630,1108012517295775942),(1631,1098995421160743045),(1632,38388006850629059836379167),(1633,14093884498194169970750),(1634,139650191056927),(1635,1135007172124975158),(1636,9445881505702342918306),(1637,9297978755151536250903),(1638,9003074085041173471428),(1639,14093884498192089202719),(1640,1121523864859746468),(1641,1121523864994226360),(1642,16711950520),(1643,136905574113464),(1644,1720444884832075831),(1645,98966516506685),(1646,10738704517),(1647,2048751176628746425861783922286597),(1648,3210003715043230998548),(1649,1720444882952609847),(1650,9002857885867424759941),(1651,136354877857879),(1652,9445881522749001294014),(1653,1607818055877165076),(1655,136903896260767),(1656,127008492937429),(1657,140203236532443),(1658,968371786755506323),(1659,118209647952019),(1660,1396163717401862163),(1661,9372080983420290474079),(1662,9408956492909435797708),(1663,9445881497455267430559),(1664,886400735277397602011667947561),(1665,1387190602873348132),(1666,1139527817807437981),(1667,140202162667727),(1668,139102516822221),(1669,959367887847751827),(1670,1117015317564457119),(1671,9335169512216416673951),(1672,1144034165945630846),(1673,208924121587772),(1674,515045321926098099812703469702),(1675,118211393142943),(1676,208915598639163),(1677,9408965508355497582782),(1678,115464222261428491102158895),(1679,37480722203628425615786028),(1680,127008023117960),(1681,1026940575633997924),(1682,140204712845519),(1683,1148557008100319422),(1684,1139542110049312935),(1685,4686035995256873680925),(1686,9003002016997144002708),(1687,1139527814586032285),(1688,1441185969176182829),(1689,1639378441399312433),(1690,11437841578103627202598),(1691,115461603364233864058429492),(1692,13134568226422474448964),(1693,4575283464424686755886),(1694,134702322122836),(1695,130857387729111),(1696,140203236565207),(1697,1441221708136013856),(1698,108312969494662),(1699,114362498449553),(1700,140202833797265),(1701,1148555359436914878),(1702,66196547657539709675143308),(1703,14430027871),(1704,127557309071505),(1705,968382783885336742),(1706,77078356052853982623973535),(1707,76473118420327971163889852),(1708,269902968788186869195566759980),(1710,1819512527466668073),(1711,1044962122311065775),(1712,140204712566957),(1713,981902380337037398),(1714,31434358922440823179313160),(1715,122060220809399),(1716,9408974512256620175567),(1717,118211594346631),(1718,140202162692231),(1719,1720444884026662943),(1720,9371954918371362455710),(1721,1139547059999326365),(1722,136905573720233),(1723,999918978473754786),(1724,129660762420795607546511374),(1725,1117010918779699359),(1726,14093884498193632993367),(1727,31133566412661804285370376),(1728,11843381719552337100862),(1729,1441176622521909277),(1730,16644784337),(1731,64382089111547529435299997),(1732,2941239),(1733,819747502366515334),(1734,116009349562505),(1735,8228216247351033626654),(1736,1148554809748152533),(1737,968375087236694163),(1738,15237582630764162039870),(1739,572017632325533727),(1740,9297978721614351212598),(1741,108202698242201285109932073),(1742,140204712829133),(1743,118211795656837),(1744,1044949476517675141),(1745,4612172457768705720352),(1746,15503966423),(1747,1108003719927685279),(1748,8560316187477793636484),(1749,609136625549358428175966994566),(1750,127556637565063),(1751,127557309087877),(1752,77078356160941475810156706),(1753,633901773896676362166604251298),(1754,31132127499066211769253910),(1755,9187519004480523124904),(1756,112713230590085),(1757,1040453574143000708),(1758,16711983287),(1759,140754200207543),(1760,8560316187477793742984),(1761,66498484090639526938181777),(1762,11806488217656794357777),(1763,515044718053547153251739172996),(1764,136348636086288),(1765,123314344747336099095494722),(1766,140204444647656),(1767,3456759802611396243639982158753626492445540356),(1768,1396172513025081391),(1769,1148545463832289456),(1770,8302034753246812422172),(1771,140202431144134),(1772,1148553160413692102),(1773,1153060607123431581),(1774,106389051217826614702506001),(1775,4219246330294658346999938901147780),(1776,954862087519248519),(1777,1396163716931960851),(1779,9003038029852519579796),(1780,981899629007347752),(1781,1148554810553540792),(1782,1035950524204638342),(1783,1121513419298078868),(1784,125908377272489),(1785,9335178535360133865692),(1786,139104932864183),(1787,1153051262549884977),(1788,631425893596645593538542952605),(1789,13171389646529085603860),(1790,140200551833772),(1791,1044961021390258340),(1792,8781663611061588770958),(1794,9076626847213796098183),(1795,9187519006129790566568),(1796,314474553264218049226603929629),(1797,140202833739935),(1798,101167217770643),(1799,123709689569415),(1800,1711436584253612092),(1801,136905708314808),(1802,1108013615867904137),(1803,101165741252743),(1804,1819512527802261548),(1805,1098999269652930707),(1806,1121530463003615447),(1807,1121530463137472681),(1808,756691059061342248),(1809,1144031963700273247),(1810,1121496924476006559),(1811,1099008066954502308),(1812,136353804632183),(1813,981897982156128310),(1814,1121526065091354820),(1815,14093884498192559169598),(1816,135254360367302),(1817,16711950519),(1818,104465954168871),(1819,1121527164602982497),(1820,1098999269787607236),(1821,1135026966690889852),(1822,85839452097665674579779604),(1823,1711436586065559597),(1824,1153051262550024368),(1826,140752589668512),(1827,122060220211335),(1828,1121517267790217364),(1829,1098999269653364869),(1830,1121517267790217349),(1831,11437553330685045162015),(1832,140204444156073),(1833,73751743860435318383739014),(1834,1441205211233746973),(1835,1153061707238989983),(1836,140752589668572),(1837,139102516387973),(1838,120960574529669),(1839,123709958094993),(1840,123709958095007),(1841,4686035991409052614685),(1842,135255434215631),(1843,1153061709118496990),(1844,140202162692255),(1845,1071984270166999255),(1846,1116992775226917012),(1847,1153061707440578750),(1848,136905574121655),(1849,125908377288852),(1850,11363577188362316300317),(1852,75264081897717705106325636),(1853,12349415572),(1854,15503909074),(1855,1153061706232479903),(1857,8560316187478465282246),(1858,1139534415078768788),(1860,136905708437673),(1861,87970863521925),(1862,87971467501701),(1863,1441220604396478496),(1865,2287666511357753425940),(1866,7748489605220487460358430080843831),(1868,140752589545631),(1869,98965240840208),(1870,135254360342735),(1871,10671521937),(1872,1121499673456427156),(1873,17114800372),(1874,302093036513242585241462652948),(1875,15503909011),(1876,136900540358813),(1877,140754200461543),(1878,1117016417612955807),(1879,9335174021313602404500),(1880,1098995421161300116),(1881,35665599345142918205931542),(1883,1441256890629062685),(1884,127557107744904),(1885,127557107253381),(1886,1720444885033271351),(1887,136904768757944),(1890,140754200477925),(1891,140754200355045),(1892,1044961022799421573),(1893,1148554810553598177),(1894,12349341831),(1895,136904097587413),(1896,139104932921559),(1897,968387732627292295),(1898,1121530463204942039),(1899,1139538264443338916),(1902,16711999669),(1904,1720497661725876279),(1905,1396185707164639254),(1906,127557309071495),(1907,140754200363189),(1908,1153045214430625887),(1909,1035947774888738918),(1910,1616862088905768998),(1911,1441185969176043549),(1912,15503941847),(1913,139102651064525),(1914,139102651064477),(1915,1860056470931300383),(1916,1098998719897100436),(1917,1044962120297414791),(1918,10738630791),(1919,15101100201),(1921,15503843494),(1923,125908847075509),(1924,120960709206197),(1925,574473698252265855907775185030),(1927,15503909077),(1928,9445804952206936891567),(1929,14631444613),(1930,123709488226439),(1931,15369674899),(1932,756690507694317608),(1933,74357498236005664951533703),(1934,15504007383),(1935,1441205211233746975),(1936,136904768790711),(1937,1153061707843354835),(1939,8818588628804915822788),(1940,127558449922184),(1941,628943061603883831368224251945),(1942,117111747141780),(1943,123707407442068),(1944,968378385771675814),(1945,140204712960220),(1946,139104932782264),(1947,136905708183736),(1948,968374535534575763),(1949,15369609380),(1950,86321663098964),(1951,3578947602616963858461),(1952,125907236135081),(1953,981897982156013608),(1954,1139547610023649464),(1955,30528955852337957577236509),(1957,1157562007659970644),(1958,1148554259522642124),(1959,140754199961769),(1960,136349979156614),(1962,13134568225872583925796),(1963,139104932913377),(1965,1445725305213214751),(1966,139104932528311),(1967,8302021209459294101648),(1969,136905708437688),(1971,1144014372185038888),(1974,74960115822792146969419805),(1975,88512699531280),(1977,1013406682913554568),(1978,9445881522748867059900),(1980,9002961468658854166676),(1981,262463237744553761983627837444),(1984,1121530462735098040),(1986,9076901597031260020902),(1988,1008892638194090080),(1989,17114800341),(1990,1121530463204597929),(1991,117110337593480),(1992,73753035317191154129731720),(1995,16980582569),(1996,140202833797333),(1997,860288145685758111),(1998,9445795929614452129967),(1999,1396163716932083743),(2001,14295695493),(2002,1387164214124494893),(2004,123705862881296),(2005,16712106167),(2006,9371648620262064889941),(2007,1116993873396342918),(2008,455616342612931225477283119236),(2009,1148554259388268703),(2011,123707407458452),(2012,5192928284428645734132113135296674),(2013,1013422629388877957),(2014,103370499912668569754288150),(2015,8264843975289668870229),(2017,8560325195776425787526),(2018,71946493676245762537683182017566621702),(2019,1112516666678870180),(2020,1035927981732978822),(2021,2576140873485644109582157144866869),(2022,1117016417277452492),(2024,122060220711091),(2025,126456051982423),(2027,1148554806459515039),(2028,17181909161),(2031,136905574113505),(2032,1139547060267884750),(2035,9371648620261259255829),(2039,1121524412534521910),(2040,9371990951015598104741),(2041,16644194441),(2043,828748653032251528),(2045,1071984270166843558),(2047,77682671222023288881840157),(2049,73751264213560902250299453),(2052,1157563659410440288),(2053,9408978992213727133853),(2055,4685896366076239069216),(2057,9335174033409303806120),(2058,17114800312),(2059,9335151509363181977757),(2060,67102135271651103980380302),(2061,140754200461495),(2062,136901479891092),(2063,76774537979768065989181566),(2065,1153045214430625949),(2066,1387155418165714973),(2068,17114800311),(2069,7046926481274970603540),(2070,1860056471401119795),(2071,16980385949),(2073,136904298971296),(2075,1008898681346891816),(2076,101165741351048),(2078,1144051210187161700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752633 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28a0fbc611182d 0x3a0a051c5952012 0x3ca220ac417089a 0x14ac2834525965a) (w 0x2054465457b825e 0xb7461845939006 0x19e60518a088b43 0x22be33c84e713c9)) (q (w 0x373a465c3d50451 0x1a450149459ba2 0x1c9c2c0876692fb 0x280e30684089307) (w 0x295258fc3fd1279 0x2a92590c4ab0a4e 0x2792592c53301e6 0x4ac23f46798cf2))) (q (q (w 0x1b6c2568795026e 0x2e4e1968a0896ff 0x46473d8d0b12f9 0x3de24becb9301e6) (w 0x1b6c0798cbf004a 0x3bc06f8c509727 0x19fc7354bcb85aa 0x189c7858daf048a)) (q (w 0x19fc1fe8f0a8cff 0xb5459a467f8c4e 0x2fe62588ca0966b 0x272445788c113ad) (w 0x32ba4beca0912fa 0x3e2c4bd451f8a3e 0x2be44b34c5d92da 0xedc4bf83810eea)))) (q (q (q (w 0x346445588151a86 0x368a57cc97b06a6 0x31be15883610c82 0x47264ec4951c15) (w 0x115c32b4cbf81da 0x1de472c42838506 0x14540f6896c88af 0xd4c1678eb299db)) (q (w 0xaf616082bc859f 0x2e9a635c1a318d5 0x1b2c70e4d0b88de 0x356e2918d2a9a87) (w 0x3e126d1c52317a9 0x373e3098f8d0416 0x28e26f2c06b1b41 0x37473d4a398962))) (q (q (w 0x201c2a78b77065e 0x25fc0f6896d0a2a 0x25c448d8bb51472 0x224c37780710066) (w 0x3aa45bb4a3987fe 0x137c28a854f134a 0x25c44bf81ed12da 0x12c437780710066)) (q (w 0x28e651c83ff1126 0x3f62701c11f018d 0x28e651c8e1d8eea 0x28e427086af1d11) (w 0x224447d4a398dde 0x12bc0ce84db14be 0x11e424c8f13117a 0x14543778daf15c6))))) (q (q (q (q (w 0x25c403881ed12da 0x3a473d4e438066 0x14542a78b77065e 0x25c403881ed12da) (w 0x1bbc51c84df0066 0x247898de49cef 0x37942578e769bcb 0x1ac3148e4307ee)) (q (w 0x38744bf406b9472 0x33b4038406b80d6 0x140a51cc03312e2 0xc947a78e7b005a) (w 0xb4a281c06b12ce 0x197462987e10942 0x1cc471f85e70c7e 0x22cc50f88711a32))) (q (q (w 0x1c5436f87551162 0x153c1bf875f12fe 0x17f41f78bd903e2 0x16e405c8c4b1b26) (w 0x29ec6b589751126 0x25cc35686af12da 0x10946ba8f4f17e2 0x18a40358967064a)) (q (w 0x1bbc038896912ee 0x3a8a035c5031472 0x224a05cc6ef1592 0x20c6dc848f146a) (w 0x188c20e42d3934a 0x65c52f8479084b 0x1bc169889111f6 0x2ddc3778c490356)))) (q (q (q (w 0x20546e288bd1472 0x25fc2a78ebd116a 0x1c401989710172 0x1f3a05cc06b1296) (w 0x2e605c89670c46 0x357405f81010f21 0xeec18183010c6a 0x2054401886315f2)) (q (w 0x366c43a886f0c46 0x25dc1c486e703f2 0x2e41f78a3912d2 0x25c42c388fb032e) (w 0x1c40f6896d0066 0x2c044ba85fb0b72 0x252c75186cb12e6 0x1fe40da40bf80d6))) (q (q (w 0x3a8c58080bf12ce 0x11540b240bf80d6 0x224c09580dd02d2 0xd3466d819f19ba) (w 0x1fe465141b580e2 0x366c2f1831912ce 0x32bc4508b0f1476 0x16e42fd83ff036a)) (q (w 0x1ac4a58a390dbe 0x25fc05c83ef0a9e 0x2fc01989a500e2 0x294c31f8c52836b) (w 0x21c468c8e3f0e62 0xc6445888b3143e 0x224427788fb0722 0x1b7c2fd81b5176a)))))) (q (q (q (q (q (w 0x25a448d83fd12ea 0x153c035894b1472 0x25fc38a80b907de 0x32420dac071017e) (w 0x37120f6c3ff00de 0x22f4169c8b5102a 0x324c3fc81ed1d7a 0x25fc0da89731056)) (q (w 0x246c2a780b9017e 0x28e4038803312e2 0x224a035c06b1296 0x36341ff8bb51d76) (w 0x137c26e88070962 0x1ac37786231236 0x22f40d5811480d7 0x205446d8aa11b8a))) (q (q (w 0x30741c588b5173a 0x31744b3897f0e2a 0xcc4b88623077e 0x1c425b806b12de) (w 0xcc27389708173 0x2fe035896f12da 0x6d646d8aa11fed 0x25fa169c2d31839)) (q (w 0x2e474d82d318ba 0x298c3fc84e712da 0x25bc019897100e2 0x32ac4b844a180d6) (w 0x140e035896f0066 0x22f474d84e70369 0x140c738896705a6 0x188c019897100e2)))) (q (q (q (w 0x25bc250901512fe 0x3b473d41b580d6 0x236c0da894b017e 0xe2c72a40bf8942) (w 0x259c4bf8815036b 0x34dc37886eb116a 0x139c4b686cd1ec6 0x2fc1b1806b12de)) (q (w 0x1286019897100e2 0x3a6c37582d312fd 0x25b431180b914c2 0x298c035896f09ce) (w 0x2fc2508fff0ff2 0xce038803312e2 0x79a035c0810fdd 0xf744cf8ff11dfe))) (q (q (w 0x25ea038c6191e76 0x1ac45f340338066 0x2fe79389b48173 0xb92250c77f1629) (w 0x354164835b1502 0x178e53884c08a07 0x1cc652b8785001d 0x2c6a3f7c5171391)) (q (w 0xc7c10848918efe 0x36a449c6af0d6e 0x3acc00f80fd0202 0x45c036833081b7) (w 0x6741db48bd822a 0x15bc2bc8d2291b7 0x16142bf8d2291f7 0x11c05584769237))))) (q (q (q (q (w 0x23ec27389da8157 0x246c4e78109137e 0x58c63c48fb8106 0x21343958b3105be) (w 0x26c04b8d2304ba 0x20c0408935013a 0x6840c488fb00fe 0x119c027416391f6)) (q (w 0xa7414b80ab016a 0xe847cd825d0526 0x9545c340ab926a 0x24d41d08f9b0156) (w 0x348c09781848157 0x23ec04181a10156 0x612055c08102c6 0x684055884d0256))) (q (q (w 0x141a055c8fb00fe 0xd141a080c702c2 0x348c12e884d0966 0x27404d809702fe) (w 0x1fc47d81630156 0x1fe49a80810106 0x2ae3ce859316f1 0x33f2097cc3f1b35)) (q (w 0x1ca401941618b06 0x5fe168863682c7 0xa4e16a831f10d1 0xa5e4eb88af1391) (w 0xb2434c88cb04f5 0x3d607a8a4684f7 0x39cc50a802d1cf1 0x3ca216fc62307c2)))) (q (q (q (w 0x12545968ded008e 0xd162b7857a8683 0x1c9c2be8b311589 0x1bd42be88068967) (w 0xd9c2918b408a0f 0x164e2998aa48af7 0x18de36d8e531845 0x1ca602680450831)) (q (w 0x232e30683fd1b5d 0x1a47948a031f75 0x23ee1ef84270006 0x246e2da84f90b6d) (w 0xc4249ac6191c81 0x92c32b494b808a 0x295c522800e92cf 0x15ac72c49698dfa))) (q (q (w 0x145428e88e292db 0x8e011842c92df 0x31c2117c519045d 0x139c4c24519865e) (w 0x3dbc6a682a492e3 0x14745418b4511ba 0x174440a80c90a2a 0x22d4458856105d2)) (q (w 0x35f412f81c511fa 0x1f0459785d5189a 0x1dd433b8667132e 0x26244a1865906ba) (w 0x1d6c30285bd0d96 0x25346388ec7131e 0x265401989870a32 0x1fe22b0cec70f02))))))) (q (q (q (q (q (q (w 0x381c638856105c2 0x1466763877b0a32 0x146628c86051e41 0x222b0c77d149d) (w 0x28c4f243e987d2 0x25ce01c89cc8ff3 0x1d224bac6c91529 0x3b479747498a7a)) (q (w 0x12d61c884b492ef 0x25ee0e68ae71515 0x25fe4bd85090f45 0x263e30883fd0f9d) (w 0xb2c1a7838515ad 0x28d627389be942b 0x262251cc4e712a5 0x354815498f931e))) (q (q (w 0x2f8458188e717b2 0xc9c15b877513ce 0x297e01c88af06ba 0x26f41938cd7153a) (w 0x182c24c88c7077e 0x694660890694f7 0x2a06037811b031a 0x2a2e03781a51859)) (q (w 0x329405a81ab11cd 0xaa45458907014a 0x357c463806f1502 0x1ab452f89e715f6) (w 0x2a7466b8b01111a 0x73453d860b064e 0xd744c4851913b6 0x27344de8039115e)))) (q (q (q (w 0x262430583bf131e 0x373c33d83c4931f 0x9443d58fd91a8a 0xb8430586ed00c2) (w 0x24c44c48519064a 0xc82128c98f12ae 0x944190c0330d9e 0x94630586ed1312)) (q (w 0x274c1e2cb3d195d 0x1b3c019860906ba 0x148c28c898b1d56 0x1e04530898511ba) (w 0x1492304c6ed0c16 0x18f449d4525892a 0x22ac6578bd70a12 0x1254573879d101e))) (q (q (w 0x5d2498c35d0e2a 0x1e0438786ed14c2 0x38aa387c60b04a2 0x1824811852b0a76) (w 0x298428c8495111a 0x2534376860b0f02 0x28c58089970e02 0x28e128870f01a6)) (q (w 0x946241848d1c55 0x1b042588c7d10f1 0x94469088cb09c2 0xff430586ed1de2) (w 0xf6c4c24609930e 0x10741fc84e71c56 0x1146c5470f883e 0x199c78184770462))))) (q (q (q (q (w 0x26145f883db1c56 0x1c3c376841709ce 0x182c051860904a2 0x132c2568d8c911b) (w 0x1b345f8810f123e 0x223420784e7130a 0x182430586ed0e1e 0x3922446c2510146)) (q (w 0x247e255852f01da 0x35f4319845f0b3d 0x28ec42c894d1b06 0x2284454832f102a) (w 0x66c28e87351156 0x2fc448f88dd198e 0x1564370888d12e2 0x177449f89970e2a))) (q (q (w 0x28c397860b0dda 0x274c4a6445f8c12 0x22ac197850f0f3a 0x331c064851d0e6a) (w 0x13fc48f84c911ba 0x14644c5872f09f2 0x2fc4366845f0146 0x1dd44cb87150c16)) (q (w 0x1a3a27fc6ed10c2 0x2ea4109850f92ce 0x1c3c02282310c67 0x162c12886671e06) (w 0x21843ba8ae509fe 0x182c28c86ed17e2 0x133c39780a30b2a 0x18244b8845f0c12)))) (q (q (q (w 0x34c4ca42518146 0xc9c639425184a2 0x100c2c8445f84a2 0x399413844ff8cce) (w 0x162e07a8e5d0d82 0x1826128860b1ce1 0x241408b8b390b41 0x49c17445a190be)) (q (w 0x217c2d087ab0192 0x22843ce8a3b1afa 0xd7428a87351156 0x1ac428c8715189a) (w 0x1b3c0198afb0e06 0x39f4366803b0cb2 0x117c05186ad1286 0x182c12886090d5e))) (q (q (w 0x1abc3bd8e7d052e 0x146622f86090d9a 0x14646d7840b062d 0x1c0c35882510dda) (w 0x182435689430cf6 0x94622f860b0146 0x1dd412880290145 0x1e045fe40a388be)) (q (w 0x139c4f342518c26 0x1072205c9d904a2 0x1c6c022845f8cf6 0x16f405182ff188a) (w 0x16861648b9a8a33 0x66471e46098146 0x10a446880c711e6 0x27ac034810f18d6)))))) (q (q (q (q (q (w 0x2cb429285091a22 0x2b046d58aab1236 0x125435686af0d62 0x3f7c4528c750f02) (w 0x252405182ff0dda 0x3e7c48981a70c22 0x1e6c27389e706ba 0x18243f687f51436)) (q (w 0xcc4ec8039115e 0x1826051840b1dba 0x259412d8b9513e1 0x407a381c0a30592) (w 0x244c7ef86af0d62 0x1c0c3f68a1b1f3e 0x28c01989d906ba 0x32433981db13ce))) (q (q (w 0x22bc2058edd0c12 0x387a0edc9d90072 0x17d433f440b8d9e 0x1cc30a80610d5a) (w 0x28c17f832f152a 0x76c2058611096e 0x182678e8db680c3 0x76c05182ff00c2)) (q (w 0x381c11b845e80c3 0x18421d8ec51c26 0x1bb40ed861107fa 0xbea030c0a305fe) (w 0x30da073c2d901ce 0x279a0edc2c9039a 0x1b347ef82378052 0x38e2030c0611396)))) (q (q (q (w 0xe04167443b8d9a 0x2e8400f886c859f 0xbfc3ad8c7b1d66 0x117e1ae82c90dd2) (w 0x80e1da82870405 0x2e8400f80cb0f11 0x28ec74a46159e7e 0x32bc39e88a103e2)) (q (w 0x3cf45ff46738e2a 0x26f4626896f1206 0x1ab43d986730f02 0x28c16489bb152a) (w 0x1bb4197835d1812 0x236c461467f8c26 0x7c445a8c0f102a 0x1e044de8b5b183a))) (q (q (w 0x28c33f838b06ba 0x1c4430986ed1812 0x1e4233fc613065e 0x3e9470c8107003e) (w 0xc1c6f182e305ca 0x1d6c401879d1702 0x1c0e37482c905fe 0x19fc387c91500c1)) (q (w 0x102c019467f865e 0x272233fc67f0e37 0x19fe33f879912ea 0x239c6708ea9120d) (w 0x1ab43398523097a 0xb2430986ed152a 0x2454030835d0146 0x9444e6871b065e))))) (q (q (q (q (w 0xe2475942518cfe 0x1424339471b820a 0x9444ba87f88f33 0xd74339870e84a3) (w 0xb2435686130dda 0x1454051840b0066 0xcbc19486c9052e 0x946128867f096e)) (q (w 0x3b8c0e1c03f0385 0xdc65788ab1006 0xd74371838b16b6 0xc140e183028653) (w 0x1abc54241c38592 0x94612886ed152a 0x26f2205ca3b1425 0x5fc180461392e6))) (q (q (w 0x5fe17f875b060a 0x19fe051838b00c1 0x19fa385c6cf0e15 0x3b74019467f9602) (w 0x1eae38580328e1f 0x91c1558ad70c85 0x118c3f588271102 0x3af43a984f1088a)) (q (w 0x22d465782478e66 0xcc16480ab1156 0x1d6c37685dd1832 0x255c4ef867f05fe) (w 0x1c5405186e304a2 0x13c63058b0100c2 0xd74321cc190065 0x13c6376860b09e2)))) (q (q (q (w 0x13c627880d30ff1 0x22d46578d13048d 0x1b8c38a80ab1156 0xd7416482ff0eb6) (w 0x209c27987de848f 0x182279c4630c5e 0x1fe412387339602 0x1774051867f1eae)) (q (w 0x200c7cf47b389e2 0x15bc45a895511f2 0x153c7a18ebd0ad6 0x408c1d885b10922) (w 0x148c2848a9f035a 0x18435689530ce6 0x1e045808fdf14c2 0xd743d9860b18ea))) (q (q (w 0x1fe405186ed0592 0x1c3c12884f11eae 0x15be31b803289e3 0xfe47818b330c65) (w 0x12fa319c6670906 0x2e8c1d044bf8956 0x16e0d2805a8c6f 0x3aac037867d016d)) (q (w 0x19f627886cb1c6e 0x19f44df84e709e1 0x38408a467d834a 0x354403783e30792) (w 0x91a3d9c1a50c22 0x1c3d947df8716 0x19f602d867d0f67 0x3aac60c86770f81)))))))) (q (q (q (q (q (q (q (w 0x18142de86cb0dda 0x1f0627882511c6e 0x60c3dc811f02a5 0x9d41de83a1101e) (w 0x25c02c80b50552 0x28d203ac075034a 0x2f5403080750f66 0x23a40cd83630a3a)) (q (w 0x28c33e87c100fe 0x327a03ac4f1000e 0x19dc2ea407f98fa 0x3aac2788e370b7a) (w 0x62a33ec6050d96 0x18409b85810eba 0x28ec1ee8c1d191a 0xb8c13e87ed1c5a))) (q (q (w 0xfe41e581c503ce 0x1fc6d584750cfa 0x306401982c906ba 0x28c17f86ed1d56) (w 0x16f4365800704a2 0x1fe2788e370c0a 0x36ac1fc83e50bd1 0x16f4302807f0006)) (q (w 0x94405182ff0dda 0x4de750803280ff 0x9444ac82d30e65 0x2324171c4f10146) (w 0x24fa03ac07500fe 0x1264464407f8b02 0x3aaa171c07505c6 0x13c471b86cb0cf6)))) (q (q (q (w 0x309a03ac07505c6 0x91c47c42e38c0a 0xe2c1718033189a 0x17742de893700c2) (w 0x1cbc27882510146 0x41412c870e88eb 0x11d44848389032e 0x13c405186e900ea)) (q (w 0x1d417189ce80eb 0x24dc3ef806085c7 0xcc39780a30bba 0x25544e785bd05c6) (w 0x31ea03ac25100ea 0xcc16482e3839a 0x13c41c481971dba 0x28c128895500ea))) (q (q (w 0x1a4c2348d6288eb 0x24fc03f8665186a 0x2b5c03082a90eea 0x13c439785dd048e) (w 0x2414128895500ea 0x28c164860b08ea 0x182c33f864306ba 0x3b446c407f8dda)) (q (w 0x1e7428e81b688eb 0x32407682e511b2 0x205410141b786ba 0x2d6c12388b512ba) (w 0x1cbc17f875b183a 0x28c2ee873306ba 0x1fc03a84f104a2 0x1bb430586430cfe))))) (q (q (q (q (w 0x1fe39787de80eb 0x18220fbc1f700e9 0x1e62101c0a305fe 0x37467a81670d86) (w 0x16c05984290302 0x3a3424980831b76 0x236427f8cef1e86 0x91c0f888f91176)) (q (w 0x1c37685dd16b6 0xb2430580750e5e 0x6740cb818d1caa 0x13c41da82a9076e) (w 0x19fc0fb803306ba 0x13ca0c0c0a304a2 0x1d4c7d28439051e 0x28ec5738f430632))) (q (q (w 0x203440784ff19de 0x6040f8895d11f2 0x1c5401b8b5b048e 0xd7458080610dc6) (w 0x17740fb80330592 0x28c12882ff0eb6 0x182c03a84f10e5e 0xa944a940618cfe)) (q (w 0x33bc33986770a2a 0x13fc2de8e371d8e 0x91c0f8895911f2 0xb241ae8c4d16b6) (w 0x1bb42ee8c170066 0x13c439780a304a2 0x18433f860b00ea 0x108c49440618e66)))) (q (q (q (w 0x14642378c151c76 0x16f471b8e071d8e 0x28c17f86ed0d96 0x184403084f104a2) (w 0x60606989ee80eb 0x1bb43088c1900ea 0x1840c0407580c2 0x7de25582de8303)) (q (w 0x30640fb80d3052d 0x1bb403a85bd0c0a 0x381c0c0825100c2 0x94405182ff0302) (w 0x6063b78b6c80eb 0x12fc5a886331c75 0x19fc79f88f101da 0x1b342e084f105fe))) (q (q (w 0xb24376861117e2 0x25f401981cd0146 0x944069896300ea 0x80c14b407580c2) (w 0x34c03a806104a2 0x1d66538dae80c3 0x258a051c009086d 0x16ac7bc40d39e32)) (q (w 0x23920fbcb9f01f2 0x9d4046420386c6 0x28a046c0b5015e 0xd3c5d040a3801e) (w 0x91e3c08930815f 0x2eb463d863d164d 0xe2412c425186ba 0x92c32b8e4084eb)))))) (q (q (q (q (q (w 0x3a0c5d38b290536 0x6b42a5428f892a 0x10bc21385ad0b6a 0xb7e293881e854b) (w 0x137a211c5371c35 0xe2c12c44378962 0xb241c58ba088df 0x2b444118da889e3)) (q (w 0x18401e824303ba 0xf6039832b0c52 0xcae4ab8ecb12c9 0x30647e1800318ad) (w 0x1846f786b71b1a 0x13ce78b83e10c3a 0x13f44ab8eb70315 0x3c1b9880f09f2))) (q (q (w 0x119c02588f915ce 0x106c67082e50892 0xb240a388d9083e 0x3cc076805f06ba) (w 0x13cc0648bbd1562 0x18746de83e1129a 0x13fe2678953122e 0x19042cf87170ed5)) (q (w 0x14741ab87350c7e 0x25744a781b70336 0x1fd442c80ed11b2 0xd74172879d1156) (w 0xb7c70741b78192 0x107c23c81b712ae 0x286c6e88bbd00be 0x3241ae82e50fda)))) (q (q (q (w 0x2534164806112b6 0x15ac7a141b7877e 0x31a42db85b10916 0x1b4c06084c885bf) (w 0x4e2060c7230a5a 0x102209cc4af0afe 0x200c5c0451992be 0x16ae40d80328aff)) (q (w 0x17a61ea81d3186d 0x205a302c0ed16a1 0x3394019427184e2 0x16262c4873a8c13) (w 0x132e35586bd0995 0x1d2305c3f71da5 0x260442446119786 0xf840a346338e3e))) (q (q (w 0x19ce3068dd2828f 0x368a33bca550065 0x19ee39788d901a6 0xb944ab8623048d) (w 0x3244b0835d189a 0x64433d42478592 0xd74278467b91b2 0x11d233ec0c91562)) (q (w 0x19f64a9867d0322 0x19ec07582470065 0x63476642478cfa 0x9bc00e8f7a8cf7) (w 0x374448084c10e72 0x1ee45388a1f01fa 0x203440787cd1436 0x3954350869f0e32))))) (q (q (q (q (w 0x21244ab8035173a 0x37c07786cf1bd6 0x25744a7803314c6 0x1b9c1c489650192) (w 0x34c4b0806112b6 0x148c12381910e5e 0x34c0c88e9311b2 0xe24064872f11b2)) (q (w 0x2a4478f8956803b 0xb944aa8ae7101e 0xcc164835d174a 0x32400e80eb1c42) (w 0x76123838912ca 0xd746708f9912a9 0x91c4b280c91562 0xca123c01d12a6))) (q (q (w 0x34c1ae80f781ee 0x2b9c53a467d8e5e 0x19f41db880f1562 0x254c1238957032e) (w 0x760648389003a 0x29b2123c7770e15 0x1bac430467f8ae2 0x1c3e24888908ddb)) (q (w 0x1c7e3368f110ec9 0x1e2c399cdd10fc1 0x203408087b71436 0x35c05d84b903a2) (w 0x2e8460283b71d66 0xb2447c81970712 0xd7456d85b90dce 0x298c3578959129a)))) (q (q (q (w 0x40547518ec5064e 0x1844ad895d129e 0x254c05dc7750dde 0x12e6377877510c2) (w 0x10ec4e283e712b1 0x32bc3a88509045e 0x1b7c4a788ab116a 0xe1438a806112b6)) (q (w 0xd74767854f024a 0x1b342548eb10192 0x3cec39687f687cf 0xb1c79889ad04aa) (w 0x1e7417482e5038a 0x153c092837f07ce 0x184278894d1d9e 0x25941ae86ef0856))) (q (q (w 0x3ac406489630972 0x11d212ac6cd0952 0x12a475882550336 0x38845a542558d9a) (w 0x22ec249808300b6 0x6340cd819d11b2 0xc9c3588f6287cf 0x2d641bf8f671862)) (q (w 0x9544a9851507ce 0x1bbc626835d11f2 0x9564b184b912ca 0x9541f3c8c10065) (w 0xc543ba8f6684ab 0x150446c8c1b1caa 0x1adc60c85cf098e 0x3ac44348bbf2006))))))) (q (q (q (q (q (q (w 0x12dc531881b1e5a 0x258c55780330d9a 0x30743ba896488eb 0x150460d8315129a) (w 0x1adc60c85cf098e 0x3cb47588869177e 0x1b344aa8a631036 0x258c12a8aaf0066)) (q (w 0x11d623a880d1476 0x36342248623083d 0x245c75884c7095a 0x6da25cc3db0d9a) (w 0x25641ed84b90c46 0x11d44aa84b709fe 0xca0dbc25512c6 0x6dc51c40eb81d6))) (q (q (w 0x25920dbc25512aa 0x1e744558caf1d46 0xedc1de82890616 0x14740cd8797101e) (w 0x13fc01a88d912b2 0x1b3433e8bbd01da 0x253c27389531562 0x956064896312ba)) (q (w 0xa266778a431e85 0x23e400e8b651299 0x9544aa80610512 0x203200ec963036e) (w 0x69474542559b2a 0x39fc4c18f428617 0x23e462683e688eb 0xa264b181b70512)))) (q (q (q (w 0x254c14480bb12c9 0x3a747a140bb92c6 0x12a44938ecf09f2 0x740db86ef0176) (w 0xf8c6c684188177 0x1b3448b800501ea 0x3d602f8424800b 0xca144c46908da)) (q (w 0xd7451e42d985b2 0x2fa45bf894d0066 0x21247c589650b1a 0x744b180050512) (w 0x152428480bb12aa 0x3d0c234846d0b2a 0x45a002c1b709f2 0xf9e0c6828994c6))) (q (q (w 0x11b448b8d8d0849 0x1b3426484ad08d2 0x1426484ab1e86 0x28e400e81b70d9a) (w 0x3cda002c0bb12aa 0xcc53184ff1096 0x2592212c4e712a6 0x139c4a98c4d1f16)) (q (w 0x3d2212c8f9084a 0x21247a183fb0906 0x6dc72e84bf1c36 0x147446c8509003a) (w 0x258c28a89530d9a 0xac60680ac81eb 0x18cc1708849004e 0x6341f38187098e))))) (q (q (q (q (w 0x255400284250d1a 0x66c46c89630176 0x9e00e819d1176 0xd22056c15d154d) (w 0x59409588491bd2 0x1a342178081015a 0x274013819b11b2 0x744b18005084a)) (q (w 0x25540ce88bb031a 0xe842c440058176 0xd7451e8965000a 0x10944a680f5122e) (w 0x40744b180bb12aa 0x67445d818d003a 0x28e40c6801d0512 0x2552002c0bb12aa))) (q (q (w 0x1b3425f40279472 0x14013cf43004e 0x740db819b11b2 0x18dc73f40058176) (w 0x19ac3ba84830c46 0xa241ae8bd512ca 0x245c570901d129a 0x6dc013814302de)) (q (w 0x7405d8955084a 0x7600280f512c6 0x9e1bf8bc51ecd 0x228c01382551ca9) (w 0x256c4aa86e512ca 0x1dd4385402780c2 0x9e01980270dd6 0x1c6422f8a1b0e65)))) (q (q (q (w 0x253412f880d0d42 0xe9c1d08e55173a 0x1bac3ba847506fe 0x1844ad891712ba) (w 0x2b63668faa8103 0x2ddc4a684e712a6 0xb8404089651146 0x23644aa8425004e)) (q (w 0x3d4002801d01a6 0x164b181b70176 0x2e740cd86a11741 0xdc4019401d86b6) (w 0x2060eb8032804f 0xca07ac32d0065 0xbf4019415d85f2 0x6de17b803282cb))) (q (q (w 0xca079c0f30065 0xbcc01941d785f6 0x97e520803284ab 0xca07dc2e101f5) (w 0x3bc01940df81be 0x3e607c803281df 0xca144c2ef0065 0x1b5401942ef8d9e)) (q (w 0xbde36d803285e7 0xca17cc6d90065 0xc7c01941dd83ba 0xb5616a803285f7) (w 0xca16bc2d70065 0xdb401942fd86d6 0x77e0ef8032863f 0xca0f1c1e30065)))))) (q (q (q (q (q (w 0xb8419841e583ca 0x79e17081e6865b 0xdea0f7c2e103dd 0xbb4019433185c2) (w 0xbc6178803285db 0xca1a4c3750065 0x2edc019436b949a 0xdc644c803286db)) (q (w 0xca1bacb730065 0x31fc019437b96f6 0xf9e44b80328743 0xca212cbbf0065) (w 0x2dd4019445f9836 0xfd61fa803288db 0xca23accad0065 0x320c01944b99902))) (q (q (w 0x1526682803289ff 0xca071c0e30065 0x358401945899a7a 0x173e5cc80328b1b) (w 0xca319ca490065 0x361c01946379a52 0x1a3644a80328cfb 0xca367cf070065)) (q (w 0x379c01946d599ee 0x1b6e3ca80328db3 0xca385cd9f0065 0x17dc019472d9e12) (w 0x1cce66880328bef 0xca39dce0d0065 0xb846f047519bb6 0x1d763d080328ea7)))) (q (q (q (w 0x1ea23b2c7cb0065 0x2994019476b85c2 0x1e665c880328f2b 0xca1ecc3d90065) (w 0xb847d847a19aaa 0x1ece55180328f53 0xca3e0c8330065 0x110c01947cb9916)) (q (w 0x1f7e77380328887 0xca3fbc2e12025 0xb841bc481b9d92 0x5260a4803286f3) (w 0x39e240fd0030065 0x1044019482385c2 0x209e1708e6c8823 0xca419cc170065))) (q (q (w 0x9340194849925e 0x5b6170816c849b 0xca108c2110065 0x83c01940c38186) (w 0x460088032841f 0x5d2425cb210065 0xb84038417585c2 0x21a659a803280e3)) (q (w 0xca440c97d0065 0x2e4c019488d9796 0xa4e14980329123 0xca44ac9230065) (w 0x224c01941418282 0x225e17088bc9127 0xca073c0e70065 0x7dc0194899964a))))) (q (q (q (q (w 0xf601e803283ef 0xca0a3c2e1028d 0x124c05b4033848e 0x271c03089c0848f) (w 0x9d6082827485c3 0x2252454c2c91ce9 0x225608b811b00be 0x22ee170803913a1)) (q (w 0x75a45ec80f0671 0x4f217ec2d705fa 0xd9c5d248c189fa 0x15cc72248c981aa) (w 0x208634b882091b7 0x240628e8a211699 0x341a48ace5d1355 0xbec0b2491f8952))) (q (q (w 0x2eb42e18c7a9247 0xd7438a838b0592 0x115e2b984568b87 0x38c2497c0070851) (w 0x1c1e5493787fe 0x24ba49dc81701c2 0x1aa449b881701c2 0x24be25485931512)) (q (w 0xffc5228c87001d 0x1cc449d8e30927f 0xf2249dc92f0952 0x24ec35484c5127e) (w 0x12a440b80e1000e 0x1c1e4493b925e 0x1cc426383e30793 0x12a449d84c90d52)))) (q (q (q (w 0x295c0094731925e 0x132435487850e62 0x1cc6254892f1276 0x4a2b1c7150ac5) (w 0x1cc42998527148a 0x106472380228a67 0x291c21640238986 0xfdc53784a90046)) (q (w 0x1cc42b88405000e 0x11ac65c84950a66 0x3d466a40238e62 0x272c5ef8b8288d7) (w 0x7e48178ea311c6 0x271c3de870112a6 0x14ce3fb85e08987 0x1c0429984c3137d))) (q (q (w 0x130e4e3846b138e 0x2c3c18186a31b35 0x1e161778ad48e63 0x1bd4393857d0ec5) (w 0x22be01c88ae925f 0x57249dc8931acd 0x2e0249fc6a90d72 0x250e164830702e2)) (q (w 0x109c217854b0761 0x31a47f085b69293 0x192430c85d292bf 0x37421445d387ba) (w 0xccc1b4496781d2 0x205440183b71dc6 0x3aca199c38b0dc6 0x23924b8c2c906b6))))))))) (q (q (q (q (q (q (q (q (w 0x18540648127185e 0x3acc5d08c0503fe 0x274436f899d1692 0x24141c582c900c2) (w 0x4244624615806e 0x18540cd819d11ca 0x3a8c4ec8037120a 0x13ca084c9bb0d9a)) (q (w 0x66c47280ed1826 0x299a279c92d031a 0x2ff46f8832f00e6 0x2d240f881f912aa) (w 0x13cc30e806113a2 0x13cc75189d889e7 0x13ce4dd82c90d9a 0x37bc016827d03cd))) (q (q (w 0x1ad435b8fc70f1a 0x6473889868c2b 0x255403089d10bf6 0x275c1ae8dcd13b2) (w 0x2d6a00cc7070ef6 0x3c844c3497383f2 0x273400c89cf12e6 0x1dec3c089d913ae)) (q (w 0x1c1c03089d11b9a 0x261c378801992aa 0x30e24bac95512e6 0x21941da8b13055a) (w 0x347421a837f0f3a 0x22c461888ab114e 0x17ec3d18735101e 0x273c09385150b72)))) (q (q (q (w 0x1ac436686cb1376 0x1b7c38a835d133a 0x10d64aa8973130e 0x275421a862312e9) (w 0x274403089d4886b 0x1b2c59b4435886a 0x23943a489d692eb 0x1d261a6835b06ba)) (q (w 0x2e124becaad1d89 0x219c00dc2230036 0x2ba43f982290fb2 0x7e43ed863d0e92) (w 0x36fc0ba42238bf6 0x49c3c08223130e 0x273c03089d112aa 0x275423589d50e02))) (q (q (w 0x1a847768820824f 0x20820bac38b15fa 0x2a64601422390e6 0x142465d4749941e) (w 0x1c5439e8b4916de 0x275c1ae897d0716 0x210c07a82c90a66 0x274480d898703f2)) (q (w 0x14ce4aa86cb00c2 0x14ca1c9c1f90725 0x49e4ea81270f02 0xdc62fb893906e1) (w 0x49e4ea8701024d 0x7c40ce8c0f1189 0x27341648b5b04a2 0x189438a838b024e))))) (q (q (q (q (w 0x27541b889d50d96 0xdc435a870c86e3 0x2754312832f0d96 0xca41e282e486e3) (w 0xca628a82c906ba 0x273460489bb0c86 0x14ce4ea8625024e 0x80c2fbcb550771)) (q (w 0xaec4628141033a 0xf20a0c2a90586 0x14cc3548141096e 0x2754197838b06e2) (w 0x1b6201ec127139a 0xcbc01e89bb01e6 0xdc429986b90d52 0x14544dd403d93aa))) (q (q (w 0x1aa44e6803d17da 0xf609385330d6e 0xf41ae83290211 0x275409389cd06e2) (w 0x276201ec9d51fb2 0x2754197803d1ca2 0x275c7cb89d4807b 0x2541f6403d807a)) (q (w 0x38943e388df057e 0x39444ec8c4d120a 0x176c43b89d71f86 0x104c03983210d62) (w 0x24b46de86291d12 0xcbc09389cd00c2 0x275401e89870de2 0x37145a3880c807b)))) (q (q (q (w 0x7e436f8127139a 0x1844e8803d12aa 0x3d41d6409593aa 0x23140d588e50fc6) (w 0x157c4ea8399012a 0x261a084c127139a 0x4264ea81090396 0x273c4c38389167d)) (q (w 0x27447628ab32036 0x176c01e895500c2 0x27643b78721155a 0x4264ea89d70212) (w 0x2f6a0a0cea313a9 0xe243d5837186ba 0x1844e886e703f2 0x1dd4375803d12aa))) (q (q (w 0x40a44c3441393aa 0x4240c689d50826 0x42401e84348827 0x49c4e6841313b2) (w 0x190c30b868c8a67 0x14cc209816f007a 0x80a299c9d50de2 0x371480788c50356)) (q (w 0x7e450e88b5102a 0x27647118533130e 0x27440b781090826 0x49c4e689d500c2) (w 0x4260c6803d12aa 0x1eac43090251375 0x2ab44078ae70eea 0x7e4807833913b2)))))) (q (q (q (q (q (w 0x6344ea806113a2 0x25540d288c5056e 0x67c4728203007a 0x273a209c109120a) (w 0x3f5c1638f470be6 0x69446282b706f6 0x67c472803d12aa 0x49c4e68109120a)) (q (w 0x27542098987064e 0x2fd41bf81648a67 0x14cc4ec86df086a 0x104c4c383270de2) (w 0x27344ea806113a2 0x231415b818d024e 0x80c01e8955034a 0x104e0848905033e))) (q (q (w 0x10d40b2837f0bed 0x69446282b7031a 0x1474101803d12aa 0x49c4e6819f11ca) (w 0x24144ea86f1064e 0x1dd435f45338212 0x2754193853313b2 0x104c2a78109120a)) (q (w 0x2f5480a89d88827 0x275428e8203031a 0x67c4728413130e 0x49c4e68109120a) (w 0x1f2427989ce8a67 0x2b9c29980f515d2 0x104c4c38339101e 0x49c4e689d50406)))) (q (q (q (w 0x231415b819f11ca 0x241401e8955034a 0x1dbc76242038212 0x3d1c4ec8aad139e) (w 0xd6c16482b71692 0xce603089d103f2 0x275419380f5130e 0x23940c68127139a)) (q (w 0x25540d288c5033e 0x275c0848905007a 0x275c7ae84138406 0x1f7a279c9d50406) (w 0x275c4ea85f90ef6 0xfcc6cd45338406 0x14c02a86a305a2 0x2c3c2998d6516fa))) (q (q (w 0x254406855d1436 0x261c0fc838b1b8a 0x1844e8899d09e6 0xadc0c68127139a) (w 0xf44aa81a5118a 0x24cc4ec8109120a 0x275410189d70826 0xce47ae8986812b)) (q (w 0x80c4eb8413012a 0x67c0d288e5118a 0x27540c68109120a 0xf44aa8127139a) (w 0x4260e589d4812b 0x5062ed814113b1 0x1a645c2802104c5 0x1fdc00c42038592))))) (q (q (q (q (w 0x21cc10189cf0c2e 0x1ffc57388630fb2 0x7e40a08b830ff6 0x1844e88109130e) (w 0x176c01e895513aa 0x50681489d48213 0x2c3c5c083810945 0x2ba432087ed1436)) (q (w 0x98e37381f90fb6 0x27444e78141130e 0xd744aa89d500c2 0x4244eb843513b2) (w 0x50601e8127139a 0x10d455686170031 0x49c4e6810913ae 0x275401e81410d96))) (q (q (w 0x1bac3ba87aa8033 0x3d404a8894807b 0x1ffa00cc9d50032 0xb6417a40958446) (w 0x49e16c81b68213 0x39ca0a0c0eb0239 0x36344a8422381da 0x51a17acf17000e)) (q (w 0x120c05141478c32 0x12ac17a83398892 0x14743cb43f39e2e 0xfcc0a3441386ce) (w 0x112c23380a2828f 0x1b5c3108a770836 0x363425586c107c2 0x51c17a8f17000e)))) (q (q (q (w 0x51c19c86ce828f 0x51e78b84ab05ea 0x13d217ac6071df5 0x243c20981930ab6) (w 0x64e4f188ef1412 0x107c20b805f0795 0x106c03988228673 0x1c1e589b1079e)) (q (w 0x8641f083a11e2e 0xfce30c86d7028e 0x3f6419786890f51 0x14640a544139e82) (w 0x1854383870d021a 0x39cc11183a10826 0x14b427e84f905ea 0xce42418449001e))) (q (q (w 0x1c78b86d70432 0x1341ff8147128e 0xf8430c805f0836 0x43428c81928297) (w 0x720c9c0190192 0x46c0d8818b06fe 0x23bc4f180c90326 0xffc025814b1412)) (q (w 0x106c27c84fd0a5a 0xfcc02f800f05ea 0x142473982230742 0x12544a3844908f2) (w 0x186419c84830932 0x3c5c36b81470432 0x2f52025c00707c2 0x12ac051414786c6))))))) (q (q (q (q (q (q (w 0x205433440a3895a 0x62e1b188e68297 0x64e39f866f08d9 0x88e390875f1f71) (w 0xbd64ab800512c1 0x39ba0d4c1a90b5d 0x78c0eb43398ef2 0x1e4467187e487c3)) (q (w 0xe562af839487e7 0x255a209c3a912c1 0x258420980bb0046 0x25843c08e588827) (w 0x121c0d385b4886b 0x25843c0843506e6 0xe24082897086e7 0x301c1c880bc8897))) (q (q (w 0xc9c13a894c817b 0x104c4aa86e50066 0x37ac375806112b6 0x2f44b289610d9a) (w 0x258c0c8841312aa 0x14d429b88d901a6 0xce1b988f9086a 0x1bac5b6866b094d)) (q (w 0x924366876f122e 0x25840198957000a 0x25840e580048493 0xfca0e5c03312ae) (w 0x3cfc51d80d103a2 0x41c066880d09e2 0xb244ac8e5501fe 0x16ac3fb835b12e2)))) (q (q (q (w 0x25347b3877b0bbe 0x9244b288a30396 0x1b944a7895d0336 0x1844ad841312aa) (w 0x25840198957000a 0x177c35b8bf68397 0x140e588d90493 0xce4b0803312ae)) (q (w 0x1a2a0c0c6eb0301 0x2aec253846908e2 0x1dec01986170c8e 0x338c3f041cb92c2) (w 0x7c0e88a3b10da 0x3cfc4b88ba1101a 0xb241ad819b1caa 0x2a1c0868eae86e7))) (q (q (w 0x3341b9895707e7 0x92446c85ab0592 0x1bc44b28f67129a 0x177c7518a9d0d6e) (w 0x25743bd81cb12b2 0x255437286cd129e 0x2584030895b0826 0x3b8a0e5c0330a9e)) (q (w 0x22c4401880509a2 0x3d9c38a8e2f116a 0x104c4aa86e512ca 0x256c2dc80330a9e) (w 0x72c4b1896100c2 0x16ac376894d0592 0xdce4ac89611b7e 0x7fc4018cf91f89))))) (q (q (q (q (w 0xb2475e8b6f116a 0x10d64a68f6706ba 0x259438a8dbf0b56 0x2584030895b129e) (w 0xcc2a7841312aa 0xdcc2e081cb12c6 0x1e044b083730dba 0x25840e5800512ae)) (q (w 0x72e37883208067 0x2aea190c6ef0bc1 0x10d407a43738ef6 0x350c4d18e7112aa) (w 0x258c002871512ae 0x253c365861706e6 0x1bfa209c74f0b82 0x258221ac3911b02))) (q (q (w 0x2ec4ab44138826 0x194c7a140bb9a86 0xa0451985830afa 0x258436580050302) (w 0x104c4b28033122e 0x255c4ba896088cf 0x104e209896508ce 0x104c4ad806112c1)) (q (w 0x2ee1b980ba8827 0x35642868463087d 0x2ee05d896086e7 0x2584002897512ad) (w 0x10fe01980bb0502 0x25942b38e6111f1 0x25840028957087e 0x153c05d89550502)))) (q (q (q (w 0x22ba05dc0330826 0xd6c2784413994a 0x13e04f804e887f 0x12233c61d1065) (w 0x129e4b080058752 0xcc4a984e712aa 0x33c0ff8fc489e7 0x32bc53a873d1156)) (q (w 0x298c1ae82c91262 0x3b14378894d1ece 0x3b2c1958cd50f02 0x184365861d12b6) (w 0x254c4a788af12c2 0x2ec28485c10066 0x3d0a067c4f312ae 0x255c05d853b0a56))) (q (q (w 0x51476240bb89e6 0x2554377882b0642 0x25842798957019e 0xc865228f42828b) (w 0x25540a28a450175 0x2ee2798957019e 0x33e29d852b0641 0x6b416f878112c1)) (q (w 0x1c7c1b740cf819e 0x516246864d15e2 0x33e06784a712ad 0xb7e5da866b0e99) (w 0x1e043118d69051d 0xa0405d8f4300c2 0x2ee01980cf12c2 0x14ec24587810b6d)))))) (q (q (q (q (q (w 0x6e2140c1ad12c2 0xa0405d852b0f02 0x33c4aa903712c2 0x259205dc03312a6) (w 0x338449888f9193a 0x34c31187df1152 0xe417a89610f02 0x23640198953115e)) (q (w 0x35423540cf8176 0xe417a8961019e 0x2ec46c803312a6 0x33c719894c819f) (w 0x254c01c82f512c2 0x15ec3e840cf8066 0x20e426086a50d3e 0x1abc65040d397d6))) (q (q (w 0x144ab86231daa 0x2baa140c0cf12aa 0xa044b28931204a 0x258c3c2878119aa) (w 0x1431183a912ae 0x2ec46c803312a6 0x32ba002c0cf12aa 0x144b040338a46)) (q (w 0x2ee29c8aee800b 0x33e4cd80611dd5 0x266a140ca870679 0x69c54342f58ad6) (w 0x3cc44986768643 0x1ba40c8844a8657 0xb5417d86d88897 0x2ecc39a446b81e6)))) (q (q (q (w 0x129e6cc89848917 0x13ce4b787ef11e1 0x37fa184c3091309 0x34a1f4c00907d2) (w 0x3c4c20c40d381aa 0x916122800489eb 0x143635686c3036d 0x6da0efc1df0009)) (q (w 0x572299c6af0d8a 0x1b1a2bdc0df05b2 0x1cec4d8414f829e 0x37c09345ab9d9a) (w 0x176e04b89b0824f 0x138216bc2d70695 0x11e08c80470a66 0x172a1a5c4891335))) (q (q (w 0x33344fb453390c6 0x87c11381f90bf2 0x17ce02589ec8bc3 0x122fbc03b138d) (w 0x122c53a405d80ba 0x262a245cae7143e 0x147439c46078096 0x904002461586ce)) (q (w 0x14fc296800e8483 0x133c753814e8c43 0x11d617d8474829f 0x12a477980c11769) (w 0xac43f340c187fe 0x32541db83bd070a 0x35e44004629871e 0x19be2ad8a31020a))))) (q (q (q (q (w 0x1b9c714806113a1 0x64445c468985fe 0x66c00a468d8332 0x65c46946999116) (w 0x3ac08b46bf8336 0x540c888f68d8f 0x23ba00ac0ef01be 0xc5c02c86f10d1a)) (q (w 0x300400a8c5b0236 0x5617d818d05aa 0x266a33dc2fb0cf5 0x10a421684330822) (w 0x3edc00380ef01be 0x5617d80150cf6 0x3e6c18b86a90849 0x104616a894b008a))) (q (q (w 0x3ac33dc2fb1801 0x6644734015802a 0x1d743e088b7118e 0x44c0318025127e) (w 0x1c17d818d01de 0x24344454025802a 0x3ac08988930822 0x1a62031c00705f6)) (q (w 0x19ec06f81139c2e 0x18c4738199118e 0x5417d818d120e 0x44c45b4063804a) (w 0xbec07580df0d7e 0x18c6008025002a 0x1b1c473402585f6 0x540128191032e)))) (q (q (q (w 0x1200ac18d05f6 0x186425040259aea 0x1dfc05d4063892a 0x44e0d58a7c8177) (w 0x351a208c1ab1d19 0xea44d844a18932 0x2f7c5c1885a8cf7 0x2134375889b03f2)) (q (w 0x208c2ef84c510f2 0x1dec7cb8dbf000a 0xf241e7899b019e 0x10a4219842d079a) (w 0xe8442986d3000e 0x33e00383cd0792 0x10cc067867b1251 0x214c003842d0852))) (q (q (w 0x10b63138004819f 0x39a313c6e90d11 0x1cac09c40e785ee 0x7de17b81f68273) (w 0x22320c0c6c90301 0xd7440f467b85f6 0x18b63168d588d13 0x22ba06bc0d70bd1)) (q (w 0x12c23545e99192 0x4b61ce812c88d7 0x9d2346ca3717dd 0x1d040c942758dd2) (w 0x34e1b380d28327 0xb5417f8b1d1711 0xcbe19780048d33 0x189400246cf8e22)))))))) (q (q (q (q (q (q (w 0xafe15f80048c4b 0x12040c0810009 0x186c002461f8c3e 0x183e30780048c37) (w 0x12192c3250009 0xaec00242c38586 0x8ae11580048577 0x12036c06d0009)) (q (w 0x19c002407380e6 0x7760ee800480cf 0x12191c3230009 0x8cc002431d863a) (w 0x81610280048467 0x12103c2070009 0x82c002420d841a 0x8c611880048417))) (q (q (w 0x1211cc2390009 0x8f400242098412 0x8ee11d8004847b 0x12121c2430009) (w 0x86c10a4005847e 0x84e10d8212842b 0x7aa10bc21b042d 0x86c0f341eb8436)) (q (w 0x8fe10d82c483cf 0x158a10dc21b0659 0x9f40f342c58dbe 0xcb6365878d0bb2) (w 0x1bbc2b1c32f0e19 0x1cc20d45d98d96 0x376236bc42d0da7 0xf2c36b46dd8de6)))) (q (q (q (w 0x2122376c0070792 0x3afa37fc2d505f6 0x2132380c32f0c4a 0x21e4196835d04c6) (w 0xf24067832701ea 0x26c40308885079e 0x139c42f42638dda 0x1bb44b988290e0f)) (q (w 0x2144442877510b6 0xf241e68429046a 0x18400384330e5e 0x98c38887811116) (w 0x28f2376c0cf1362 0x20cc383472b86c6 0x222c11a88510dda 0xf2413187110f02))) (q (q (w 0x10a41e680cf0e5e 0x188c4d880070866 0x35c11440cf9362 0x8d630b832c81af) (w 0x199400383cb0bdd 0x98e307885b079e 0x2c4a196c6b710c1 0x364c06743c9916a)) (q (w 0x90a1e5c32300ce 0x1cc12043cd80e6 0xc8c18b43cf8646 0xbdc0eb44298dfa) (w 0x91e16182468867 0x17be15f82bb04b9 0x10bc21389411aed 0xffc1048d52885f))))) (q (q (q (q (w 0xc8c03981191ea2 0x1cc216841c87ff 0xbd62b882f48ddb 0x240a383c77113e9) (w 0x2ca39cc9bb0aea 0x33a021c0b70086 0x374067474d80ba 0x46c08b89990ebf)) (q (w 0x12ca3c6c88f0edf 0x247c1388dd70a5e 0x2b3c1d282168967 0x33c75382dd1b26) (w 0x464034807300be 0x1f1e2f7868e8f53 0x80a3e8c3891d25 0x2b9c43187d910e6))) (q (q (w 0x85a3f7c7fb0ffe 0x187c2ec42a38546 0x187e033874c8bb3 0x2ba201ec03d13c5) (w 0x17ec16480d781ae 0xc9c19789bd1312 0xd7475190150d9a 0x1844ee85b9007a)) (q (w 0x135c6cd403d93c6 0x1b9450d8b0f060e 0xdf44ed430783f2 0xf64f1803d0dcb) (w 0x1bac01e85df0ff1 0xc1c3f6403d93c6 0x17ec2dc82c915d2 0x323c10b8312860f)))) (q (q (q (w 0xb5437f8e0508be 0xbdc07986f705f6 0x1a8c69a8d1a88bf 0x2c3c2f28d9b0cb2) (w 0x17960fc86e71436 0x462351c7750d9d 0x1cc08c474d81e6 0x100410685908fef)) (q (w 0x3be406382628b23 0x2894360847f0432 0x1bcc3a78a730be2 0x38c2131c6650b22) (w 0x19c1484591958a 0x17c624980b08523 0x190a402c6250d45 0x3fc40f346438c4a))) (q (q (w 0x90c16d85ee903f 0x3ae2410c3230852 0x3ba411c3dd0c32 0x20a608a811b0436) (w 0x20941ae851f1379 0x2734275883319a6 0xf44f389df1342 0x2f3c65944eb93c6)) (q (w 0x13ac62f811b031a 0x22d418c8cc308c6 0x286c4018a1f101a 0x1844ee86df0ff6) (w 0x279c1c58b2313c6 0xd8c6d14463807a 0x3ac07988e7137a 0x46408d818d0b86)))))) (q (q (q (q (q (w 0x2794591803d13ce 0x17e42fd86cf0ef6 0x13ae4f1806113ba 0x8245ac8f891f7d) (w 0xc5c28fc18d06fe 0xd7408c811b062a 0x39c40e589bd0d62 0x13ac4c486f1077e)) (q (w 0x2c8c367877b13ca 0x277401e89e70bf6 0x72e2fc89e300c2 0x32cc4de8a1f0065) (w 0xedc05e80f3101e 0xf44f3838b09e2 0x239a019c18d0192 0xcc1ae836301d6))) (q (q (w 0x46408d86ef139a 0x3c844c486cb0e1a 0x278c2fc81cb13b6 0x45406485a089d7) (w 0xdc43fd818d15ce 0xcbc07a81f91032 0x1844ee86df09d6 0x276c79089890716)) (q (w 0x279c4f185f90396 0xea430944eb807a 0x276c27589e50096 0x276a0e5c9e30396) (w 0x12c359838b167e 0x184c53087df1312 0x188c768877b1ce2 0x1844ee803d13ce)))) (q (q (q (w 0x13ae4f189e50d92 0x170e3bd86250d9d 0x13ae4f189e509d6 0x1b2e0f882a90485) (w 0x1c5416488ed04a1 0x1a142ea42518716 0x9440ef85d5848a 0x2624388803d13ce)) (q (w 0x2c8c38686b51ce2 0x9464f184eb0c4a 0x46c075818b0065 0x1bbc4e684eb0232) (w 0x39c44c48b230e1a 0x3a92019c9e30c4a 0x3b8c26881190192 0x118c019835d0592))) (q (q (w 0x273412889db0b72 0x39c438689890dde 0x1c5403089dd0dbe 0x1894591803d13ce) (w 0xc0a019c9e309d6 0xb2431584630d96 0x279c36f89a10716 0x13ac3128b23007a)) (q (w 0xcc36689bd05de 0x62e4f1806113ba 0x2f6408c851f0235 0xd740c58989062e) (w 0x1ac436682ef137a 0x189438880330d52 0x278c01e89e71646 0x13410b403389d6))))) (q (q (q (w 0x46418b829d1b82 0x1bc4019806117b2 0xefc79083270e22 0x188c4f18e710d62) (w 0x368c473418b93c6 0x46408d80eb031a 0x62c4c4803d13ce 0x94627589e301ea)) (q (w 0x3d447380eb0231 0x1d344de446393c6 0x3d4231836304a2 0xdca128c9e309d6) (w 0x20345eb8267088a 0x286c45588b51c22 0xeac0558b6f0e7a 0x9441ae82c91032))) (q (w 0xe2c0fc83930cba 0x1c54019818b1312 0x277c4d081cb09d6 0x278c03089dd0dbe) (w 0x19c03d13ce 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,421969742839352174943318742096617521856516),(2,8560081975006121230376),(3,163),(4,119860593524869),(6,139103724937380),(7,119860593524871),(8,127008962437172),(9,119860593524883),(10,12281348129),(12,1753174),(13,59156649663194098976360092661241380869),(14,4612122901679660310548),(17,15101255893),(18,136905573720104),(19,103915459944500),(20,17046683745),(25,15033499744),(27,572010483016966175),(28,16979255381),(29,136903426236500),(30,17114595424),(33,7674638256168252833927),(35,74356870853029284300251188),(37,1876181),(39,7637843850512110256263),(43,402911936814960922834865905627892243546116),(45,936836143399403655),(46,9195020328),(48,2040039),(49,139104194699489),(50,959381083127947397),(51,9195003944),(53,7674624745370176069774),(54,9731907624),(56,9371981943267929989173),(57,1122344),(58,1044958823239434373),(62,2988723844902211919876),(63,4686036000754431860777),(64,95118829191208),(67,8707854109071897763973),(70,515044717463179285298995593348),(72,1013430876330262687),(74,11474428817081627369510),(76,4422080338314117699579800034803847),(81,117112150016204),(85,130870573684141169553350697),(86,16711852215),(87,2287662006658413101076),(92,9039850439461139808403),(93,139103322087612),(94,4686035992508430024735),(95,5192871332234740295032563905962180),(96,9335052418626105172130),(97,1044961022799355956),(98,76473634987712128990503090),(102,4685936917164583174191),(103,9798992004),(105,4612100396326914007069),(107,17282053283486592224247271043323281449),(108,1918587497101152796676),(109,160627235338296661227070977358947600793621),(111,10000425012),(113,968361341596360756),(115,959370085729984564),(117,10537312308),(119,10000310324),(121,14295408692),(122,16711622708),(123,117108525670452),(124,117107988668468),(125,7822122130718134927413),(132,7859029134062616993844),(137,923325345322639495),(146,38386863039906499495460884),(147,1098981675520647220),(150,609128765908023778923649409168),(151,115758484614792717451845673),(153,986388934245384339),(154,9039904516195933970589),(155,1121499673254854708),(156,990912328974688415),(159,123709353918621),(160,828750302903599156),(162,633902378470293669815803723933),(163,4686035995256873549853),(164,1153060607593242676),(165,1950127360879861777),(166,8302034749398522790045),(167,1040449720550473860),(174,9002839868169239298100),(176,1148554259388358860),(177,9408969982263881269300),(178,1107989974287310900),(182,623988277066311086771828523061),(186,4685968447862754172966),(187,1071984268623061157),(191,6287839163020111044943508718927876),(192,9408979025201693687970),(195,999920074226901139),(201,626467785730337810705343070260),(212,8302034753246813479057),(217,2211017883516157902312198535028742),(218,11806488217657130016797),(219,9002857885867223187508),(220,140752589652125),(221,9445872500154369015956),(222,140204712960188),(223,8560329699926749085863),(224,1013431975707672733),(225,6287839156976330528628998995689493),(234,14647097636781151133702),(235,9002857882567748780084),(236,1153060607929073883),(237,257522057164172480027539349524),(238,90718635196456),(239,125905154768936),(240,1144031413340717084),(241,125905692565556),(242,125905155432500),(243,774709854475821097),(244,4612172457767900258321),(245,1026915284114505769),(246,968383332164542609),(247,1026915284114505781),(250,2150190453584585897409895756611588),(251,990909028358987828),(256,1153052362330144913),(257,7261984144513478249273217291558953),(258,100617059360808),(259,96218475716648),(260,100616522227752),(261,127005875298344),(262,127004801294376),(263,9335083923479846879284),(264,9076897063741529686068),(265,819750800901324841),(266,1035927981531652137),(267,1035923583015108649),(268,134154714497157),(269,1116994424627699753),(270,1153045213960839328),(273,631425893596650097140116676770),(276,93393320049403090404974596),(277,101716705206312),(278,292187098531873319065309487142),(279,2576175538225075449395465035399212),(280,101716033871912),(281,128105521143848),(282,75264081897717701884157993),(283,17047486590),(284,128104178720808),(285,6789194543930004275240),(286,8560118009300832780328),(287,797232803100098601),(288,8560118003803140194344),(289,8560118009300832550952),(290,8560118009300698333224),(291,7563885725885284810792),(292,139104932765853),(294,120960574447668),(297,9445746396066267529375),(298,846777896022474804),(299,175934544527408),(300,37783285573811974187515926),(301,11363649245956354228265),(302,102266259734690),(303,56825417196149820548546612),(304,1819512527668027438),(305,42374254107338315629355580154237321256),(307,14020966716627682312237),(308,13134550210374361653293),(309,15385147558008279416877),(310,140204713124072),(312,117111814070405),(314,4612077861835095932959),(317,31133566480215799031472148),(320,1139547060267827360),(321,138554371768461),(322,8458398706495535807934369781587988),(324,101715899752500),(326,886461786547801479550077362208),(327,5192925808245671562635258044776652),(328,117110337478696),(329,117110270623796),(331,138552828133500),(337,8486502191232848289833),(338,77380550627781392973037775),(339,4686035991407039340573),(342,1387177408666705956),(345,139103590449316),(349,11879702568),(350,102266460979345),(351,11879686184),(353,11879456808),(354,63473212974265539158703144723340951583),(358,8458022326779394266463513256206342),(359,4612217475622701891606),(361,38388006895679899986894865),(362,12282388532),(363,9224227824150619832372),(364,12013690932),(367,77380661276716789212479650),(368,14227914836),(369,37782658384512368349880352),(373,1445724206037172275),(374,103916265316404),(375,16712114228),(376,103914923008052),(377,16980549684),(378,1117016417613045964),(379,16443416628),(380,16443547700),(381,12416639028),(382,9002853371271070253108),(384,1396149973036613654),(387,31133566489225747199598633),(388,7822239228153448603702),(389,87421107708037),(391,67),(392,104465954168998),(396,14093884498194169839678),(398,101717106917416),(399,139100906020916),(400,139103322153119),(401,12416639016),(402,136901614297128),(404,38388006895679352244461621),(405,120960574742580),(406,140754200207571),(407,16711622696),(408,1135011022429847605),(409,71947041444919403689405532169012740118),(410,127008962699430),(412,140202833731774),(413,8301967167363277267080),(414,139104865665236),(416,633895426298168055672946090144),(417,9076694405056833142919),(418,9224385467181551575197),(419,15385147559110341468186),(420,139100905775156),(421,1117012568382734481),(426,1783483730783207455),(427,1711436584052023325),(436,307041168527758110209454997532),(437,16442687540),(438,9002857885867558862900),(439,1139514621251829917),(440,37783285573811974187565088),(442,851275997957562420),(444,860291444220592181),(445,140200014766132),(446,17114800357),(455,1441221702901375008),(458,14093884494344469569567),(459,4686022490505305563183),(461,14093884489946221633567),(463,1148522920622260386),(464,117112082825268),(468,16980582615),(469,38387195256940211869229097),(470,16980582584),(471,7261635009754919196802422227656802),(472,1153045214430617760),(479,136904768659639),(480,9445872513349582594261),(481,1026937276964839565),(482,1391682112235208764),(483,216060880781411),(484,15938558901715424993342),(485,7932924201695576113192),(486,1044936280432230440),(487,1044935730005311528),(491,1459226208289464324),(492,77380661434346622581719092),(496,73752924452052736723288116),(499,9445872477611964604468),(500,8560320694376492990597),(501,1031444175731146949),(502,1026937276964839556),(505,9335174021313602404537),(506,76775866442592694123528244),(511,1117010917370077224),(514,122060220784775),(515,127008023134343),(516,1035945575865442438),(517,15237582630762551107615),(520,10537279621),(521,572004987136368669),(522,8560316192426536075462),(528,184724061036560),(529,1099002018432000147),(530,9002839868169843277876),(532,968374537145335848),(534,1908776),(535,136354341773519),(536,1711436585126035507),(537,7859159749997756579892),(538,38387896309794898530533407),(539,135254830145683),(541,1121517267924459716),(543,4685720721840937345044),(545,9408956496205822722100),(549,391843407708020765),(552,7564052382712138514580),(553,2576106208444534829790038247866390),(555,140202833838295),(556,8117504253867792375965),(559,631425590848641303079366852649),(560,11363649242107861958661),(562,8377402724799867251619418779992086),(563,136904567349300),(565,134154714275892),(566,1139514621251829812),(567,38388006990237899841339414),(570,1148518521837469748),(575,623995532539951397781544075412),(576,8560302678328783331490),(578,7637744768021773295752),(581,8458368983844965922367143781261365),(592,13289160849),(593,886396201694690895436865437737),(595,9298113876332685008950),(601,9408825884122060963997),(602,38386863030895451614470164),(604,1022420481855488052),(607,1098998719897116820),(609,9335065927768336924727),(611,120960574849172),(613,138003005079700),(614,1130537661654278292),(622,14899929286),(625,140202162249863),(626,140203236507863),(632,4685743240939995136020),(633,1135023664799686749),(634,981893583572369541),(635,860288146155643045),(639,1022418281489924148),(641,25691961310803129731907613),(642,628949711360505988119847649435),(643,17114554583),(646,1022420481855356980),(647,623993719446414914264226988207),(648,38388006936194704312893469),(652,569519521350397852855865434266),(656,139102516387987),(658,9445777924561254482056),(665,15385052988466639962148),(675,1135030266232471708),(676,1139527817807241268),(678,32702415023542671729326757736682564768141433520132),(681,122408425186410819356295234),(688,1139547610023682263),(689,1121531563521933352),(695,64987621964039613358063668),(701,1098979475155214388),(703,15975411826677053300774),(708,134698496589876),(709,9076897089582066278533),(710,140204712501300),(712,9076766475293845241988),(713,123709353992340),(720,1387177408398270484),(724,6715317451105015078933),(725,1116993873396138036),(733,125359158239381),(735,15436906723),(737,16980582440),(741,13134550211474074664996),(743,9408979006505968984116),(744,15385147558008749203492),(745,134155788370125),(746,5213183453003797728877527323181096),(747,1062977070777794724),(748,136904567349288),(749,9150301213174770294916),(751,16980582646),(752,402935533451752793340480380489748885831688),(753,15384998935374231797780),(754,68626567915882336072864278090709655593),(755,108203546823956623799140390),(756,26297272802364132197392413),(757,1715941285405900855),(759,102266460979240),(760,7563957783479456989320),(761,16644743268),(762,8560329699923728597126),(763,14228578388),(766,122060220588179),(770,14295867549),(771,117110202990646),(772,9002857885867223064628),(773,118211393126535),(775,15638257704),(776,8560329705424642687109),(777,1139533865390080096),(778,14020088505352818434077),(781,15638241320),(783,9799016488),(784,1139532216055480455),(786,16712015912),(787,14362271799),(788,123624471543818437576171552),(789,314474552710761668426156384304),(790,32946918338680239438708780),(791,4095636594410358423596),(792,38387748686308213263155236),(793,117112082309172),(794,107598235323386772274356229),(795,1139542110049198132),(796,1819524075560099884),(797,8117414157133750182035),(801,136905706864680),(802,1639378441399271468),(807,9445872507300859060397),(810,9445881522747256512685),(811,1135037413527748780),(816,1648378493358686254),(817,1648386740299874350),(820,1441220602986995729),(823,240186664045584383773675610126),(825,140203236532400),(826,1144045712428351662),(827,120960574963764),(828,16912449632),(829,9076694401207132921908),(830,64382089098034530724585524),(831,1121520017039089871),(836,9002839868166621528125),(838,76774538038323107482206355),(844,1148519072331563060),(849,140204444549160),(851,1153060608667254963),(861,631425288912419899384035377314),(863,86871888371745),(867,101165808459828),(871,140754200363048),(873,127556637982760),(874,118207835955252),(875,13289160744),(876,9003038029852318007348),(877,945840594076459060),(878,140203236540614),(882,1148554809210339424),(886,13960265768),(895,117110606323764),(896,16711950376),(897,1072088114281993254781722206246),(898,1040435979809603719),(899,9408979001009820156061),(900,9445872504002324045969),(901,118211795263540),(903,139103322226893),(904,140754200363192),(909,35666521682346603683512351),(911,77380661420849021664755887),(916,114362363994247),(917,38388006895682650913562653),(918,120960709206068),(920,68627683121558699099494753616242483238),(921,1121523864859607092),(923,2535603289261842429467074712936489),(924,8302039252440206442526),(925,101165808377908),(926,38388006873147058443141158),(930,16980549732),(931,9335178535360335151292),(932,35665525535647524913930269),(936,1153060607123234868),(937,954848892909838389),(939,1720444884026638398),(940,4685968442362444513312),(941,1491011),(942,135252212572212),(943,86321663099012),(946,125906363392052),(948,1153061708313116862),(949,103915594154037),(951,7932928714642596012164),(953,8412417914134711410709),(962,136904298913844),(963,8191210140627843129491),(964,25994340227052891329839108),(965,1787965337157812228),(966,968375087236645021),(967,1751958533056086060),(968,1823994134176776196),(969,127557308653639),(970,139100503121972),(971,15385147558008749203476),(972,140200014823476),(973,3514653),(974,3547445),(975,15237542063728671211558),(976,77078356052853981348880436),(977,126035128835757662777286697),(978,3318029),(979,1148557009711014095),(980,1148536114828992660),(981,140754200477748),(982,1153045214430683343),(983,435579043897361968613270922093486078681105),(984,1117016417478754461),(985,1112492474402766900),(986,3318043),(987,124826203092707527279206455),(988,3416349),(989,9408956494009484419229),(990,16980549716),(991,3547421),(992,6789185535631103860788),(994,3514655),(995,71939794175222702046199848),(996,1878069769794920477),(997,1117016414928232500),(998,35665525535645875176710166),(999,1121523864994103479),(1000,2213857015963857444884),(1003,3449129),(1004,3481897),(1005,3984960646211910934569),(1006,1769972931565568044),(1007,140754200363060),(1008,1783483730447679532),(1009,572010482547023901),(1010,1819512527466643500),(1011,1842030525603495980),(1013,14942340130748496445506),(1015,11474338740137988890665),(1016,1121512867863625780),(1019,12349243432),(1020,138555176222816),(1022,3137847),(1025,3547447),(1026,17114800168),(1027,135254830178519),(1028,1121517267924459677),(1029,127557644689544),(1034,3547457),(1035,14765695109),(1036,11437445230550093045801),(1037,1044961022799028276),(1038,3318085),(1039,628943666140936430689460854825),(1040,70125630461850189386809384),(1041,15369609352),(1042,3252569),(1043,1116992773884641333),(1044,9150404803662177148969),(1045,136904567349432),(1046,3318105),(1048,1148557009576493229),(1049,136904768675892),(1050,1535761561820725280),(1051,1108009217821393055),(1052,3514709),(1053,1139547059999383758),(1055,12655038443398636167190),(1056,3514711),(1059,105016045478050),(1061,123709756710964),(1066,13023973324872827199510),(1068,3514721),(1072,140754200477909),(1073,3416421),(1074,3449189),(1075,3481957),(1076,968375087236694068),(1078,14647106643980540108804),(1080,3449191),(1081,3481959),(1088,16912449588),(1092,1153061709118496958),(1093,1008886589873487968),(1095,12349341829),(1096,959367884894674996),(1097,116010758864948),(1099,9150404803662982553653),(1100,123709353992244),(1102,4686035992507624710161),(1103,9408979012006949699732),(1106,15503990919),(1110,11363865441278456307741),(1111,8322211925),(1117,1139537163924963430),(1118,1873566167684325393),(1120,995397782834741403),(1125,127008023117957),(1130,1153060607593250989),(1131,126034354072493372836585513),(1133,1153061707440644256),(1135,13221953669),(1136,138548934582325),(1146,1139538264174731440),(1149,123709421101189),(1151,7563957791726800871560),(1152,314474552489441279634735104029),(1158,7748456757111532191891),(1162,9150575969586484781190),(1164,140752589668497),(1165,1153045214363517088),(1166,1441205211233591313),(1167,140202162692303),(1168,1819512527667970077),(1169,135252682399796),(1170,51178016225478991900676069276831260692),(1171,1121517267924459668),(1173,140204712976574),(1175,1153061708313092311),(1176,93398965343154660168409141),(1178,1153051262348697776),(1179,135254360367239),(1181,999917327058370612),(1182,127557309087889),(1183,1112490274037334068),(1185,93696104699462275607814171),(1186,421967749342211455522458759613479662010372),(1188,77380550627775895078961308),(1199,77380587624853981290430624),(1203,923326994590113926),(1204,1013428127350055047),(1205,1153060609405583580),(1206,1153045214430716119),(1208,35665599322623819349467158),(1209,38388006922706995309355049),(1211,123709353820317),(1212,139103590695076),(1213,1032508491542867359161358131241),(1215,1032506372676056076587421311017),(1224,38387195256953955764576297),(1229,136354073264332),(1231,15369773189),(1233,136904567431352),(1234,1144037465621373086),(1235,63144820480369490933441471402446651424),(1236,633902377695440329134866563206),(1240,136349240836228),(1242,9445804950009323200717),(1243,1441185968370737169),(1244,15975335260535250034708),(1257,11363649242107258052628),(1264,1387164214124453908),(1269,127558449922193),(1279,14905446623357811671084),(1281,1049456374747553926),(1283,139103590686896),(1287,1441184869798633501),(1288,76473782579684614330622005),(1290,4685927890723740713001),(1291,1945624866401779772),(1292,1008923424519667808),(1293,3383607),(1294,14093884498192760234015),(1295,3416445),(1297,113260906135695),(1299,1153061708313116883),(1300,1013422626704695429),(1301,1860056471401062422),(1302,7563953288127307718796),(1303,9445872506202152935572),(1305,1148557009912430812),(1309,3383679),(1310,38388006895682650913603639),(1311,4686035995259021262879),(1313,14430101663),(1314,15101255887),(1317,1067469668241670228),(1319,1153060607929049303),(1320,123707407458440),(1321,108203214782563847118823494),(1323,135255031505111),(1324,93997782959226897801060393),(1325,9408884439714115485872),(1326,1148557009576755388),(1328,1153058410315186389),(1329,12415565864),(1332,968365188880334983),(1333,2548021),(1334,1121520017173348559),(1336,3416405),(1340,9887797135016103903245),(1343,2629941),(1345,1441205211099373585),(1347,139103322153120),(1348,1099002018432434381),(1350,14899929223),(1351,1720444884831944759),(1353,93696104915636158239940630),(1355,127558449938568),(1356,2629943),(1357,18740564052032768300023828),(1358,17181909176),(1360,81919253839900),(1363,999886538988011662),(1364,1139531116677685405),(1365,140752589652128),(1370,140202162569375),(1371,1441184868859109393),(1372,136349441753140),(1374,127008962699471),(1375,262470492037476332793191841836),(1377,124825944730198056974729238),(1378,968383332164452484),(1379,7748722306208515335563014614532116),(1381,1121523864993988743),(1382,1153060608197230779),(1383,1148522370933645490),(1384,8560316187478397616260),(1385,9445872506202152952006),(1386,136905574064343),(1387,30527664611779644701933609),(1388,139654620700759),(1389,140202162667679),(1390,14905469169393964777511),(1391,1139527817807241364),(1393,127557107761288),(1394,1144037465621446861),(1395,3416373),(1396,11363649245956488470569),(1398,1153060607593439420),(1400,1153060606586618013),(1401,1013431426018943123),(1402,135254360342663),(1403,117111746961555),(1407,1153049061714428077),(1410,69219231389185426411004063),(1411,1029997548557217048855180664870),(1412,125909182636167),(1413,123709353599112),(1414,123709488152735),(1415,3383655),(1416,1135030266232430748),(1417,14093884494344469831742),(1419,116010826260646),(1420,9335052421375286984858),(1423,1044962121573073041),(1428,1144045712428294318),(1429,77380550686333686760734917),(1430,9445746390018014355616),(1433,127557309087879),(1437,37783285542285676277661727),(1439,42540427933790799723709891247849513001),(1441,37783433282875301464145940),(1442,1121512867863625782),(1444,4685743240939793858592),(1445,10738630801),(1446,14020097521897922011165),(1447,74357940935342691024519315),(1448,117111746961556),(1449,12986944728738600452125),(1451,1711436585126035509),(1454,37783433282875301464260644),(1455,37783433305389451108974621),(1456,38386973688841895869202461),(1457,101165808459909),(1459,1441221706256875551),(1460,2629929),(1461,1107986675685277759),(1462,633902378470275654318923940002),(1463,38387896201690914952200230),(1464,140752589652113),(1470,1396185707164614694),(1473,1396185707164639270),(1474,13134545706772720951337),(1476,9408668240540568223906),(1477,11363649242107862032389),(1478,75566940623001156505264311),(1479,89464348029142593159110694),(1483,38388006895662307465281567),(1486,563017030140674077),(1488,2287666510258040471572),(1489,1153052362061512877),(1492,833265998501306502),(1493,1148555905367113890),(1494,4612235516959716245536),(1495,2287643989510319243286),(1496,67102135271651103913255057),(1498,981902929958592674),(1500,140752857964720),(1501,141303955308668),(1504,1391682107537244198),(1505,127008694296791),(1507,1148557009844699232),(1508,1720444882952634419),(1510,257522056057331805708100116512),(1512,1396163716931960863),(1513,9445881522749001547966),(1514,4686035995257209282592),(1516,1157562009875103927),(1518,1950092726263603217),(1520,4686035992507154948113),(1521,140203236311206),(1522,75566940623001156706558099),(1524,959367336615452819),(1525,15790975927630359339028),(1528,1121531562716471480),(1529,14094316880042885357686),(1530,314474553264204520835401515040),(1531,139102516822173),(1532,140202833797267),(1533,1135044007711178792),(1537,11437512780696078565407),(1539,1720444885033213983),(1541,135254830145749),(1544,819740898182479925),(1546,134155922612429),(1550,14093884498192760496183),(1551,8302025743298779676831),(1552,76775866352537745550262430),(1553,1098996520874180756),(1554,9408979002109734609058),(1556,136904567349431),(1557,4685909891718528237599),(1561,105015575683230),(1562,1153052362061488304),(1565,119697676230352541267116076),(1566,386578382959305066761281567924922548912145),(1568,37178822664007408513450006),(1569,139650795937950),(1571,1607853794636169276),(1572,135254360244371),(1574,572025878662783007),(1575,136905774383158),(1576,609126650177158998776142250116),(1577,314470321470415540720478142508),(1578,125909182496964),(1580,633902378470275642221879804062),(1581,101166278246535),(1584,1153061707440578720),(1585,135254628819103),(1586,484604630497370034430242834934598407102500),(1587,1153045214564835488),(1588,1153045214095073440),(1590,9445746396066401747101),(1591,4612140932570307436576),(1595,1040453574143418566),(1597,4611965270744698748960),(1602,1117020804383842343),(1604,140202833797318),(1610,1842030525804879918),(1611,1751958533391613983),(1612,11806195463339580317713),(1613,1148522370866495654),(1614,17114603679),(1616,140202833797330),(1620,9482639885311252005000),(1623,1711437685778513980),(1624,14130777965446639697951),(1625,88517128732700),(1626,127008694124680),(1627,13208364209366676987945),(1628,1117016417478811854),(1630,1108012517295775942),(1631,959367886438375560),(1633,14093884498194169970750),(1634,139650191056927),(1636,9445881505702342918306),(1637,9297978755151536250903),(1639,14093884498192089202719),(1641,1121523864994226360),(1642,16711950520),(1644,1720444884832075831),(1646,10738704517),(1647,2048751176628746425861783922286597),(1648,3210003715043230998548),(1649,1720444882952609847),(1651,136354877857879),(1652,9445881522749001294014),(1653,1607818055877165076),(1655,136903896260767),(1656,127008492937429),(1657,140203236532443),(1661,9372080983420290474079),(1663,9445881497455267430559),(1664,886400735277397602011667947561),(1665,1387190602873348132),(1667,140202162667727),(1668,139102516822221),(1669,633901471001066607665733009607),(1670,1117015317564457119),(1671,9335169512216416673951),(1674,515045321926098099812703469702),(1675,118211393142943),(1676,208915598639163),(1679,37480722203628425615786028),(1680,127008023117960),(1682,140204712845519),(1683,1148557008100319422),(1685,4686035995256873680925),(1686,9003002016997144002708),(1687,1139527814586032285),(1688,1441185969176182829),(1689,1639378441399312433),(1692,13134568226422474448964),(1693,4575283464424686755886),(1695,130857387729111),(1696,140203236565207),(1697,136904567431383),(1700,140202833797265),(1701,1148555359436914878),(1703,14430027871),(1704,127557309071505),(1707,76473118420327971163889852),(1709,4686035991408582983709),(1715,122060220809399),(1716,9408974512256620175567),(1717,118211594346631),(1718,140202162692231),(1719,1720444884026662943),(1720,9371954918371362455710),(1721,1139547059999326365),(1725,1117010918779699359),(1726,14093884498193632993367),(1727,31133566412661804285370376),(1728,11843381719552337100862),(1729,1441176622521909277),(1730,16644784337),(1732,2941239),(1734,116009349562505),(1735,8228216247351033626654),(1736,1148554809748152533),(1737,968375087236694163),(1739,572017632325533727),(1741,108202698242201285109932073),(1742,140204712829133),(1744,1044949476517675141),(1746,15503966423),(1747,1108003719927685279),(1748,8560316187477793636484),(1750,127556637565063),(1751,127557309087877),(1752,77078356160941475810156706),(1753,633901773896676362166604251298),(1754,31132127499066211769253910),(1757,1040453574143000708),(1758,16711983287),(1759,140754200207543),(1760,8560316187477793742984),(1761,66498484090639526938181777),(1762,11806488217656794357777),(1763,515044718053547153251739172996),(1764,136348636086288),(1765,123314344747336099095494722),(1768,1396172513025081391),(1770,8302034753246812422172),(1771,140202431144134),(1774,106389051217826614702506001),(1775,4219246330294658346999938901147780),(1777,1396163716931960851),(1785,9335178535360133865692),(1786,139104932864183),(1787,1153051262549884977),(1788,631425893596645593538542952605),(1789,13171389646529085603860),(1790,140200551833772),(1792,8781663611061588770958),(1793,945853788215992347),(1794,9076626847213796098183),(1796,314474553264218049226603929629),(1797,140202833739935),(1801,136905708314808),(1802,1108013615867904137),(1803,101165741252743),(1804,1819512527802261548),(1811,1099008066954502308),(1812,136353804632183),(1815,14093884498192559169598),(1816,135254360367302),(1817,16711950519),(1818,104465954168871),(1824,1153051262550024368),(1826,140752589668512),(1828,1121517267790217364),(1829,1098999269653364869),(1830,1121517267790217349),(1831,11437553330685045162015),(1834,1441205211233746973),(1835,1153061707238989983),(1836,140752589668572),(1837,139102516387973),(1838,120960574529669),(1839,123709958094993),(1841,4686035991409052614685),(1842,135255434215631),(1843,1153061709118496990),(1844,140202162692255),(1845,1071984270166999255),(1848,136905574121655),(1854,15503909074),(1855,1153061706232479903),(1857,8560316187478465282246),(1858,1139534415078768788),(1863,1441220604396478496),(1868,140752589545631),(1870,135254360342735),(1871,10671521937),(1873,17114800372),(1875,15503909011),(1878,1117016417612955807),(1880,1098995421161300116),(1886,1720444885033271351),(1890,140754200477925),(1894,12349341831),(1895,136904097587413),(1896,139104932921559),(1899,1139538264443338916),(1904,1720497661725876279),(1906,127557309071495),(1908,1153045214430625887),(1911,1441185969176043549),(1913,139102651064525),(1914,139102651064477),(1915,1860056470931300383),(1916,1098998719897100436),(1918,10738630791),(1921,15503843494),(1927,15503909077),(1930,123709488226439),(1933,74357498236005664951533703),(1937,1153061707843354835),(1940,127558449922184),(1941,628943061603883831368224251945),(1943,123707407442068),(1944,968378385771675814),(1945,140204712960220),(1946,139104932782264),(1948,968374535534575763),(1949,15369609380),(1951,3578947602616963858461),(1954,1139547610023649464),(1955,30528955852337957577236509),(1957,1157562007659970644),(1958,1148554259522642124),(1960,136349979156614),(1962,13134568225872583925796),(1965,1445725305213214751),(1967,8302021209459294101648),(1969,136905708437688),(1974,74960115822792146969419805),(1975,88512699531280),(1977,1013406682913554568),(1978,9445881522748867059900),(1981,262463237744553761983627837444),(1984,1121530462735098040),(1989,17114800341),(1991,117110337593480),(1992,73753035317191154129731720),(1997,860288145685758111),(1998,9445795929614452129967),(1999,1396163716932083743),(2001,14295695493),(2004,123705862881296),(2006,9371648620262064889941),(2007,1116993873396342918),(2009,1148554259388268703),(2013,1013422629388877957),(2014,103370499912668569754288150),(2020,1035927981732978822),(2021,2576140873485644109582157144866869),(2022,1117016417277452492),(2024,122060220711091),(2025,126456051982423),(2032,1139547060267884750),(2035,9371648620261259255829),(2039,1121524412534521910),(2040,9371990951015598104741),(2041,16644194441),(2045,1071984270166843558),(2053,9408978992213727133853),(2055,4685896366076239069216),(2058,17114800312),(2059,9335151509363181977757),(2060,67102135271651103980380302),(2061,140754200461495),(2065,1153045214430625949),(2066,1387155418165714973),(2068,17114800311),(2070,1860056471401119795),(2071,16980385949),(2073,136904298971296),(2076,101165741351048),(2078,1144051210187161700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752633 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfbc6d480310835 0x90c12281f10bce 0x3bc0ee82548063 0x72e312870c8317) (w 0x9460f881c50009 0x308a0e5c3250395 0x38c420786cd1432 0x278c01986ef126e)) (q (w 0xbdc17d83f484ab 0xe4e02f803286e7 0x20cc31583a913c9 0x26f44d086ef1c2a) (w 0x1bc46382b704aa 0x3a9c4ee84b100e6 0xe4c01980691116 0x9564f1803d13ce))) (q (q (w 0xc5414ec29d042d 0x278c1938d93081f 0x9544c486fd05ba 0x1cc034888b1d4e) (w 0x1b1a12ac3930066 0x18ac4738cb301ea 0x262415b889d1ab6 0x1bc6de89bd118e)) (q (w 0xf44f389a10096 0x1844ee89cd0066 0xe4e4ed825513c6 0xe4c4f2804b0c25) (w 0xc5a1c9c25513b6 0x1a444582dd081e 0xc9c378806100be 0x1f4a207c9e30066)))) (q (q (q (w 0x89426984d71456 0x106e0fc85fb1afe 0x106c15b806f118d 0x26244f1806113ba) (w 0xf44f38393081e 0x9544e6803300a2 0x963668024807b 0xf6019803d00e5)) (q (w 0xe4e1228fc90481 0xc4418b84f70485 0xc44102825c8487 0xe7e5c4839f05b6) (w 0x33a207c2bf0489 0x17403382390af6 0x106e3128bf08473 0x174121c2430481))) (q (q (w 0x7442e444458412 0xd943208c470c82 0x11b4224871e86cb 0x1c843268f750e86) (w 0x4d45b6444985e6 0x15f42988aa918b2 0x20412241358dea 0x118e103804504ba)) (q (w 0x240078013019d 0x3e29c85290013 0x1a42009c67b1275 0x134633a864f047e) (w 0x1a52275c8d51991 0x13de30d864b057e 0x175a152c4870549 0x33a28fc61b03be))))) (q (q (q (q (w 0x152a294c99f1612 0x2b1479483df100e 0x15cc21686ed00e6 0x6b45fc84950dea) (w 0xa6614c823e8a73 0x1aea2e4c6031369 0x199452d85d79746 0x8f6231823c8bcf)) (q (w 0x118e293856d0b65 0x1a42293c4870011 0x222d9c4910ca2 0x15e4004461398d2) (w 0x15dc004464f84a6 0x15dc2b680088cf7 0x33a342c21d1c8a 0x9f412246bb80ce))) (q (q (w 0xb7430f427784ee 0x1b2e06f82108d8f 0xc7618e820910d1 0xaec11e86bb0489) (w 0x186c07587c105fa 0x77c53182f90af6 0xd1e2aa834685fb 0x46a2aac4b11219)) (q (w 0x1c3c00446bb8646 0x1d3632680088de3 0x223e0c53b0011 0x5140044807813a) (w 0x1c843b88d25026a 0x141c00441358dea 0x14c427541459486 0x1c1c80580090afa)))) (q (q (q (w 0x3a275c7711a4a 0x14e42da45319a4a 0x1de472c8531092a 0x1aea298c0070ae6) (w 0x103a29cc1ad00e6 0x4c64440818102 0x4e00385730dea 0x14ec29582df0011)) (q (w 0x15cc3bc8e59000e 0x298c0d6814085bf 0x1341c9414180e6 0x15f4004404d8482) (w 0x1b4c1f2814e881f 0x8341fe860f00e6 0x1244004420d866a 0x11244978008866b))) (q (q (w 0x17922dacd250ee2 0x137c26e86bd07de 0xa8410b45e58dea 0xa861a1876d1936) (w 0x6ac6e143438d8a 0xbe401383e08da7 0x322435e82a0804f 0xa862b986f51942)) (q (w 0x1bd46b3834309b9 0x3494224840e8687 0xf8637a87711a4e 0x2224339860d0bad) (w 0x103e24a87790cca 0x1bc22ebc0c902d9 0x1bd43bc87a703b2 0x2fe429441d98ae6)))))) (q (q (q (q (q (w 0x16d4336846c8ce7 0x2d72378c6f5037a 0x126458f470786ba 0x14ae29587c08edb) (w 0x2aa325c64b1269 0x172400440ab86ba 0x1726332877919e6 0x15ba043c08703cd)) (q (w 0x1cb4079873f008e 0x13847c78ac4808f 0x12a419180731f46 0x1cfe296800883cf) (w 0x2ed2123c083048d 0x9c42598ac515ee 0x33a3d3c007123e 0x6ac47f47c181e2))) (q (q (w 0x12a40798eb09087 0x2bd4067484985ee 0x10b4039880a909b 0x214e7d689ca90a3) (w 0x68447f88070169 0x216e2448008900f 0x217e16188ff100e 0x16140ad8a2d0011)) (q (w 0xe8c04d8bb10306 0x2aa40d0836f06ee 0x161480c409b800e 0x684244809d00d6) (w 0x18a46e5406b800e 0x259a04ec55d0b32 0x20c24986d300b6 0x314c1cd8abe80b7)))) (q (q (q (w 0x26c02d800882b7 0x16e0038aa900d6 0x1ac02d85450011 0xb2c057405b9552) (w 0x1b24192870c80d7 0x26e1ff86fd0c4a 0x1b24057c6250ac5 0x2a640e141a18dde)) (q (w 0x1b8c1c58037076e 0x22d4143857e8387 0x157432f87570eb2 0xe5a143c6e30716) (w 0x314c6e881fd012a 0x2aa442f40958592 0x65c466890f00da 0x136a165c18d033a))) (q (q (w 0xac257816b0a02 0x1b5c6d48dc11b0a 0x1be41fe820d1a42 0xb9a015c073085a) (w 0x200c3ce8b8304a2 0x1d5c3ac88b50552 0x314c04a82610aa6 0xd341ac802b13ee)) (q (w 0x26bc4fe84f100d6 0x1cc216838b0592 0x68425b82cb097a 0xae284850b0a26) (w 0x264c01581351415 0x2332015c0070342 0xaa41578dc9100e 0xaa04acaa91b0a))))) (q (q (q (q (w 0x9445c1402b8136 0x16e440188630b9a 0x191445a88b10552 0x220c3ab87590c02) (w 0xd6464a8c5310fa 0x12ec2cb84f100d6 0x17e4289850b097a 0x1cc1c589af13fa)) (q (w 0x5ae0e184f080d7 0x325443e806b0bfd 0x1ae267816b13fa 0x203448780950775) (w 0x37440668a1b0abe 0xa1c3f5887b0bfe 0xb24505838b00d6 0x142c3978993026a))) (q (q (w 0xb2c4d789fd0a26 0x1ae04d80070056 0x1b2437785f90ac5 0x582015c02b00d6) (w 0x1c37a8db11b3a 0x256145862e80d7 0x26e0158ef5138d 0x26c37787bd015d)) (q (w 0x3046bd402b8056 0x1f8c4878ef31a1a 0x1c477806b1416 0x101c067409b938e) (w 0x26a057c4a901c2 0xac28488ef0a2e 0x6042be874c8057 0x26e0038d251466)))) (q (q (q (w 0x31ea015c1a10055 0x1f441c486e701b6 0x266a060c35d0592 0x341c259891516a2) (w 0x36e00384a91ada 0x14544e385091416 0xac504851d11de 0x8ac33a8c3482c3)) (q (w 0x3cc418a82050466 0xffc41341818dfa 0x313448780ed033e 0x271c28e88ef02c2) (w 0x5860158a090a2a 0x68637a87a71c61 0x40e20e1c0371416 0x233c5fd891100da))) (q (q (w 0x334a115c19d032e 0x22c2119c625065e 0x272a128ca8f0916 0x145431282330d46) (w 0x394426423382c2 0x94425486ef11ba 0x393436680250a9e 0xd742548ecf124e)) (q (w 0x1cc81c40258e2a 0x13cc481832f01cb 0x14741198c4d004a 0x58401585090a2a) (w 0x97416d8314804b 0x1f1a119c0071f36 0x3e6c24686511652 0xc5400483a3073a))))))) (q (q (q (q (q (q (w 0x1ac42708e9d18c6 0x18419281cb0d5e 0x72e00386250dde 0x21c401882a91b2d) (w 0xd3c6298d6f1166 0x16e4488803706b2 0x2eec81c850b0a26 0x1cc27989c913de)) (q (w 0x2fec20d882b0e22 0x189401289b313f2 0xac0b080610dde 0x1bf45f48590804b) (w 0x282c4fb83ab1326 0x70c48780db1e1e 0x23bc0258e5d13da 0xae003835d138e))) (q (q (w 0xc60e68ceb1709 0xf442278df71799 0x21e22c808682c3 0x23a20e1c0ed11d5) (w 0x1614582425181da 0x98407688d284c3 0x9441be81e1189a 0xf4406481c30062)) (q (w 0xd74767843b124e 0x65c06041c380c2 0x61c66e8ac48183 0x240c6c7819f156a) (w 0x129c4b989cb0182 0x70c27982e10bee 0x1cbc28a851d0056 0xae00380250a12)))) (q (q (q (w 0x4d2060c3d10061 0x3cea09ac00709d6 0x17ca043c3dd010e 0x23bc1ad83d10062) (w 0x2bc4fb8a091dea 0x132472584c50192 0x14243de89c70952 0x2be0158a09004a)) (q (w 0x337406741c3897a 0x18346ab41e19dfa 0x94601b834d1cfa 0x361473e8d8d1a41) (w 0x282c128890f1552 0x28242848ea7026a 0x2bc28b88ef0056 0x2d2a128c00713ee))) (q (q (w 0x7b461042618356 0x206422d89930dfa 0xadc4018abf119a 0x35bc6cb88b50556) (w 0xe441ac834f18a6 0x27f42ca816f006e 0xa1e0038a0b135e 0x3cc443a82c71371)) (q (w 0x8b41bf81f1075e 0x16e42fd86df0eb2 0x278453f8628845b 0x142c32d8c531b96) (w 0x2a34067428b8a26 0xa2c116854f030e 0x23340ce82b7142a 0x27b413d899300b6))))) (q (q (q (q (w 0x2466e864d010e 0x2aa40cf8a431b0a 0x4d45058287121e 0x27f401285090386) (w 0x142c0158a09135e 0x2bc28b88ef0a26 0xc9c3c6405b84a2 0xac1d489f8810f)) (q (w 0x2612057c05b00c2 0xac469841878076 0x274671875718a6 0x286c401880d116a) (w 0x2760fc838b1706 0x272a0e1c2950429 0x2eec43089c90136 0xea44e4422d8dde))) (q (q (w 0x94628480c9124e 0x26143fd81f91705 0x27247a5803b050a 0x142411685fb1012) (w 0xac02d80af04a2 0x12c4f7422d804a 0xa161d489c904a3 0x8b6116802b00b6)) (q (w 0x27c416481f916c1 0x406c30b8fef11d2 0x1b2404d877b1da2 0x76c6088030850f) (w 0x10ec49383d10192 0xeaa0edc5b90bf6 0x272c4718b4506b6 0x1dec79a901b03b6)))) (q (q (q (w 0xc20edc6c90136 0x10ec49383d10192 0xa140ed89c911c2 0xac0128509045a) (w 0x28320edc0af00b6 0x30a41be84a7013a 0xc3c289850b096e 0x3f2a04ec3a91402)) (q (w 0xadc01b8d97142a 0x6ac0cf88cf1222 0xc3c4c88995010e 0x29646018910810f) (w 0x129c56d81f90dce 0x405475183270d5e 0x2744f78087141a 0x144c28584b70752))) (q (q (w 0x406c4c88308810f 0x26c3bd8853050e 0x12dc04384f30d92 0xac02d80af03b6) (w 0x279a012c509004a 0x1e044b6402b8dca 0x408c043c33500b7 0x12d204ec67f0f02)) (q (w 0xc44f840af86ba 0x8b6012825483b7 0x272142cd81076d 0x46a04ec22d0a12) (w 0xaf42d9422d80e6 0x1344392825d0cea 0x124405d8df30ed6 0x18433f80090c9a)))))) (q (q (q (q (q (w 0x15843be809b0d92 0x29b4043409b800e 0x21e3bb85730b5a 0xe4439c8dbf11f9) (w 0x249c4e042878716 0x49414280c90dbe 0x153c2ba818d050e 0x2424885ad0b6e)) (q (w 0x133c33f878100b6 0x1fe4470871500c2 0x76a143c03d0136 0x15ac1e880c907d6) (w 0x3b3c21d89270ae2 0x23cc4e589fb06b6 0xf40438061050e 0x10d20edc03d0e02))) (q (q (w 0x153c0c68cb30dbe 0x1c542d685b711d6 0x1fe447084910a46 0x1e0402d809b0012) (w 0x95403085090cfe 0x1af441b891280b7 0x194c50d87431806 0x9ec81289f10fda)) (q (w 0x244cb86e703f2 0x1df42b08df50f5a 0x27ec29187f90d92 0x18402d88f31fce) (w 0x142412a80870dde 0x2740ed82550e02 0x271a02dc0250a12 0x125460f40878046)))) (q (q (q (w 0x295c35983448137 0x6b404d409d895e 0x16c424882f48137 0x5b20edc77f12be) (w 0x2cc08780a50496 0x29604188ff0086 0xaa416085d7015d 0x10c0528fae815f)) (q (w 0x28244878083015e 0x27dc69f89ec8087 0x1b7c32c8ae704b6 0xa143ac880f0d36) (w 0x23340ca89b7056e 0x124438a83910086 0x15c42b982f51416 0xd7404d890f0a9e))) (q (q (w 0x10e0d681db1412 0x264c50d881900fd 0x12bc4db8d67101a 0x282c4cd88cd0722) (w 0x1de424384910936 0x243c02185b10b5e 0x6b40ed8a090136 0x20e03682468087)) (q (w 0x264c02e82310795 0x3243718115022e 0x23340ca8125050a 0x282c38a83910106) (w 0x6b42a7857305ea 0x6ca041c35d121e 0x2eb4142803f0ad2 0x1b8c2788b4908de))))) (q (q (q (q (w 0x6546b389930592 0x233438a8391095e 0x124424d8a0b1336 0x16c42d78779090e) (w 0x28241ae80430106 0x26bc01189c703b6 0x278c04d890f035a 0x20e02d8509004a)) (q (w 0xc8c44783230edd 0x29662183788137 0x1c3c52787ad0011 0x148c04340af8efe) (w 0x344f640b39412 0x134454d81c5039a 0x140a006c8cd056e 0x19d44c986910552))) (q (q (w 0x10a44c9416d8302 0x1a2c15485ed0a06 0x2b4c0b6860f0d2a 0x320b6c64d0d4e) (w 0x294043816d01aa 0x193405d83910ed6 0x6340d785a7121e 0x1dfc2b8857505ea)) (q (w 0x23bc1ad80af03b6 0x20c284800d8e9e 0x2cc012805b13c6 0x16c4f1808311de) (w 0x115c5054083804a 0x9402d89e30106 0x14044cd40258a12 0x2202dce9d09be)))) (q (q (q (w 0x22041c5410a5e 0x36c48f84b30a82 0x26946b340a5800e 0x20ec03540b38952) (w 0xd745ea406b9a4a 0x5b623d859e81b7 0x35ac6d38271019d 0x60625486fd17d2)) (q (w 0x9c448a8f39019d 0x302c74e805b1ae2 0x12a46b580b30dfa 0x6ce63180088167) (w 0x8c6522809d1335 0x91e5228a570011 0x2eaa12ac00704b9 0x1c1ba425b800e))) (q (q (w 0x9c6003846c84bb 0x173a143c007113d 0x1c33e428b800e 0xb2e0038bb4855f) (w 0x36ca16dc0071b75 0x1c3d042e7800e 0xc560038c248613 0x34b2192c0071a5d)) (q (w 0x1c240436f800e 0xcee003833a86eb 0x36c21bbc0071b19 0x1c4234379800e) (w 0xe6e0038cc8872f 0xaf21cec00718a1 0x1c0f642bd800e 0x88e003822283db)))))))) (q (q (q (q (q (q (q (w 0x2b120c9c0070325 0x1c6fc43a3800e 0xebe0038cfe8757 0xbf21e5c00708e9) (w 0x1c22442fd800e 0x10a6003882087d7 0x8f221dc0070bdd 0x1c2f3423d800e)) (q (w 0xe7e003839e8893 0xf82227c0070b69 0x1c20743e1800e 0x115e00386f0881f) (w 0x1842003c00703cd 0xb0405841e787fa 0xb601681ee8583 0x116639184fd0e95))) (q (q (w 0xd0a236c583085d 0x161c1d38adb0d7a 0xe9e41287e08687 0x2237c19b087d) (w 0x616480cb01a2 0x20340ff8a1b08de 0x1f8c1c581b51692 0x26bc267806b1416)) (q (w 0x66c37382c906b6 0x9ac7bd446f91de 0x7f440780d10e32 0x1f445ce810101fa) (w 0xe243e68749141e 0x14445058e69121e 0xd6c4d789fd004a 0x11d60cd86e70592)))) (q (q (q (w 0x23bc23a846f1411 0x1e7400085a088df 0x64445581ff1006 0xe2c2888caf0e7a) (w 0x637382c906b6 0x6c415f80850be1 0x11d619186bb073e 0x271a006cfe10019)) (q (w 0xd6c267846f02d6 0x120650588ef0336 0x19d432882bf0d1d 0xc8c21482050466) (w 0x1bf4521842d00e6 0x213c40786288913 0x27b42748a090f46 0x133c25b804b1a1e))) (q (q (w 0x243c0cd89fd004a 0x124e477835b006e 0x208c79d8069103d 0x32bc69d44a78c32) (w 0x54472a83bd066e 0x203c455828d1eaa 0x1e7458788670f36 0x1fb43f987f515ce)) (q (w 0x27b40e685fb13a6 0x124c4e380d5094e 0x36144cd84390912 0x12044c986fd18c6) (w 0x1b7c01b890f1486 0xd6c4fb80251416 0xae2146c8ef0336 0x1f843f4878b00ee))))) (q (q (q (q (w 0x7fc1d982650fba 0x250c1c481230242 0xb246e886e706b6 0x12346d089b080ef) (w 0x161c2718145086e 0x7fe039842d0dea 0x203c0a8807702a9 0x1fd45738a1b0f36)) (q (w 0x271c06a90250fda 0x27f44d7802508de 0x1de477819b06b6 0x141c51184751335) (w 0x1dc4c9842908da 0x10b403981ff121e 0x1de4f1828d13ee 0x51421b83771045))) (q (q (w 0x300c487858715b6 0x9ec3f689ed1436 0x1b9c4e380d5204a 0x1bd447781f908de) (w 0x3bbc64b884483ff 0x1744637880f09d2 0x1ac4f68a09039a 0x9426784b70096)) (q (w 0x23bc0cd835b13fa 0x1bc13c823e84cb 0x208c79d81bd1772 0xaac5c741bd8ee2) (w 0x48443f81f50f1e 0x55413786450246 0x219c3cd8f5502a2 0x1fcc3fa83d50fb2)))) (q (q (q (w 0x7342fd89d30062 0x193438f81bd13da 0x26bc39787210ee2 0x35421c835b13fa) (w 0x5543d28a788247 0x1e6c55b8d830fca 0x2fac4078383071a 0x282406987c9003a)) (q (w 0x9944e380d50246 0x243c6c2899b0872 0x264c1a1846d0a0e 0xa3437a807703fe) (w 0x944fb835b0336 0x1de4f188ef13fa 0x39f46c283771a41 0x48e75386f918c6))) (q (q (w 0x30840dec6c11cc9 0x7d61fe86f91cfa 0x278c47787e31415 0x7fe03b8123121e) (w 0x375c3608d85037d 0x7fc0dfc6dd17c6 0x1de03b860d07fa 0x3603b8a450019)) (q (w 0x1cc79483d101a5 0x271c4778025085a 0x3450480770046 0x91c03889ec83ff) (w 0x1e7437e81ff13a6 0x32bc00088ab1326 0x282c1ad800d1412 0x27f44d78025099e)))))) (q (q (q (q (q (w 0x8c4e388ef01aa 0xa82006c9f700ee 0x2a6c6b3837f0d8a 0xadc13d81cd1326) (w 0x23344f6835d031a 0x14c43398a0911b6 0x7643bc85731a92 0x271c06a89f7001a)) (q (w 0x3647780770046 0x3a9c45288cb1361 0x3603b8495001a 0x17c08785551361) (w 0xe8c5718d7a80e3 0x67c4138cdd01ba 0x191c80b4077801a 0x36a46c286d1021f))) (q (q (w 0x37407483a30dda 0x7fe77a8073085a 0x8fe24183f70dd9 0x91e08080fd0f15) (w 0x167c406847d0f5d 0xe2c0cb88551456 0x1d1408742658abe 0x20e4563410f93da)) (q (w 0xf543f687f51476 0x91c0ea810f08c2 0x26bc27782650202 0x157c1c582c913fa) (w 0xdc1a78359069a 0x1d1a080cc4d1412 0x137c34786a90d66 0x26c409884b10876)))) (q (q (q (w 0x193454683df08a2 0x36144cd858f083e 0x9413088cd0202 0x7fc77a89c71326) (w 0x8fc6b98037069a 0x1dc4878c4d1412 0x10b4039800d07fe 0xd3c3f089e31416)) (q (w 0x157c01b80cd06b2 0x264c16489fd1416 0x341ff8077121e 0x4064f1842d00e6) (w 0x91c50f826b1875 0x2e8400f81fd101e 0x31ec1b882591d1e 0xe2409a8a0906ba))) (q (q (w 0x1dc48781970202 0xffc4c982c90dce 0x26bc012842d00e6 0x7e4f1800d13fa) (w 0x233403781ab0235 0x2df450d880d1b8a 0xbfc16481f90436 0x37ec5c24077801a)) (q (w 0x35ac20c849d07a2 0x32406e8f510746 0x129c03889ed022a 0x271c6c2899b0ede) (w 0x290c0c08c6319ba 0x1bf40068025033e 0x7c50580771326 0x2332038c9f713c6))))) (q (q (q (q (w 0x2e14208886b17ba 0x18641e889ed07da 0x120c1fb841d0832 0x56a080c00d084e) (w 0x28ec42c8b131bba 0x365c40688130cb6 0x65c36f82b7136e 0x3082098c3910abe)) (q (w 0x233403781ed0202 0xe441ac834f0262 0x1c448780b3006e 0x282c03b89930dfa) (w 0x344fe89af004a 0x1c64fb801f13c6 0x138c1a18f51104d 0x27dc00f800d033e))) (q (q (w 0x7e459d407780e2 0xaa442140b38dce 0x203c54183bd119a 0xd7441189ed0f46) (w 0x71c23d862c8203 0x21642cf834716ae 0x47c50f87a30ba2 0x3ce440788130a9e)) (q (w 0x26c47a88ab70bfa 0x1bc034805f119a 0x26bc01284390202 0x4060cb835d001a) (w 0x56e23685071335 0x65c05989930202 0x28244e38077121e 0x7c0388135014a)))) (q (q (q (w 0x7e4fb800d13c6 0x28241ae83c50b41 0x3d4478a87b103b6 0x6b401281150192) (w 0x14f40ed4071801a 0x2334036807080ef 0x264c01280db032a 0x6b403b8a090136)) (q (w 0x7041184071801a 0x282a03bc1ad0aea 0x1dc48782df00e2 0x1ec2038c00d003e) (w 0x7c0388043148a 0x157c229400d801a 0x32f42418e82803f 0x10e610860d084e))) (q (q (w 0x1c6006812303e9 0x1de30683fd037d 0x2f0c45280751361 0xff4306807700e2) (w 0x7a006c00d1d4e 0x2ac50b401f8732 0x1c61c586e306ba 0x2ca03ac35b0369)) (q (w 0xf747c8409b832e 0x51436084b106ee 0x1c6425140a595b6 0xca447e40ab90de) (w 0x27e2059cc4d1206 0x1f8c47540db80fe 0x65c17141019216 0x242c4f482c90712))))))) (q (q (q (q (q (q (w 0x300a09ac98d13f2 0x7e448889ef0fde 0x3a41d141458dce 0xca44fc40dd81ba) (w 0x238a074c9fb1382 0x272400080b32072 0xc3c26789c31396 0x66c0b5400185fe)) (q (w 0x9920c0c8f111c2 0x6d61c583330792 0x2b2c08c80170ebd 0x3343f081b5048e) (w 0x24444678359069e 0x40e40d5816b19f6 0x6040a1822b045a 0xb241878a0d1402))) (q (q (w 0x18407480010dce 0xcbc377841b099e 0xca4014401780e6 0x133c0748001002e) (w 0x106c03983a900c2 0x63778623065e 0x27e462681cb1215 0xea403089fb131a)) (q (w 0x1f8c06e88f0802f 0x72c3e781191222 0x188c1d48a0d132a 0xb2066c32f00e6) (w 0x46400483931fe2 0x133c0598cef15ea 0x8fc2ec807300c2 0xcbc38686af0836)))) (q (q (q (w 0x359a016c6ef0c46 0x28ec0168bd917e6 0x1b3c36f8caf1142 0x188c197870d0d5e) (w 0x3341ae80170dde 0xc5a000c0290002 0x2b2c3588bd9053a 0x1841938e71153a)) (q (w 0x24f200bc6230dde 0x233c478849903da 0x286c4068dc500ea 0x27e450681f91706) (w 0x1e8c0558706805b 0x3cac4f88641039a 0x290c6778009094e 0x1c44fd809b1226))) (q (q (w 0x184164802d06ba 0xb600086230752 0x262c74f81cd1a05 0x2454184a7117e) (w 0x290c67788150f3a 0xd7439a88fd1156 0x265c4ca8715189a 0x1840008017005a)) (q (w 0x1c0401940018752 0xce000802d80e6 0x296441b8c031225 0x350c4e586af13e2) (w 0x7e4373802315aa 0x18403889fb13ce 0x41d487f90dde 0xe4416240ab8066))))) (q (q (q (q (w 0x22c447e82ad0e6e 0x20dc0e685fb0b72 0x262c49887a30872 0x1e0438a828f0d5e) (w 0x26340118ad51a86 0x5c0558989132e 0x43fc835d0066 0xea418786ef00c2)) (q (w 0x16e406b40018c46 0x26c48489030bf6 0x5e164814506ba 0x15f420f81610011) (w 0x22fc3b3806f0932 0x203c1db8a8306fe 0xd742fd87a3032e 0x5c4ca898b11fa))) (q (q (w 0x29646014017826a 0x241c4c481f90dce 0x32844ee802b137a 0x1abc6838adb002e) (w 0x20146c883270d56 0x40543ba8ea306fa 0xea431180010e9e 0x9400680610dde)) (q (w 0x3675681a88003 0x1aac26640178226 0xae7d983aa804b 0x14393830d0ecd) (w 0x35a413e82771336 0xafc27b8e4115fe 0xe6c37b8495085a 0xfec02740058ef2)))) (q (q (q (w 0x12ac7de84f48067 0x13e10c83e3093a 0x62407080f10bb5 0x3624549409b9d3e) (w 0x2b743ab40ab8946 0xfc38e8a3b0f22 0x20340e981d10196 0x10fc8078971050a)) (q (w 0x66c1ad80751e7e 0x2cca01fc38b0592 0x10b442880a307f6 0x2ac73289f68167) (w 0x18140518359069e 0x361401b81050166 0x243c4d886b70d82 0x396c5fb8521097e))) (q (q (w 0xfc477832501da 0xcf43de804b13da 0x27f44d78a09115e 0x2754505855915b2) (w 0x167414240ab8002 0x2ce1ae8715147a 0x156456c838b0156 0x2ae00089d51416)) (q (w 0x82c18b86c70485 0x33619186fb0c1e 0x25c06bc0e10f81 0x14041a5808c81bb) (w 0x25c0c4818315ca 0x69407080f11362 0x3a67f98114811b 0x67c4e38be901da)))))) (q (q (q (q (q (w 0x44e3408b3281e3 0x18846848b191335 0x5f40bd8e091412 0xcc1888b1706fe) (w 0x46c07089b10412 0xc8c03982910232 0x139c4e3855915b2 0x1f8c487800113aa)) (q (w 0xce05589931416 0x205c10c81bd1075 0x38637d8705019e 0x88422081fb0599) (w 0x7342fd8b851eaa 0x2a42cf413590c6 0x47c10f850902a6 0x12b406381f10992))) (q (q (w 0x27dc37d80e10636 0x32450487bd026a 0xa144e98b4d06fe 0x2b9c50f87d710b2) (w 0x204c16386a10f72 0x2a0c7a3880f1022 0x66c2ac8ad9056e 0x2ac4c98a0b06b6)) (q (w 0x12c4f68033039a 0x44ea84e7138e 0x4941bf808c8067 0x23340378e9f0192) (w 0xd6c3f1890f0066 0x15642ca81430336 0x275427389c71416 0x361408940338002)))) (q (q (q (w 0x28c4d88a1107f6 0x396c57684bf004a 0x1ef42a18bf70a42 0x313401b8a09069a) (w 0x3c430280ed121e 0x139c4e3803311de 0x275450580ab1326 0xcfc58c40338002)) (q (w 0x1adc73f82551336 0x29741bc82e70caa 0x367439084b70f7a 0x20ea046c7711cae) (w 0x1c841bc87630cd6 0x2e3412a40a98ee2 0x19b479986550b7e 0x33a45e9883b0146))) (q (q (w 0x1dc439086f71256 0x1c6c48740ab9b3a 0x367452e834d0056 0xe419e87bd0a86) (w 0x2e8c1d7402b93aa 0x23441d866b0906 0x1c645ce408d8ee2 0x3863f58abf1c32)) (q (w 0xb940a980cb0251 0x1854455879d0f7e 0x386431f807b0f6a 0x14741ad82c901c2) (w 0xad445e407b870e 0xb2403d80e184d6 0x69404d407b8a3a 0xdfc03d809b919a))))) (q (q (q (q (w 0x155c26a8971059e 0x27544fe89af0aa2 0x27b44c980011c52 0x234504816f0096) (w 0xcc21688511f66 0x1f946e889f681e3 0x1c643c88a1b04c6 0x7c40e881d30192)) (q (w 0x2e7407f8107101a 0x39541b88c7b003a 0x16544fe89af12e2 0xb240008e2913aa) (w 0xd6c02589ed1326 0x3ecc0468a0911de 0x76019842d10a2 0x22841f7886d1585))) (q (q (w 0x2d7c39a86ed03a6 0x13bc38b84a51b0a 0x471489d5135e 0x12c4f689930592) (w 0x251207fc51d06b6 0x1e5c4fb8b8b0196 0x215c6a588030f3a 0x266c2cf872710ba)) (q (w 0x3fc03d845b08f6 0xcc4fe89af0fc2 0x27b4164800113aa 0x1474428835b0096) (w 0xe041c3837f1412 0x264c16480e11326 0xdfc04d8a090a3a 0x3ecc04680f1003a)))) (q (q (q (w 0x5bc0198851085a 0x35c08e401d91de 0x233403781a51c2e 0x7410d8f47056e) (w 0x27b44c982c911de 0x67c413401d8096 0x282200ec01d01da 0x112c13a88ef0056)) (q (w 0x2754019801d121e 0x264c16480011c52 0x23bc0768826803b 0x7600e818d0336) (w 0x74015c4e7138d 0x35a00ec00113aa 0xc8c2168119088a 0xcc00e86f700e6))) (q (q (w 0x20c418a883a80f7 0x2a40558dfd0446 0x23625b86f70f7a 0x69408a80dd0169) (w 0x5c422e84d88137 0x1a7c4558151134e 0x2d0c3ce879b0d2e 0x20f440789d317d6)) (q (w 0x2a61ad81cd0ba2 0x1945888a031aa1 0x19624c881707c6 0x1f445587bf02a5) (w 0x380c0b98093134e 0x19406784ad05ba 0x3443c580350206 0x108405480c90196))))))))) (q (q (q (q (q (q (q (q (w 0xd5464b859f105e 0x126404d890f0ab6 0xef446682a900de 0x1f0c42b86691caa) (w 0x147463785d1101e 0x26bc477819b06b6 0x44ea859513fa 0x12c4f6807b039a)) (q (w 0xcc00e808d1412 0x266c09980ce806b 0x1322032c3f90802 0x19436e86ad0d82) (w 0x14242fd881713ee 0x12c4f687a312fe 0x234504835d00f6 0x18140768033003a))) (q (q (w 0x9844664065806a 0x1944078a8300fb 0x282401a835d01da 0x74019807b011a) (w 0x7600089d50056 0x16c42db84471e99 0xd63388ffa8067 0x1b47b980dd112d)) (q (w 0x3f32032c1a70586 0x1de4705821d04a6 0x194466406d834e 0x1b450585110332) (w 0x264c4fe83211412 0x243a032c01d13c6 0x44ea80650896 0x12b405c406d9326)))) (q (q (q (w 0x278c585861f0846 0xca03dc0ed003a 0x22d46038a0b0ef2 0x1ec4878f9f1006) (w 0x14dc09f8a871412 0x275403688ef035a 0x264c00e89e30002 0x19403d88ee8067)) (q (w 0x1b629180d280cb 0x1ec451d8ee11ba9 0x3d442d083fb0fda 0x23bc00e89e30192) (w 0x1944e3806d104e 0x1494505877f1412 0x264c0b781a7193a 0x125420f83d10dda))) (q (q (w 0x744f1842d00e6 0x6b43bc852480cb 0x17a460388ef1416 0x22d401989c7115e) (w 0x243c7cf83891006 0x1cc21686ed00ca 0x44ea8993092a 0x20d2019c01d13c6)) (q (w 0x310c0f7406586fe 0x35c10483cf0622 0x282c20989c70096 0x14e4477800113aa) (w 0x237c08c8a51121e 0x1cc79480330646 0x1ee216801d13c6 0xe7c22282bf1351))))) (q (q (q (q (w 0x33403d87790dee 0x10b401983230002 0x744f184950dda 0x56404f81848067) (w 0x3d3448c88cc80f7 0x1ee03d8f508127 0xcf204fc1910179 0x23419e40a98a6a)) (q (w 0x8747a68918811b 0x27b2055c1af0ef2 0x52c45540b9915a 0x2f8450440cb8e6a) (w 0x16bc28480ca819b 0x2e42c940cb892a 0x2b9c3e489c70096 0xadc0cc83bd101e))) (q (q (w 0xd9c38a80cb1d5a 0x40d382811412 0x282c00e89e30066 0xa1205cc8ef119a) (w 0xadc1c88ad70d42 0xcf402589ed06b6 0x282c2b38ad90066 0x243c0c7800113aa)) (q (w 0x33446688ef0172 0x282c01980b9121e 0x2e6466800113aa 0xed47f9837f0f0d) (w 0x1ec4558815022a 0x1ec415b835d195e 0x12540198dd50a12 0x40bc50481ad0286)))) (q (q (q (w 0x1ee0b7801d13c6 0x2d0a03fc62b00fd 0x27b40e680310976 0x3d4445289f7094e) (w 0x271c38a80330192 0x1ec756835d0c0a 0x40bc5048a0b119a 0xc600e89e30172)) (q (w 0x1adc044812d0661 0x4ac486816702d2 0x264c01881151fe6 0x18144e382b700fe) (w 0x1ec75685790a76 0x23345058033135e 0x2e48178a09035a 0x243a018c01d13c6))) (q (q (w 0x40bc504803117c2 0x278c01988cd0172 0x44ea8a0b003a 0xf4430c89ea8063) (w 0x271c0e6806d13da 0x1c542848cb91686 0x243c08a80c90676 0xa045048367013e)) (q (w 0x275401988ef1416 0xc40d7806f0002 0x26a036c01d13c6 0x148c4e3880b0d0e) (w 0x208c4f681cd1686 0x32403685b7001a 0xd9c04f890f022a 0x125c01989d511de)))))) (q (q (q (q (q (w 0xa04504871500de 0x744f18031035e 0x3d42006ca0b0002 0xcec08a87b1002e) (w 0xc40d7806f092e 0x5e006801d13c6 0x45406489251ea1 0x287c1da82670556)) (q (w 0x22d445888150f3a 0x243c1ae8c070722 0x282438a800d002e 0xc403781af0502) (w 0x27544fe89af1416 0x744f180330002 0x47b689d4801b 0x10742e48408802f))) (q (q (w 0x12c30c82a50ea6 0x2e3a018c779092a 0x17e41bf87d91c6a 0x274c7948a9b0fe6) (w 0xc44f685bb039a 0xd6c01980c9021a 0x16b4000808d11de 0x278c24a800d0ef2)) (q (w 0x1943b34031803a 0x3541e884fb0982 0x271c794854b093e 0x275402586191046) (w 0x1424477835b0002 0x125400687790b5a 0x14ca032c01d13c6 0x132c4fb880f07a2)))) (q (q (q (w 0x1d8c2fc860d0766 0xce43358d6906fe 0x12543bc85ad1972 0x17ec529406d93da) (w 0x27dc673865907e2 0x1e6c2078769187a 0x1fd41bf838d161e 0x3544e98a9b0fda)) (q (w 0x27b40e6806d138e 0x27f44d7803100ca 0x1bdc1ad818f13aa 0xcc15b8017011a) (w 0x44778c9d121e 0x343bc85ad0a12 0xc600e89e3092a 0xc5c0638f23042d))) (q (q (w 0x3fcc088810b05ba 0x93c460803100be 0x12541cd85ad0496 0xadc00b86f70ef2) (w 0x278c64e890f0066 0xc600688ef003a 0x1b1416e8a8901f5 0x2a6c1bf8acf0d62)) (q (w 0x1532032c0c9021a 0xfc409085b90bf6 0x5444fb8ce700f2 0x1e6c2078155187a) (w 0xdfc1c1838d161e 0x274c54d87ed0fea 0x127c06a852319be 0x7340328593138e))))) (q (q (q (q (w 0x63c4ea89fd135e 0x23ec0468a0906b6 0x5c00080311e9a 0x32744878033056e) (w 0x23bc00e89e3001a 0xf742e480be802f 0x15dc00b89ed0c32 0x125400080311e9a)) (q (w 0x744f1800d0ef2 0x17241a08c54802f 0x1de472285770c32 0x27dc2fd82268063) (w 0xdfc3c5840f00a6 0x48415b83b306aa 0x203c0aa815100f2 0x1fd457387d90f36))) (q (q (w 0x73466f82e90fe6 0x127c06a803113da 0x14244e38367089a 0x2aac3428a091e9a) (w 0x63c00b8bc71c8a 0x44ea89fd135e 0x327448787790066 0x23bc00e89e3001a)) (q (w 0x34543a98efc802f 0x2f1c4a48f4d08aa 0x6bc0558b711232 0x125400b88cd00de) (w 0x278c0068779193a 0x1eec7224017803a 0x5c018c1ad0372 0x744f1800d0ef2)))) (q (q (q (w 0x5e6df803a801b 0x27ec025803f13d1 0x1d6c00089f31176 0x27e400680611fa6) (w 0x168200ec00d00c2 0xce16481f91782 0x1fea01dc77510c1 0x319c00440658916)) (q (w 0x1b610e82530c9e 0x27c203cc3ad0ff1 0x1e04430407b8096 0x37f203fc04b13b6) (w 0xec4e040899746 0x235a01dc06113f6 0x2bb2046c86318ca 0xd3456f877b0a86))) (q (q (w 0x313401b80ed13f2 0x34030890b0202 0x150c5768bf68137 0x1f8c01b88dd069a) (w 0x343bd801711fa 0x2ae2e18250806f 0x7404d832511d5 0x3403089fb13f2)) (q (w 0x76000801905fe 0x1844fc8c4f0bbd 0x18406d89fa8137 0x1f5400d40b9801a) (w 0x1c0c4bf822910d6 0x1ec0e685fb15d2 0x2e40fc8973140a 0x1cbc000801906ba))))))) (q (q (q (q (q (q (w 0x184056898c8037 0x2b60568606817f 0x292c46186590401 0x22d459f8dc50eae) (w 0x200c38986c9101a 0x2dbc7a589c91436 0x15641c5897316fa 0xb2400080191396)) (q (w 0x1844e0818703f2 0x1e041e040cd801a 0x1e040d3806c81a3 0x2ba45358f9e80db) (w 0x3403089e91216 0x32069c0010032 0x1f6c069402d805a 0x1adc31e834d00fe))) (q (q (w 0x4347428a2f0376 0x14d40688321150e 0xf43c087f900f2 0x192068c02d001a) (w 0x1fc38a8b7d0d6e 0xb2400686cd00f6 0x1cbc05c81f906ba 0x25fc458402d805a)) (q (w 0x2dba032c35d180e 0x1c438a85091dd2 0xcd203dc2c90716 0x15b43c090230762) (w 0x14ac0d687810b62 0x23203fc1ad18c2 0x3431180610002 0x262a046c5fb039a)))) (q (q (q (w 0x35680a832706fa 0x105203fc78100fd 0x246c1a08009094e 0x3a640d390331556) (w 0x188c3c080610002 0x7a06dc495001a 0x19bc4678c2b014e 0x6ac4888ccb0a12)) (q (w 0x3b40728e49031a 0x1cc35b88f1197e 0x2ac5008bf1007e 0xcbc2e1830f1e96) (w 0x156427386250d9e 0x1b840068701007a 0xe2c17f80010032 0xf42ac838b0166))) (q (q (w 0x64370800d0e02 0x5dc0f7401f8002 0x1bb46be804d0cb2 0x240445084791476) (w 0x40e446e819b169a 0x1cc626821911fa 0x2b44ca86b70b82 0x61c36683bf17e2)) (q (w 0x139c0148559003e 0x1c0401e85c3065e 0x6400680610c4a 0x841eb401f8002) (w 0x229c4328b851eaa 0x8bc40e8caf1686 0x35f471783850c72 0x864bf83651162))))) (q (q (q (q (w 0x12c128824911d1 0x21cc406820300ea 0x286c57388630fb2 0x7440c87fb0ffe) (w 0x642ac801f001a 0x76014838b0002 0x7c00686230199 0x25ec241873e807f)) (q (w 0x34243bd85fb011a 0x1d600685df0d6e 0x126438481a51bbd 0xef445f82a900de) (w 0x66c03a880f1506 0x8646848c1111ba 0x177c01b86b7064a 0x188c73889950ef6))) (q (q (w 0x7c00e809b015a 0x3401f86cd0052 0x17ec3188020803b 0x2fc05681cd0b72) (w 0x7438a801b06ba 0xa42ac86e1007e 0x400c830f001a 0x130c4e0401b803e)) (q (w 0x1fe401e806101a2 0xfca00ec00d0036 0x1e400e8187065a 0x6c01e87810ff2) (w 0x125403d401d801a 0xc1c0fc802d1396 0x1e0400f80190172 0x34000801b007a)))) (q (q (q (w 0x8600e835d0e5e 0x1b42fd806511f9 0x61c4cb80bf015a 0x1e0400b801d0042) (w 0x64006801b007a 0xca00bc01f0002 0x2e44578071097a 0x400c80170072)) (q (w 0xaa464c401b803e 0x11c4037869311a2 0x246c5968009083a 0x3f9c40681ad2066) (w 0x3e7c1c48ce11436 0x267c48986b5046a 0x125406d84a71d8a 0xc1c00d89f1207a))) (q (q (w 0x12dc00f80610172 0x1e04457835d0072 0x6400b84e7007a 0x6e200dc00d0002) (w 0x104c51f88dd0a12 0x335406d832711fa 0x22bc1ae84b7003e 0x5c273803d0f02)) (q (w 0x6c00680010032 0x747198996803b 0x5c273803d0036 0x5e0008019001a) (w 0x6e20b8ee50811 0x760068f8b002d 0x74311826d052d 0x7e0008017001a)))))) (q (q (q (q (q (w 0x29845a28307137d 0x7c1ae8623202a 0x400c84e70076 0xdf437587750e9e) (w 0x7e0068017100a 0x26fc471835b060d 0x1bac3a780190076 0xf403f880506fa)) (q (w 0x3400b8001003e 0x32740694021803a 0xe4470880506fa 0xf403f80190042) (w 0x3400b8001003e 0x32746708908805b 0x238401683070ee6 0xdf400c80210072))) (q (q (w 0x7c01e807f100a 0x8600680170002 0xb603090291319 0xc9c00d85a90181) (w 0x188c80a84951ad2 0x35401c88e1005a 0x1fc00e8021030e 0xdf4402801f007a)) (q (w 0x340308019002e 0x81418940018002 0x5e2488526801b 0x391200dc53f0e7d) (w 0x123c42d401d8efe 0x8604b80ce803f 0x9405183450011 0x68c29b85930122)))) (q (q (q (w 0xdd414d8674804b 0x15dc2248e66805b 0xce3bc85c9090e 0x7201bca430365) (w 0xcd42d7401d834e 0x1a475380ce8077 0xfc0f3814e807f 0x182c69f83ec807f)) (q (w 0xb6c61089a508e2 0xff437c80031e1e 0xfe452803e8007 0x33a032c4031a2d) (w 0x118c004405980b2 0x126c3bc8c61043a 0x31240674069835e 0x1b637c84070806))) (q (q (w 0xd242a486c50865 0x2b32038c00101ee 0x2f5203ac001063e 0x42203cc3630336) (w 0x286c398407b8002 0xc140f989fe80ff 0x2e5c487408d8602 0x1bf407983728123)) (q (w 0x157c21a40978002 0x29e7b781168137 0x119203cc51d00f1 0x453140ab9436) (w 0x8f406f80ce815b 0x9c418f802f0576 0x3b5c28f84b909fe 0x430d81df0c8e))))) (q (q (q (q (w 0x316c09c81b0805f 0xe4c0048dad0876 0x3cec02682450482 0x77c11f820d00e6) (w 0x165400082fd0c36 0x33c03383928167 0xbf42a380b28173 0xbc00085950096)) (q (w 0x33a017c019015a 0x3a9c40d80370006 0xbe42de86f9182a 0x242059c0010c32) (w 0x24635c82c7006e 0x2f54657859b0bd5 0x3cec04881d6817f 0x33a048c00105f2))) (q (q (w 0x243c071819f1dfa 0x79413088cd0262 0xd341a983610122 0x271c28a81f913fa) (w 0x1e447780eb0096 0x3a7c48740918002 0x6740cb88cd0183 0x23bc075809117aa)) (q (w 0x264c50580790a2a 0x12c05989f7138e 0x220400085950eb6 0xe8a066c001005e) (w 0xf9402d84e10daa 0x3cec15986b50d82 0xb2a02dc00112f2 0x2f240288d4f1046)))) (q (q (q (w 0x28ec3eb8b7d043e 0xadc40688111436 0x43c13088cd1b8a 0x16c0e2838b0b82) (w 0x12c422c86da81a3 0x208c20e83a30596 0x191c17c806f0932 0x1e22069c0010c32)) (q (w 0x2f2402980550abe 0x1f5c5be821f05a2 0x20445d78a1b1476 0x23346e282b7101a) (w 0x344477819b01a6 0x7140f2828905da 0x2cc4fb81f900b6 0x4505838b0b2a))) (q (q (w 0xbc3ad80cd1326 0x24745b485e0819b 0x14403788cd056e 0x3cec41183dd038a) (w 0x243c1c4815b0c92 0x417c8619014a 0x2034350879e81a7 0xe245078b9d01ab)) (q (w 0x3541db40db86c6 0x3560cd8363173a 0xbc06680d31325 0x1b041f2884c819b) (w 0x15ec4bc82b30d6a 0x2fa069c00105f2 0x282c05989f70122 0x12c4e385150b2a)))))))) (q (q (q (q (q (w 0x2fe79d815a8123 0x1b0428681570db5 0x56c08c85d31fe6 0x3ac05f81e50b56) (w 0x1b9c0fc80db11de 0x350405289f7121e 0x244000861905f2 0x3ac1a480d08123)) (q (w 0x2cc4fb81f91416 0x296000859508ae 0xd3420e81270745 0x6c4807806f0932) (w 0x6342ca816f0abe 0x1543c440bf8002 0xc0c10f82d100a6 0x20445d78a1b0fae))) (q (q (w 0x23346e282b7101a 0x29405f890f034a 0x27dc2d581f9031a 0x7140f286e30716) (w 0x115c02d8a0b0166 0x165417c80911102 0x1d6c4c980010c32 0xbe4ea802f019a)) (q (w 0x406186c3004d 0xbc025802a804f 0x47a587de805f 0x22bc419801880ab) (w 0x4025861d00aa 0x1cc2ea405b805e 0x24600082f903be 0x1e47278aa1014d)))) (q (q (q (w 0x200c04881f905a6 0x272c35a8c1d116a 0x119c80a8e130032 0xb840c387f10fbe) (w 0x1e6000861d0096 0x1e423384e70031 0xbe000802f00b6 0x268a02dc8af0031)) (q (w 0x1e6000804b0fe2 0xa5470085a30d25 0xfe47818213053e 0x2463338487114a) (w 0x12c4de8079138d 0x40ae4079805e 0x29e0008164814b 0x75a059c001036d))) (q (q (w 0x412f40bf8002 0x33600080f68187 0x3ba068c00101bd 0x407c40dd8002) (w 0x38600082d881bf 0xbca072c00105dd 0x417b40ed8002 0x3c600082f881df)) (q (w 0xc7a07bc00105a9 0x40f140f98002 0x3fe00081e481f7 0xd22080c00105e1) (w 0x455041038002 0x4260008676820f 0x2ae2085c00106d5 0x41b6410d8002))))) (q (w 0x44600087f0821f 0xdea089c00104b9 0x41d0411f8002 0x49600083e68243) (w 0x9c2094c0010849 0x4071412d8002 0x4c6000816281c7 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,9371986444118106816647),(2,631425591512778154370728525864),(3,1108003720128815144),(4,14631420108),(6,74355948497810652570968104),(7,139103322218702),(8,127008962437172),(9,1148541614467506228),(10,12281348129),(11,15101280465),(12,1753174),(13,139103053717710),(14,139103322226847),(15,14631444625),(16,716152614832693380),(17,15101255893),(18,1013427024818315412),(19,1044961019242455188),(20,17046683745),(21,136353669718103),(22,628945781835020355566958993585),(23,15369420897),(24,1153061708984230045),(25,1148545463832322273),(26,1148545463832141990),(27,135254360293535),(28,16979255381),(29,8302034753247484952736),(30,1835104),(31,127558852813015),(33,628947897418284165925072060574),(35,77682819070744941636812852),(37,1876181),(38,574473698805677192465142054952),(39,6937188263568360558474791198842902),(42,1121523864792170580),(43,402911936814960922834865905627892243546116),(44,80274080735364),(45,14362312789),(46,9195020328),(48,2040039),(49,139104194699489),(50,127008023109791),(51,9195003944),(52,140202833780881),(53,1148557009845149909),(54,1040449725517127812),(56,139102516445341),(57,1122344),(58,140754468774075),(59,140204377432279),(60,15369420884),(61,959354142341628051),(62,136349979148304),(63,8376927351593282889380696152154150),(64,8560118007649551155240),(65,121510330744989),(67,136354543099988),(68,77380661366798127675728055),(70,8194861038366854454673730475204630),(72,70126220946841972032061481),(73,9445881519998812913680),(74,4095636594410358448172),(75,139652406878391),(76,4422080338314117699579800034803847),(77,38387896309796547797975071),(78,1013430327111311517),(79,4686035992508430016541),(81,117112150016204),(82,1098979476094877844),(83,135252682408119),(84,1139547060267884758),(85,1022574139820154865833218457622),(86,1515560),(87,1139534415682830551),(89,1098981675520901268),(92,574473698252265853157788139560),(93,139103322087612),(94,4686035992508430024735),(95,1098981675118133396),(96,136349375143966),(97,6936696435076882391180),(98,76473634987712128990503090),(101,4564091854560713574305923766394897),(102,14295474325),(103,9798992004),(104,1220755),(105,1139536614236029092),(106,37783285731441809570447389),(107,14295408774),(108,1918587497101152796676),(109,37783285731437960138842141),(110,1220741),(111,14295408773),(112,1466515),(113,118208171581587),(114,2040053),(115,959370085729984564),(116,136350180475026),(117,10537312308),(118,2072821),(119,2007253),(120,2007269),(121,14295408692),(122,16711622708),(123,1499315),(124,16980091067),(125,15369347237),(127,15369281669),(128,12684927125),(129,16980091037),(131,9999908892),(132,14765695186),(133,2007164),(134,16644218964),(135,1098981675520942244),(136,136903426252884),(137,12685000861),(143,17114259615),(144,14295908548),(145,136354945753247),(146,1153060605177241773),(147,1098981675520647220),(148,1098979476094951572),(150,16980091054),(151,115758484614792717451845673),(152,1148555906038071444),(155,1121499673254854708),(160,123705594642472),(163,4686035995256873549853),(164,1153060607593242676),(166,8302034749398522790045),(173,140204377301196),(182,106389051217826614836723729),(186,4685968447862754172966),(191,6287839163020111044943508718927876),(195,136903425425462),(197,846777893941313576),(201,76473118375285377283366964),(208,140202162692253),(225,1035927981732978729),(236,140204712927447),(237,9335169517714444837024),(238,90718635196456),(239,125905154768936),(240,87971467526290),(244,4612172457767900258321),(245,1026915284114505769),(251,990909028358987828),(259,96218475716648),(260,100616522227752),(263,9335083923479846879284),(264,9076897063741529686068),(265,819750800901324841),(266,1035927981531652137),(267,1035923583015108649),(278,12349341736),(281,9076626847213527859359),(283,17047486590),(284,9003060547847702609960),(285,6789194543930004275240),(287,14430101544),(291,14647012062339440762884),(294,120960574447668),(298,12483674284),(299,175934544527408),(301,140204578291884),(304,10537304209),(307,14020966716627682312237),(308,13134550210374361653293),(321,138554371768461),(323,1148557008301629588),(325,1148557007630098484),(329,117110270623796),(331,138552828133500),(332,797231701709414441),(337,8486502191232848289833),(339,4686035991407039340573),(343,7859141735599918260276),(349,11879702568),(350,12483698833),(352,7674624737122832187528),(359,4612217475622701891606),(361,38388006895679899986894865),(363,9224227824150619832372),(365,127008492937348),(367,140202833797277),(368,14227914836),(373,1445724206037172275),(378,1117016417613045964),(381,12416639028),(382,125904617898024),(384,1396149973036613654),(388,9408979010358151995444),(389,87421107708037),(391,67),(396,14093884498194169839678),(398,968374534258720808),(400,139103322153119),(401,12416639016),(405,120960574742580),(407,16711622696),(412,140202833731774),(414,139104865665236),(427,1711436584052023325),(436,307041168527758110209454997532),(439,1098999269652955284),(455,1441221702901375008),(458,14093884494344469569567),(459,12819341489),(462,74356280539203979342659716),(465,118210855846020),(467,1553800149451784236),(468,16980582615),(471,1153061706232332447),(481,1026937276964839565),(483,216060880781411),(485,140200014872628),(486,1044936280432230440),(492,77380661434346622581719092),(496,1148557007630352436),(500,8560320694376492990597),(501,9445881522749001277492),(502,1026937276964839556),(506,76775866442592694123528244),(514,122060220784775),(515,127008023134343),(516,1035945575865442438),(517,15237582630762551107615),(519,140203236532414),(520,10537279621),(521,572004987136368669),(534,1908776),(535,136354341773519),(536,1711436585126035507),(537,7859159749997756579892),(539,135254830145683),(545,9408956496205822722100),(551,9408979023553499947060),(555,1148557008570081332),(559,631425590848641303079366852649),(565,134154714275892),(566,140204377301199),(575,623995532539951397781544075412),(578,7637744768021773295752),(592,13289160849),(607,1098998719897116820),(611,120960574849172),(622,14899929286),(626,140203236507863),(633,1135023664799686749),(642,628949711360505988119847649435),(647,623993719446414914264226988207),(652,569519521350397852855865434266),(660,125909182636178),(695,64987621964039613358063668),(701,1098979475155214388),(708,134698496589876),(709,9076897089582066278533),(710,140204712501300),(725,1116993873396138036),(735,15436906723),(737,16980582440),(741,13134550211474074664996),(745,134155788370125),(753,15384998935374231797780),(754,1022615549662047239505007009833),(762,8560329699923728597126),(763,14228578388),(770,14295867549),(772,9002857885867223064628),(775,15638257704),(777,9445746395516646293664),(781,15638241320),(786,16712015912),(787,14362271799),(793,117112082309172),(794,107598235323386772274356229),(795,1139542110049198132),(797,8117414157133750182035),(801,136905706864680),(805,1153047413789163693),(811,1135037413527748780),(816,1648378493358686254),(817,1648386740299874350),(820,1441220602986995729),(825,140203102314711),(828,16912449632),(829,1148541615004664012),(836,9002839868166621528125),(838,76774538038323107482206355),(844,1148519072331563060),(863,86871888371745),(869,9076897063741529677876),(874,118207835955252),(876,9003038029852318007348),(886,13960265768),(895,117110606323764),(896,16711950376),(901,118211795263540),(916,114362363994247),(917,38388006895682650913562653),(918,120960709206068),(921,1121523864859607092),(925,101165808377908),(936,1153060607123234868),(941,1491011),(942,135252212572212),(946,125906363392052),(950,127558852731025),(962,136904298913844),(968,1823994134176776196),(969,127557308653639),(970,139100503121972),(972,140200014823476),(980,1148536114828992660),(981,140754200477748),(984,1117016417478754461),(985,1112492474402766900),(987,124826203092707527279206455),(994,3514655),(997,1117016414928232500),(998,35665525535645875176710166),(1003,3449129),(1006,1769972931565568044),(1008,1783483730447679532),(1011,1842030525603495980),(1013,14942340130748496445506),(1019,12349243432),(1022,3137847),(1025,3547447),(1026,17114800168),(1034,3547457),(1035,14765695109),(1044,9150404803662177148969),(1046,3318105),(1053,1139547059999383758),(1055,12655038443398636167190),(1056,3514711),(1060,118211795853364),(1061,123709756710964),(1062,1108003719927185540),(1064,14295867432),(1068,3514721),(1073,3416421),(1076,968375087236694068),(1081,3481959),(1088,16912449588),(1095,12349341829),(1096,959367884894674996),(1097,116010758864948),(1100,123709353992244),(1111,8322211925),(1120,995397782834741403),(1135,13221953669),(1146,1139538264174731440),(1149,123709421101189),(1166,1441205211233591313),(1168,1819512527667970077),(1169,135252682399796),(1183,1112490274037334068),(1199,77380587624853981290430624),(1204,1013428127350055047),(1205,1153060609405583580),(1211,123709353820317),(1231,15369773189),(1233,136904567431352),(1243,1441185968370737169),(1283,139103590686896),(1293,3383607),(1294,14093884498192760234015),(1295,3416445),(1297,113260906135695),(1299,1153061708313116883),(1300,1013422626704695429),(1309,3383679),(1310,38388006895682650913603639),(1314,15101255887),(1319,1153060607929049303),(1332,968365188880334983),(1336,3416405),(1350,14899929223),(1351,1720444884831944759),(1355,127558449938568),(1358,17181909176),(1363,999886538988011662),(1370,140202162569375),(1374,127008962699471),(1375,262470492037476332793191841836),(1384,8560316187478397616260),(1386,136905574064343),(1400,1153060606586618013),(1401,1013431426018943123),(1411,1029997548557217048855180664870),(1414,123709488152735),(1417,14093884494344469831742),(1429,77380550686333686760734917),(1433,127557309087879),(1445,10738630801),(1447,74357940935342691024519315),(1449,12986944728738600452125),(1457,101165808459909),(1459,1441221706256875551),(1461,1107986675685277759),(1464,140752589652113),(1470,1396185707164614694),(1486,563017030140674077),(1492,833265998501306502),(1495,2287643989510319243286),(1500,140752857964720),(1508,1720444882952634419),(1512,1396163716931960863),(1514,4686035995257209282592),(1520,4686035992507154948113),(1522,75566940623001156706558099),(1528,1121531562716471480),(1530,314474553264204520835401515040),(1531,139102516822173),(1539,1720444885033213983),(1556,136904567349431),(1561,105015575683230),(1568,37178822664007408513450006),(1569,139650795937950),(1585,135254628819103),(1590,9445746396066401747101),(1591,4612140932570307436576),(1595,1040453574143418566),(1602,1117020804383842343),(1614,17114603679),(1620,9482639885311252005000),(1623,1711437685778513980),(1624,14130777965446639697951),(1626,127008694124680),(1627,13208364209366676987945),(1633,14093884498194169970750),(1634,139650191056927),(1639,14093884498192089202719),(1644,1720444884832075831),(1656,127008492937429),(1657,140203236532443),(1664,886400735277397602011667947561),(1669,633901471001066607665733009607),(1670,1117015317564457119),(1676,208915598639163),(1679,37480722203628425615786028),(1682,140204712845519),(1685,4686035995256873680925),(1689,1639378441399312433),(1692,13134568226422474448964),(1697,136904567431383),(1700,140202833797265),(1703,14430027871),(1709,4686035991408582983709),(1716,9408974512256620175567),(1718,140202162692231),(1719,1720444884026662943),(1727,31133566412661804285370376),(1729,1441176622521909277),(1730,16644784337),(1741,108202698242201285109932073),(1742,140204712829133),(1746,15503966423),(1748,8560316187477793636484),(1750,127556637565063),(1751,127557309087877),(1754,31132127499066211769253910),(1758,16711983287),(1760,8560316187477793742984),(1762,11806488217656794357777),(1763,515044718053547153251739172996),(1770,8302034753246812422172),(1771,140202431144134),(1777,1396163716931960851),(1794,9076626847213796098183),(1804,1819512527802261548),(1811,1099008066954502308),(1812,136353804632183),(1815,14093884498192559169598),(1839,123709958094993),(1841,4686035991409052614685),(1842,135255434215631),(1845,1071984270166999255),(1871,10671521937),(1873,17114800372),(1875,15503909011),(1878,1117016417612955807),(1886,1720444885033271351),(1894,12349341831),(1915,1860056470931300383),(1916,1098998719897100436),(1918,10738630791),(1921,15503843494),(1930,123709488226439),(1933,74357498236005664951533703),(1940,127558449922184),(1943,123707407442068),(1954,1139547610023649464),(1958,1148554259522642124),(1965,1445725305213214751),(1967,8302021209459294101648),(1969,136905708437688),(1984,1121530462735098040),(1998,9445795929614452129967),(2004,123705862881296),(2013,1013422629388877957),(2024,122060220711091),(2041,16644194441),(2055,4685896366076239069216),(2058,17114800312),(2070,1860056471401119795)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752633 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1632099c0010b11 0x414541358002 0x4fe00083688273 0x18da0a2c0010c65) (w 0x4157414b8002 0x5460008608829f 0x1b5209bc001026d 0x436c41538002)) (q (w 0x55e000870a82ab 0x1cca0acc0010e59 0x439d415d8002 0x58e000875082c3) (w 0x1d920b2c0010eb9 0x406c41678002 0x5a6000879481b3 0xfd20b5c0010f31))) (q (q (w 0x41ec41718002 0x5de000830882e7 0x1f2a0bdc0010f65 0x422141818002) (w 0x52600081488307 0x8420c2c0010499 0x410741898002 0x3ce00080f2831f)) (q (w 0x21a2008c0010021 0x444041998002 0x6a600088908347 0x15ba0d5c0010525) (w 0x444941b38002 0x39e00080e6836b 0x212a0dbc0011131 0x43d541b98002)))) (q (q (q (w 0x6f600082fa8377 0x3aa07ac00101e9 0x40fb40eb8002 0x7060008784837f) (w 0x24fa0c9c0010325 0x40ef41c78002 0x49e00081268397 0xb5a0e6c0010b55)) (q (w 0x40ee41d18002 0x56000801483a7 0x1a620eac0010655 0x41e541d78002) (w 0x77e000846a83bb 0xbf20f1c0010af5 0x411c41e58002 0x7b600083ea83cf))) (q (q (w 0x62a0f7c0010dfd 0x40a0418b8002 0x7c600086ca8283 0x190a040c0010101) (w 0x422f41f58002 0x7ee000843283ef 0xf820fec0010639 0x422b41ff8002)) (q (w 0x80e000844e8403 0x2122023c001008d 0x400942058002 0x600089228027) (w 0x384068818f04a9 0x18c29480750536 0xf40c7c77f140e 0x6bc24d895e8417))))) (q (q (q (q (w 0x620d7c77f0752 0xbc03c88af0416 0x3d47a2420b8346 0x13454b803c841b) (w 0x2b40f180b900ba 0x72c2ee802f01e2 0xbc01e405d8c36 0x153c205880c8173)) (q (w 0x243c46685af136e 0x6b4071826115e6 0x72e1c58a4501a2 0xadc0c68b4b1199) (w 0x148c1b18d5b17aa 0x34450581cb11de 0x70433984950a52 0x454208805883c7))) (q (q (w 0x32c4667405981d6 0x84607a89a2841f 0x30c55380a10225 0x174c0458ead0012) (w 0x3d7c09580c70d82 0x3bf474f80cf01c2 0x3c40d680eb004e 0x9e4cf82110c32)) (q (w 0x28ec18084d51d79 0x32bc45588a11006 0x9c477852306c6 0xe2c1078211121e) (w 0xc2045c01903f2 0x2ee404940318ef2 0x6441d982a9056e 0x203401888ef06c6)))) (q (q (q (w 0x243c1c48bd11436 0x8445058779193a 0x7e4373807e8127 0x7e4045809280ff) (w 0x17405c81e30032 0x33a02ec0790416 0x69c766888f02c2 0x640c781a28117)) (q (w 0x3fc1f44093915e 0x180c2ba8c6305b6 0x2f52050c6f9157a 0x30e29183630322) (w 0x31e37c8f1b019d 0xbd463686830b5d 0x3fc5148e2707d2 0x6b4050860301e2))) (q (q (w 0x3fe6a18abd0f62 0x3840a984b10a09 0x6b407580ff018e 0x243c50580c311de) (w 0x180c37c80a10066 0x3c46a189f70b7a 0x22c48740a18e5e 0x2b40f288ef0826)) (q (w 0x84430180331416 0x1bc1f78cb4818f 0x2f8441f88cd09b2 0x9c4878567020a) (w 0x180c0198a0b0716 0x31c24f86270422 0x9e050821113ee 0x25444383c70f6d)))))) (q (q (q (q (q (w 0x38bc66185650cc2 0xaac15888a11476 0x148c1b18d5b195e 0xe2c063802711de) (w 0x6424f86270b82 0x282c03c80930142 0x1744fb86030066 0x5fa013c0b90422)) (q (w 0xa6c12a4033848e 0x1d40318a07024a 0x8444c9405d8efe 0x9e01780271312) (w 0x1e4a017c32f1e89 0x233441f84d9092e 0x1b8c0828be10ace 0x3ac79740758716))) (q (q (w 0xb6c06e830a80f3 0x2562f2880c8127 0x271a050c4e70079 0x9c61480b98096) (w 0x36b411981b0818f 0x33c1ce80fb1d9a 0x5a40f8816501a6 0x3dc0788167037a)) (q (w 0x282430c80270dfa 0x28241008a0a81a7 0x281c30c802c81ff 0x68c013801100c6) (w 0x4607f80d30e9e 0x3ac016ce6311dd 0x6f4000818906fe 0x31c37e801501e2)))) (q (q (q (w 0x2c2008c0270022 0x6c408d401f803e 0x43c1cb827f003e 0x3ec6eb8049008a) (w 0xe740b580cf01d6 0x7c40c181dd023e 0x3c40b381bd0002 0x282c01386fd01ee)) (q (w 0x4450586730022 0x17da008c0271852 0x9c00c804b09ce 0x17200fc011007a) (w 0x440258297037a 0x2ca022c01f004e 0x2f4477834d01d6 0x5407b80f10826))) (q (q (w 0x4400c80b9037a 0x9cc3254049804e 0x1de40eb80fb021e 0x1140de80491416) (w 0x7e00f802701e2 0x7e00f8dbd004d 0x243a008c0110031 0x116273803d0302)) (q (w 0x9a024c1bd0115 0x4405c801f008a 0x262008c0271b7a 0x6c410a81c30496) (w 0x7e77e805f14d2 0x93c19f81eb01cd 0x440ac81531182 0x1014239801e804f))))) (q (q (q (q (w 0x55c2418027019e 0x6c00fc20501e6 0x6a013c1590a5a 0x9e0138159047e) (w 0x13a2025c6e31325 0x20541c789fd074e 0xc641b08353116a 0x65c662855f0136)) (q (w 0x243c38a804b0e9e 0x150c02fc1a300bb 0x1b2031c159015a 0x2b4254801f02ae) (w 0x17c0ac801b0a5a 0x20a00fc0ad00c6 0x1a2202fc159047e 0x26c0ab83a31fa2))) (q (q (w 0x234a031c71501de 0x12c03188fd028e 0x13e40a981590a12 0x3bc35f847f1df2) (w 0x18e0ac80f30952 0x68c031805d00bd 0x1a4415e81b080bb 0x3e43a0811d08d2)) (q (w 0x11c0d981a918ee 0x101c03686670806 0x2fdc00d80270df2 0x12a4079815900ba) (w 0x3994004401f803e 0xf400f8018804f 0x11e306876c803f 0x55200fc01f138d)))) (q (q (q (w 0x3cc10280370d72 0x233201bc01101de 0x1fc4068dc51d3e 0x13744fb83ef0bf6) (w 0xdc68680ad19e2 0x27b41c580f3040a 0xde0088993138e 0x6202ec0f30fed)) (q (w 0x7e01e801f006e 0x3bc06f81d30149 0x7c04b89c6806f 0x6f402e401f8e9e) (w 0x7e00f89d480bf 0x782003c6fd000d 0x3702031c0e301d6 0x46406880dd0746))) (q (q (w 0x2b4008842d00e6 0x1fec431826880db 0x19748078b7d027e 0x1b0c05f408383f2) (w 0xc7358ff30bea 0x20c4fb860d1d4e 0x2a3c5e486590d3a 0x27f43a78d6f072a)) (q (w 0x243c2af838b13da 0x42c075814313c6 0x371403e40038022 0xc041c8b5102a) (w 0x3ac4f181a30206 0xc0418a1c8007 0x264c4f1804b01d6 0xe48784b700da))))))) (q (q (q (q (q (q (w 0x167c5b38d330b8d 0x216440683d31106 0x286c3f587e710c6 0x24841af87fb1002) (w 0x197432d900f16fa 0x145c061855f03f2 0x3fcc6e081148107 0x11c75383fd0362)) (q (w 0x1a7404189f70c1a 0x35bc1ca8a8f1792 0x27f4025875b1626 0x1b44c9838b13da) (w 0x278c487855f096e 0x18d2041c01111de 0x11c01989f70b72 0x360c1a888cd0fc2))) (q (q (w 0x218c1db8dc5071e 0x22d445888151006 0x243c00188ef0106 0x27b44fe804b0eb6) (w 0x1b44f189930716 0x18a001c011096e 0x3440104033833e 0x3a7c24c80b51052)) (q (w 0xaa446681a500de 0x264c1c583bb1b8a 0xfbc6a7902c8043 0x203450d807f16fa) (w 0x48c4fb81f90042 0x278c4c9838b0006 0x243a001c4b700da 0x66c0cb88ef00c6)))) (q (q (q (w 0xff40214021831a 0x17ec4fb86f90246 0x27b425b806d0006 0x444f180210e9e) (w 0x3740674003803e 0x1cc08c80d10087 0x662025c1fd0646 0x6f40b28da50546)) (q (w 0x3fcc08c40638dfa 0x6f407581b50d1a 0x20e37e81650002 0x7340f5817d1885) (w 0x42c0968151021e 0x40de80f70346 0x4403186fd02ca 0x233402389f68133))) (q (q (w 0xee418c82b70dbe 0x22ac45088151476 0x153c04c8363195e 0xdfc00a874f00c6) (w 0x23bc28b86fd0002 0x63a7804b0106 0x11e37e80f716d5 0x7c001800113c5)) (q (w 0x1bbc0fa400193aa 0x39407a8f628007 0x5d2000c0010dde 0x400c401f83f2) (w 0x28c1fd80ce8003 0x205c3768109030a 0x2b402e406390a2 0x22bc041c9c700bb))))) (q (q (q (q (w 0x342c00440998002 0x21446c2841d0137 0x12fc008842d00e6 0x1caa058c0f301de) (w 0x405888ef0a3a 0x1e0c27389c70e5e 0x43a780990e5e 0x2b421683cc8133)) (q (w 0x264c02f802a8163 0x68a02fc0990002 0x55204cc05f0b86 0x1c3435c801101e6) (w 0x17c0728625065e 0x2b441038408816b 0x44c0e980b11b52 0x2fd409b81c70552))) (q (q (w 0x1474279859d020e 0xe2c3448073147a 0x133c273870d0d72 0x39403085590dc2) (w 0x44312872f065e 0x26402f80b50002 0x4273818680c3 0x17e02f8061016a)) (q (w 0x2df426b812f1791 0x1860fc838b0602 0x23bc28d843d16a5 0x7140e480711a3e) (w 0x12841e885cb1a72 0x371458983ef119a 0x216440688b51b36 0x200450d880310e6)))) (q (q (q (w 0x196c43180610ffe 0x16e42fd801f160e 0x27b42ac86e103f2 0x7aa00fc0110716) (w 0x64c10981fb0496 0xfe424180719666 0x13240a2801b1e06 0x26600886b70d72)) (q (w 0x1b0425583db004d 0x1c2013c109098e 0x399424186c31b5e 0x9c00d8f0307f2) (w 0x9e30680110132 0x434099801f13ee 0x7e17f8001115e 0x7c038c1df1325))) (q (q (w 0x4cc02f830f0346 0x22bc4e38001115e 0xb4c03e401f8002 0x2d8c0af81be8133) (w 0x7bc0d5812903d6 0x2644c980f7037a 0x4425b810d01de 0xd8c51e80708133)) (q (w 0x404c88ef0a3a 0x7e00f805f01de 0x7e00f802b0001 0x7aa038c0f51539) (w 0x5ec5f840998252 0x17ec03040b181ea 0x5140f540b58b72 0x57405886b704f2)))))) (q (q (q (q (q (w 0x4407980f517e2 0x7c02f80b18c46 0x16c31180548173 0x1ff40304055899e) (w 0x61c2dc85fb1d7a 0x156427389bf05c2 0x17c00080550022 0x601e80b9003e)) (q (w 0x37405d8969019d 0x7c40b28171025a 0x4076874f037a 0x183401f401f8dfa) (w 0x960668024807f 0x402ac78100e1 0x33a02fc01113da 0x62c09380091e2a))) (q (q (w 0x293c05680ed0176 0x69c11640618efe 0x293c3094071815a 0x40c0d68af10efe) (w 0x15d400e40b98efe 0x1d042438f9c803b 0x2f6096877f001e 0x52c11d81010231)) (q (w 0x193447a869103ce 0x76c05782f50b4e 0x18409682bb017a 0xbe01780ad0efe) (w 0x704057842f001d 0x1fc1f78fba801f 0x54c406884d1fe6 0x25ac09e83b30d7a)))) (q (q (q (w 0x19340a4834d0e86 0x3c17a85a50176 0x125401f895f13ee 0xadc3bf8a4f0172) (w 0x6540e081af119a 0x40e081af119a 0x27da007c16f0716 0x3c01fc5fb007e)) (q (w 0x7400f890f1326 0x68c085802f041a 0x562007c05f0002 0x6444e38bd50a12) (w 0x243c47780c306c6 0x7600080710282 0x2b400e80e51f01 0xa9c2fb401d8002))) (q (q (w 0x264c4778007002a 0x40388141121e 0xe007801d0006 0x3a2003c0230001) (w 0x3ac0e084950396 0x30c4778001035a 0x40e08007138e 0x760e0803e800f)) (q (w 0x27dc03287b10075 0x14446682b71afe 0x274071811500b2 0x69c2ba81c101d6) (w 0x27da00fcb0d07de 0x2334450807f0126 0x356c29182b7195e 0x7c4778363010e))))) (q (q (q (q (w 0x243c2ba8b0d07de 0x40e0801d000e 0xe2c001805f001e 0x271c03c802c8007) (w 0x5404b81bd008e 0x704000874f1326 0x64000800f0006 0x69c07981168007)) (q (w 0x3e1b1809e800f 0x76054849500c5 0x243c00e800f0345 0x44bb800711de) (w 0x23ba003c0ad099e 0x448784130282 0x2b4000808b0006 0x1e0018007138e))) (q (q (w 0xd8c05980cd11dd 0x264a007c0ef069a 0x7541c889b71eb6 0xc845b8890f119a) (w 0x43bf80a9067a 0x20b4276401d899e 0x22844018267011a 0x3bdc08288b5101a)) (q (w 0x1b840008595180e 0x7e1c587150006 0xaa4466806f0909 0x14241b18d2b0196) (w 0xdbc756800911de 0x3bc38a81b7004a 0x40d381b901e6 0x27f425b801f121e)))) (q (q (q (w 0xc003801d0346 0x83c6428074803f 0x740d18001121e 0x271c24f89930716) (w 0x9630680908047 0x200c2fd88751a01 0x944fb81f90602 0x134c26a8dd50f62)) (q (w 0x125447789930a9e 0xadc12b863a805b 0x3a7c08a88cd1fe6 0xbe47780eb034e) (w 0x1ec401280b513ed 0x22d440a8803005e 0x17c000802d0632 0xe2c00e81a30dc2))) (q (q (w 0x264c00f802302de 0x964778003000e 0x183428c83c30831 0xa0c2a5868f09fa) (w 0x397c05b848508aa 0x4424d81a700de 0x1d5466c854f0cb2 0xadc45088cd1476)) (q (w 0x148c6ad8caf0552 0x8c012814306c6 0x264c1c5801f138e 0x1c5437084cf0002) (w 0xc003801d0346 0x243c04f88ee803f 0x40248977001e 0x46a007c1bd01ee)))))))) (q (q (q (q (q (q (w 0x23347d481bd00de 0x271c0008be10826 0x271c0228003001e 0x740d1801f001e) (w 0x292001c0070006 0xa003c0110132 0x1bb2000c00100aa 0x32a403140038136)) (q (w 0xc24a80f300e6 0x10b424a81b9036e 0x1ac50540038022 0x462007c0010032) (w 0xf6c051401d81e6 0x43441d8109098e 0x12dc041401f896e 0x240b980c48047))) (q (q (w 0x1dc469281ed0ec2 0x1bd4076820303fe 0x282c2ee85bf004b 0x10a016c0010022) (w 0x2a340398119086e 0x282c37a802d0b0e 0x1744e3805b015a 0x5da016c0010346)) (q (w 0xebc00d80090b02 0x6e6ce8771026a 0x1b2012c1390049 0x27540568073003a) (w 0x11fc0708b4e803b 0x3bc06b80cf0992 0x1cbc0568002805f 0x8c0154003807a)))) (q (q (q (w 0xb4001802b803a 0x16b43b081d08007 0x96c12a81010276 0x19b408c842b089a) (w 0x237c595800b07da 0x20420f8409009a 0x125421686ed1ad2 0xc0398c9d0ef2)) (q (w 0x1774015803d0282 0x74267802d0e5e 0x400880ad1416 0xd8c6208b9c8007) (w 0x33c0988be48017 0x3dc1d2800c805b 0xb2006c6f70646 0xb637b80ef01ae))) (q (q (w 0x53c0168209062d 0x1bdc19180f7006e 0x12c001400d801a 0x3443fb402d93aa) (w 0xc8c0b58209019e 0x3d3201bc0011416 0x19c505800511f6 0x133c273803d0002)) (q (w 0x16fc00689c70072 0xb401b8a0b0bba 0xe00880010006 0x5c59580731e51) (w 0x183c332877919e6 0xac4f18a0b13ee 0x133c011833d0006 0xe0008011003a))))) (q (q (q (q (w 0x40018701046d 0x8da001c003100a 0x1dc40b140058002 0x3e267800e801b) (w 0x7c241804f1b8d 0x23340bc808f00de 0xaa415b87c51082 0x4142ad8db51002)) (q (w 0x66c487838917a2 0x23bc09a801b1b3a 0xf40fc86e713aa 0x3e00181a3001e) (w 0x3c4fb80f3004d 0x140d18133001a 0x1dd40dd400d8006 0x344c9400f8dd6))) (q (q (w 0x4052006c005001e 0x27b200bc9c70222 0x6844ea401b8022 0x73c0298790803b) (w 0x200c11082251bc6 0x32dc05588750fa6 0x38643ee88870cc6 0x67c1b7850918de)) (q (w 0xb3c1c38389121e 0x17ec06680ef175e 0xc15b89fd03f2 0x1ec074401f8002) (w 0x334082890f033e 0x1f40ce801e8047 0x1814004845b0046 0x334077830f097e)))) (q (q (q (w 0x6c00e81a11c52 0x2ea4287401d802e 0x1b0c59980070426 0x162c732803507f2) (w 0x19943068d850012 0x27dc25f86050de6 0x33439780ef003a 0x1e0018011002e)) (q (w 0x35b40ab85bf005d 0x275403b84a90dea 0x4400280170e5e 0xe1c0f980d4803b) (w 0x155c0b6401f8006 0xd5c39a8717157e 0x7a450f88590c7e 0x19a415b880f1026))) (q (q (w 0x14740cd8c6f06c6 0x41400540238006 0x3040cd86e90712 0x23bc00f8023119a) (w 0x6c18780f313fa 0x1ba40028017007a 0x5c0068007003a 0x3a8c4c9803d000a)) (q (w 0x1e002801701de 0x3bc07981bd0311 0x1c00280170dee 0x40588a0a800b) (w 0x19ec0a640078006 0x6b40dc81b7092a 0x1a4414c84768017 0x30cc0908657081a)))))) (q (q (q (q (w 0xce43358d69144e 0x12543bc8069193a 0x6e40db80090aee 0x3cc14380110006) (w 0x3430681f6801b 0x6dc00482871ad2 0x1407981b90016 0x160088003000e)) (q (w 0x400280171395 0x1e0008a0a800b 0x3ac1c4891d00f9 0x171426040098006) (w 0x1a9421880d900ae 0x18d468c804101fa 0x287c3eb83010606 0x286c03f8a7110c6))) (q (q (w 0x24406880f1022 0x27f41c480db11de 0x31bc37381f90b72 0x144f680210a2a) (w 0x2332004c0110006 0x203406e830b0cd2 0x10dc2f283a311de 0x243c2c38ab50066)) (q (w 0x27dc0128a090012 0x1bd44c980770b7e 0x27540088003000e 0x17ec03b89f68013) (w 0x278c4f689d50012 0x139c0088003000e 0xb02004c00513c6 0x3fcc0d88085091e)))) (q (q (q (w 0x3740688a23039a 0x6640ad846d01d6 0x6f408f81dd0f52 0x139c003800913aa) (w 0x19a2004c00513c6 0x23bc6a488cd012a 0x16540ec867905be 0x15cc27289f70bf6)) (q (w 0x264c008800313da 0x2400980070012 0xbac3e6400b800e 0xd8c2918191076e) (w 0x243c4778389020a 0x16c4ea8c9d0062 0x360028e291326 0x103c332860d0111))) (q (q (w 0x203a008c779092a 0xf441db80c90bc6 0x85c394837f1c0a 0x6f40b2816b014e) (w 0x5407b89d5093e 0x148c1b184950dee 0x34008803111de 0x1c005805b0012)) (q (w 0xa2001c003000a 0x2b544f340078002 0xc00080e5000e 0x400780028003) (w 0x405080188003 0x1540014001800a 0x2 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h58 h60 h64 h75 h76 h100 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752633 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3578,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z957,Z4158,Z957,Z957⟩,(R u100 Z1801 100),(R (R (R Z2673 u36 36) u56 56) u60 60)⟩,⟨⟨Z287,Z3816,Z287,Z287⟩,(R u85 Z1111 85),(R u100 Z2042 100),(R u120 Z2896 120)⟩,⟨⟨Z529,Z3968,Z529,Z529⟩,(R Z1362 u28 28),(R u101 Z2317 101),Z3089⟩,⟨⟨Z765,Z4051,Z765,Z765⟩,(R u32 Z1554 32),Z2424,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1011 u28 28),(R u37 Z1875 37),(R u100 Z2689 100)⟩,⟨⟨Z346,Z3873,Z346,Z346⟩,(R u85 Z1168 85),(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨⟨Z619,Z3990,Z619,Z619⟩,Z1424,Z2347,(R u121 Z3132 121)⟩,⟨⟨Z805,Z4085,Z805,Z805⟩,Z1595,Z2463,Z3351⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3722,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1039,(R u37 Z1911 37),Z2771⟩,⟨⟨(R u65 Z437 65),Z3904,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1224 120),(R Z2142 u58 58),(R u121 Z2942 121)⟩,⟨⟨(R Z670 u69 69),(R Z4012 u60 60),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1484 85),Z2373,Z3204⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4117,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u37 (R u1 Z1666 1) 37),Z2541,Z3460⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3775,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1077 21),(R u37 Z1970 37),(R Z2829 u56 56)⟩,⟨⟨(R u76 Z489 76),Z3948,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1288,(R (R Z2220 u75 75) u108 108),(R u57 Z3011 57)⟩,⟨⟨Z715,(R Z4031 u60 60),Z715,Z715⟩,(R u32 Z1515 32),Z2394,Z3257⟩,⟨⟨Z925,Z4136,Z925,Z925⟩,(R u100 Z1752 100),Z2616,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3602,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z970,(R Z4165 u60 60),Z970,Z970⟩,Z1817,Z2677⟩,⟨⟨Z293,Z3821,Z293,Z293⟩,(R u21 Z1131 21),(R u120 Z2047 120),(R u120 Z2905 120)⟩,⟨⟨(R Z534 u12 12),Z3973,(R Z534 u12 12),(R Z534 u12 12)⟩,(R Z1366 u28 28),Z2329,Z3100⟩,⟨⟨(R Z775 u75 75),Z4056,(R Z775 u75 75),(R Z775 u75 75)⟩,(R u32 Z1559 32),Z2428,Z3319⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1016,(R u101 Z1890 101),(R u100 Z2693 100)⟩,⟨⟨Z366,Z3878,Z366,Z366⟩,Z1182,(R u121 Z2093 121),(R u121 Z2930 121)⟩,⟨⟨(R Z644 u5 5),Z3996,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u76 Z1434 76),Z2358,(R u121 Z3144 121)⟩,⟨⟨Z812,Z4089,Z812,Z812⟩,Z1599,Z2471,Z3385⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3727,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1933 101),(R u120 Z2791 120)⟩,⟨⟨Z459,Z3910,Z459,Z459⟩,(R u57 Z1239 57),(R Z2166 u108 108),(R u121 Z2973 121)⟩,⟨⟨Z677,Z4016,Z677,Z677⟩,(R u85 Z1493 85),Z2379,Z3208⟩,⟨⟨Z896,Z4122,Z896,Z896⟩,(R u101 (R u65 Z1692 65) 101),(R Z2563 u58 58),Z3489⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3782,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u21 Z1081 21),(R u101 Z1986 101),(R u120 Z2839 120)⟩,⟨⟨(R u76 Z496 76),Z3953,(R u76 Z496 76),(R u76 Z496 76)⟩,(R (R Z1314 u28 28) u58 58),(R (R u44 (R (R Z2247 u12 12) u36 36) 44) u60 60),(R u57 Z3015 57)⟩,⟨⟨Z720,Z4036,Z720,Z720⟩,Z1525,Z2402,Z3261⟩,⟨⟨Z931,Z4141,Z931,Z931⟩,Z1757,Z2630,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,Z982,(R u100 Z1854 100),(R u100 Z2681 100)⟩,⟨⟨Z309,Z3833,Z309,Z309⟩,(R u21 Z1144 21),(R u120 Z2051 120),(R u120 Z2909 120)⟩,⟨⟨(R u76 Z608 76),Z3979,(R u76 Z608 76),(R u76 Z608 76)⟩,(R Z1388 u75 75),Z2339,(R Z3104 u108 108)⟩,⟨⟨(R u32 Z780 32),Z4060,(R u32 Z780 32),(R u32 Z780 32)⟩,(R u32 Z1563 32),Z2433,Z3325⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3696,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1023,(R u101 Z1896 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z402,Z3882,Z402,Z402⟩,(R u32 Z1193 32),(R u121 Z2106 121),(R u121 Z2934 121)⟩,⟨⟨Z650,Z4000,Z650,Z650⟩,(R Z1442 u96 96),Z2365,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z827 u96 96),(R Z4098 u60 60),(R Z827 u96 96),(R Z827 u96 96)⟩,(R u32 Z1608 32),(R Z2484 u108 108),Z3441⟩⟩,⟨⟨⟨Z141,Z3735,Z141,Z141⟩,(R u85 Z1064 85),(R u101 Z1938 101),(R u120 Z2795 120)⟩,⟨⟨Z476,Z3917,Z476,Z476⟩,(R u57 Z1251 57),(R u44 Z2174 44),(R u121 Z2977 121)⟩,⟨⟨Z694,Z4021,Z694,Z694⟩,(R u32 Z1503 32),Z2383,(R Z3232 u64 64)⟩,⟨⟨Z901,Z4126,Z901,Z901⟩,Z1712,Z2586,Z3505⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3787,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1103 85),(R u101 Z1998 101),Z2849⟩,⟨⟨(R u76 Z500 76),Z3959,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1331,(R u37 Z2278 37),(R u121 Z3029 121)⟩,⟨⟨Z736,Z4041,Z736,Z736⟩,Z1543,Z2413,(R u120 Z3292 120)⟩,⟨⟨Z936,Z4147,Z936,Z936⟩,Z1782,Z2642,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3632,(R u1 Z37 1),(R u1 Z37 1)⟩,Z988,(R (R u100 Z1866 100) u108 108),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z333,Z3854,Z333,Z333⟩,(R u85 Z1158 85),(R u120 (R u100 Z2056 100) 120),(R u57 Z2921 57)⟩,⟨⟨(R (R u76 (R Z615 u75 75) 76) u108 108),Z3983,(R (R u76 (R Z615 u75 75) 76) u108 108),(R (R u76 (R Z615 u75 75) 76) u108 108)⟩,(R Z1392 u75 75),Z2343,(R u57 Z3112 57)⟩,⟨⟨(R u32 Z791 32),Z4081,(R u32 Z791 32),(R u32 Z791 32)⟩,Z1572,Z2439,Z3333⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3713,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1031,Z1905,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z406,Z3897,Z406,Z406⟩,(R Z1205 u56 56),(R u44 Z2121 44),(R u121 Z2938 121)⟩,⟨⟨Z660,Z4004,Z660,Z660⟩,(R u21 Z1467 21),Z2369,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4102,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R (R u32 Z1630 32) u64 64),(R u57 Z2490 57),Z3452⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3762,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1069 85),Z1957,Z2806⟩,⟨⟨(R Z480 u12 12),Z3943,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u121 Z1271 121),Z2196,(R u121 Z2981 121)⟩,⟨⟨Z704,Z4026,Z704,Z704⟩,(R u32 Z1511 32),Z2388,(R Z3236 u64 64)⟩,⟨⟨Z921,Z4132,Z921,Z921⟩,(R Z1735 u36 36),Z2591,Z3512⟩⟩,⟨⟨⟨Z261,Z3797,Z261,Z261⟩,(R u85 Z1107 85),Z2011,(R u120 Z2891 120)⟩,⟨⟨Z505,Z3963,Z505,Z505⟩,Z1338,(R u101 Z2304 101),(R u121 Z3039 121)⟩,⟨⟨Z749,Z4045,Z749,Z749⟩,(R Z1547 u96 96),Z2417,(R u120 Z3298 120)⟩,⟨⟨Z945,Z4152,Z945,Z945⟩,(R u100 Z1797 100),Z2647,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z959,Z4159,Z959,Z959⟩,Z1808,(R u120 Z2674 120)⟩,⟨⟨Z288,Z3817,Z288,Z288⟩,(R u85 Z1112 85),(R u120 (R u100 Z2043 100) 120),(R u120 Z2899 120)⟩,⟨⟨Z530,Z3970,Z530,Z530⟩,(R Z1363 u28 28),(R u101 Z2320 101),Z3091⟩,⟨⟨(R Z771 u75 75),Z4052,(R Z771 u75 75),(R Z771 u75 75)⟩,(R u32 Z1556 32),Z2425,(R Z3313 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1013 u28 28),(R u37 Z1879 37),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R Z349 u69 69),Z3874,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1169 85),(R u57 Z2074 57),(R u57 Z2927 57)⟩,⟨⟨Z621,Z3991,Z621,Z621⟩,(R u76 Z1428 76),Z2348,(R u121 Z3137 121)⟩,⟨⟨Z807,Z4086,Z807,Z807⟩,Z1596,Z2464,Z3352⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1040,(R u37 Z1912 37),(R Z2776 u56 56)⟩,⟨⟨(R u65 Z441 65),Z3907,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 Z1227 120),Z2161,(R u121 Z2943 121)⟩,⟨⟨Z671,Z4013,Z671,Z671⟩,(R u85 Z1487 85),Z2374,Z3205⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4118,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u37 (R u1 Z1672 1) 37),Z2554,Z3462⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3776,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1078 21),(R u37 Z1972 37),(R Z2830 u56 56)⟩,⟨⟨Z491,Z3950,Z491,Z491⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2221 u75 75) u108 108),(R u57 Z3012 57)⟩,⟨⟨Z717,Z4032,Z717,Z717⟩,(R u32 Z1516 32),Z2398,Z3258⟩,⟨⟨Z927,(R Z4138 u60 60),Z927,Z927⟩,(R u100 Z1753 100),Z2618,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,(R Z4166 u60 60),Z971,Z971⟩,(R u100 Z1845 100),(R u120 Z2678 120)⟩,⟨⟨(R Z296 u69 69),Z3823,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1133 21),(R u100 Z2048 100),(R u120 Z2906 120)⟩,⟨⟨(R u76 Z602 76),Z3974,(R u76 Z602 76),(R u76 Z602 76)⟩,Z1367,Z2330,(R Z3101 u108 108)⟩,⟨⟨(R Z776 u75 75),Z4057,(R Z776 u75 75),(R Z776 u75 75)⟩,(R u32 Z1560 32),Z2429,Z3321⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1020,(R u101 Z1891 101),Z2700⟩,⟨⟨Z392,Z3879,Z392,Z392⟩,(R u32 Z1187 32),(R u121 Z2096 121),(R u121 Z2931 121)⟩,⟨⟨Z645,Z3997,Z645,Z645⟩,Z1435,Z2359,(R u121 Z3150 121)⟩,⟨⟨(R u76 Z814 76),Z4090,(R u76 Z814 76),(R u76 Z814 76)⟩,(R Z1600 u96 96),Z2477,Z3412⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3729,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1060 85),(R u101 Z1934 101),(R u120 Z2792 120)⟩,⟨⟨Z465,Z3913,Z465,Z465⟩,(R u57 Z1242 57),(R Z2167 u108 108),(R u121 Z2974 121)⟩,⟨⟨Z678,Z4017,Z678,Z678⟩,Z1496,Z2380,Z3209⟩,⟨⟨Z897,Z4123,Z897,Z897⟩,(R u101 (R u65 Z1698 65) 101),(R Z2565 u58 58),Z3493⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3783,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1083 21),(R u101 Z1987 101),(R u120 Z2840 120)⟩,⟨⟨(R u76 Z497 76),Z3954,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1319,(R (R u44 (R (R Z2248 u12 12) u36 36) 44) u60 60),(R u121 Z3026 121)⟩,⟨⟨Z722,Z4037,Z722,Z722⟩,Z1532,Z2409,Z3262⟩,⟨⟨Z932,Z4143,Z932,Z932⟩,Z1758,Z2636,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3618,(R u65 Z32 65),(R u65 Z32 65)⟩,Z983,(R u100 Z1856 100),Z2682⟩,⟨⟨Z318,Z3835,Z318,Z318⟩,(R u21 Z1145 21),(R u120 Z2053 120),(R u120 Z2910 120)⟩,⟨⟨(R u76 (R Z612 u75 75) 76),Z3980,(R u76 (R Z612 u75 75) 76),(R u76 (R Z612 u75 75) 76)⟩,Z1389,Z2340,Z3105⟩,⟨⟨Z781,(R Z4062 u60 60),Z781,Z781⟩,Z1566,Z2434,Z3327⟩⟩,⟨⟨⟨Z87,Z3707,Z87,Z87⟩,Z1024,(R u101 Z1898 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z403,Z3883,Z403,Z403⟩,Z1194,(R u121 Z2109 121),(R u121 Z2935 121)⟩,⟨⟨Z651,Z4001,Z651,Z651⟩,(R u21 Z1449 21),Z2366,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z830,Z4099,Z830,Z830⟩,(R u32 (R Z1627 u28 28) 32),Z2485,Z3446⟩⟩,⟨⟨⟨Z147,Z3756,Z147,Z147⟩,(R u85 Z1065 85),(R u101 Z1939 101),Z2796⟩,⟨⟨Z477,Z3940,Z477,Z477⟩,Z1256,(R u44 Z2175 44),(R u121 Z2978 121)⟩,⟨⟨Z695,Z4023,Z695,Z695⟩,(R u32 Z1504 32),Z2385,(R Z3233 u64 64)⟩,⟨⟨Z903,Z4128,Z903,Z903⟩,Z1729,Z2588,Z3508⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3789,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u85 Z1104 85),(R u101 Z1999 101),Z2850⟩,⟨⟨(R u76 Z501 76),Z3960,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1335,(R u37 Z2291 37),(R u121 Z3036 121)⟩,⟨⟨Z746,Z4042,Z746,Z746⟩,Z1544,Z2414,Z3293⟩,⟨⟨Z941,Z4148,Z941,Z941⟩,(R Z1787 u36 36),Z2643,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,Z989,(R (R u100 Z1868 100) u108 108),(R u120 Z2686 120)⟩,⟨⟨Z334,Z3861,Z334,Z334⟩,(R u85 Z1159 85),(R u120 Z2057 120),(R u57 Z2922 57)⟩,⟨⟨(R (R u76 (R Z616 u75 75) 76) u108 108),Z3984,(R (R u76 (R Z616 u75 75) 76) u108 108),(R (R u76 (R Z616 u75 75) 76) u108 108)⟩,(R Z1393 u75 75),Z2344,(R u57 Z3117 57)⟩,⟨⟨(R u32 Z793 32),Z4082,(R u32 Z793 32),(R u32 Z793 32)⟩,Z1573,(R u44 Z2442 44),Z3337⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3716,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1036,(R u37 Z1906 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u1 Z408 1),Z3900,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1215 120),(R u44 Z2128 44),(R u121 Z2939 121)⟩,⟨⟨(R Z666 u69 69),Z4006,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1470,Z2370,Z3198⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4114,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2511,Z3454⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3763,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1073 85),Z1958,Z2823⟩,⟨⟨(R Z481 u12 12),Z3944,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u121 Z1274 121),(R Z2217 u108 108),(R u121 Z2982 121)⟩,⟨⟨Z705,Z4027,Z705,Z705⟩,(R u32 Z1512 32),Z2389,Z3237⟩,⟨⟨Z922,Z4133,Z922,Z922⟩,(R u100 Z1749 100),Z2593,Z3515⟩⟩,⟨⟨⟨Z262,Z3799,Z262,Z262⟩,(R u85 Z1108 85),Z2020,(R u120 Z2893 120)⟩,⟨⟨Z510,Z3964,Z510,Z510⟩,Z1339,(R u101 Z2310 101),(R u121 Z3040 121)⟩,⟨⟨Z753,(R Z4047 u60 60),Z753,Z753⟩,(R Z1548 u96 96),Z2418,(R u120 Z3301 120)⟩,⟨⟨Z946,Z4153,Z946,Z946⟩,(R u100 Z1798 100),Z2651,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,Z4160,Z967,Z967⟩,Z1809,Z2675⟩,⟨⟨Z289,Z3818,Z289,Z289⟩,Z1129,(R u100 Z2044 100),(R u120 Z2900 120)⟩,⟨⟨Z531,Z3971,Z531,Z531⟩,(R Z1364 u28 28),(R u101 Z2322 101),Z3096⟩,⟨⟨(R Z772 u75 75),Z4054,(R Z772 u75 75),(R Z772 u75 75)⟩,(R u32 Z1557 32),Z2426,Z3317⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1014 u28 28),(R u37 (R Z1888 u5 5) 37),(R u120 Z2691 120)⟩,⟨⟨(R Z352 u69 69),Z3875,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1170 85),(R u57 Z2076 57),(R u57 Z2928 57)⟩,⟨⟨Z622,Z3992,Z622,Z622⟩,Z1429,Z2349,(R u121 Z3138 121)⟩,⟨⟨(R u76 Z808 76),Z4087,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1597,Z2465,Z3378⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3725,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1041,(R u37 Z1913 37),(R Z2777 u56 56)⟩,⟨⟨(R u65 Z450 65),Z3908,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1229 u96 96),(R Z2164 u108 108),(R u121 Z2944 121)⟩,⟨⟨Z672,Z4014,Z672,Z672⟩,(R u85 Z1488 85),Z2375,Z3206⟩,⟨⟨Z883,Z4119,Z883,Z883⟩,(R u37 (R u1 Z1677 1) 37),Z2560,Z3465⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3778,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1079 21),(R u37 Z1974 37),(R u120 Z2837 120)⟩,⟨⟨Z492,Z3951,Z492,Z492⟩,(R (R Z1311 u28 28) u58 58),(R Z2222 u75 75),(R u57 Z3013 57)⟩,⟨⟨Z718,Z4033,Z718,Z718⟩,Z1518,Z2399,Z3259⟩,⟨⟨Z929,Z4139,Z929,Z929⟩,(R u100 Z1754 100),Z2619,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z972,Z4167,Z972,Z972⟩,(R u100 Z1847 100),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R Z298 u69 69),Z3825,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1140 21),(R u120 (R u100 Z2049 100) 120),(R u120 Z2907 120)⟩,⟨⟨(R u76 Z603 76),Z3976,(R u76 Z603 76),(R u76 Z603 76)⟩,Z1372,Z2332,(R Z3102 u108 108)⟩,⟨⟨Z777,Z4058,Z777,Z777⟩,(R u32 Z1561 32),Z2431,Z3322⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1021,(R u101 Z1894 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z400,Z3880,Z400,Z400⟩,Z1188,(R u121 Z2100 121),(R u121 Z2932 121)⟩,⟨⟨Z647,Z3998,Z647,Z647⟩,(R u76 Z1436 76),Z2361,Z3155⟩,⟨⟨(R u76 Z816 76),Z4092,(R u76 Z816 76),(R u76 Z816 76)⟩,(R Z1601 u96 96),(R Z2482 u108 108),Z3424⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3730,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1061 85),(R u101 Z1936 101),(R u120 Z2793 120)⟩,⟨⟨Z466,(R Z3915 u60 60),Z466,Z466⟩,(R u57 Z1245 57),(R Z2169 u108 108),(R u121 Z2975 121)⟩,⟨⟨Z684,Z4018,Z684,Z684⟩,Z1500,Z2381,Z3210⟩,⟨⟨Z898,Z4124,Z898,Z898⟩,(R u101 (R u65 Z1703 65) 101),(R Z2566 u58 58),Z3495⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3784,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1085 21),(R u101 Z1995 101),(R u120 Z2841 120)⟩,⟨⟨(R u76 Z498 76),Z3956,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1325,(R (R u44 (R (R Z2249 u12 12) u36 36) 44) u60 60),(R u121 Z3027 121)⟩,⟨⟨Z723,Z4039,Z723,Z723⟩,Z1533,Z2411,Z3263⟩,⟨⟨Z933,(R Z4145 u60 60),Z933,Z933⟩,Z1763,Z2639,Z3563⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3619,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z984,(R u100 Z1863 100),(R u100 Z2683 100)⟩,⟨⟨(R Z323 u5 5),Z3837,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1156 85),(R u120 (R u100 Z2054 100) 120),(R u120 Z2911 120)⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u108 108),Z3981,(R (R u76 (R Z613 u75 75) 76) u108 108),(R (R u76 (R Z613 u75 75) 76) u108 108)⟩,(R Z1390 u75 75),Z2341,(R u57 Z3106 57)⟩,⟨⟨(R u32 Z785 32),Z4063,(R u32 Z785 32),(R u32 Z785 32)⟩,Z1569,Z2435,Z3328⟩⟩,⟨⟨⟨Z88,Z3708,Z88,Z88⟩,Z1027,(R u101 Z1901 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z404,Z3886,Z404,Z404⟩,(R u32 Z1196 32),Z2112,(R u121 Z2936 121)⟩,⟨⟨Z654,Z4002,Z654,Z654⟩,(R u21 Z1452 21),Z2367,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4100,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2486 u108 108),Z3447⟩⟩,⟨⟨⟨Z153,Z3758,Z153,Z153⟩,(R u85 Z1066 85),(R u101 Z1940 101),Z2797⟩,⟨⟨Z478,Z3941,Z478,Z478⟩,(R u121 Z1265 121),(R u44 Z2177 44),(R u121 Z2979 121)⟩,⟨⟨Z697,Z4024,Z697,Z697⟩,Z1507,Z2386,(R Z3234 u64 64)⟩,⟨⟨Z906,(R Z4130 u60 60),Z906,Z906⟩,Z1732,Z2589,Z3509⟩⟩,⟨⟨⟨Z247,Z3792,Z247,Z247⟩,(R u85 Z1105 85),(R u101 Z2000 101),Z2858⟩,⟨⟨Z503,Z3961,Z503,Z503⟩,Z1336,(R u37 Z2296 37),(R u121 Z3037 121)⟩,⟨⟨Z747,Z4043,Z747,Z747⟩,Z1545,Z2415,(R u120 Z3295 120)⟩,⟨⟨Z943,Z4149,Z943,Z943⟩,(R Z1788 u36 36),Z2644,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3639,(R u1 Z42 1),(R u1 Z42 1)⟩,Z990,(R (R u100 Z1869 100) u108 108),(R u100 Z2687 100)⟩,⟨⟨Z335,Z3866,Z335,Z335⟩,(R u85 Z1166 85),Z2064,(R u57 Z2923 57)⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z3985,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,Z1422,Z2345,(R u57 Z3118 57)⟩,⟨⟨(R u32 Z797 32),Z4083,(R u32 Z797 32),(R u32 Z797 32)⟩,Z1591,(R u44 Z2448 44),Z3339⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3718,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1037,(R u37 Z1908 37),Z2753⟩,⟨⟨(R u1 Z411 1),Z3901,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u120 Z1218 120),(R u44 Z2130 44),(R u121 Z2940 121)⟩,⟨⟨(R Z668 u69 69),Z4008,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u85 Z1475 85),Z2371,Z3199⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4115,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u121 Z2516 121),Z3456⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3764,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1959 37),Z2824⟩,⟨⟨(R u76 Z486 76),Z3945,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u121 Z1277 121),(R (R Z2218 u75 75) u108 108),Z2999⟩,⟨⟨Z707,Z4028,Z707,Z707⟩,(R u32 Z1513 32),Z2390,Z3246⟩,⟨⟨Z923,Z4134,Z923,Z923⟩,(R u100 Z1750 100),Z2594,Z3517⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3800,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1109 85),Z2026,(R u120 Z2894 120)⟩,⟨⟨Z524,Z3965,Z524,Z524⟩,Z1340,(R u101 Z2311 101),(R u121 Z3041 121)⟩,⟨⟨Z760,Z4048,Z760,Z760⟩,(R Z1550 u96 96),Z2420,Z3302⟩,⟨⟨Z954,(R Z4156 u60 60),Z954,Z954⟩,(R u100 Z1799 100),(R (R (R Z2668 u36 36) u56 56) u60 60),Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z968,Z4161,Z968,Z968⟩,Z1811,(R u100 Z2676 100)⟩,⟨⟨Z291,Z3820,Z291,Z291⟩,(R u21 Z1130 21),(R u120 Z2045 120),(R u120 Z2903 120)⟩,⟨⟨Z532,Z3972,Z532,Z532⟩,(R Z1365 u28 28),Z2325,(R Z3099 u108 108)⟩,⟨⟨(R Z773 u75 75),Z4055,(R Z773 u75 75),(R Z773 u75 75)⟩,(R u32 Z1558 32),Z2427,Z3318⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1015 u28 28),(R u101 Z1889 101),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z363,Z3876,Z363,Z363⟩,(R u85 Z1171 85),(R u57 Z2083 57),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z643 u5 5),Z3995,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u76 Z1430 76),Z2356,(R u121 Z3143 121)⟩,⟨⟨(R u76 Z810 76),Z4088,(R u76 Z810 76),(R u76 Z810 76)⟩,Z1598,Z2470,Z3380⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3726,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1044 21),(R u101 Z1932 101),(R u120 Z2790 120)⟩,⟨⟨(R Z455 u75 75),Z3909,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1235,(R Z2165 u108 108),(R u121 Z2945 121)⟩,⟨⟨Z675,Z4015,Z675,Z675⟩,(R u85 Z1490 85),Z2378,Z3207⟩,⟨⟨Z894,(R Z4121 u60 60),Z894,Z894⟩,(R u37 (R u1 Z1678 1) 37),(R Z2562 u58 58),Z3488⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3780,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1080 21),(R u101 Z1985 101),(R u120 Z2838 120)⟩,⟨⟨Z495,Z3952,Z495,Z495⟩,(R (R Z1312 u28 28) u58 58),(R u44 Z2224 44),(R u57 Z3014 57)⟩,⟨⟨Z719,Z4034,Z719,Z719⟩,Z1519,Z2401,Z3260⟩,⟨⟨Z930,Z4140,Z930,Z930⟩,Z1755,Z2620,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R u65 Z27 65),(R u65 Z27 65)⟩,Z980,(R u100 Z1848 100),(R u120 Z2680 120)⟩,⟨⟨Z300,Z3830,Z300,Z300⟩,(R u21 Z1142 21),(R u100 Z2050 100),(R u120 Z2908 120)⟩,⟨⟨(R u76 Z605 76),(R Z3978 u60 60),(R u76 Z605 76),(R u76 Z605 76)⟩,Z1378,Z2335,(R Z3103 u108 108)⟩,⟨⟨Z779,Z4059,Z779,Z779⟩,(R u32 Z1562 32),Z2432,Z3323⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1022,(R u101 Z1895 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z401,Z3881,Z401,Z401⟩,(R u32 Z1190 32),(R u121 Z2102 121),(R u121 Z2933 121)⟩,⟨⟨Z648,Z3999,Z648,Z648⟩,(R u76 Z1440 76),Z2362,Z3158⟩,⟨⟨(R u76 Z821 76),(R Z4097 u60 60),(R u76 Z821 76),(R u76 Z821 76)⟩,(R Z1603 u96 96),(R Z2483 u108 108),Z3427⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3732,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1062 85),(R u101 Z1937 101),(R u120 Z2794 120)⟩,⟨⟨Z469,Z3916,Z469,Z469⟩,(R u57 Z1248 57),Z2170,(R u121 Z2976 121)⟩,⟨⟨Z690,Z4020,Z690,Z690⟩,(R u32 Z1501 32),Z2382,Z3211⟩,⟨⟨Z899,Z4125,Z899,Z899⟩,(R u101 (R u65 Z1704 65) 101),Z2583,Z3500⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3786,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u21 Z1086 21),(R u101 Z1996 101),(R u120 Z2842 120)⟩,⟨⟨(R u76 Z499 76),(R Z3958 u60 60),(R u76 Z499 76),(R u76 Z499 76)⟩,Z1328,Z2276,(R u121 Z3028 121)⟩,⟨⟨Z724,Z4040,Z724,Z724⟩,Z1536,Z2412,Z3291⟩,⟨⟨Z934,Z4146,Z934,Z934⟩,Z1765,Z2641,Z3564⟩⟩⟩,⟨⟨⟨⟨Z35,Z3620,Z35,Z35⟩,Z985,(R (R u100 Z1865 100) u108 108),(R u120 Z2684 120)⟩,⟨⟨Z331,Z3841,Z331,Z331⟩,(R u85 Z1157 85),(R u100 Z2055 100),(R u57 Z2919 57)⟩,⟨⟨(R (R u76 (R Z614 u75 75) 76) u108 108),Z3982,(R (R u76 (R Z614 u75 75) 76) u108 108),(R (R u76 (R Z614 u75 75) 76) u108 108)⟩,(R Z1391 u75 75),Z2342,(R u57 Z3111 57)⟩,⟨⟨(R u32 Z787 32),Z4064,(R u32 Z787 32),(R u32 Z787 32)⟩,Z1571,(R u44 Z2436 44),Z3331⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3710,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1029,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z405,Z3896,Z405,Z405⟩,(R u32 Z1199 32),Z2117,(R u121 Z2937 121)⟩,⟨⟨Z657,Z4003,Z657,Z657⟩,(R u21 Z1461 21),Z2368,(R Z3183 u58 58)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4101,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z2487 u108 108),Z3449⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3759,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u85 Z1068 85),(R u101 Z1941 101),Z2804⟩,⟨⟨Z479,Z3942,Z479,Z479⟩,(R u121 Z1268 121),(R u44 Z2179 44),(R u121 Z2980 121)⟩,⟨⟨Z700,Z4025,Z700,Z700⟩,Z1510,Z2387,(R Z3235 u64 64)⟩,⟨⟨Z920,Z4131,Z920,Z920⟩,(R Z1734 u36 36),Z2590,Z3510⟩⟩,⟨⟨⟨Z258,Z3793,Z258,Z258⟩,(R u85 Z1106 85),Z2009,(R u120 Z2887 120)⟩,⟨⟨Z504,Z3962,Z504,Z504⟩,Z1337,Z2299,(R u121 Z3038 121)⟩,⟨⟨Z748,Z4044,Z748,Z748⟩,Z1546,Z2416,Z3296⟩,⟨⟨Z944,(R Z4151 u60 60),Z944,Z944⟩,(R u100 Z1796 100),Z2645,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3641,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1010 u28 28),(R (R u100 Z1870 100) u108 108),Z2688⟩,⟨⟨Z344,Z3868,Z344,Z344⟩,(R u85 Z1167 85),(R u57 Z2067 57),(R u57 Z2924 57)⟩,⟨⟨Z618,Z3986,Z618,Z618⟩,(R u76 Z1423 76),Z2346,(R u57 Z3124 57)⟩,⟨⟨(R u76 Z804 76),Z4084,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1592,(R Z2459 u64 64),Z3341⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1038,(R u37 Z1909 37),Z2770⟩,⟨⟨(R u1 Z420 1),Z3902,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u120 Z1221 120),(R u44 Z2132 44),(R u121 Z2941 121)⟩,⟨⟨(R Z669 u69 69),(R Z4011 u60 60),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1481 85),Z2372,Z3200⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4116,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1659,Z2537,Z3458⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3767,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1076,(R u37 Z1961 37),Z2826⟩,⟨⟨(R u76 Z488 76),Z3947,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u121 Z1280 121),(R (R Z2219 u75 75) u108 108),(R u57 Z3010 57)⟩,⟨⟨Z713,Z4029,Z713,Z713⟩,(R u32 Z1514 32),Z2392,Z3247⟩,⟨⟨Z924,Z4135,Z924,Z924⟩,(R u100 Z1751 100),Z2615,Z3519⟩⟩,⟨⟨⟨Z284,Z3810,Z284,Z284⟩,(R u85 Z1110 85),(R (R Z2034 u36 36) u56 56),(R u120 Z2895 120)⟩,⟨⟨Z528,Z3967,Z528,Z528⟩,Z1341,(R u101 Z2313 101),Z3087⟩,⟨⟨Z764,Z4049,Z764,Z764⟩,Z1553,Z2421,(R u120 Z3304 120)⟩,⟨⟨Z956,(R Z4157 u60 60),Z956,Z956⟩,(R u100 Z1800 100),(R (R (R Z2672 u36 36) u56 56) u60 60),Z3577⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
