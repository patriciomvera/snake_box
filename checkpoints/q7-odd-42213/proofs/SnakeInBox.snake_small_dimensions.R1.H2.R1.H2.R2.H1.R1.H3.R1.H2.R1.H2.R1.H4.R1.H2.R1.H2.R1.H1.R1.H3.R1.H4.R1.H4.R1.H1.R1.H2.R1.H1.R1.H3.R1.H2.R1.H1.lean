import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2724838 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1144019321196232862) (lf 140202699579599) (lf 3309867)) (node (lf 46731190542357) (lf 468418346611146760) (lf 128108608659657) (lf 123155772080156)) (node (lf 125906229469349) (lf 62128917192721) (lf 9372026984762365821102) (lf 16913031292)) (node (lf 132504104607917) (lf 4501428942933745877018) (lf 8389615675) (lf 132504104607917))) (node (node (lf 11074183301) (lf 46734412161093) (lf 15101305049) (lf 3293515)) (node (lf 47830433718291) (lf 1925325) (lf 1941739) (lf 442403)) (node (lf 1384489) (lf 1728595) (lf 9445818464107209818288) (lf 138552827412566)) (node (lf 34638307581975) (lf 68725718556749) (lf 139105067180221) (lf 34638307581975))) (node (node (lf 13745036271623) (lf 125908377182341) (lf 1062977070778040484) (lf 109960827043856)) (node (lf 120407194820755) (lf 14832771277) (lf 139104396091597) (lf 12080472116)) (node (lf 7315365933) (lf 522468140014665748) (lf 2023635) (lf 16108052592)) (node (lf 1548349) (lf 139103053717661) (lf 9445881521099734106334) (lf 1548349))) (node (node (lf 113811198713999) (lf 127007486189767) (lf 1908841) (lf 14362001432)) (node (lf 12953313425) (lf 14966972615) (lf 110620845065368920025317422) (lf 17046683702)) (node (lf 7449468943) (lf 122609976533143) (lf 2023543) (lf 7449468943)) (node (lf 9298023808194401632412) (lf 69825364451359) (lf 3162371) (lf 9298023808194401632412)))) (node (node (node (lf 1204359) (lf 12953559217) (lf 9371954918371161194654) (lf 3309887)) (node (lf 46732801187861) (lf 128107668906181) (lf 128108608430249) (lf 138548935098396)) (node (lf 810742502202318980) (lf 114912858284177) (lf 508967238281003088) (lf 125357748158536)) (node (lf 3691421747) (lf 1810525) (lf 16980599003) (lf 3691421747))) (node (node (lf 2617434119) (lf 55530236715013) (lf 15504023779) (lf 3211615)) (node (lf 30238650327047) (lf 1794243) (lf 1941613) (lf 109962437656616)) (node (lf 1044928033423917192) (lf 6107619411) (lf 958563) (lf 131956428636256)) (node (lf 532535) (lf 123709890978005) (lf 1153060609606910140) (lf 532535))) (node (node (lf 40133852274697) (lf 1630279) (lf 1892455) (lf 131951059927056)) (node (lf 10537361557) (lf 13758931085) (lf 139104127393965) (lf 548918)) (node (lf 11611185293) (lf 990910679573217476) (lf 2056371) (lf 139654083887216)) (node (lf 95507501207548606221221916) (lf 9298154428528259072156) (lf 9445881518900173848766) (lf 95507501207548606221221916))) (node (node (lf 7674638247921714299016) (lf 127007083520135) (lf 7584161895) (lf 876568)) (node (lf 15100780689) (lf 1712209) (lf 132507192058063) (lf 116561118134336)) (node (lf 12819226791) (lf 9076798002144061571222) (lf 974903) (lf 12819226791)) (node (lf 69823350956079) (lf 69825364353055) (lf 3293443) (lf 69823350956079)))) (node (node (node (lf 4630585349) (lf 581699) (lf 1843297) (lf 3227973)) (node (lf 117110136283283) (lf 8560226109437932765320) (lf 132506789159081) (lf 109961766567966)) (node (lf 56628540203047) (lf 132506252353741) (lf 132507192107241) (lf 138551887888456)) (node (lf 1482805) (lf 68725718605909) (lf 16846119099) (lf 1482805))) (node (node (lf 11208302727) (lf 97926681079912863791333380) (lf 59930162274341) (lf 3211631)) (node (lf 86871553228934) (lf 5436448837) (lf 68727060930637) (lf 131952670539816)) (node (lf 1433773) (lf 14295916691) (lf 974899) (lf 131956697071716)) (node (lf 434201) (lf 139103053766813) (lf 2089087) (lf 434201))) (node (node (lf 110512261111943) (lf 47833655336967) (lf 4353927054535982366758) (lf 11274616856)) (node (lf 1302559) (lf 6376005711) (lf 1957999) (lf 14362001462)) (node (lf 15906218125) (lf 990910679573102740) (lf 1126035161941164210) (lf 15906218125)) (node (lf 106115557138605) (lf 53332690034719) (lf 141304359002305) (lf 106115557138605))) (node (node (lf 14161191059) (lf 127008023044231) (lf 7584161893) (lf 17046683672)) (node (lf 123155906789520) (lf 53331750412305) (lf 132507191861423) (lf 126456722931776)) (node (lf 1450033) (lf 123709622509781) (lf 7986798679) (lf 1450033)) (node (lf 69823216672799) (lf 123710025162959) (lf 3178789) (lf 69823216672799)))) (node (node (node (lf 10000343173) (lf 1630403) (lf 6510313552) (lf 3162443)) (node (lf 117110136283269) (lf 12175328519692063703106) (lf 893035) (lf 125354929586206)) (node (lf 127004935774343) (lf 132506252353681) (lf 141303419314353) (lf 138552693194836)) (node (lf 99517749035156) (lf 53332555767837) (lf 563017031416119356) (lf 99517749035156))) (node (node (lf 13355901063) (lf 125908377215173) (lf 4280131071041755185188) (lf 3187075)) (node (lf 50029859676187) (lf 7315497029) (lf 110016382146554406048989228) (lf 116560312827956)) (node (lf 3288703013) (lf 1744981) (lf 811091) (lf 131956831289446)) (node (lf 8254906427) (lf 139103322218701) (lf 572024230268092478) (lf 8254906427))) (node (node (lf 42333143965709) (lf 98530627489893313900199942) (lf 8781695141208057757862) (lf 548888)) (node (lf 12819095707) (lf 7449862223) (lf 69826572574799) (lf 876598)) (node (lf 7449485359) (lf 531476438915366934) (lf 8389566565) (lf 7449485359)) (node (lf 139101174472861) (lf 69825498701903) (lf 141304224686305) (lf 139101174472861))) (node (node (lf 15944596496403) (lf 1646665) (lf 7584161865) (lf 10469531676)) (node (lf 88253503491431971867082756) (lf 62127843418129) (lf 140203773255855) (lf 15301640259)) (node (lf 132503030849705) (lf 123159866687700) (lf 16577781975) (lf 132503030849705)) (node (lf 140200686117051) (lf 140202833862815) (lf 3227943) (lf 140200686117051))))) (node (node (node (node (lf 1106053) (lf 1581121) (lf 122609976598687) (lf 3326251)) (node (lf 46730922074117) (lf 114912455614661) (lf 128108608659625) (lf 125354795368476)) (node (lf 125905424130181) (lf 101553901283135817486237712) (lf 9372022478413690945710) (lf 116561655005256)) (node (lf 106114751733905) (lf 14967087323) (lf 8523833435) (lf 106114751733905))) (node (node (lf 13221666949) (lf 55530505183301) (lf 15101305041) (lf 3342667)) (node (lf 47830836387863) (lf 1695939) (lf 1958123) (lf 98967321215016)) (node (lf 128104984289445) (lf 5839167571) (lf 9445818464106941382832) (lf 139652339056726)) (node (lf 4353710854812276670486) (lf 68725718556701) (lf 141304224522429) (lf 4353710854812276670486))) (node (node (lf 40133852209159) (lf 7822338331541218279556) (lf 1044961022799544484) (lf 116557896908816)) (node (lf 120409073901723) (lf 15906513101) (lf 139104396091565) (lf 131953475846196)) (node (lf 12685025453) (lf 121510599237781) (lf 2023603) (lf 16912449643)) (node (lf 68723570860061) (lf 139103053652125) (lf 9445881521099734106302) (lf 68723570860061))) (node (node (lf 96217938911367) (lf 113812943986823) (lf 62129454243941) (lf 15033171992)) (node (lf 15100797073) (lf 16040714439) (lf 110621361578709332567638062) (lf 12885450816)) (node (lf 11879702695) (lf 135804653068439) (lf 1040503) (lf 11879702695)) (node (lf 1564735) (lf 69825364418639) (lf 3187075) (lf 1564735)))) (node (node (node (lf 1597575) (lf 17248559293) (lf 9371954918371161129118) (lf 3326271)) (node (lf 46732801122309) (lf 119310502109321) (lf 132506789388489) (lf 139648446742556)) (node (lf 1026915284316102788) (lf 132506252353743) (lf 508967238281003056) (lf 126457259802696)) (node (lf 12550840499) (lf 53332555817045) (lf 16980598971) (lf 12550840499))) (node (node (lf 4764917767) (lf 55531042086981) (lf 1053968771944571074) (lf 3318163)) (node (lf 47832447049751) (lf 1925339) (lf 68727060930661) (lf 125355600674856)) (node (lf 1044931881915957384) (lf 5839151123) (lf 958547) (lf 138553498501216)) (node (lf 450601) (lf 139103322218715) (lf 1153060609606779068) (lf 450601))) (node (node (lf 40134926082057) (lf 47834058006599) (lf 4353927054535982596166) (lf 10469212184)) (node (lf 12684861595) (lf 15906611405) (lf 8855504637150434525356) (lf 1597494)) (node (lf 15906218149) (lf 990910679573217428) (lf 1859795) (lf 139654889193596)) (node (lf 106115557187765) (lf 1826911) (lf 9408965512754617893054) (lf 106115557187765))) (node (node (lf 10134659219) (lf 127008023109831) (lf 62129454243913) (lf 1925144)) (node (lf 15101075613) (lf 53331750412361) (lf 132507192058031) (lf 117660629778496)) (node (lf 16040452263) (lf 9076770979996205891734) (lf 8523800679) (lf 16040452263)) (node (lf 69823216705591) (lf 105785658223678075989245982) (lf 3326211) (lf 69823216705591)))) (node (node (node (lf 2483200005) (lf 680003) (lf 53332622934096) (lf 3211591)) (node (lf 99516339626117) (lf 8560262138234951729288) (lf 1080992019110461640) (lf 116558836432926)) (node (lf 88858040197222780681601030) (lf 132506252353737) (lf 132507192107217) (lf 139651399532616)) (node (lf 103915996881045) (lf 68725718605853) (lf 2072701) (lf 103915996881045))) (node (node (lf 13355786375) (lf 97926681115943859833552900) (lf 4280131071041755430980) (lf 3285391)) (node (lf 117658348609682) (lf 6241787981) (lf 68727060930605) (lf 139649252048936)) (node (lf 1532077) (lf 14698602707) (lf 1007715) (lf 138553766936676)) (node (lf 532505) (lf 123709890928845) (lf 572024230805094494) (lf 532505))) (node (node (lf 110512261111941) (lf 56629748359175) (lf 131407277777095) (lf 12080021528)) (node (lf 423372451913842702) (lf 7449747535) (lf 69826572574823) (lf 15033172022)) (node (lf 1433647) (lf 1761367) (lf 1024117) (lf 1433647)) (node (lf 106115557138589) (lf 53332690001999) (lf 141304358904033) (lf 106115557138589))) (node (node (lf 10403111059) (lf 7896134315035445444742) (lf 62129454227529) (lf 86871887822876)) (node (lf 303139) (lf 53331750395977) (lf 140203773452495) (lf 12885778496)) (node (lf 62125695688721) (lf 119311441764553) (lf 7986798647) (lf 62125695688721)) (node (lf 69823216607263) (lf 140202833862871) (lf 3227941) (lf 69823216607263)))) (node (node (node (lf 11074084997) (lf 1728707) (lf 15101321437) (lf 3195211)) (node (lf 810733704834072708) (lf 1695949) (lf 909419) (lf 10604077086)) (node (lf 127005338427527) (lf 8855378520966094717072) (lf 9445818464107210014928) (lf 139652204838996)) (node (lf 846776247694688404) (lf 68725987057741) (lf 563017031415988284) (lf 846776247694688404))) (node (node (lf 13356032135) (lf 117111478853765) (lf 130307766132933) (lf 3219847)) (node (lf 87421711769747) (lf 7315628109) (lf 139104396091621) (lf 117659824472116)) (node (lf 4094042157) (lf 522468140014780484) (lf 4501537042519412064306) (lf 138553901154406)) (node (lf 12819341499) (lf 139103322218653) (lf 572022031244836926) (lf 12819341499))) (node (node (lf 918828892453707908) (lf 98531217785703672605851654) (lf 9076843046387410583718) (lf 1597464)) (node (lf 12819095703) (lf 14027448519) (lf 69826572574767) (lf 1925174)) (node (lf 4228243495) (lf 531472590289027094) (lf 8389566549) (lf 4228243495)) (node (lf 139100905971885) (lf 53332689936415) (lf 141304224686273) (lf 139100905971885))) (node (node (lf 46730922074131) (lf 468418346611163204) (lf 7584161833) (lf 13087506460)) (node (lf 99517413531813) (lf 62128917192777) (lf 9372026984762366017742) (lf 15436636262)) (node (lf 132504104607919) (lf 123159866687688) (lf 2056315) (lf 132504104607919)) (node (lf 106115691307167) (lf 140202699612375) (lf 3309863) (lf 106115691307167))))) (node (node (node (node (lf 1204357) (lf 12953575613) (lf 140202699579551) (lf 3178801)) (node (lf 46732801155093) (lf 119310502125765) (lf 132506789404873) (lf 10469859356)) (node (lf 125906229502117) (lf 123709085573321) (lf 1974385) (lf 117661166649416)) (node (lf 132504104607913) (lf 16846135515) (lf 8523833403) (lf 132504104607913))) (node (node (lf 13221798021) (lf 55531042054213) (lf 9445746397716005191888) (lf 3178833)) (node (lf 47830433718279) (lf 1794255) (lf 1925347) (lf 11274731560)) (node (lf 792726454291169416) (lf 6107603027) (lf 9445818463007429755056) (lf 125359358771296)) (node (lf 450613) (lf 68725718491165) (lf 139104127525053) (lf 450613))) (node (node (lf 13745036271621) (lf 8412634141899923931268) (lf 1062975421309026468) (lf 117657408552976)) (node (lf 837756402579759250) (lf 14832738501) (lf 139104127590605) (lf 139650057355316)) (node (lf 15906250925) (lf 119311307415701) (lf 2056419) (lf 17046683755)) (node (lf 68723839311917) (lf 8265136760400524181660) (lf 9445881521099733975230) (lf 68723839311917))) (node (node (lf 927837191354318991) (lf 127008023060679) (lf 7047274597) (lf 15301640216)) (node (lf 15101075615) (lf 16040845519) (lf 110621361574202983892762670) (lf 13087801408)) (node (lf 12819243183) (lf 9076798002144061571270) (lf 974951) (lf 12819243183)) (node (lf 69823350956091) (lf 52232641437727) (lf 3227907) (lf 69823350956091)))) (node (node (node (lf 1597587) (lf 1153027620231151792) (lf 9371954918370892693662) (lf 3350935)) (node (lf 99516339626131) (lf 8560262142083443769540) (lf 132506789388457) (lf 98966650126366)) (node (lf 1026919682631049348) (lf 123709085556937) (lf 508967238012370992) (lf 13422649416)) (node (lf 12148170899) (lf 68725987057755) (lf 17114816731) (lf 12148170899))) (node (node (lf 4765048839) (lf 55531042021381) (lf 1876069) (lf 3178861)) (node (lf 118208171532435) (lf 1053962173398220994) (lf 62129722662989) (lf 126455112319016)) (node (lf 1044931881915941000) (lf 14430150867) (lf 1007735) (lf 139653010145376)) (node (lf 450585) (lf 139103053766869) (lf 1139548160517701820) (lf 450585))) (node (node (lf 92918464454791) (lf 56630151028807) (lf 4353927054535982596134) (lf 10603446296)) (node (lf 12684861589) (lf 1695823) (lf 9298240007368015970476) (lf 13422362678)) (node (lf 12684992653) (lf 972894631594852500) (lf 1859763) (lf 12684992653)) (node (lf 139101174472891) (lf 53332690034775) (lf 141304359002353) (lf 139101174472891))) (node (node (lf 10403094675) (lf 118211393151111) (lf 7047274569) (lf 16107044888)) (node (lf 15101075601) (lf 62127843434569) (lf 140203907735759) (lf 123158187999296)) (node (lf 16040583343) (lf 9076798002144061472918) (lf 8523800663) (lf 16040583343)) (node (lf 69823216705567) (lf 123710025195735) (lf 3350935) (lf 69823216705567)))) (node (node (node (lf 4630683653) (lf 811075) (lf 6510329948) (lf 3227975)) (node (lf 117108525670533) (lf 8560262142083443769480) (lf 1049465172316979368) (lf 117658348077086)) (node (lf 96218610196615) (lf 123709085524113) (lf 132507192107185) (lf 117661971955796)) (node (lf 103366241173668) (lf 53332555767885) (lf 68726792364093) (lf 103366241173668))) (node (node (lf 10134610055) (lf 117111747322053) (lf 4280131071041755430948) (lf 3342703)) (node (lf 117658348609670) (lf 7315529805) (lf 68726792429645) (lf 12080037940)) (node (lf 1532079) (lf 14430134419) (lf 1007699) (lf 139653278580836)) (node (lf 335897) (lf 139103322218709) (lf 572024230805094462) (lf 335897))) (node (node (lf 110512261177481) (lf 56630687948871) (lf 9076870068535266394310) (lf 442392)) (node (lf 10671579287) (lf 6375989319) (lf 62129856897103) (lf 15301640246)) (node (lf 3288719399) (lf 531476438915366982) (lf 958565) (lf 3288719399)) (node (lf 139101174472885) (lf 69825498701911) (lf 141304358904001) (lf 139101174472885))) (node (node (lf 7748434236364146507923) (lf 8486430125394151096454) (lf 7047258185) (lf 98966515908636)) (node (lf 319523) (lf 44535388905489) (lf 140203773452463) (lf 131954281152576)) (node (lf 91880723694654925561987088) (lf 123709622509769) (lf 17114783975) (lf 91880723694654925561987088)) (node (lf 96111964126363120197550110) (lf 123710025162911) (lf 3309861) (lf 96111964126363120197550110)))) (node (node (node (lf 13221568645) (lf 1859779) (lf 15101321433) (lf 3244363)) (node (lf 954848892909928580) (lf 1679555) (lf 876643) (lf 138549069316126)) (node (lf 95668787273862) (lf 8855446076609906933904) (lf 9445818464107210014896) (lf 123159664394326)) (node (lf 103366241058964) (lf 53332555702301) (lf 563017030879117372) (lf 103366241058964))) (node (node (lf 7305658333200028598407) (lf 125907571875973) (lf 130307497435301) (lf 9663873040)) (node (lf 120407060603027) (lf 3984911095072614285324) (lf 132507057823949) (lf 125356405981236)) (node (lf 7315267629) (lf 522468140014780436) (lf 2056439) (lf 139653412798566)) (node (lf 12685107355) (lf 139103053717709) (lf 140204310388927) (lf 12685107355))) (node (node (lf 9961593105863934074886) (lf 98531217821735768159698950) (lf 9076870068535266164902) (lf 13422362648)) (node (lf 12953313437) (lf 14966989007) (lf 69826438291535) (lf 16107044918)) (node (lf 7449468967) (lf 531476438915268630) (lf 7852564565) (lf 7449468967)) (node (lf 139100905971869) (lf 69825498701855) (lf 141304224555201) (lf 139100905971869))) (node (node (lf 46731190509587) (lf 468414498119122952) (lf 7047028777) (lf 109961632350236)) (node (lf 125905692598437) (lf 53331750363153) (lf 9372026984762366017710) (lf 16107724912)) (node (lf 106114751766697) (lf 123159866671304) (lf 8523849851) (lf 106114751766697)) (node (lf 140200686117039) (lf 122610245099679) (lf 3162411) (lf 140200686117039))))) (node (node (node (node (lf 1597573) (lf 17248559295) (lf 140202699514015) (lf 3178813)) (node (lf 46731190509573) (lf 128107132035271) (lf 132506789404841) (lf 131951865233436)) (node (lf 125906229436549) (lf 132505178595529) (lf 62129856946257) (lf 123158724870216)) (node (lf 132503030800529) (lf 9224371956933029675162) (lf 17114833147) (lf 132503030800529))) (node (node (lf 1105927) (lf 46734143692805) (lf 6913040483) (lf 3277149)) (node (lf 47832447000599) (lf 1925327) (lf 2056427) (lf 105564391079976)) (node (lf 1044931881915957412) (lf 5704933395) (lf 1007733) (lf 15033262176)) (node (lf 4362526745) (lf 105181121517887267174711324) (lf 1153060609606910172) (lf 4362526745))) (node (node (lf 40133852209157) (lf 8412670172895966150788) (lf 1062977070777794724) (lf 126453501706256)) (node (lf 51131384569877) (lf 15906480325) (lf 139104127590573) (lf 12885426230)) (node (lf 12684992677) (lf 121510330671253) (lf 2056403) (lf 138554572243056)) (node (lf 68723570745373) (lf 9298167940976811278492) (lf 9445881521099197104318) (lf 68723570745373))) (node (node (lf 927837191354310790) (lf 118210990497927) (lf 57731273498697) (lf 15435874328)) (node (lf 12953297041) (lf 8781650092566125265038) (lf 140203907735783) (lf 109964048269376)) (node (lf 16040468655) (lf 8191327264458147414166) (lf 974935) (lf 16040468655)) (node (lf 69823350956087) (lf 69825364418591) (lf 3252619) (lf 69823350956087)))) (node (node (node (lf 106662426886276) (lf 565315) (lf 9371950412022486253726) (lf 3178821)) (node (lf 117108525670547) (lf 7969930299079227113608) (lf 128108474212521) (lf 10603642910)) (node (lf 1368103) (lf 132505178579145) (lf 508966138500743216) (lf 131954818023496)) (node (lf 12550824083) (lf 53332555816989) (lf 17114816699) (lf 12550824083))) (node (node (lf 10134560903) (lf 97926090784102505085681668) (lf 59930430971973) (lf 3309933)) (node (lf 118208171532423) (lf 1679437) (lf 62129722662957) (lf 11275165736)) (node (lf 10994736881380318609442) (lf 14698586323) (lf 974931) (lf 126459138850916)) (node (lf 532533) (lf 121510733455517) (lf 1153060608667254972) (lf 532533))) (node (node (lf 110510650499207) (lf 56630687899719) (lf 4353900032388126785574) (lf 286744)) (node (lf 14832345237) (lf 5436465223) (lf 9298226494919463764140) (lf 14227767350)) (node (lf 15906349229) (lf 990909030104334484) (lf 1728691) (lf 15906349229)) (node (lf 139100906021045) (lf 69825498701915) (lf 141304359002337) (lf 139100906021045))) (node (node (lf 12013707411) (lf 127007486173319) (lf 7047274537) (lf 16912449560)) (node (lf 105563720745104) (lf 62128917192783) (lf 140203907735727) (lf 125357211287616)) (node (lf 8781505959783715618958) (lf 9076798001593970114710) (lf 8523800631) (lf 8781505959783715618958)) (node (lf 69823216672815) (lf 140202833862875) (lf 3326223) (lf 69823216672815)))) (node (node (node (lf 4630814725) (lf 1614019) (lf 6510329936) (lf 3342663)) (node (lf 117110136348821) (lf 8560262142083443753096) (lf 1080992019110232232) (lf 123155906297886)) (node (lf 127005338443943) (lf 132505178546321) (lf 132507057660081) (lf 123159530176596)) (node (lf 103366241173652) (lf 68725987057749) (lf 563017031416119388) (lf 103366241173652))) (node (node (lf 11208417415) (lf 125907840344261) (lf 4280113054993776934948) (lf 3252619)) (node (lf 13745371906056) (lf 6241755205) (lf 68726792429613) (lf 105565196386356)) (node (lf 128655344124076) (lf 14698569875) (lf 1007667) (lf 15435915366)) (node (lf 4228358203) (lf 123709890928797) (lf 572024230804963390) (lf 4228358203))) (node (node (lf 900799099506311300) (lf 56630687883271) (lf 9076870068535266394278) (lf 12885426200)) (node (lf 10671579279) (lf 7449731143) (lf 62129856897071) (lf 15435874358)) (node (lf 4228259887) (lf 423386199232135190) (lf 958549) (lf 4228259887)) (node (lf 139101174472877) (lf 53332690001951) (lf 141304358772929) (lf 139101174472877))) (node (node (lf 1220629) (lf 8486466154191170060422) (lf 7047258153) (lf 10469425180)) (node (lf 1351717) (lf 62128917192781) (lf 131407143362735) (lf 138551351017536)) (node (lf 106114751783081) (lf 123709622493385) (lf 17114783959) (lf 106114751783081)) (node (lf 106115691405471) (lf 140202833862863) (lf 3326245) (lf 106115691405471)))) (node (node (node (lf 13221601413) (lf 1613893) (lf 17248821471) (lf 3260747)) (node (lf 1237015) (lf 1794253) (lf 1007723) (lf 139648580960286)) (node (lf 126455515504774) (lf 8855446076609772716176) (lf 8892402629997261095088) (lf 125358687682646)) (node (lf 4228309031) (lf 68725987057693) (lf 563013732344234044) (lf 4228309031))) (node (node (lf 1122313) (lf 125908377247941) (lf 1062977070778040516) (lf 9664118800)) (node (lf 102815008776339) (lf 14027432133) (lf 132507057823917) (lf 126455917625396)) (node (lf 4094009381) (lf 522464291522641940) (lf 2023651) (lf 16107044971)) (node (lf 16845873339) (lf 121510330736797) (lf 140203773386943) (lf 16845873339))) (node (node (lf 113809185431687) (lf 118211393167559) (lf 9076870067985174806694) (lf 14227767320)) (node (lf 15100797085) (lf 16040730831) (lf 69826438291503) (lf 16912449590)) (node (lf 7449600047) (lf 4353854987594686316566) (lf 7852433461) (lf 7449600047)) (node (lf 7084401006900703232156) (lf 52232909938719) (lf 141303419248833) (lf 7084401006900703232156))) (node (node (lf 46732801122323) (lf 468418346611163144) (lf 132506789404901) (lf 116558702215196)) (node (lf 99517145063557) (lf 62127843385361) (lf 8855513644349823500462) (lf 16912449603)) (node (lf 132503030833321) (lf 6376104027) (lf 8389615707) (lf 132503030833321)) (node (lf 140200686117023) (lf 140202699612319) (lf 3244331) (lf 140200686117023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d3636b84690db9 0x1d3e04980ff0339 0x7c43a8c57d0b6d 0xc8c1ac47538ade) (w 0x165c29a833a8eab 0x7e40fe81368eaf 0x14bc29a85b683f3 0xd7429783568eb3)) (q (w 0x15dc200836486af 0x1d6e127835686bb 0x16d23aec3dd0ea5 0x17c034475f89a6) (w 0x170202fc2ad00b6 0x9123b0c5410a8e 0xd241a584bb0046 0x1d8e19785890b4e))) (q (q (w 0x326064806d0189 0x1d962d385470695 0xcf23b3c5870b4d 0x15dc1b447698646) (w 0x1db62be859a8ed7 0xd9e1b3854106d9 0xd321b6c3f104be 0x1dc604c876f8476)) (q (w 0x7de0fb81fb026d 0x16aa3b9c4270895 0xd523bac5870ba2 0x18ec30d47778646) (w 0x1dee2c385aa8ef3 0x19c43bec1d50ee9 0x10da3bfc6570cde 0x15f42d947818a72)))) (q (q (q (w 0x1e1629a85b28f07 0xd023c3c3d5082d 0x8d41a443418aae 0x1e2e2be85b48f13) (w 0xd9a3c6c5870b51 0x79c2db478f84ce 0x1dde2b387768f23 0x16d23bdc5cf0ef5)) (q (w 0x5f409b47938ac6 0x1e5e11a83508f2b 0x16a23ccc4bb0b5d 0x15ec2db479b8a92) (w 0x180431586208f3b 0x65a3cfc12f0532 0x1e8e04887a1831a 0x3a3d2c1850419))) (q (q (w 0x13bc28e47a784ce 0x1eae0ea85aa8f53 0x180e09785ed0c05 0x8323d6c32d0695) (w 0x1ebe0ea80fb03f2 0xa523d8c1dd0b55 0x16ba3d9c293057e 0xd423dac3c30982)) (q (w 0x23e11a83bf011e 0x1ede33684710cc9 0x1e9a3dcc3970cdd 0x109c21b47a78432) (w 0x107e20f85aa8f77 0xe1a3dec5830b6d 0xee421247bf8b12 0x1806300812e8f83))))) (q (q (q (q (w 0x4aa3e1c4d30b75 0x1ec23e2c4890232 0xb8c28147c78776 0x1f2e2ef85228f93) (w 0x2f619b80bd070d 0x1f3621384d30895 0x1f3e0be80fb0259 0x1f46261817f0a49)) (q (w 0x4aa3e9c75906b1 0x15423eac491030a 0xefc3cb4385870a 0x1f5e11c84428f2f) (w 0x18c22c8c5910aa1 0x1f6627082990ef2 0x17023edc21f04f5 0x18dc2f247dd8b0e))) (q (q (w 0x73c0ed81368fbf 0x43ef861c8fc3 0x18dc30e47df8532 0x1f9629984348fc7) (w 0x1f9e2b683d506a9 0x10ca2f5c5ed0bd5 0x1fa619d85ed8a72 0x165a3d0c08d0f41)) (q (w 0x22419e47eb8afa 0x16da3f6c55f0732 0x12ac36e47ef83e2 0xbec20c47f18daa) (w 0x148c0a2851a8fe7 0x1fde28d84cf0feb 0x105a3fcc58f026d 0x89419d47fb8602)))) (q (q (q (w 0x19d604086748ffb 0x156c22084a90b2d 0x179c2f280008fff 0x5a40b1820c8bcb) (w 0x148c16184ce8bcf 0x7042cd48018a3a 0x164619985909007 0x1b32402c6030c69)) (q (w 0x165a403c6d5044a 0x1dc1a042b98572 0x202e08b81369013 0x165a2ffc5ff025d) (w 0x10ca406c33d0a6a 0x187414c480f8a66 0x20460e581368c3b 0xcec409c5350b35))) (q (q (w 0x51e0a38196902b 0x190233ac0850ce9 0x1102320c2fb0602 0x14dc2db4817898e) (w 0x178c2f080008a6f 0x178e1cc833c8bc3 0x1fe240cc3990829 0x161c2e144a7894e)) (q (w 0x206e1cc86768ff3 0x201240ec0a30d1d 0x16dc0af84e103ca 0x90422148058b66) (w 0x20862558596903f 0xe643b448238ab2 0x1e422afc0890abe 0x1dc19e47918ade)))))) (q (q (q (q (q (w 0xa643bc8628904b 0x74440843eb87d6 0x1de6196834c8c53 0x204629182c30a39) (w 0x209e12783e706ad 0x20a61ad85390895 0x9fa415c0810ced 0x134c2d9482d85fe)) (q (w 0x20c627a8136905f 0xd92419c3f106c9 0xdaa41ac33307da 0x1e0419f4837866a) (w 0xdaa41cc55d044a 0x171220ec36f083a 0x157419f483b87f2 0x20fe213844c907b))) (q (q (w 0x4cc0c5810b0329 0x210e07b819c9083 0x1e7a422c3c90849 0x113a26fc4dd09be) (w 0x134c41f48478a72 0x212e1f387529093 0x10e2426c4ab0b31 0xbfc140484f8956)) (q (w 0x214e2a4819690a3 0x113a42ac4210b55 0x1db242bc427049e 0xeec04e476d8aa6) (w 0x242ee85ab076a 0x158c3a848598006 0x6400d819c90b7 0x217e03b884290bb)))) (q (q (q (w 0x211e127884706a9 0x6d4430c1ab0ca9 0x11f4237870a90c7 0x219e25d85a890cb) (w 0xd6a3e1c5630f85 0xcc22d4869849e 0x21b62b3875490d7 0x21b2437c4d30f05)) (q (w 0x15340ca487187ce 0x21d62a6819890e7 0x21de24583130a45 0xd9a2f5c5eb0001) (w 0xfcc1b3487987da 0x21f617f850e90f7 0x21fe23d84770e61 0x148a228c24f08a1))) (q (q (w 0x9a414a48818616 0x51e0a381989107 0x142a442c3f30ed5 0x704421488789a6) (w 0x2226213844e9087 0x170a42bc57110ad 0x8e4085488b894e 0x2d400480b2911b)) (q (w 0x24001809c8167 0x223e17f863c816b 0x4da448c3b50695 0x1152449c1d7039a) (w 0x13bc25348958852 0x184244bc5c90b8a 0x8c611882990fc6 0x1112308c4ab0962))))) (q (q (q (q (w 0x14f42e447e38a8a 0x128c28145c78b8e 0x13ee25184fa8a07 0x13f227fc4a309fd) (w 0x86413a44fd8946 0x10ae10e842a84eb 0x91a139c21904e5 0x85c1214247842e)) (q (w 0x91610b82448487 0x9da1b6c37506d9 0x128c28042778432 0x132e25084ca8a03) (w 0x133a266c4a10999 0x128c3e444cf8942 0x12e624c84b88b93 0x44a3e4c543032d))) (q (q (w 0x83c11940f581ea 0x8ce10882588227 0x96a12cc21104b9 0x3cc07c425b8422) (w 0x3e624d84e281e7 0x1392117c20f045d 0x126c270425d8936 0x138e02887c489c3)) (q (w 0x1d7a272c46710ad 0x118c42447c58ad6 0x1d8e15487629093 0x165a42bc39f0829) (w 0x126430848998ab6 0x137e24d84de8c23 0x17a44dc463107d 0x177442a405f8016)))) (q (q (q (w 0x21a62b8886890ab 0x4ba000c5e90001 0x186414c412f8bfa 0x17f630d82988bd3) (w 0xa6230cc61f0531 0x188c14c461b8c42 0x4be31c812e8533 0x17f22f4c6390bd1)) (q (w 0x18dc2f945fd8c76 0x17e631b85f88be7 0x186230ac6370c29 0x18ac00046198c66) (w 0x186e315861a8003 0x17ba305c60d0c15 0x18342fb45ef8c1a 0xa8e151800e8bef))) (q (q (w 0x3a10dc21b001d 0x8640074217842e 0x87610e800e8433 0x3a14ec29d001d) (w 0x1b9400742a98552 0x187e380800e8c1b 0x3a310c6fd001d 0x1bec00746238d96)) (q (w 0x18ce32d800e8c57 0xab2007c67b001d 0x1c156400d801a 0x2e00582ac800f) (w 0x1d8a156c56b1091 0x83c3084637853e 0x17e001805e8c23 0x18e600580070435))))))) (q (q (q (q (q (q (w 0x18ee198876109da 0x196e2cf84a90889 0x130431d83f70c71 0x1d94198832f0942) (w 0x86a250c3b50696 0xd2c1a883310476 0x11dc3844639876a 0x1564426463b88fa)) (q (w 0x12f4188851a8cf7 0x132c0a785aa8d97 0x51c0f081968dcb 0xa522c7c5490b1e) (w 0x179237dc3130922 0xd641ab832b04a2 0x16417a82bc8dfb 0x16625a83a50446))) (q (q (w 0xaf636184d30d7d 0xbd636a84710db9 0x1c0623884790e11 0x1d8636a84750d99) (w 0x1d8e23284710e71 0x1cca372c6e50b4d 0x1092424c5530aaa 0x22761fb884d8616)) (q (w 0x161c1a482c70dc9 0x21f244fc3b50ece 0x87c1a7487d88f2 0x228e26885b49143) (w 0x62c452c0210329 0x183c11748419082 0x10d42998596845f 0xc943ef48a78ab2)))) (q (q (q (w 0x2041a048a9864e 0x22b617d82809157 0x10da457c2f70831 0x1dc29c819d01ee) (w 0x22c62ae83410676 0xb2c459c14b0995 0x16a42d58195116b 0x171245bc53d0a86)) (q (w 0x21040cb48b98b0e 0xf3c3de48418316 0xbbc17b82988f7b 0x22ee2a3836a85ef) (w 0x1d21e8c3d10829 0x63403ac335015a 0xcf205dc08d0176 0x39c33b48bd8102))) (q (q (w 0xf3c20a48bf8c7e 0x22e2461c38b1183 0x7fc34748c58aee 0x162c2d548c78dc2) (w 0x232e1ca88ae9193 0x174420281ff1189 0x23061c788c0880b 0x912164c2c900b5)) (q (w 0xf742dd48cd804a 0x98c14748cf83e2 0x234e16585aa91a3 0x1e2246ac25f06b9) (w 0x2641a548d7877a 0x236e112828091b3 0x142246ec5d11171 0x134c28448df8952))))) (q (q (q (q (w 0x1e3e057878e91c3 0x1bfc471c4ab0865 0x1bfe10782150df2 0x19ea472c3970831) (w 0x181c0e448e78afa 0x12ac1cb88a68393 0x23a61b9834a8c0f 0x16042cd48eb812e)) (q (w 0x15dc2e548ed8386 0x55c0ac85b491df 0x84c107833a82af 0x23ce2e8878c91e3) (w 0x16d447ac4d10a41 0xc0c2f4862491ef 0x15e413283648607 0x23e62e687dc8c4b))) (q (q (w 0x1fa247dc13b0b3d 0x113a47ec4b50456 0x55441f48ff8056 0x8ac454490182b2) (w 0x240e478833d0682 0xb6616a82d90895 0x24160ea81d30d11 0x148a014c02911fd)) (q (w 0x109c21948ff89ce 0x1b1c2ed86dc920f 0x1e41d349098dbe 0x18642f2862700f6) (w 0xcb447440798c3a 0x127c24d85b2874f 0x1bcc3be87448c33 0xaec21946278e86)))) (q (q (q (w 0x23a613284548577 0xa42485c32d069d 0x1594444490d862e 0x105c16985b29113) (w 0x4ec2cc490f87b2 0xcb4475413b896e 0x2446407859891d7 0x10e2489c025042d)) (q (w 0x1f9409d49158b2a 0x130c085413b896e 0x23ee09e88fa922f 0x187a41fc565107d) (w 0x25c1a7461f8132 0x78c2db4919865a 0xac415a87e89237 0x247e2c285b4923b))) (q (q (w 0x24861a682c5078d 0x248e0ed84c30f19 0x1d5a492c00d0431 0x12e2493c2b1056a) (w 0x1382317c61b0c5e 0x185430e44e18c6a 0x24ae17482949253 0x248a496c3970829)) (q (w 0x14b42dc492f8b9a 0x7e444b45b98b76 0x7e444545bb8baa 0x222e2ea818102f6) (w 0x23d2114c22904f9 0xcb431248978952 0x17bc02e493186e6 0x17be132829480bb)))))) (q (q (q (q (q (w 0xd2c1a682c50489 0x24d600280911267 0x165a49bc58b0b51 0x130c2d4442f885e) (w 0x2c249cc1370fc2 0xda449dc3650072 0x24fe1ee8414927b 0x9124a0c00b1225)) (q (w 0xd2c1a682c5000e 0xf641e7861a9287 0xf641e7861c928b 0x25261c48414928f) (w 0x6060c0817b026d 0x7e24a5c2fd082d 0x15240cc49239246 0x253e067809c929b))) (q (q (w 0x20524a8c3970dbd 0x1fa24a9c8b10382 0x1fa62ae83970956 0x3e04b8099001d) (w 0x249612f82671249 0x1d04006800b0c41 0x255604882188c43 0x165a4abc32d0ee1)) (q (w 0x24400749598afe 0x13c18b8294801f 0x10ae252842a92b7 0x7614a801d0519) (w 0xd32252c2470519 0x22940cb495d8122 0x257e0b684fe914b 0xa3a462c8c50fba)))) (q (q (q (w 0x24ec3b54961805e 0x24ee19a821a8ed7 0x1d9a3fbc4ed0fed 0x6523b3c4c1077a) (w 0x150c2d488a5122e 0xb5420b49178a7a 0x10ca4b1c2eb04f6 0x88e2ac8223096a)) (q (w 0x105a4b2c2c70489 0xb411942d985b2 0x12d4115875692cf 0xb3c22544b58ab2) (w 0xb6616c875785a6 0x3e24b4c24904f5 0x15644a946318c62 0xf6e1ed841692a7))) (q (q (w 0xd024b5c3fb06c9 0x9d24b6c22d0106 0x114e229896f85c6 0x21ba4b8c3d70829) (w 0xf9c3aa486f8ad6 0x107e20d841e92e7 0xd424bac5d90b4d 0x12ec2d34977876a)) (q (w 0x254e112895292f3 0x12ac488c5591221 0x139c445497b844a 0x89421c488b8aea) (w 0x9f6112827c8873 0x10ca435c03110d5 0x11c435844338952 0x1454479497d8d56))))) (q (q (q (q (w 0x1fe42778893041a 0x25fe2e887f88a2b 0x10624c0c2fb082d 0xb8413a49838602) (w 0x93422542e186d2 0x2ac436424d89aa 0x1aa423686ac930b 0x245e48b88b6930f)) (q (w 0x22324c4c24f04f5 0x21d4221488d8476 0x6640a3810a9317 0x263e03b8768931b) (w 0x2602443c469110d 0x7043b6499187ba 0x12fc08284409327 0x265e11288b0932b))) (q (q (w 0x11024ccc55d0ff9 0x11d44a9499b8852 0x1d462b6875092a7 0x1d524cec32d06d5) (w 0x22341a8499f8ae2 0x14564918514911b 0x1a92455c2251155 0x268e32889a1835a)) (q (w 0x26960ec83c10ee9 0x17aa4d3c1710a15 0xa6437e80a1014a 0x15ac41746fd8c3a) (w 0x238e2ac88e2905f 0xd224d4c32d0691 0x22324d5c3770472 0xdc43d6488d86ee)))) (q (q (q (w 0x214602488508f5b 0x16ba446c88d0331 0xc4c29249ad876a 0x20b6024882c935f) (w 0x10d2455c3a31155 0x1e4a4d8c42708c6 0x11c437f47938afa 0x10a42a846f98df2)) (q (w 0xd24011834a8dff 0x65c0c689129367 0x74c489c34f033a 0x13bc2e349b5812e) (w 0xc4c1ba8424936f 0x25411d83509373 0x13cc1308454812b 0x4040ce49bb8aea))) (q (q (w 0x15d427385c0937b 0x27062bc88e8937f 0xdaa4e1c3f70b8d 0x8e41a649c58af2) (w 0xfe61fc85c6938f 0x1304252c01d0949 0x27264d7831306ea 0x131c2c381d70b51)) (q (w 0x19660d686589397 0xd324e6c239088d 0xd2a4e7c34b058a 0x15f43c849219242) (w 0x27461d983508f23 0xe61b2803906d1 0xd9a4e9c2c70995 0xdba4eac0af04da)))))))) (q (q (q (q (q (q (q (w 0x12ec22049d7815e 0x12ec260824493b3 0x17044af85c493b7 0x1e461ea879092bf) (w 0x235e196837311ad 0x277629e85470071 0x1e4a4efc3f50f1d 0x278e0f889e189a6)) (q (w 0x1b224f2c1d31379 0x12ec49b46598cb2 0x5960b285208d93 0x1efa49bc4290885) (w 0x17743d547bf87da 0x15e4132845c93cf 0x27ae0a784cc93d3 0x148a4f6c3330071))) (q (q (w 0x8e414649ef860e 0x27c612f83070916 0xa3a4f9c4f10a39 0x9d41b249f585ba) (w 0x27e61cb833a93ef 0xda24d4c2391351 0x57407c49fb8666 0x27f61da834881f3)) (q (w 0x19e21a2c3450885 0xb1c123467983a6 0x1fda4ffc28d003a 0x1fde2e9829b0616) (w 0xd9c1b482711275 0x59c280493b8af2 0x4040c581949403 0x1e560bb87949407)))) (q (q (q (w 0x281608b81790255 0x281e0118347048d 0x1e7a504c57508a9 0x422505c1eb03de) (w 0x57407a4109804a 0x932227c44b089e 0x22c2f5424d88d6 0xe5c40a407f80fe)) (q (w 0x2c00686328117 0x1efa506c66b000e 0x2a3dfc3ab0666 0x1ce2507c305061a) (w 0x4da508c46d08f2 0x16ac2d3814f0376 0x2856067819c9427 0x18863a080070c41))) (q (q (w 0x1d062bb833312d5 0x159c4b5c0a306b1 0xecc3c44a178646 0x2866167825a8f13) (w 0x255a50dc2e900d1 0x12ac453495786e6 0x1da62ab8768943b 0x6623c2c78506b1)) (q (w 0x6b43504a1f8a9e 0xdcc4e3464f8c9e 0x15d43fc46a1865a 0x10a447447f989ce) (w 0x2886163824291d3 0x16ca511c3cb105d 0x1062512c57d07aa 0x28a617e8a27873e))))) (q (q (q (q (w 0x280a515c09f06dd 0x13b44f741cb8396 0x464134845a93df 0x28b61ea84149407) (w 0x243c16785350fcd 0x22262328888945f 0x28c626083110a49 0x17123dac1d90f69)) (q (w 0x11e43ed4a338af6 0x281e1628a068fb7 0x272a4efc37513bd 0x17343fc49cb8ba2) (w 0x26a61b989a88ff3 0x22723dac5db0f69 0x119441f489d8ba6 0x28162438a04907f))) (q (q (w 0x18da4f8c37313e1 0x15bc4674637875a 0x18e61bb8638919f 0x163a3e6c4630f99) (w 0xe8425a458f8b0e 0x1fde15387f6896b 0x12823d7c5d10f5d 0x173c44f44a18ba6)) (q (w 0x20562ad8814913f 0x247247ec55b11f9 0x14ac409491d8aba 0x204e2bb88c48a57) (w 0x1be2462c5d51245 0x15c441446f99092 0x238e23888e29053 0x249a491c1d31429)))) (q (q (q (w 0x4e409d49278ab6 0x1e162b687848277 0x223228ac5d50a29 0x17644e4488d828e) (w 0xc7c14d831c9393 0x1024152840c863b 0x116429f845c863f 0x10362b587cc8813)) (q (w 0x289222cc3311269 0xe8447e445d8ada 0x23f6159891c8f9b 0x4ea48ec3a1124d) (w 0x11dc397413b8ab2 0x1ac41b492788de 0xc004894e906f 0x25060068940926b))) (q (q (w 0x25c0ee88530f61 0x21944c3494f8782 0x261e2e787dc90cb 0x28562c483b10f61) (w 0xd6a512c2c70b5d 0x15c4127832b0142 0x109c127844a8657 0x9ec19088a0946b)) (q (w 0x76c2d748a186aa 0xddc21241db8986 0x14a419e4a378626 0x9543ef45298a72) (w 0x193c4cf83550142 0x255604c89548fbf 0x25541a782850695 0x15dc199836e850b)))))) (q (q (q (q (q (w 0xe8415c833a933f 0xf741eb87228573 0x1a541ea869e8e47 0x15a437046958e46) (w 0x14e41ac469f8ac6 0x11d43874723886a 0x1022380c7010e62 0x15a43684a3989ea)) (q (w 0x7c43e94a3b8ace 0x19ea51ec0ab07ce 0x7c42dc47e58fca 0x128c4184a3f89a6) (w 0xdba251c57508be 0x1432418c57707e6 0x27f2520c15502ba 0x7fc41d4a4386e2))) (q (q (w 0xdc01d83669077 0xbc0198366948b 0x15e41328834948f 0x28c1f38784906b) (w 0x105c15984148f0b 0x201632788049493 0x178226fc64f09bd 0x193c45445e18c9e)) (q (w 0x17ae32785ea9153 0x22f2c64f0bc9 0x193c30040018c9e 0x180e32786028c03) (w 0x4ba2ffc64f0bfd 0x193c481412f8c9e 0x1e7e327879e9207 0x1bf203cc64f00f1)))) (q (q (q (w 0x193c50546fd8c9e 0x1fe327807e9417 0x1b5a298c5310a6d 0x23a229bc6d508ca) (w 0x17e407a464f8902 0xbec28645f98bfe 0x292e2f5829891d3 0x29361e183b11419)) (q (w 0x65442e818d0c65 0x29463d28650949f 0x25fc1c182e51419 0x23cc3be82cb0b76) (w 0x24bc33588c503aa 0x23145288121122e 0x4860ea85d10cd6 0x22e427983831419))) (q (q (w 0xb2c2e8857512fe 0x24be0ea88f30efa 0x482529c2fb0461 0x7542c385d110ce) (w 0x19b425489a68243 0x23cc2e884d1041a 0x484336846903aa 0x198a090c92f0cce)) (q (w 0xe0c50683f7082a 0x174409085c70796 0x23cc3be82cb0712 0xe244b8412183aa) (w 0x4840ff864d0efa 0x150c412819a925f 0xfdc50649a78646 0x197c4d383ab0fba))))) (q (q (q (q (w 0x17444978663076a 0x52c3be82cb0712 0x19942aa81d511e6 0x19ac09081f91396) (w 0xe0c2008a0c934f 0x198252ac5770fba 0xb2c2e88a55134e 0x269e0ea88f30efa)) (q (w 0xe240ea898f0339 0x24bc33183b50cbe 0x23cc0a5877d0aaa 0x7e44e5866503aa) (w 0x1062497c1210cd6 0xa940338a4f1436 0x198c07883c5126a 0x6343b588550686))) (q (q (w 0x654491819d0a9e 0x1df416583890b0e 0x24bc330815103fa 0x52c4d385bd0b7e) (w 0x7fc0ea88f3028a 0x19e335812103f2 0x1992090c2c51449 0x153425484ab088a)) (q (w 0x4ac00d812682a3 0x19b4447865c8037 0x16f64058408888b 0x16fe49d827506cd) (w 0x13642d982d10a11 0xf8c12583548cd7 0x9c422d476b8ac6 0x223e1108a4a90ab)))) (q (q (q (w 0x248e2b683e712d5 0x1d42497c3970679 0xcc139496b87aa 0x263e0d68a0c84e7) (w 0x269e22b803b08a9 0x96e30e861504b5 0x263a4ebc27113ad 0x1b6c15082a70556)) (q (w 0xa9e2be875e8543 0x25fa155c0230485 0x218c4d146db8aea 0x8c03682188ebf) (w 0x263e1968a4292ff 0x286e1da832d1365 0x289609f81410869 0x290e07985f30bfd))) (q (q (w 0xe462bf83910b2d 0x18d252ac5430329 0xec13a4a578c06 0x296e2be859894b3) (w 0xa9a52ec22d0fbd 0x42fd42a783ce 0xe3426f444f889e 0xa9e2b582a694bf)) (q (w 0x18b2530c39712a5 0x29c3aa462d825e 0x105c1c682f68eab 0x2942f54a63882a) (w 0x89447140a18142 0x4f428440a5884e 0x29c4364a658a1a 0x165c159850894cf))))))) (q (q (q (q (q (q (w 0xb5413d4a698962 0xae2535c21f05a2 0x14cc22642b98646 0x29be269882f14db) (w 0x29c60ad815f0899 0x22e23c0c2250f01 0x95c1ad4a738b9e 0x143a2f5c0a10bd6)) (q (w 0xcea48ec91d0962 0xd5215dc22b0576 0x12dc2cc4a199432 0x3dc33c819c94eb) (w 0xcfc21b80770102 0x85610782150dc6 0x16ca21bc1b51345 0x166233cc5ad0af6))) (q (q (w 0x142439f45998b02 0x37407586968dc7 0x1b7c3be86e08d2f 0x29e6167841694ef) (w 0xa3253ac1c514e9 0x149253dc4850626 0x292a53ec4bb0916 0x19c2525c2270496)) (q (w 0x19e329866f00ce 0x1b4c33b85cf0f8d 0xb5c28447c78b0e 0x13ac22f4a7f859e) (w 0x16140db85b69503 0x12ec24584468b0b 0x19bc44987749507 0x189c3604a858542)))) (q (q (q (w 0x8841288a4a8c4f 0x17642ed86ec8443 0x1bb6075864a84a3 0x29dc35a4a4b8cc6) (w 0x2a1e2a2843e94ef 0x1702544c47f087d 0x10a45444a8b8af6 0x7e615081f89513)) (q (w 0x17a09bc2a1026d 0xa840fb405f8542 0x1ebe15087ae83ef 0x18a2400c2a11001) (w 0xa8444946298542 0x1f8615087e09127 0x2a003c2a1000d 0xa84006400b8542))) (q (q (w 0x24e61508938801b 0x16ea4a1c2a11285 0xa8428a45bb8542 0x60615081808a2b) (w 0x222a462c2a11189 0xa84492488b8542 0x284e1508a12924b 0x283a3cac2a10f29)) (q (w 0xa844a04a0f8542 0x16f615085bc9283 0x27e2150c2a11015 0x394326480b8aae) (w 0x1da2546c66313f3 0x210c2cf4a8f872e 0x2a4e2558a91914e 0x188a0e4c12f0391))))) (q (q (q (q (w 0x18aa54ac007001a 0x18ae003800d0016 0x1ec11585eb0531 0x25b419e833b11e2) (w 0x2a5e2b385570646 0xba42ea828d0dcd 0x15142e04a998832 0x121c2738a091532)) (q (w 0x2a6636b86dd0aea 0x1c2c3238055051d 0x2a6e244828c8c8f 0xba418086470d9a) (w 0x3ca323ca990832 0x12ac303859f027e 0xd6c1248646827f 0x87c11582990142))) (q (q (w 0x25b44cc833b152e 0x159c2ab8323042a 0x19541e683d30796 0xd4c20883790ebe) (w 0x18a210ac6e10672 0x171c528864789de 0x17cc09f866d0baa 0x202c116822b0c3a)) (q (w 0x19c4337864d03fe 0x6b40c885570cae 0xf4c1e682150cb2 0x4fe1e588630646) (w 0x20433b86970d8d 0x19542ab8323067a 0x2a3432b4215827e 0x175c2ea87288457)))) (q (q (q (w 0x8540d6822a8be7 0x95c2f2413f827e 0x18741ad808700fa 0x155c19187cd067a) (w 0x1f632c80ab0ace 0x1704408858d1419 0x15d424384e70fee 0x3ac325807d0cce)) (q (w 0x1954337842d030a 0x2a4203ec75f0bae 0x19b4255876900ee 0x195c337866300fa) (w 0x22f433b407d8aae 0x155c19186d301d6 0x1f40d686c700fa 0xf7c1f283d70796))) (q (q (w 0x6b4370407d827e 0x1f603e80878ce2 0x194c09fc1a50ca9 0x95e04286b4842b) (w 0x1f410a81ad0ed2 0x1adc0d286c680fb 0x191e323820c8bcb 0x26f404081d30d0d)) (q (w 0x1f3603b87310cda 0x83c20c88cb14a5 0x6640a8859e8fef 0x19944de81010382) (w 0xf341e987f682a3 0x1fde191880b002a 0x22f6080848d1315 0x1a6404080dd0d05)))))) (q (q (q (q (q (w 0x1fdc3e688bd0cca 0x1d7c191880b043e 0x24123fbc07707ae 0x1ccc33789bd0102) (w 0x1d7c03b87f71017 0x1f42ab8323067a 0x1a0407286728fef 0x279434046738d2e)) (q (w 0x20433946978e4a 0x20434b48cb8456 0x72234bc0770cc6 0x142447d81590b02) (w 0xac448e82b90b3e 0xd6c11082310c22 0x544051808100f6 0xcec478821f002a))) (q (q (w 0x1d7c2b385570646 0x16ea00ac0770322 0x26f40cc81d10a86 0x56633281518202) (w 0x56404081510d05 0xf7c00a87cd01d6 0x1dc1e588cb07ca 0x1a2a00ac75f0d2e)) (q (w 0x1cd404089bd03a6 0x202a0a8c0770ce2 0x1f403b8151002a 0x563b487f70ebe) (w 0x19d404280dd0d19 0x1bb20a8c3d7042a 0x54433186530112 0x6b412b4151802a)))) (q (q (q (w 0x563b4801502a2 0x26f443a81c10cb5 0xcec10f85e50202 0x1bdc37780770646) (w 0x542ab88630d4e 0x1a3a00ac76900fa 0x2040d6867701ba 0x4fa03ec59300ce)) (q (w 0xf5c3b4807d010a 0x1f1c12b407d802a 0x164c03381ad0102 0x2140448a4a82a3) (w 0xc8c03e833d02a2 0x1a2a00ac0150aae 0x1a543b4808101ba 0x3ac345407d86a6))) (q (q (w 0x1cb43b486710102 0x5600a867100fa 0x65c3d7818b0f29 0x1e9203ec1d5033a) (w 0x2160ea85d1118a 0x195c044c1ad0d8d 0x195200ac01502a3 0x8860d481598366)) (q (w 0x52118c1a90ca9 0x120c49b40158442 0x123425d844684af 0xae62628a0c8563) (w 0xd6e20c83010c79 0x19ba262c491135d 0x184636f85e5835a 0x1df432dc22102a1))))) (q (q (q (q (w 0x541cb83890c22 0x88407586c68ceb 0x88432b46838da6 0x6b433180eb0d17) (w 0x6b432546838d06 0x1842341c6830cee 0x1a0e00a86830746 0x1a0c3be82210d8d)) (q (w 0x1a2a34ac0150712 0x1df434a8697835a 0x19d400a83890d06 0x61c248812a802b) (w 0x95e0808256830f 0x194a33ac0f70f75 0x1ada341c015035a 0x1a0c35a46958366))) (q (q (w 0x6943694015802a 0x5e40bf81368d07 0x1bb60d886548d4f 0x394347472d834a) (w 0x69437680148ed3 0x1ebe3708015802a 0x543ddc1ad0ce1 0x19c32b40158f5e)) (q (w 0x1b7c3be86c68f5f 0x105435a83970712 0x1f1e376801502b2 0x299c0d2892d0f5d) (w 0x1f1e00a87c70352 0x1f3620b83010c7d 0x21b23fbc82b0ca9 0x28c3b4480b802a)))) (q (q (q (w 0x202c36986550d8e 0x3dc21a480b8f8e 0x299c4c2822a886b 0x8843e380151016) (w 0x23404986328f8f 0x15fc1c0480b8c96 0xc4c24885228703 0x20ae0058a948aff)) (q (w 0x543388a670dc1 0xb3c14c40158f8e 0x105c4618a490142 0x28610883d50106) (w 0x19b23e3c3d51259 0x176c462c63d0ff6 0x18c08a803d009a 0x4dc31981f7041a))) (q (q (w 0x63407d80ff0f2a 0x7540cb819d0316 0x261432687c70cde 0x28432986570caa) (w 0x21b404f875f00ee 0x543f3824907aa 0xa8422d40638646 0x1b5c2a6818b0912)) (q (w 0x3ec11687df032e 0x26f40ce87c90daa 0x1b342b38323120a 0x1b52050c6550d8e) (w 0x122424786d714ba 0x23431180510526 0xc8c32a86770e9e 0x1b1c482821f0ace))))))))) (q (q (q (q (q (q (q (q (w 0x10441bc80a10d9a 0x924108833906a6 0xf5443687e70056 0xe2c19f82b7151e) (w 0xc8c031833d0732 0x2863af8557002a 0x1dac11386fd0ca9 0x1f9c10883d50142)) (q (w 0xcf41c5833f056e 0x155c00a832300c6 0x1932050c6b50ace 0x261432b864b01ba) (w 0xcf41cc80a114ce 0x155c19183d500c6 0x6b435a4063802a 0x8b63b486d28143))) (q (q (w 0x1bf65468379835a 0x54400a806307ce 0x1da605588708e9f 0x1bf23b5ca67151a) (w 0x214c3d546fd80c6 0x285c32a47df83aa 0x543b5874f0dfa 0x1b1a00ac74f00c6)) (q (w 0x1d3c00a865714ce 0x18e53386b4802b 0x72c24787950259 0x89c44746fd8202) (w 0x1d3e26d85b4844f 0x540d481590029 0x56626d850a802b 0x25e424684bb150d)))) (q (q (q (w 0x1dae2ed820c8a17 0x9ea376c6ed0029 0x69400a42b38566 0x39437940158dda) (w 0x1a6c1ea81e70e4e 0x159c51e85b30b6a 0x1b6400a849b093e 0x1b6400a41e7802a)) (q (w 0x3ac393469b8352 0x165c1d183970d0a 0x1f2342c49f0932 0x189c3a18389104a) (w 0xc8c34d86f30d0a 0x1b0443186af0aae 0x1f600a81e70e8a 0x159c29d81890db1))) (q (q (w 0x12742ab8323093e 0x198a00ac01500fa 0x72203ec6810102 0x3f440b41898282) (w 0x61e02a81868393 0x4aa0f3c4eb08ad 0x171a24ec179022a 0x127e2ea81850c8e)) (q (w 0x110229dc5d912f1 0x103a313c4bb091a 0x203c4104647853e 0x1a6e10f82968d0b) (w 0x28820acc15702b1 0x8e22184410046 0x1132357c55b125d 0xcea088c4d70222))))) (q (q (q (q (w 0x15d44c344d78ab6 0x21cc01146c189e6 0x40452a46ed937a 0x1c9e127840c8de7) (w 0x47a29fc53f0885 0x5c4286480f82c6 0x12e631684b8902f 0x26ba316ca190825)) (q (w 0xe8c325482193fe 0xffc203882a904b 0x214e4e581f8880f 0xb9445c48718b8a) (w 0x89a447c5870b86 0xe0c4154227841e 0x23c612382909197 0x7da47dc4c303f1))) (q (q (w 0x24162d4820d0986 0x48248ec4e90a45 0x94084824303ae 0x12ec23f843f0882) (w 0x23ec28e41098852 0x1fe644584e70ff2 0x8f611e81070885 0x41c445c1210485)) (q (w 0x19343b4865491f7 0x1da2497c0dd0ed3 0x192c2af866301ca 0xae43c64769925e) (w 0x13d454288930706 0x7e445c86db111e 0x19b423886651396 0x1da433885750ff2)))) (q (q (q (w 0x5423085930cce 0x18b403f86168573 0x155c2b38323067a 0xe2c53c825a80ff) (w 0x21b4015807f072a 0x1fe19183d50fce 0x8dc4a083070a49 0x110421f85890302)) (q (w 0x185e43f897c8707 0xe0a316c7950255 0x12ec43386c90a8a 0x13d627a86da8707) (w 0x1b6e39484710e49 0x73444981810f51 0x11ec39c84bb10ce 0x1da62c38461124e))) (q (q (w 0x19441c184770cc9 0x1a8a3d4c4610cba 0x5235ec6bd08ee 0x11ec33647a98f52) (w 0x11ec35147e78ca2 0x1ea43f3447b8d86 0x13ac28e46a3802a 0x11ec44984bb0302)) (q (w 0x1a8c0e681d50d7a 0x11ee15c801508c2 0xe241cc880b0fbd 0xeac3d546a3945a) (w 0x13ac09b8a0d0b16 0x28c42bf87d109d2 0x138c35186630626 0x118432981850cba)))))) (q (q (q (q (q (w 0x1a8e23d82b9002a 0x7243ca82a1024d 0x1af621481cb0202 0x1a8c23086530f6e) (w 0x199c00a847b0572 0xe0c23b873488f7 0x11843fc87130d66 0x1cf43b486ac88ef)) (q (w 0xae423d87ae8d47 0x75447d42b98b26 0x12ec0848441087e 0x219435886ab0852) (w 0x222c21f410988c2 0x10a431384bb0206 0x19b423083390cca 0x11e423a81090cce))) (q (q (w 0x11ee19c827908fa 0x13ac28e84bb0cc9 0x199c33681851126 0x11e423a810908f6) (w 0xce415c827908fa 0x5215cc01508c2 0x11ee15c85db0fce 0x176c3db86bd0429)) (q (w 0x54230847b0572 0xe0c33242b98cce 0x1aaa23dc65d0cda 0x147635486b10706) (w 0x1a4634883830d31 0x11ea356c7ed0e51 0x19b223dc01508c2 0x11a4232847b0bb6)))) (q (q (q (w 0x198a23dc2b9002a 0x1e5425d89af0abe 0x194433686650c96 0x73400a84610cba) (w 0x11a4237847b03b2 0x194c15c801508ca 0x1b0a0e6c47b03aa 0x176c2ee86870d5a)) (q (w 0x75400a8469039a 0xae4191847b03b2 0x7342368014839b 0x12143fc41cd8572) (w 0x986130840883b3 0x224c0eb81f909e9 0xc8e24583828573 0x1b521c1c31314f9))) (q (q (w 0x11be36686dd0646 0x28223dc2110eed 0x6c403140a18362 0xe243ce87aa80c7) (w 0x8340f18567082a 0x1d5423744f5830a 0x13d627a89a08abf 0x13d627a8a670db9)) (q (w 0x194605380a30459 0x18c27a86ad90da 0x1b6403f4063836a 0x11a4533847b0d6a) (w 0xbd203fc6ad002a 0x1a94230874d0d7a 0x54282807f08f7 0x18e0da806314ce))))) (q (q (q (q (w 0x147423b84650d45 0x1fe4362407f88c2 0x76436b44778d7e 0x11da0ecc6e10d9a) (w 0x5423084650362 0x1b8223bc5670abe 0x159c23b80850eaa 0x1b7203fc01500fe)) (q (w 0x1fe2b3807f0eaa 0x171444782cb1195 0x15d442987750f1a 0x1b843a682f50b0e) (w 0x1fc2828a6708ef 0x18e0da8063002a 0x18c1ea83e706f1 0x1fe0d6847a80c7))) (q (q (w 0xbd21bcc1ad0399 0x10b4232837903b2 0x7660e68063002a 0xde4237850508ed) (w 0x734031801503b2 0x18c0ea80a080c7 0x2840e64063839a 0x1cc4234872e83b3)) (q (w 0x7640da807e86f3 0x18c2ed8015039a 0x1fe364818080c7 0x1b52237c1010dd9) (w 0xce4084846f035a 0x11e423e81d504f2 0x42600a846108ea 0x176c380846f0d61)))) (q (q (q (w 0x11f423c84610212 0xce40ec81d5002a 0x18e0318279039a 0x542084c3071239) (w 0x27fc292406380c6 0x7662618136839b 0x266a23bc4f10a35 0xbc420b447b88fe)) (q (w 0x169c16186e485e3 0x7e00f82c888fb 0x267a164c3751069 0x15e432744f587f6) (w 0x14761b88a1a8a37 0x28c22afc5d71075 0x158c3c1464f8bb2 0x1a962a987ea8d47))) (q (q (w 0x22a21c1c5d90705 0x15c451a42138426 0x1ac62ac884e8d5b 0x1fea088c5730221) (w 0x156c04546b387ba 0x1afe2b68a3c8117 0x96a361c571108d 0x120c35e42118422)) (q (w 0x1af62b58a6e84b7 0x166a376c3831391 0x157415d47558aa6 0x1da62ae89028577) (w 0x20122f5c5710bd5 0x155454947778c32 0x1f460ee87a08f53 0xa2c144849d0995))))))) (q (q (q (q (q (q (w 0x4dc1a582c7048a 0xc0a5810b0316 0x153c1a7843d1226 0xf040cb85490b5a) (w 0x42e0ee8097033a 0x1ea2144c4670d59 0x89441e43c188e2 0x16bc2c581d8887b)) (q (w 0x13c429141d98b56 0x404313449d860e 0xc34182800689e3 0x1ab6469878c8c4f) (w 0x1aa212eca5704b9 0x11d435546a98c76 0x90a31dc63b0d52 0x199a354c283057e))) (q (q (w 0x198a355c66508ca 0x1f9e36987a9835a 0x4da031c22100c5 0x1c2a3f5c7e11192) (w 0x1cba3f6c47508ca 0x1fb63f6870908da 0x13ac50282730b79 0x1c10e4273826a)) (q (w 0xde22dec00b001a 0x15142d543798ec6 0x1c3c234870a8ec7 0x1dde48787768e17) (w 0x148a3bac2b90ee9 0x841a847f989d6 0x12a428386788043 0x10a424087d68cf3)))) (q (q (q (w 0x6c0a5810c900b 0xafc1224835824e 0x23741de84069077 0x1b8446385750eea) (w 0x11e428444078d1e 0x191e14d8646907b 0x8fc005800d042d 0x183c08948478482)) (q (w 0x183e2b687d28227 0x8523e9c0a71039 0xb7c00540a18142 0x180c270481d857e) (w 0x91612289fc89c3 0xd22427c1a50d9d 0x1eba432c3ad065e 0x222e2c9887f835a))) (q (q (w 0x1d8c3f5853d1501 0x22a60ea87ab03b6 0x1524464c0fb0329 0x6143d2890503ee) (w 0xcc02f48cb83aa 0x4c4099820091a7 0x2ac053864c8403 0x23ee2a2886691bb)) (q (w 0x25e42858589108d 0x1c006809a8a17 0x24162a383489207 0x66248ec3ef137d) (w 0x153c260888d119a 0xed4448876512ee 0x76644981d88ecb 0x72435389f3026d))))) (q (q (q (q (w 0x123425d85450b16 0x1a9e0fe89c28393 0x16244ba85111069 0x6c434a4511876a) (w 0xfbc06689028d2b 0xed43b3877b0942 0xb9c4698276819b 0xed44d9824484ef)) (q (w 0xa6c0308276848b 0x7242854061854a 0x9de0ea86f28393 0x117a250c4f90d4d) (w 0x46e27b811b04de 0x16c42c9813f00cd 0x6b435a81b1027f 0x9be09f83b50efa))) (q (q (w 0x65227bca110e15 0x7543d581010a92 0x142e182842489f3 0x75446484cb1359) (w 0x1a9e1da86e50a92 0x1b02122c5470489 0x76c3f546c187ee 0xbcc1ce84188dcb)) (q (w 0x1bce0c8888a85e7 0x183e0f880ab0c1d 0x422385c567145d 0x6e40fa4109890a) (w 0x16aa0dcc7c3105e 0x46c005477b920a 0x135412a87728237 0x1c2e385841684ab)))) (q (q (q (w 0x6e23a2c6190e89 0x56e35e87c302b6 0x8420dcc4d10a3d 0xae1aa83590056) (w 0xe2429184eb03b1 0x176c20b841505d2 0x10541c782f68423 0xa2439b4359882e)) (q (w 0x126c371438f8936 0x57431846bd8932 0xe3c14484e50bfa 0x164c0d2887e82bb) (w 0x232a144c2210b62 0x1afc326438f8bb6 0x38446244e5871e 0x139435f864d07aa))) (q (q (w 0x195c33881a50ca6 0x8840d682890ebe 0x1ad2272c6550513 0x20fa318c2890e5a) (w 0x21436e40f581ea 0x25243be40858d8e 0x6cc36346e38c62 0x139414486e30e6f)) (q (w 0x20ac0c380608dc7 0x16242f3816d0982 0x1eac0ec81db0b5e 0x25240ea87a5030a) (w 0xc7c078878705d2 0x1b74484838f129e 0xd4c2c986e10d8e 0x18c4144875f0822)))))) (q (q (q (q (q (w 0x1e140ad40618892 0x19dc26983590c16 0x139414486e10216 0x1d1437180610c62) (w 0x13940d986e30ace 0x22e413b88b680c3 0x1b1c2e881d5118e 0xf2c37080850a0a)) (q (w 0x61e24787d682b7 0xf541eb81b302b5 0x1d7c144863100c2 0x842030c65909ca) (w 0x4b20adc185090e 0x1540c18539086a 0x1b343e6802b0912 0x56c36e82fb0cf2))) (q (q (w 0x105452488c10712 0x19dc2aa870b082e 0x75412d810b0daa 0x1b64318875f0ace) (w 0x1cdc03082890dae 0xa2427286e30dc2 0xf5c20387368057 0xa2436b802b07aa)) (q (w 0x1d32015c06109ca 0x6b436b4061835a 0x1b7423c86cc82b7 0x16c437980848513) (w 0x21ca18fc5050ebe 0x404278865703aa 0x8e454144078cca 0x1b5221ac1010cba)))) (q (q (q (w 0x1d7c20384350352 0x101e015846d08ca 0x176c1ea860f0d21 0x1cd41c7c1d5071e) (w 0xe3c38944358dde 0x40415882390dce 0xac230875f086a 0x1b340ea83228563)) (q (w 0xac436385371212 0x11242828593063e 0xac6015846d08ca 0x28415881b3080d) (w 0xe3e35f86548563 0x8460c283d50421 0x164c33386570f5e 0x64401584610ebe))) (q (q (w 0x1b5a203c2b10142 0x6b436386e10422 0x11843af831f080e 0x84615880a10056) (w 0x8440d986550352 0x75443981868423 0x13dc37a81878202 0xac6224846906f2)) (q (w 0x199c32b825b0f6d 0x61c27b431f8562 0x61e15886f106f2 0x1d7c01581ad063d) (w 0xc7e12d86f48563 0xc7c23c825b0dcd 0x61e0c38101100a 0x1d7c0c382b105e9))))) (q (q (q (q (w 0x61e10880a10056 0x96e33384690cd9 0x95c23c82390d99 0x6a43a686dd05ea) (w 0x1d7c0508211030e 0x6b412d402b8056 0x1b940bc87f8830f 0xac6003821a8423)) (q (w 0xc7e333846d0cb9 0x103a036c06d0135 0x5ec0728589093a 0x1a3204dc7ab0efa) (w 0x1b1415e878501ca 0xcc14642bd8d6e 0xac3314407852e 0x1dfc1c7864c886b))) (q (q (w 0xed42c9821501ca 0x1dea10ac4350cae 0xe3e35381d5046a 0x85424ec1ad0da5) (w 0x21435a44e58056 0x209c36640858a0a 0x1b8407287d30d1e 0x8540d881ad010a)) (q (w 0x103a042c4e50ebe 0x764066816b0a22 0x1d7c0c283b506a6 0x1b92066c2e501ca) (w 0x28dc2bf80cd0136 0x614042849106ee 0xac128875f06a6 0x852042c4e5076a)))) (q (q (q (w 0x1272042c0850112 0x1c9c36e409b8056 0x9bc0d686e10d9a 0x29c41440cd8136) (w 0x1cd4269824f0daa 0x9bc06687310e12 0xed41c740a78136 0xaf2066c3770bba)) (q (w 0x139413780cd0362 0xde410a875f014e 0x21610a8089010a 0x26431940a78352) (w 0x6cc053865483b3 0x11c1144085810a 0x93c195844e814f 0xed40e4853a8453))) (q (q (w 0xaf601586828393 0xaf4338826f0cad 0x9440e4426f835e 0x7c44fc86568393) (w 0x94632a82bd04de 0x19b43e183e713f1 0xaf40e482510cae 0x9bc042875f0056)) (q (w 0x177427c41af835e 0xed4329868b0393 0x2143af81af086a 0x1b1c0e486b4835f) (w 0x6c404d83b5035a 0x6cc3af8085035e 0x26e3338085835e 0x21604d808502b5)))))))) (q (q (q (q (q (q (q (w 0xae015849d0869 0x152c2a084891405 0x16b4459819a8137 0x18e408d87e082b7) (w 0x152c197823502b6 0x25dc2a085470a9e 0x46e1bb83b51122 0x56e2ec83770ec9)) (q (w 0x15a09ac1350dc9 0x22a4076801b0066 0xa840a881850c5a 0x121c2ec81db026a) (w 0x28401583b5010a 0x20b431f401b8ebe 0x9240d686cd0dba 0x1fac106816d08be))) (q (q (w 0x162c26482a10f2a 0x16bc3b188b701da 0x17740ea89e70d4e 0x28401583b5010a) (w 0x85400d80890ebe 0x176418982108037 0x280427141af8912 0x102414a889f060a)) (q (w 0x9a408c80510136 0x24404c860d042b 0xddc0d780cd0236 0xed4042801b0912) (w 0x6e3af80a10056 0x1b94108830b04e5 0x17641da81db090e 0x6cc118801a819b)))) (q (q (q (w 0x26c31c401b8036 0x85204dc3771122 0x24404c8633035e 0xddc24483b50136) (w 0xd4c06680a08137 0x18ec380802b010a 0x9a44aa40cd8036 0x56c29181630812)) (q (w 0x176418986e509d6 0x46e23083b50c2e 0x28408d83b5035d 0x21401580cd0036) (w 0x46c0d6809a82b7 0xac05080cd0036 0x6c0ad82f5010a 0xed40e481508037))) (q (q (w 0x6c015875f0142 0x4bc302401b8442 0x11cc11287e88057 0xfcc1ba8364810b) (w 0x1cfc17d86bc8137 0xcb41b88364819b 0x4be1e585b88237 0xd520adc4e91129)) (q (w 0x6be3ab82d10a72 0x115c22a803b0239 0x7262e78812823b 0x1cc0de80cb0189) (w 0x8462d581db81aa 0xa7c15286370635 0xc4c4d5847c842b 0xcbc1d58589042a))))) (q (q (q (q (w 0x197c0d986e8842b 0x1982128c0630036 0x41c154426f8366 0xa0c14389fb0a7e) (w 0x1baa139c9df06ce 0x11f4139828384de 0x30421282510626 0x37c06181df01aa)) (q (w 0x16ac2d3814f01ca 0x4da06fc5890756 0x15e452c81df82de 0xa0c15289fb06ce) (w 0x37c18d85170a26 0x30c06a80d901ae 0x394128829f054a 0x16ac0a7842501c6))) (q (q (w 0x30e2c483ab0b4e 0x94406187bf0505 0x1efc13740c381ca 0x18c2c485ab0196) (w 0x80c212831501de 0x1aea06ac0c30756 0x1bac33087ab0362 0x35e03183ab0b12)) (q (w 0x3bc06cc7ab0141 0x16aa06fc425062a 0x1efc06f80cb8196 0x30c2c480d501ae) (w 0x2413a40d58756 0x6f40ed80c506ce 0x32c3df40098b56 0xa0a065c3ab0b12)))) (q (q (q (w 0x3bc06580d780c6 0xeac21283190186 0x15e44b4836481bf 0x1efc23a82250012) (w 0x197433086650666 0x30c21282e9054a 0x162429d80d500c6 0x38e1d580df01d6)) (q (w 0x27ec01c80730161 0xccc3df80090af2 0x30c2c482a500e7 0x236a0edc3ab01d6) (w 0x1c7c382804908ea 0x37c07181db0c8a 0xba42c4853b0632 0x35403183ab084a))) (q (q (w 0x15e410889fa81bf 0x1cc06b40098012 0x37c18d80ed01d2 0x162414f82a501aa) (w 0x1ce06183ab084a 0xeac2c482a50011 0x2606587bf0186 0x1ae2065c1a90d9d)) (q (w 0x6c403b86e90fbe 0x28c02480b70366 0x197c32187150e06 0x28e1d582150d26) (w 0x356374801b0dd5 0x1aec1c381cf0191 0x162400d832f1122 0x16242d580cb0756)))))) (q (q (q (q (q (w 0x30c05180ed01aa 0x1cc00483ab084a 0x26cc03683868193 0x644427832f1122) (w 0x162405180e90192 0x1cc06183ab084a 0x6c435c40098012 0x1b632f80ef0f56)) (q (w 0x1b407587b10d29 0x85406185890cbe 0xeac2128009062a 0x15dc2af400980e6) (w 0x1ce0d9808880db 0x142a044c25f06c9 0x89448340a387e2 0x197433286670187))) (q (q (w 0xfc41ba80888193 0x85c4928a7a8113 0x3400386210c56 0x261a065c3750016) (w 0x2c13a40d58aee 0xfb400440d785b6 0x26e2bb809a81bf 0x18cc071c1ad0c45)) (q (w 0x91c247875e81d3 0xed4523828f052a 0x283c00580a307e2 0xdd406f892501d2) (w 0x4943af41db8bba 0x75c0ea8209021a 0xdc1478121046e 0xdd42ee830d005e)))) (q (q (q (w 0x14f445d410d84ce 0x1d7a104c5a703af 0x824163828f00a2 0xc341dc8267021a) (w 0x76c14e83750bba 0x76e00180b0821b 0x149c2cf4209821a 0x13642dc42118b3a)) (q (w 0x11ac4c4421587b2 0x13cc1358a0884a3 0x15dc1f98a7284e7 0x41c43a881e850f) (w 0xaf62548210853f 0xd9216dc0970f59 0xd9218ac5430a9e 0x1b3a18dc2190436))) (q (q (w 0x1c5a1aac6d100c6 0x124a1c7c0630036 0x4a40c287950396 0xadc159440f824a) (w 0x3561f980d48567 0xade1a883890421 0xada0d0c1a10eb5 0x178a15bc21f0862)) (q (w 0xb543cf43518aae 0x10d6295833c8863 0x5d21abc24b06ad 0x7ac48f402b8056) (w 0x7ae494823282eb 0x113e22689670895 0x203222fc38d12b1 0x11f61cb846b8aa6))))) (q (q (q (q (w 0x10d62a980810869 0x1d4a264c4a90d49 0xedc16d44d98796 0x1ec041800085b7) (w 0x11540b585008003 0x15f4411407b88b6 0x113a271c3970107 0xdc41a444e58c2a)) (q (w 0x101620280b089e3 0xe241cf800f069d 0x71c0ac879e801f 0x5661d283930386) (w 0xe2285c3f10071 0x7f40f0451187da 0x220ddc1bb0262 0x149c3fe40098b9e))) (q (q (w 0x56433d41e18a6a 0x12ac2be86a50cd6 0x144e1d1895282b3 0xcee2ae87810675) (w 0x11c02185710451 0x14ae1cd84188453 0x820adc26b02b5 0xb941b34021804a)) (q (w 0x5b42e4402585c6 0xefc1d780068a77 0x15e413588328a7f 0x157e2ef87a48a83) (w 0x8422cec33112b9 0x7a259c1c70966 0xfb44fd401f8292 0x167e1328a7a8293)))) (q (q (q (w 0xd2a2e4c3af0695 0x27aa198c3310122 0x174c47f45e383aa 0xa6c15283c68c0b) (w 0x249412f80068c17 0x8fe11f89d08c1f 0x17f44a38583105d 0x17fa2c1c6130c2a)) (q (w 0x2b418d44e589ca 0x26c218dc93b015e 0x155425788870272 0x7860f088988273) (w 0x1fa257c4eb1001 0x56a03fc17b1126 0x27b413a415b8af2 0x17544df45ff8e82))) (q (q (w 0x18860f887928c2f 0x1fa315c42711c5 0x214c447407f8bb6 0x15dc438462d8aee) (w 0x174431646318ba2 0x18de1ee84168c5b 0x14e41b282490895 0x5ac22d46398642)) (q (w 0x15e413284290902 0x72222dc4fb0a02 0x15dc47c41c987e6 0x1406248875e89f7) (w 0x13ee276840109f5 0x9ea0adc47f02b5 0xf6417585b305ae 0x16e0a6805a84f7))))))) (q (q (q (q (q (q (w 0x16ea0a6c27b0425 0x9c44e242138aee 0x16ce5128a4284f7 0x7d205fc0bf00e9) (w 0x57c2c2879f038a 0x18242be85b70f06 0xe2449f41f58c36 0xd244bf83868c13)) (q (w 0x191651580b68c87 0x257a329c55314b5 0x90448546798b1a 0x1a0e2e687668cf7) (w 0x1714509816d0fb9 0x1a462e6868d8b0e 0x89425585ed0879 0x6be16781ae8bdb))) (q (q (w 0x21ec349c3350161 0x1a562bb83f306ca 0x117a0aec44902b9 0xcdc1c2445f8ab2) (w 0x110c40f8216866f 0xe1408380e8870b 0x10d61d18434870b 0x236046809301d1)) (q (w 0x762049c847087d 0x6dc0c441d98122 0x65c0c680e88313 0x1dca353c19d020e) (w 0x3e62b2888901f2 0x178400083270879 0x10c02385f10bea 0x1d440af87828003)))) (q (q (q (w 0x12862eb84a08bc3 0x2fa004c3ef0011 0x74446440bf831e 0xa7e04c829e831f) (w 0x28a1f7c3770f11 0xccc28840a386ea 0x14461ba859e8667 0xe420bac56f02e9)) (q (w 0x176c19143918ab6 0x9562b882548647 0x30a13ec47504f9 0x15e418d40c38aba) (w 0x62624c81888637 0x6ba270c49b09c1 0x89419d41af8ae2 0x14be29786388677))) (q (q (w 0x8a20acc47102b1 0x18640fa404b8096 0xe8c26484c483eb 0x61423a864b0cba) (w 0x1edc33280eb0bbe 0x8a6031866f002a 0x11b42ef88770cb9 0xa840b5866704b6)) (q (w 0x72c3ca81d10c52 0x13240188a4e8993 0x4043ca8127025a 0x118432b82290396) (w 0x8a6110875f002a 0x65442e806f01c5 0x21dc366406f833a 0x1b5c3a6846d0bbe))))) (q (q (q (q (w 0x74431482a102d6 0x49c096803100de 0x6b423081cb0f2a 0x25ca037c75f0202) (w 0x159c072868f0fa6 0x8a40398229035a 0x2740c6818e81c7 0x3ec3e7885d033a)) (q (w 0x21c07581f9040a 0xce411080e302a2 0x8a63af801508c2 0x4042e2857b0ffd) (w 0x96c3db84290aea 0x118443683cb093e 0x192c05583a3002a 0x10443d7822b0caa))) (q (q (w 0x1d7c07582290322 0x38c0a880870bae 0xc4c30240ab8442 0x1d8417a8537030a) (w 0x21c05581ad00de 0x118411080e302a2 0x1be050875f002a 0x2ae366846d0dad)) (q (w 0x472071c1ad0dbd 0x47628f845702c6 0x5462e9858d1239 0x1514253816308ad) (w 0x1c07441638aea 0x1c040c2863a8323 0xb2411b80ca8453 0x1414224851102b6)))) (q (q (q (w 0x1ba403786ea8197 0x141c16984e08457 0x1a8c20984df02be 0x1f8c43342a190b6) (w 0xe222bc5db0976 0x26b224fc57707e6 0x1aa408e44c98bb2 0x15e422a81070202)) (q (w 0x11fc544847b0852 0xd941868274823b 0x14f414d842513ba 0xb5c35144558a8e) (w 0xb4435142d585aa 0xb1425242d185a6 0xea44d542d3851a 0x7c434e42d7865e))) (q (q (w 0x72c3ca812688f7 0x23fa0e5c48d0202 0xc9c11344a58baa 0x89e1a0833d064a) (w 0x241a192c2630529 0x26c2193c55508ca 0x1386255819901ee 0xf3414c82f70a55)) (q (w 0x194a14cca6307a6 0x10521e6c4b7144a 0x17821e9c3d5071a 0x17a4117450787aa) (w 0x144610f86b0845f 0x105a28fc55914e9 0x129c2e542eb85d6 0x6242cd44a789fe)))))) (q (q (q (q (q (w 0x6262be85530d4a 0xe6c20982b50b2d 0x13fe1e5886e8827 0x47a0d0c1a10d85) (w 0xa9433c452b8062 0x143409e802a8adf 0x21040c0402b8a12 0x4f60c281d500fe)) (q (w 0x28203fc07f0705 0x75405041818c52 0x167e048861e8707 0xcce199850b0015) (w 0x142e214847f1329 0xd1643983450339 0x1f022f0c3990e31 0x6fc09b45f58bb2))) (q (q (w 0x163e2c780a0837f 0x183619889b30c19 0x47a30cc3fb0add 0x5b4281416982d2) (w 0xfec05e87a68a07 0x98c14640bd8b1a 0x187e0d6866c84c7 0x23cc3be88b50339)) (q (w 0x187c36e41d583aa 0x18e616584ce8c53 0xfc4051811b0791 0x97c1f882e68147) (w 0xa9412f80a28793 0xe5c49f40a38536 0x19e649c80a08c77 0x1aa60f681f30f3d)))) (q (q (q (w 0xf4c35284130541 0x154c3b681c70386 0x19fa150c39f0afa 0xa8a1e9c397073e) (w 0xe3c38e467f8032 0x1ad61cd8a5e871f 0x9ea35bc3fd1419 0x9ee31180af815e)) (q (w 0x1ae625585590fc9 0x66a0a7c14f099d 0x1a1235dc18d0122 0xa52342c4ab0ab2) (w 0x1af61498409103a 0x265a1a2c1010689 0x22c405046bf88e6 0x172619785c88d87))) (q (q (w 0x12ac48882b70d71 0x1b164358882856f 0x12ac30388430421 0x70404546e3872e) (w 0x72045c3971162 0xdc35e46278c4e 0x8450f46bd805e 0x642010c8d90132)) (q (w 0x1baa0c8c00d0016 0x217a372c6e900c6 0x25ec2f686b10382 0x11ce23982250aba) (w 0x1ac627984010fb9 0x642158c00b0561 0x6421d8c3b10786 0x1dd41dec3ad077a))))) (q (q (q (q (w 0x1bce3a081908787 0x44a381c30d0321 0x36c01241138bd2 0x211206dc1c901aa) (w 0x257c2e0829b05be 0x283c192456f8ade 0x156448343258322 0x1b5c36a87f108c6)) (q (w 0x190c1a547058dba 0x282321c589075a 0x211c1a441d383a6 0x4140e881948e13) (w 0xd7417187dc820b 0x2821aec5770802 0x2294050400f801e 0x121624289e88e17))) (q (q (w 0x189a389c0ad06cd 0xb6c05047158592 0x25e04b80a085b7 0x170a38fc3110be9) (w 0x2820b2c4ef02ca 0xfec2ff44e189c2 0x63405045c3854a 0x136c0ab850c831b)) (q (w 0x136e241846e82af 0x1c6038806b1109 0x28207dc0fb0141 0x6640504195832a) (w 0x65e0cb80a08333 0x2820e8c1d10141 0x674050419b8336 0x24604880a0833b)))) (q (q (q (w 0x28204cc0990141 0x62c05040ff81fe 0x73e0e780a08317 0x282080c1010141) (w 0x64c0504107820e 0x7760ee80a08327 0x282286c85d0141 0x1f840504147828e)) (q (w 0x1c9e43980a08bff 0x28239bc8750141 0x246405040bb8176 0x116622c80a08e7f) (w 0x2823a2c7710141 0x145405047518efa 0x1d8e48b80a08a2b 0x2823b2c8eb0141))) (q (q (w 0x26f405047679226 0x1df64f380a08ee3 0x2823bfc9b50141 0xa14050478192ae) (w 0x1e1650a80a0850b 0x2823c3c9550141 0x29540504789949e 0x1eb653080a08f57)) (q (w 0x2821e0c3c10141 0x202c05046fd8dfa 0x95e12b80a08f5f 0x2823d8c8bd0141) (w 0x1f2405047bf8fbe 0x1e863d080a08f83 0x282085c10b0141 0x1f44050446f88de)))))))))) (q (q (q (q (q (q (w 0x8f611e80a08f93 0x28213bc2770141 0x1fac05044f989f2 0x63e0c780a08f9b) (w 0x28209ac1350141 0x103c050429f853e 0xcc619880a0881f 0x2822f1c5e30141)) (q (w 0x167405047cf931a 0x1e8e3d180a08b3b 0x2821c2c3850141 0x23405041d983b2) (w 0x1a9e35380a0811b 0x28208ec11d0141 0x144c05047d1929a 0x183630680a08a27))) (q (q (w 0x28235dc6bb0141 0x4f4050459f8b3e 0xd161a280a0827b 0x282285c50b0141) (w 0x75405041cb8396 0x1afe35f80a083ab 0x282371c6e30141 0x84050408b8116)) (q (w 0x11ce23980a08043 0x282082c1050141 0x6b436840a189b6 0x134c22744db8cc2) (w 0xf84354444f884e 0xb5413f46a987d2 0x6b433047dd85a2 0xebc1df81908fbf)))) (q (q (q (w 0x149415f8446877f 0x12a406142bf897a 0x17fc3c640c38b52 0xc9414782470876) (w 0xfcc34a8003148e 0xc1414d80db01be 0x173c1ba81c905c6 0x36e14380d502da)) (q (w 0x17ba0b6c3050e05 0xcb438441c986ea 0x152c4e3424786e2 0xa5c0198787070a) (w 0x29b214bc59d051a 0xdcc46a429b8a5a 0x6b43334305865a 0x10ee16483258dae))) (q (q (w 0xcb41ba85410649 0x12f421d8190897b 0x267221dc32d07de 0xcb41f744bd92c2) (w 0x764072807287df 0x6a4306452d93be 0x16c00f81948bdf 0x256c01a851900d2)) (q (w 0x99c523854306ce 0x7e18983750666 0x3bc00f85ef0c45 0xf2c1f78a370bbe) (w 0xcb41a487810a5a 0x113a02dc3750662 0x126425685fd0c26 0x1a61f483e1064e))))) (q (q (q (q (w 0x1a72193c62b0e95 0xf8619380690c56 0x1cd434c89e30e65 0xd4c086862907c2) (w 0xf86224837904f2 0x1a5a1f4c1a90ddd 0x1b7a1f0c65907c2 0x1a4347444f8e0a)) (q (w 0xf8437086d50dba 0x127c199856106f2 0xcc410f805b01d2 0x9e41a987810692) (w 0x19644d4832d06ea 0x14b41f7843b0892 0x524307836a80b7 0x5261ba83330162))) (q (q (w 0xdd41b688790015 0x7c077436b84ce 0x26cc1f78a370bbe 0x7e1ba832d0692) (w 0xc9c4378a3f0d39 0x1a643a9873287c3 0x112422783e10e6a 0x1b7a1f0c21f0c52)) (q (w 0x113e43785b908f6 0x6f44e985ad07c1 0x21a062c0c50266 0x3bc0868629089e) (w 0x13f4098816700be 0x6440b683c909a2 0xd400f80c5070e 0x85c1b58363005e)))) (q (q (q (w 0x14f42bb89b30692 0x26a419683750292 0x16c1f7843b0892 0x16e1ba8330803f) (w 0xcb41ba89b301d1 0xb6c02d801f13be 0x7e19683750696 0x177c0c2814f0989)) (q (w 0x16e3af86970f46 0x17e2ef81850989 0xdb403586a100b5 0xed41d983a9001a) (w 0x19d435d405b803e 0x3162be8803043e 0x1b8436a85370dbe 0xed41c4884900b6))) (q (q (w 0xd343508541060a 0x341b6806b06ea 0xcb400f83b30752 0x341ba8541064a) (w 0xcb400f83b30752 0x1cbc041873880b7 0x1cc2041c73b0e7a 0x316062869913c6)) (q (w 0x1d1c0f880690f85 0x31439980698d3a 0x316424821f0cb2 0x3be39a83270e91) (w 0x1b7a062c21f018a 0x4c636a86dd0c56 0x87c09883790189 0x1a841a6805b0106)))))) (q (q (q (q (w 0x22403580ad0ac2 0x34182836d0a82 0xcb41ba827906a6 0xecc1d483b50712) (w 0x291c33f405b803e 0x8e44e380c5851e 0xd1c0624133865a 0x1ccc3108698818b)) (q (w 0x6b4270866c829f 0x3bc424814f00d2 0x9e41a983790262 0x4cc32c8315060a) (w 0x20c196834d043e 0x277c01a83c909a2 0x3141a6823b01d2 0x150404485610266))) (q (q (w 0x183c182836d07e2 0xcb41ba819102da 0xecc1d483b50712 0x1f3a034c05b003e) (w 0xc01780c50df6 0xc4c02d801f0162 0xfc41b6806913e2 0x2242a1837504be)) (q (w 0x1dbc1514083865a 0x277c12f832d018a 0x16c00f83750106 0x20e1f880690626) (w 0x86410b85010519 0xc4c041800b000e 0xea41d9805b00d2 0x183a00fc375003e)))) (q (q (q (w 0x197a02dc3ab0772 0xcd41044069835a 0x20e1ba854106da 0x197c062c1ad0d9d) (w 0x23b400b8a4281df 0x4c625588a70d0a 0x4ce2e082070b95 0x15dc2c683fb0b81)) (q (w 0x1524155819a829f 0x219c1918457058a 0x59e1c185db0f32 0x150c2a7818d0291) (w 0x14744ed898e8293 0xd520dec01f0992 0x8261a982078036 0x1a3c12fc0e50d8d))) (q (q (w 0x82436f42ab8da6 0xc8e03186108413 0x7a40f981ef0555 0x7ce22d851a83d3) (w 0xcea155c5430331 0xc961128559122a 0xc9e2478101088d 0x5ee2ea817b0419)) (q (w 0xf1a19dc18b0945 0xc2446843558582 0x16f425d80928613 0xc1c1314093878e) (w 0x8f415142638016 0x17242a582b104c6 0x122c04b8797138e 0x158c2390b3a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,88557542911920581306949641),(3,119860593524869),(4,1148557008301678808),(5,119860593524871),(6,119860593524883),(7,64383048409769164197863517),(10,6980034645),(13,16980287575),(14,8560262142083443769477),(15,123709488275657),(16,120960776315013),(17,70126147164364328548991125),(18,1076479072627450006),(20,4353900032388126400519),(21,18777576767993061740090821619862536208),(28,9076798002144061571207),(37,2109625644049759155253443901464585),(44,4612140924325849178129),(45,9335065932723656401095),(46,15089787958355189424134),(47,8892393616748611903657),(48,131956831232025),(49,16979255381),(51,869264005636980760),(52,14227767351),(54,9408965501208202059935),(55,15100207189),(56,9408852906269715112083),(57,1572889),(58,7932901679850289528979),(60,168797668150216573936684183442075429158916),(61,628947897750361596845895565510),(62,1008892084881104917),(63,9335137994716411928769),(65,626467483646488384835922960542),(66,4612194980717128228937),(67,2080894),(68,9076811512392852299977),(69,4612154448320481894468),(70,10537312390),(71,7969952819276588228755),(72,14295408787),(73,40047699459092883851810911001029214364),(74,8117540287063193264261),(75,14295474325),(76,14295408773),(77,9408852905719624179910),(80,8523427202930136547497),(81,633901471517561934779009015964),(82,4612194981816908292169),(83,3837377671030823395333),(85,126457259827254),(87,8523368657784919023751),(89,14362591383),(90,116558702747783),(93,118208171581587),(94,631415919036265033522105000068),(95,968376734893375635),(97,5192923331759506201066626370674761),(98,14227767321),(100,569521334222213066737758937112),(101,8892371100951109099721),(102,1080922741421121609),(106,1148557009174143191),(107,8486484173537817460935),(108,1153060609606779073),(109,631425893449107672498221777097),(111,9445872500154771898583),(113,16912449561),(116,9798992004),(119,1736788),(121,10773132750418941878276),(122,727941992360327176379422801926),(124,906210194052755325548975734854),(125,11611218085),(127,11342749829),(128,15369314469),(130,125907034849453),(131,15369281669),(132,9445818460256972906672),(133,16980287645),(134,76472860093842898354847876),(136,4169432591651031146543),(137,2150183033198864486649485104529412),(141,9076811516241478590662),(142,72846562344937014544752852),(144,1153060606586691772),(151,122604070223934),(152,1393954484703910895195010122429072670250565661),(153,9408965512754617893057),(154,1153060609002799291),(155,12483674284),(156,572019281996062765),(157,563007134804353069),(158,139104395731121),(159,140204712665112),(163,11946795156),(164,8302003219252859265182),(166,11602029752402043848491271768660174674572869681156),(167,1153061708313092311),(168,1148550411634614491),(171,38387896309805346844180527),(172,314474553264290113420328976413),(173,1085494519158989007),(174,20937612818534210775861838628795260994),(177,77078282337941882249027756),(178,633902378359595188228338614447),(179,9335137994715539447972),(180,126456656355462),(182,123709689569481),(186,69826370822199),(189,9408924951217691918511),(192,12953559214),(195,131956831232055),(196,314474552304838721562902642716),(197,1532083),(198,1466515),(199,106114818875561),(200,14631420108),(201,12684927125),(202,12617924772),(203,12617924756),(204,11946721428),(205,103366039732372),(206,12617810068),(208,31435871762645741338091575),(215,468430991934496847),(220,8892393620597372223599),(221,9408974489714014150812),(222,9335137992516717682876),(223,138001394286764),(228,70126220946838673564442760),(229,1085493417231065254),(230,42540184500304882955576795958911484080),(231,16980091067),(232,12953559213),(233,12953559197),(234,9408979020254293794964),(235,1130522268155822230),(236,117107988676632),(237,86871553228933),(238,16980091037),(239,71938096867584744782872718),(240,4612172462718655832137),(243,74357830281905344559308966),(244,69825431330863),(245,2150158273188931589491075288940550),(249,76775645023141755612676297),(250,172884213976827971911900159792626597806110),(251,106115691282591),(252,140200686117036),(256,139650795937950),(259,139102582923318),(260,8322211894),(264,68726725247036),(265,9408924967162288283820),(266,572019281593229374),(267,108311694327940),(268,109411205955716),(269,116008275722372),(270,124804368744580),(272,65),(273,4612154448320548937801),(275,287234129043011769866463117318),(276,1026930679156711529),(277,1013427578131185728),(278,106109314973726),(279,2150158272584468679683760567369732),(280,532504),(281,12027664488512367419398),(286,1044961022799585413),(287,8449622214436684669076),(289,954875284611965060),(290,626473528386311963368935227592),(291,69219305198682468769243342),(294,4353940564784773193801),(296,4169428079254102941764),(298,4169432591651232735311),(299,127008962543785),(300,12027736550504854511622),(301,131956831232024),(302,311994441502579288907440308268),(303,123705728958518),(304,8781695141206782714022),(305,596757224676844246814063886471),(311,14362001473),(313,9408884439714182652111),(314,1035941177416278150),(315,1139546510780276905),(317,571993588077150672016657907766),(318,454910296508121096),(321,14362869846),(322,8117526774615044055174),(323,1148557008301646014),(324,131954817966134),(331,70126147119328882568274116),(332,123315045795675641727344706),(333,554003234286264358),(334,112709740839044),(335,127558718496901),(336,38388006895683750425280541),(337,113809252466820),(339,4686036006804967137335),(340,120406322233476),(341,16577233044),(342,572019281996062758),(344,8892362086604223357085),(345,468425493705203782),(347,534854477731978015660810477628),(348,1148557008704118973),(349,3837377684775725842509),(350,130300517253180),(351,77380144830940816575168676),(356,1040455223679312073),(360,69827377635407),(361,574473095154568256077478568134),(362,69827377619015),(363,1031448024424554697),(364,4353900032388127006799),(365,123709488275613),(368,4990042280206309504225034221305990),(373,53332622827593),(376,53332622827537),(377,53331481927709),(378,131956697014326),(379,123314603042287727034376258),(385,2271892346101135253292025345753104),(386,1148536116775346377),(388,65289632116567778161393799),(394,999917878962077875),(397,8523395679932774604932),(398,1080987069898621072),(399,126457259827224),(401,8322211925),(402,37782769240634789804351524),(403,1062975419631304873),(405,463918595274121235),(408,120960776315027),(409,74357239914028594649202823),(411,9076816019291618295955),(413,77077544414117043151143078),(416,50583239688212),(418,8560320693827207135401),(424,436895898602283028),(426,9298167940976811319452),(427,423386199030833174),(428,123314603042287727302688797),(429,648580475258634264),(430,77380661434343326463181007),(435,999917878962077846),(438,1013428127551529110),(444,131956832239721),(448,4612109407376003186714),(449,16980123837),(450,8560320698775009116294),(455,139103255052384),(456,68726725238869),(467,990910129817329812),(472,139103053660317),(478,139103053717710),(479,121510330744989),(480,666601471911698524),(481,9408979015305484943553),(486,38388006981257641843245101),(488,53332488708127),(489,954848891298914397),(493,53331683303455),(500,125357211287607),(501,2555846082063747991168796903096350),(508,9445881514501254660255),(514,77078356021313939812008070),(515,8560262142083443753095),(516,1071984270166769830),(518,572019281996062790),(519,69520614194758309322719368),(521,4612235521360111845453),(526,9076811512392852226198),(527,1139548159779528892),(533,15436906723),(535,37783433390986434754347077),(536,2150170653798176453410861072367660),(537,8744279165676485886020),(538,562996686692261913),(539,1376281),(540,35062833733974059618213924),(542,454910297112125460),(546,1080973871396036632),(552,35667370430758768689618982),(553,1076488417469587590),(554,5192918373956085552022920585994445),(556,1026939476592099475),(557,76775645059170552631640265),(558,572025879535558743),(559,563009333828001883),(565,563009333223923732),(567,8560320691077555650729),(569,563012082606973001),(571,77380144848956864553672879),(574,563009333559468052),(578,8892402627247341117606),(590,15033171993),(591,9408852906269715611783),(592,1148541613930717359),(594,77077913376038258994585776),(595,5172623587974540044265836049186988),(599,5192920853160968421677524556570796),(601,563012082002665501),(602,68726255427661),(604,277331515939669825596911108140),(606,4990007617582904262690735348285575),(613,1080994217999302828),(614,1135039063399170220),(615,1135037413527748780),(619,563000536661114948),(620,1004372544281042975),(621,1753174),(623,314470321470415540720478142508),(625,4686036006804833181781),(626,1315893708569132548068716301173253449003155500),(632,8302025743299115630788),(634,1148538315932745878),(635,131956832010345),(636,9445872502353862074537),(637,1148557009375387855),(639,1004372544281518183),(641,1144045712428351679),(643,4686036009553343733807),(645,132506655170733),(646,12617588869),(648,7268580177124371767332),(649,563005484463366173),(650,1148557009711145153),(653,1071983720276877513),(654,1139534415213011077),(655,563017030409134125),(660,54432000286740),(661,126455515504777),(663,609133602681357481412095959123),(664,69825297104947),(667,126459138875446),(669,1144045712428294335),(671,995412629462950021),(672,8523409190731657134287),(687,8892344059559786545321),(695,2854842515301932198114110859174158771685064860),(703,77380144857960215047700649),(705,6632662411320140293001569326694466),(706,572022030170824763),(711,1148555906574942356),(712,9076816018191838306482),(716,563013732343971899),(718,118761551593619),(719,1135024214086041724),(729,1293587518520363331346141255849648490618855428),(732,69826371108926),(733,9408947495606255362220),(735,549710667369995835210221011076),(737,77078097834465200302645448),(739,1153061708313116862),(752,9298113844446847803421),(753,1080994216388599997),(754,16912449591),(755,1153027620096827559),(756,14352044320389790793794),(757,1012666085185398941849200246788),(758,309520072839546483521494786068),(761,1157565304919687264),(762,76473450434700799750308045),(763,3350821),(764,262460819745340580137078677510),(767,16980091054),(768,1819512527466643500),(769,1842030525603495980),(770,77077913376038260135559344),(771,37783101295547713162223652),(772,121504558489631),(773,1135030266232430748),(775,981902929958609095),(776,2064508),(778,3252551),(779,9408965510005369061569),(780,77380661402831324217827543),(781,14942340130748496445506),(782,14610298737421724516418),(783,16107044919),(786,8523395679932775022793),(787,70125999554385140944257157),(788,1966192),(789,563012082741321796),(790,9408979014206107541697),(791,2271899778577775274351287710793772),(792,77078356178959722744570049),(793,80273342496792),(795,69825498578975),(796,1135037413527888044),(797,572025878663045151),(800,900799097895395409),(801,626464763342037829934531534982),(802,609133602644441523639749345288),(803,1144036915261579422),(807,9335137996365679403184),(808,869247510479314967),(809,69827377856572),(812,67),(813,192),(821,38387896309805347112812623),(825,106109314777116),(828,9445872513900143394990),(829,8449599695888791535749),(833,1148557009375371469),(834,4612194982366664163396),(837,1572888),(838,9445881522749001416924),(840,9408979023553701331164),(841,968389928965824646),(843,1572919),(845,8560262142083443261509),(847,2080887),(848,1031442526463664276),(849,69827377872990),(850,69827377856604),(851,125906699059334),(852,314468810017930061362114166815),(853,126459138875416),(854,9445881522749269713084),(855,563003285440184340),(856,77380661434359820211380431),(857,572019281592836113),(858,2576175538225075449395465035399212),(859,8228216244057733849112),(860,4612194982366663901220),(861,117110606168211),(862,574474001738252496559116836999),(863,6936484734004196188233),(864,1148557008704381135),(865,6936444201607549853764),(866,609136625549358438073316745351),(868,9445872508951535780027),(869,77380144857964065217847501),(877,1080989269927731296),(881,44734867520723646128332885),(882,1139528367697559616),(886,5132046386948807711423298992128176),(889,9408812373322709434566),(892,138553766846531),(894,1031434828539830408),(895,9224480049372071608498),(896,131956697792617),(901,12617924741),(905,8191327264457341788307),(906,574474001996506921287833665669),(911,9335137992517187469517),(913,2393611567964845825527116802064406),(915,15235252388),(918,53),(923,15235055764),(927,990910129817288861),(928,1148538315999994054),(930,972894631594893445),(934,131956831232054),(935,4686022498755535159343),(936,140204712886465),(938,68727664771132),(939,4353900032388126875727),(940,69825297276990),(941,463922444504735766),(942,572025878662799391),(943,168),(944,125357748199478),(945,9445872512250003554472),(946,990910129817329821),(947,8117526774614171222150),(948,262473817100029646078455365636),(949,9335137974922853712048),(950,69827377725500),(952,125906699231380),(953,4353927054535982620742),(954,1148557008704340161),(955,2576168112700791985352942507532332),(956,972895731307806868),(957,77380587498748243787415740),(958,1139548159779504321),(959,8117526774614506840198),(960,118211795820677),(961,572025880072536158),(962,140754468692125),(963,117111344242822),(964,846766899094143000),(965,572025880072536126),(967,8191327264457543114887),(968,4686035998007800373303),(969,69827377872958),(970,106115355779241),(973,1153060608666992819),(974,1130473333377974334),(975,262470492037476332793191841836),(976,12617752723),(977,14295728275),(978,9445818439365111021737),(979,968384434159108228),(980,15033172023),(981,16577429668),(982,563005485268770889),(983,81922609086488),(984,1085493417432391828),(985,8560262140434176327816),(986,1139543210634780829),(987,131956697014296),(988,1134960438653132824),(989,17046683703),(990,572022030372397118),(991,1153060607593291924),(992,16577429652),(994,572024230469492798),(995,572025878663061589),(996,16979828883),(997,72846562326919316090921136),(998,1153060607593136300),(1000,16845668500),(1001,86867257270295),(1002,8892235973167320187016),(1003,8560320698775009566884),(1004,2271904730338006202848682145497134),(1005,887271254368264262),(1006,4686036001855554265096),(1007,14362001463),(1009,1130533264211607716),(1011,1835104),(1014,126459139653737),(1015,4686022498754260033567),(1016,1080989263283986486),(1017,62128917282889),(1018,9445818464106941382829),(1019,85767611662357),(1021,62128917299217),(1023,574473397570256365456716431445),(1024,633901471333153050184327233708),(1026,1040457422299799716),(1027,1026930671908069430),(1028,81919790981188),(1031,126455716831366),(1032,9445818464106941358256),(1033,633902378470248625024578281678),(1034,563000536661000252),(1035,797199263834374224),(1036,53332622876701),(1037,702614874425565238),(1039,8560320698775009263749),(1040,348489191426497603892315798599155198771376),(1041,563017031214735452),(1042,702630267588354072),(1046,4169432575156477435921),(1048,9408852905719624155286),(1051,9076770979995400183955),(1052,3837377677628094578708),(1053,1026935627428962436),(1054,508967238280806473),(1059,1031444175731146949),(1060,16913301621),(1061,572025877991710751),(1062,77380144799411771899838671),(1064,4169432575156343218193),(1065,1148557008569901247),(1066,74357498236005668642668679),(1067,68725987065885),(1068,76473782476078181724102791),(1069,69827377741886),(1072,335896),(1073,41),(1074,1139531116745236676),(1075,9445872513900143747260),(1076,463918595878494230),(1077,9076843046387410083975),(1079,572025879736934494),(1083,77380144857962415681773744),(1085,9408852906269715513494),(1086,508966136420106257),(1088,77380144857964064949264560),(1090,9408852906269715611798),(1091,572019282331623472),(1092,56631627399206),(1095,9445881522749001294014),(1099,9445818447610508075117),(1101,4353940568633399615526),(1102,9408924968811891458255),(1104,36558090403796683088152341383712677958),(1105,1076430138118160446),(1107,4612172464368527310884),(1109,4612140928723895689241),(1110,4169432588350818648072),(1111,62128917282893),(1119,106106496188432),(1120,69825498669085),(1121,69825498669141),(1127,572017632325591071),(1130,9408812373322977894601),(1131,1139528917520589001),(1134,86867257516055),(1135,1067415241476603984),(1136,4685981960860727042128),(1137,563012082607079492),(1138,68725986992208),(1139,572025879736918076),(1140,4169459613798484222000),(1142,563013731270221853),(1143,9408965508355497582782),(1144,4706083592785844875715963922743428),(1145,1148557009039663292),(1146,9445818463005818880111),(1147,5192893616968061177324143782051902),(1149,9445872508951536099516),(1150,468429892288651341),(1152,4353900032388327940143),(1156,1157493281471856694),(1157,990910129817288852),(1158,72846340826363998915141768),(1159,572024230804987983),(1160,4612172464368527114300),(1165,860257356004376670),(1167,572022031244574779),(1168,623989487689483388551901184148),(1169,572004986935042073),(1173,8560262138234951237713),(1174,68725987065941),(1176,1040453574143418569),(1177,68916741670855888258367620),(1178,121510263169159),(1181,8523395679932774531204),(1182,74357129233564152391516306),(1183,69825498677279),(1185,564566552341255224669725327508),(1186,122408425186410819356295234),(1189,53332622778385),(1192,1134960438653132854),(1199,633902378359595187678180262094),(1201,468427692862677060),(1202,1067478469435760772),(1205,572025878663061566),(1206,454914145603756037),(1207,1076486768202145926),(1208,53332488675359),(1212,9445872513900143747292),(1216,62128917299273),(1217,62128917282833),(1223,1139534415213011140),(1224,572019281593180191),(1225,103912372674652),(1230,9076770979996407218326),(1233,1376296),(1234,1148557007496159389),(1235,9076870068535266394247),(1240,4280153591239049781284),(1241,990910679573217413),(1243,9445881516150320775343),(1244,77380144799411771899830473),(1245,9408884439714182586569),(1247,9445881521099398504670),(1248,8781695141208057897161),(1254,8707908163812835532964),(1255,972894631594926228),(1258,8191327264457945768071),(1259,74357461301979076927676551),(1260,9335137996365948010660),(1262,1130525566757953671),(1264,572025879736934462),(1268,8781695141207319584934),(1269,1135039063399170237),(1271,77380661380308926490812592),(1274,67405584369311056089612424),(1275,4990042282019735149658621567631494),(1279,586853704731496090487578239174),(1283,125359158239381),(1285,2576128490155799620174094440783916),(1286,119860593524760),(1288,131956831232073),(1294,4612194982366664163364),(1297,1004372544080191591),(1299,68725986951197),(1300,563003284634443793),(1305,9445881518899099844731),(1307,77380144799411771899814089),(1308,9408884439712303276198),(1309,1753207),(1312,508963937866604583),(1314,999917878961823879),(1315,999917878961578119),(1316,6510329933),(1318,1139532215585316888),(1324,1035941177416278183),(1330,508967238012370989),(1332,37783433390990833404936269),(1333,887266307572621385),(1336,4353900032388126728239),(1339,8117436656437839708212),(1343,508966138500735047),(1348,1085497268072390852),(1349,9445881518900173848699),(1350,106109314777112),(1357,69823436013043914066395305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2724838,get4 s2724838 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2724838 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa341a483130125 0x86414e82a30436 0xac411c859d0916 0x98c18784068127) (w 0x8f42a587448433 0x8e410c809284c7 0x198a049c48b04c6 0xba410cc4370832)) (q (w 0xaa4203838905ae 0xd242ce848b04c6 0xa36049832f0472 0xa3419385170255) (w 0xaa420380330076 0x122c049859d04c6 0x14410c428d8472 0xe2416b828d0526))) (q (q (w 0x101c174832f0692 0x167413180930552 0x1542049c2390916 0x1440ec4219831a) (w 0x6b434b87b10dfa 0x111a131c75f0472 0x154c2cb428d857a 0x60408a821c853b)) (q (w 0xd140e587d70122 0x1cc14f81010f62 0x24c2458239086e 0x17fa049c2630caa) (w 0xc220e5c5a308ee 0x244074404f809e 0xa8210ec6a10f02 0x5b4212426387aa)))) (q (q (q (w 0x8ce2c182328543 0x20f2016c02d0bf1 0xbb428442a985f6 0x55c520829a8563) (w 0x35a0abc4d30ad6 0x151c1b2842508aa 0x66e404819a81af 0x134c29a8a230a5d)) (q (w 0x14cc21985ac8537 0xb3c13e42bd8af6 0x2415042818502 0x261ba83f30b9e) (w 0xeac11382cd0321 0x642150c3890772 0x35406d83b909e6 0x136a004c01f0012))) (q (q (w 0x6c330406380c6 0x283206ac0630cbe 0x2418984fb0bea 0x17741ba83f301be) (w 0x260d6867101aa 0x28341dc812f0849 0x17741ba80df06da 0x20dc385810c825f)) (q (w 0xd8c1b087bf0a92 0xdd42ee841b083e 0x1ac08642cd8706 0xee40a4870b032e) (w 0xe0c09782cd084a 0x134c072864d03e2 0x37c004862902da 0x4362ee80d506ea))))) (q (q (q (q (w 0x17c2bf853b13fd 0x4f41c1855f0922 0x1fc18985dd0ebe 0x7c2d88449021a) (w 0x2600480d506ea 0x1d7a02fc3830b5d 0xee402f82c71536 0x9940418a0d061a)) (q (w 0x37c07280090cce 0x6b42ee80d506ea 0x17e100820c8013 0x2202002c00503b5) (w 0x1fb4380822909d2 0x6c3ef407f88c2 0xccc10b408380d2 0x14741b881210662))) (q (q (w 0x14f42a38083131e 0x177403483b501b2 0x150406b40698706 0x20e2a3853d07e2) (w 0x6b403387ef0c99 0xb0c21283cb0ad2 0x15ec2c980e50322 0xe0c2ee85af01b2)) (q (w 0x2406c8083034a 0x106c041c5dd01be 0x3405885be81ab 0x65a003c00b000e) (w 0x360c6800b8706 0xda429e88670ec5 0x6b406440d78706 0x61429184610aae)))) (q (q (q (w 0x219c2d484a901ae 0x1ac1b480250a7a 0xe0c19a8541001a 0x354003830b00d2) (w 0x2406f80830772 0xc540cb400d8bba 0x3404e82a304da 0xeec03483390706)) (q (w 0x20c1dc80d5000e 0x3600485dd01be 0x3fc2868169081d 0x148425d84950f4a) (w 0x94135813d0a46 0x34001800506ce 0x2406a80070616 0xee42ee80df0706))) (q (q (w 0x1fa003c0e50106 0xcf2006c46108de 0x9dc33380770536 0x1afc33280a10ee2) (w 0x6b432e866d00ce 0x6443af8557001a 0x20c1c483b9000e 0xe0c2ee859301be)) (q (w 0x2403481a50672 0x197421c8664800f 0x4ac23081ad0aae 0x1f3402b80f70bce) (w 0x63c38581950f2a 0x2d42a4858b0952 0x1efc06c85af09f2 0x177407580ed0842)))))) (q (q (q (q (q (w 0x2403483390706 0x13441734007800e 0x18c003875e8013 0x6a4372400780d2) (w 0x16ac0908244801b 0x1972012c3b50ef6 0x1932031c66508ea 0x254436740698eba)) (q (w 0xf4c2f0868880ff 0x28640d86ce8107 0x32626b85350539 0x1b4c367806f0da1) (w 0x35e132809a81ab 0xa0c086c0070da1 0x4be28a81d48243 0x672096c12d1345))) (q (q (w 0xb2c479413d83a6 0x65a0a4c3830ea2 0x4044d1418f8a9a 0x7560c68198834b) (w 0x76e2b485650dad 0x65a100c63b0d1d 0x14441a742178a92 0x2282114ca1d0712)) (q (w 0x268a122c3e305a2 0x1f544d141298252 0x9cc2a2861684d7 0x6dc48f42778802) (w 0xa0e2758484836f 0xcb446b86430c1d 0x7a43a7429b84ce 0xa8e25888e083d3)))) (q (q (q (w 0x1ab2166c1b30d15 0x81c36842cf8b0e 0xfec2008190840f 0xb9e53b807285a3) (w 0x532176c5630e5a 0x22b429a8043008e 0x53623c8557067e 0x404083827b092d)) (q (w 0x87c40387e3087e 0x4062d685470a8a 0x134c21b82570dad 0x201c08084a90552) (w 0x1b4413c8505043e 0x4061c48479002a 0x10c023896300f1 0x2ec08088ad029a))) (q (q (w 0x77417386370d1e 0xe2c03f82ed0e5a 0xe240508397072a 0x1b6432c837d0fe6) (w 0x1b4417d82790822 0x10e3678479002a 0x2752023c4911345 0x118c12a40798806)) (q (w 0x4062bb86188177 0x170a0a6c5750d61 0x7f40bd41dd8aee 0x7f6496832282f7) (w 0x141a12ac5870c61 0x138c19142578ada 0x97624d825c84f7 0x1bb2154c4990971))))) (q (q (q (q (w 0x15541e642e7803e 0xc2624d87d885db 0x8ba186c4990c5d 0x158c0ac420f841e) (w 0x3e623280f882b3 0x72a117c55d0bd9 0x149c15e41cb8b4a 0xa0623a8280857b)) (q (w 0x15240a381bf042d 0x5f60be89a2828f 0x268a0bfc17f1345 0x5dc4d140fb81f6) (w 0x60e0c189a282ef 0x268a0c2c1851345 0x120c4d141bf891a 0xc5624789a2861f))) (q (q (w 0x268a193c4871345 0x5e44d1432f8912 0x48e09189a282f3 0x268a02ac0551345) (w 0x1444d1404d809a 0x3fe07f89a280a3 0x268a08ac1151345 0x4644d14117822e)) (q (w 0x3f607e89a28233 0x268a081c1031345 0x49c4d1405380a6 0x49609289a2824f) (w 0x30a095c12b1345 0x156409840c388ce 0x9162b382448263 0x110a19fc38d07a1)))) (q (q (q (w 0x1544864345834a 0x6fc1a2434f808e 0xca42f5863486c3 0xcac127815d01f2) (w 0x5fc0bc813681f3 0xcae19684f082f3 0x4f2158c4d50561 0x6b406a413d812e)) (q (w 0x19bc00d865e86c7 0xea41d98a0c86d3 0xdb61d4819086d7 0xb7c362801d01d1) (w 0x146c240842908b6 0x25200ec2650af2 0xebc05e40958a7e 0x2f618280950e82))) (q (q (w 0xb7e13481190811 0x207a170c2e11339 0x40e18784290206 0xb82120c2410ef1) (w 0xcc4ce42e1865a 0x203c0944387805e 0x5fc096438b825a 0x12c4159829c872b)) (q (w 0x1e0c53884308567 0x109c26f85b50ee6 0x5921d7c57d0ad6 0xb3c2d385ff0582) (w 0x7e20b2c5870982 0x3ec0ca42c181f6 0x84c2a481d10777 0x15dc27684010266))))))) (q (q (q (q (q (q (w 0x834160819c878f 0xd0c1c381248793 0x3a42d58679022a 0x65404c85490316) (w 0xe0c35d87ab033a 0x45c0f343cd830a 0xe0c2d441e7864e 0x6d42a783ba87a3)) (q (w 0x15dc447835d03f2 0x5341e1435d8706 0xee41d581908777 0xee61f8884c8757) (w 0xf0e37780070da9 0x1b32014c5390051 0x1c36743d3800e 0x23ec4ec43e18dd2))) (q (q (w 0x72e0df81a50396 0xa619e8029044d 0x6fc25f817f0a49 0xfcc24f89f682ff) (w 0x6bc07c42278aee 0x12c11180a704fe 0x12e213846d049e 0x58a053c47f0d95)) (q (w 0x3e627386050fea 0x4ca0b1c01900ad 0xb8c3c384a1028e 0xdc408d8227093e) (w 0x4ce1f98577065a 0x1e1c1a589cf06d9 0x6be08a8056828f 0x1294408830b0321)))) (q (q (q (w 0x139c0a88327030a 0xafe15f81908447 0x3f626380fd0881 0x5160a2814b0259) (w 0x1b3436e80430ca9 0x33438640438da6 0x1b3c00a86d0819b 0x4ac0d284928297)) (q (w 0x25bc1b242e3824a 0x17142e3854713ba 0x5940c8433d8aee 0x17342bb84fb03ba) (w 0xac42ca852882cb 0x1972126c565049a 0xeac34642b1835a 0xdb605084188697))) (q (q (w 0x16c439681ad00cd 0x5241ae819087c7 0xf8c021435d8ba2 0x1fcc33643ef8cb6) (w 0xac43d48397035a 0x1b7a158c3ef0086 0x1b320b2c3e302ca 0x5fc36a43e3835a)) (q (w 0xf2c174833d03f2 0x1eb42ea892d11ca 0x6fc0d282be82ff 0x17540c28665078e) (w 0x5fc3d681ad03ba 0x196c158837d02ca 0x5fe1f1865c82cb 0xf0a0b2c7e702ca))))) (q (q (q (q (w 0xa1c42983830186 0x80c36f86d70b0e 0x93401440c38bae 0x12421a83a3016e) (w 0x1b7431f86770fee 0x1b5c32a85650aae 0x1b6407680c301d6 0x1c2f2402989ee)) (q (w 0x2c422988308187 0x63405a80230b82 0x1c9c0ce85490a9e 0x7761f98577032a) (w 0x7442cd81f91465 0x1524036424d8382 0x694126819503ba 0x192c05283a30cca))) (q (q (w 0x3ac2ab866d0cce 0xfcc2eb80290186 0x6b432d81650aee 0x5fc32d81650052) (w 0x5a40b181248053 0x3b410683c9016a 0x175c07581d101f6 0xa4109865b030a)) (q (w 0x3bc32d816507e6 0xc7c0d680aa8053 0x3bc01484db002a 0x1b617783da8053) (w 0x16ca052c0fb0729 0x109c47180170222 0x12ac41182110b02 0x1dc23e40ab8c0e)))) (q (q (q (w 0x30e06d8028816b 0x110410f854d0335 0x133206dc4a9088e 0x110411b828b028a) (w 0x58e0d28315068a 0xa32030c06104b5 0x1ba20b2c815043e 0xec1c541698352)) (q (w 0xb3c0c8403b8252 0x5fe2e8862d0202 0x10fa0cdc74d0295 0x1bc26d41dd862a) (w 0x5fe1c1817e8423 0x8dc3d388d50de5 0xd1411e81630a9e 0x74c39387a1032a))) (q (q (w 0x4b2109c1a5062a 0x18fa02ac18300aa 0x20c1ad8983035a 0x36e0e080da8107) (w 0x1cac1d1843508d6 0x20c340866300fa 0x6940bf821300aa 0x196c0148629062a)) (q (w 0x40406783c480fb 0x17440a48751025e 0xe5c05540838aee 0x195433386690cca) (w 0x1aba055c55700ce 0xa74371853500ee 0x33e1cb87f10daa 0x16c405580e3035a)))))) (q (q (q (q (q (w 0x1f9c32d872d0c52 0x18432d807d0106 0x1cec3b9873280c3 0x8142e384d1049a) (w 0x7740388379042e 0xb2c16282490162 0x26c44281db0712 0x151c4ee8191084a)) (q (w 0x15bc051816d0a8a 0xdd406180e50202 0x1842eb80eb07e6 0x196c2ab80290aee) (w 0x61c00a87de80c3 0x22ba030c0610336 0x18407740718736 0x49c028811e80c3))) (q (q (w 0x614023817b025a 0x17540c2820d0582 0xc5c1ff80f080fb 0x204429188770322) (w 0x6ec27789b71002 0xe0c2ea89ef0302 0x1f4041c1d103a6 0x196c0308047030a)) (q (w 0x1af410d40298052 0x35c43d8627066a 0x1861ba82c904ca 0x3e413983110321) (w 0x174c1f989bf0a8a 0x214332407d82a2 0xf12042c65d0cda 0x1dd416783fb0762)))) (q (q (q (w 0x17440a682b904aa 0x53c13b81908137 0x182051c4e70baa 0x11e432e4061865e) (w 0x27ac0ce40ab8cda 0x11042218023058e 0x2c6214830f034a 0x110c254821f0191)) (q (w 0x14c07440c38882 0xbd40a5405380a2 0x12ac05a83c08193 0x178c0ce40b5872e) (w 0x11042218023058e 0x35e214830f034a 0xfbc06b81ad0109 0x216014865b0086))) (q (q (w 0x19c014809b01c5 0x26e39685b10cb6 0x24d427a806b0809 0x524097814d0322) (w 0x16c436f8a770ba2 0x19c04d81ad0aea 0xa4132872d0b62 0x1bca035c65b010a)) (q (w 0x110c0b189bb058e 0xcbc21481a50882 0xbd4067409b84ca 0x4060d68664819f) (w 0x164c04d80cf016a 0xa4042862900d6 0xc9c40880a280d7 0x26e0c285d509ce))))) (q (q (q (q (w 0x196c04d806b0fcd 0x6b4103406b8052 0x28e2d8861100ce 0x4140a2818d00a5) (w 0x110422182c7099a 0x33e1978429034a 0x2d406781010191 0x21431480a30b26)) (q (w 0x1ac014872d0cb6 0x1b6c06780d6810b 0x21438e838f002a 0x56035865b0052) (w 0x129430882e911c9 0x61419387e70a2a 0xa42ba865b002a 0x1ae16686f6802b))) (q (q (w 0x15d42e786c10695 0x54035808587e6 0x184058406b8052 0x28e0148015010a) (w 0x17c400082810bd1 0xc94117801301e6 0xe8432a8911038a 0x1fc436a839103c2)) (q (w 0x1b7436388070d9a 0x18438086d90cb2 0xa400a872d0146 0x2c4014400180d6) (w 0x11cc0d486f48027 0x28c0d486e68147 0x4009806107d2 0xa4030808500d6)))) (q (q (q (w 0x9bc1154001802a 0x5403780010027 0x1f403780128003 0x540148001064e) (w 0x4e07180668003 0x1b3433b88ab0da9 0x11cc32e406b8caa 0x1ac0d6866d0cca)) (q (w 0x18404280d70026 0x175c07582110446 0x16c439680150002 0xb1c4f540018052) (w 0x218c00080ee8027 0x5604686a68003 0x52014c18b0b21 0x5042cb401583a6))) (q (q (w 0x29c0c840618eaa 0x1ae27385d302a2 0x235c168829b06c9 0x2161b9832d0aee) (w 0x1e9c0748051051d 0xd242ce83bf06aa 0x8d41b9832d0f02 0xeb40c840a38322)) (q (w 0x15dc34184fb0d22 0x296401b836e814f 0x3262e88812816b 0x5f40bb81f9094d) (w 0x296401982e2819f 0xbc171403384ea 0xce019836f016a 0x3dc0d286b90cc9)))))))) (q (q (q (q (q (q (q (w 0x6343d181990382 0x674105895e81df 0x3bc07480ff0fa2 0x15dc067803303b2) (w 0x19c27b8001065a 0x22080c66d0b62 0x5c40c188e9063a 0xdc01a802f05c6)) (q (w 0xcb42bb826d06de 0x1992004c4f70002 0x192c33d839f0782 0x3a407f813d0c16) (w 0x40400481d901de 0x197409f80010cc6 0x196c39680670cda 0x196c09984f70b62))) (q (q (w 0x3be0d8802f8002 0x38a080c073005d 0x32601781010192 0x5fc1ae8343025d) (w 0x42d886df14ee 0x32415281ad0aee 0x32608080ef005e 0x1dfc077c1ad0ced)) (q (w 0x15dc0678033020b 0xe240808001065a 0xce0178419073e 0xe7c01980090209) (w 0xbc19684190712 0xbec00081010266 0x7e447740098192 0xbc004849c8067)))) (q (q (q (w 0x2600081010266 0x24064c1ad0db9 0x2601783e3005e 0x1e9c2c6842b0431) (w 0xd943c080a3043a 0xdcc18280850072 0xcb42bb8009003e 0x17441dd40098002)) (q (w 0x242c2888664805f 0x25c1df80f7034a 0x192a042c66d027a 0x19c33682fb144e) (w 0x24c4396865d0b62 0x172a051c0010012 0x3ec10b84f303f2 0x4f40e98097010a))) (q (q (w 0x1a2c03386630146 0x400485770b62 0x21603980678e5a 0x185439f82590fb5) (w 0xe241cf861d0cee 0xcfc03687f300e2 0xbec1a986d90cb2 0x1b60008449004e)) (q (w 0xe241cf877f0ced 0x1a3c17d806d0832 0xcb436686d30dbe 0x9c419d406d8002) (w 0x3ec0cb818f0232 0x74c04b83bf0efe 0xca051c32d027a 0x28c07d821709e6))))) (q (q (q (q (w 0x409e81d3012e 0x6b403640338012 0x2401780671262 0x19c06480850002) (w 0x28e53583ea80db 0xdfc1c4839d1216 0x1a242cf89810832 0x42d883530e86)) (q (w 0x3a064c2fb0cb2 0x1064038837f0146 0x32406682fb1302 0x196449885b106a6) (w 0x275c0688033005e 0x15dc000832d0012 0x1c44513867c801f 0xbc498800f0c82))) (q (q (w 0x2407080330002 0x2140368067093a 0x1d1c5148686801f 0x3c32487290e1e) (w 0xbc019806d01c2 0x40048931010a 0x46c2a08146801f 0xcb42bb8371093e)) (q (w 0xce08c8854805f 0x163437f818d01d2 0x10a41398443108e 0x11843808103034a) (w 0x24498802f001e 0x26000832d0aee 0x2f43d3808f0c1d 0x3e1828373012a)))) (q (q (q (w 0xa140c683371241 0x10ac3d38787001e 0x24c3c0803906ca 0x29c196857706e6) (w 0x13b405a8124801f 0x152407485c1009a 0x4f40ca80f10132 0x74407d87a30792)) (q (w 0x196c0c285d50b76 0x24007832d0aee 0x744106400f8002 0x6142ea85bb03fe) (w 0x242bb800f0cb6 0x2404d868a801f 0x24007809b00e6 0xbe193807c801f))) (q (q (w 0xedc1e387870b1d 0x89c276889d0b82 0xdc424f811b005e 0x2400785d3003e) (w 0x26000832d0aee 0x2600481b510c2 0xfec0c881490cb5 0x3e30880090802)) (q (w 0x192c4a580e70c79 0xbf41cf88bf035a 0x3c1e58417082a 0x1f9a007c65b0012) (w 0x3e007800907e6 0x12f2017c3cb10ad 0x25c0ec87a706aa 0x8d44e7859d0692)))))) (q (q (q (q (q (w 0x19741b9878111ae 0xfcc000832d0aee 0x2420083fb0322 0x3e00783e3001e) (w 0xd543d384bd01d1 0x273c1a4859d012e 0xdcc3c088d7046a 0x41968577001e)) (q (w 0x10041fd819107e6 0x3e37080098012 0x1102026c5490b59 0xff40c84067861e) (w 0x37c1dc819080db 0x197a038c5d90e3e 0x15e44eb407d8f72 0xfb41f88246810b))) (q (q (w 0x256412865e811f 0x26e2b9811109c9 0x28e19a80ad06dd 0x37c327860f05cd) (w 0xb4a053c3750bb2 0x99438a405b80b6 0x2d608c812a815b 0xfc404783b30321)) (q (w 0x251417b82a2811f 0x14ac09640bd879e 0x5c10740c9824e 0x19e2148066819b) (w 0x2e61ef80b90701 0x1332067c4f304c1 0x346096844102fa 0x237206fc0070de9)))) (q (q (q (w 0x67c4f0410181ca 0x416269857108a2 0x13e432804f0321 0x46e4bc854513b1) (w 0x1b5a05ec0bd10dd 0x434375411f8af2 0x4be1f08718821b 0xb6225802d0899)) (q (w 0xfe2086c10d0e41 0x19ba099c5d703fe 0x1b4209fc655000e 0xed4038400f801e) (w 0x81c36f407186e2 0x2514175861a828f 0x27a20a4c2f31182 0x43438e414b865e))) (q (q (w 0x53e0978716829b 0xcbc164816d0391 0x1b9c1e9870682a3 0x1bc00d812e82c7) (w 0x1b2097c38f029a 0x438d406d8806 0x5ee18a89cc82e3 0x1f2a0bfc6270635)) (q (w 0x7c3674187830a 0x994410419b8da2 0x1e438980e88363 0xef411d860f0806) (w 0xdcc1d3834d075a 0x9940bf41bb865a 0xfd41ba832f0592 0x716191836882ff))))) (q (q (q (q (w 0x7cc00e83350111 0x1bc200ec3750af2 0x3e44df40898352 0x23e1f6808e81f3) (w 0x1ac18583f701f1 0x4370406b8ba6 0x72649f868e81f3 0x4da0ddc8d70375)) (q (w 0x79c1b088470052 0x15e4214850b02b6 0x56e0ea80e88053 0x3443d1886b01d1) (w 0x40c1a282c713d6 0x15e4214830f00ce 0x1441494103834a 0x8741b9831504ce))) (q (q (w 0x176c1e641d58472 0x29940a4860083b7 0xbec269815702ea 0x786187803283bb) (w 0x63435d85a10dfd 0x7cc019838483e7 0x28442bc842900ce 0xce19681a508c2)) (q (w 0x1e20f9c177026d 0x26407483bd0686 0x77433341ff8122 0x42c32586690cb2) (w 0x19b432a80090ce2 0x19740d281db0066 0x1eac0ec81e103aa 0xe0c0d2819d0e4e)))) (q (q (q (w 0x1a2c09f866310c2 0x237c02641e18c22 0x8160d28383032a 0x8141c481ff0391) (w 0x674019801b001e 0x75436682fb0706 0xce0d281db0dba 0x134c36b830f134d)) (q (w 0x2164369803309a2 0x1b7404c854901d2 0x67439387ab032a 0x1cc1c181db0f46) (w 0x6d40d681a5001e 0xce308801b03c2 0xcc33081ad028d 0x902019c6110036))) (q (q (w 0x6fc08d41e18132 0x1b2208dc1a50bb2 0x3b40d741cf839e 0xa7c09380c9025a) (w 0x69401481bf030a 0x1e4432b41af83aa 0x816393844083ff 0xb5c1bb816d052d)) (q (w 0x1e220b6c239062a 0x178c06887ab10d6 0xc3c0338345058e 0xb5412242078852) (w 0x25c1c4838d0612 0x1174209864b0312 0xf544b5826304ae 0x62639685530afa))))))) (q (q (q (q (q (q (w 0x98c105c0dd0c95 0x846425864d0cb2 0xc3c03380130885 0x4e0d280330b26) (w 0x4540adc1d902b5 0x614064829f024e 0xa60d28029037e 0x18ca109c65903b9)) (q (w 0x90411f818d0666 0xdc419682ab0332 0x4940bb8180842f 0xe45238a450f56) (w 0x85c0ec808f0073 0x199c109866306e2 0xa433681030156 0x164c19681d50cba))) (q (q (w 0x4f432586690066 0xc40ad4029834a 0x61414f8127025a 0x81a047c1a5037e) (w 0x23c0d280330b26 0x5b4082865c82b7 0x199c12d82630cc6 0x1984047866d02b6)) (q (w 0x69409e864b0052 0x196401981ab0cb6 0x4160b6865c8053 0x2e619483930171) (w 0x25c4103c0e10c99 0x24330839f06b6 0xacc08942138c96 0xf9429a827f0022)))) (q (q (q (w 0x1d6c43480b904a2 0x3b4080864d088a 0x4140b6824f01ca 0x96c32582130cc6) (w 0x198409e866d0cce 0x240d2808f02b6 0x19a433881ab0cb6 0xcc19c842d0052)) (q (w 0x2440cc40118cb2 0xec1484029831a 0x21ac068403b8586 0xd141c282c70f56) (w 0x10a418780670026 0x69401480330b26 0x19e15a830c8027 0x289c46086a500c2))) (q (q (w 0x15f42a9890f073e 0x460d68010811f 0x1fcc04740d18caa 0xc4074408f873e) (w 0x4060968127053e 0xe2047c563011d 0x40c07486d709fe 0xdc40d781e10dba)) (q (w 0x754366808f0da6 0x10b400786d1065a 0x196401480330b26 0x23e0d2813d0cee) (w 0x14c0a2803b0999 0x8e418a817b100a 0xa401985930126 0x384347403b834a))))) (q (q (q (q (w 0xe7c51489710c7e 0x6fc0c281008127 0x18fa014c1a50052 0x93c416810181da) (w 0xa436e80130dae 0xec36680930da6 0x1cc09e8677011e 0x440da81a50066)) (q (w 0xa4144401381a2 0x4c0da80730076 0x1a92008c01101a2 0x195a009c16501b6) (w 0xc43c4402982ce 0x1db409681270382 0x19bc03e8657030a 0xa400881bf034a))) (q (q (w 0x433881a50022 0xa632a81ab0022 0x154008807d06b5 0xce33681a5062a) (w 0x3a409b81150251 0x62c07e823d00a6 0xe0c0ca8727031a 0xce0d283150066)) (q (w 0x1e43378a4d0099 0x74c00a80bd032a 0x180c30084a90c9a 0x233c0ba8a650c96) (w 0x134c0ee8157107a 0x2ac06b82fb0cce 0x694019837d0cba 0x19c432a84110cb2)))) (q (q (q (w 0xa433686690002 0x4411086570cc2 0x812014c6550356 0x6940968143028a) (w 0xee3e3865e8067 0x433881c50022 0x19a014c0290022 0x243c20a8419079e)) (q (w 0x19e0d68028809b 0x74c3d0850d01d1 0x1a940a0804c811f 0x1b7c03f857d0eda) (w 0x141434f8659085a 0x4403380010dc2 0x59c0da81a4809b 0xa403386c7009a))) (q (q (w 0x7ca026c2210022 0x1440c5812d0066 0x6940e98015032a 0xc041b68015862a) (w 0x69418a80550c7e 0x104402680430dba 0x4403382210d8e 0x8a014c029036a)) (q (w 0x1c9c096808f00a2 0x440e98185033a 0x3a2011c1bf034a 0x4432f4033817e) (w 0xeac18581ca809b 0x198c02ac5d90236 0x1cb407940678052 0x2ae3968130811f)))))) (q (q (q (q (q (w 0x19c39481a901bd 0x19e431866f0052 0x32404a89930bcd 0x177c0c28023024e) (w 0x433882210cae 0x6fc0d284490022 0x218c01480670cc6 0xa433140678cda)) (q (w 0x4742758136817b 0x73c04480110a16 0x12ec00385d90242 0xaa2044c66f0646) (w 0x1344157879303de 0x41c544811d0486 0x1a9406180610952 0x3ac325809511da))) (q (q (w 0x15f406581a90cae 0x1ac03786710cc2 0x156c333842908fe 0x134008842d0112) (w 0x6b433680bd00ce 0x3240b5812680c3 0x1952033c185030e 0x1ae101807300c2)) (q (w 0x64189831900ad 0x1ffc214873700ce 0x19dc2be80310746 0x8c36f812d024e) (w 0x6940df8055030a 0x1b4c36e806b0d8e 0x4403086cf0052 0x74c0cb401990c6)))) (q (q (q (w 0x18400c80f88047 0x8f404e40198022 0xc60088015062a 0x1a2a02ac1ad0179) (w 0x15e02a866f000e 0x195c4f081f11519 0x15c0148667054e 0x7405840618032)) (q (w 0x4402b859300c2 0x1542d880190a0a 0xe8c009401d835a 0x76431801c8027) (w 0x13202bc1630e21 0x1540d687df00de 0x43dd401d803a 0x195400ec011003a))) (q (q (w 0x1c9c0c68030809b 0x1b7c1c1819d032a 0x1b3c00a86770026 0xc540d28011003a) (w 0x1341a9800f00e6 0x3ac3694013803a 0x5600e86c70052 0x29a421a81c70d51)) (q (w 0x155c2be89e110de 0x94c225403189a6 0x1df41c482a10a52 0x1b7c1c181950a92) (w 0x5433b87f70062 0x1b1c06b86d709a6 0x1b4c36c86590366 0xa242ab81a50052))))) (q (q (q (q (w 0x1a7c36780190a0a 0x7436680110002 0x97c0d9804c802b 0x3c00980150d1e) (w 0xd4c014801d0da6 0x7406a8863009a 0x19ba008c0110052 0x7b448f40138c76)) (q (w 0xdcc3c780e8802b 0x1e435b40198f02 0x235c04881d90032 0x6200ec1bb06e6) (w 0x6ec46b809100da 0x24404c80e88053 0x1361ec82f08063 0x1a202ac0470cd9))) (q (q (w 0x42c32a866f01ba 0x16b42ed84ca80c3 0x19e008838301b2 0x19c1a389f50779) (w 0x75c3e087ab01f6 0x1e9c029899d06ce 0x1a63c083830f46 0x4dc172817702dd)) (q (w 0x16242c589dd0816 0x3ec092406b80ce 0x1e74033406d82fa 0x19341ee85630712) (w 0x13c078406780da 0xcb449e87c1068e 0xe0c3d1878101d2 0x48c0ef404f8052)))) (q (q (q (w 0x281c005819d0316 0xb741728295051e 0xa403583bd009e 0xdc03680350f4e) (w 0x14c3c080e900d2 0x2e00883830f46 0x1a401b80670829 0xdcc46b805301d2)) (q (w 0xf741c187a30f02 0xd6326865503e2 0x24fc2bd838901b1 0x260433685db0b6e) (w 0xf740f880350cba 0xd632a85630c9a 0x252c027c0e10c79 0xe0c0c2876a80cf))) (q (q (w 0x1ac07d81f680d7 0x3fc0ce406d83b6 0x764044c0e900df 0x21433340958f46) (w 0x19b403381dd0796 0x7403680630cba 0xe0c04a8655006a 0xcb433486590cde)) (q (w 0x7600880610c96 0x64443780550f65 0x1e41e583fd0cce 0x14c3d38019015e) (w 0x1e0419687a3012a 0x14408a826a8033 0xdcc4c98018806b 0x13a00cc64b073e))))))))) (q (q (q (q (q (q (q (w 0x193400c865d1452 0x192c00e839f127e 0x17200cc65f00c2 0x8543fd835902c2) (w 0x19dc1ee80d30b72 0x18a40d686d90d1e 0x27c01b81e304d6 0x3a4034800b004e)) (q (w 0x1e041b988d700a6 0x1e8c08586590b62 0x15ec06c400b8706 0x24fc0f183890b6e) (w 0x264436e890900d6 0x6b434786cd07ba 0x158c10180e30016 0x1d406089208017))) (q (q (w 0x32200ec18d0122 0xde0fd81f701f6 0x109c20682d90465 0x264037404f8ac6) (w 0x6b400c405581d2 0x134c07a405d8cb6 0x9c04286d702ae 0x1d9a030c0110daa)) (q (w 0x17ec03080e90132 0xf2c20c83890292 0x1d8436e898105f6 0x1b43d186770d9a) (w 0x1b7c1c1810b0052 0x1964005805d0db2 0x4432d8019065a 0xa604680888017)))) (q (q (q (w 0x196c00c800b0189 0x17630487648017 0x1b34073894b0c7d 0x1a3c33b83dd00ba) (w 0x6b40e4405d835a 0x22202ec05d073e 0x37407740618f46 0xbc3c7406780ba)) (q (w 0xbc00e80e8805f 0xcb42c9878106e6 0xbe070863e803b 0x6b400e86cd1452) (w 0x31402e80dd00ce 0x2e32d80190016 0x15200cc0970045 0x2c3f3401d8f46))) (q (q (w 0x52c333400b90c6 0x1344135866d09a6 0x13740f588888047 0x27043d7818e80ab) (w 0x1543338119065e 0x8c08781a30152 0x1d6426885330576 0x233c3de85b70a62)) (q (w 0x19a433286590ac6 0x74c13c81f107ba 0x2832011c0110c96 0x176c3da81090f0a) (w 0x8c3db86ab030a 0x4432587c900a6 0x4e1ee88190026 0x16dc36183890579))))) (q (q (q (q (w 0x18ec112866f0706 0x7c400980630cba 0x44332856307ba 0xba40dc878a8027) (w 0x18f402684191416 0xebc3338265069e 0x61402384a91186 0x22c3368597043e)) (q (w 0x5640e381c3096a 0x19642ab85630eda 0x192c2be86690cca 0x46413540238022) (w 0xcc09b404d80a2 0x63c07d80ff03ce 0xa0a019c579033a 0x10bc1a04055822e))) (q (q (w 0x155c332857d00ee 0x1540c080330022 0x8c3db86ab009a 0xce4337807d01ba) (w 0x11c01b40238022 0xaa019c18500d6 0x260c0ba809b0eae 0x19b426981110272)) (q (w 0x37432583990066 0x80c3328667084e 0x9e4009864d0cd2 0x292015c0110ac6) (w 0x1340fb80fb0f12 0xce197838300d6 0x46426888170255 0xd6a01bc32f05be)))) (q (q (q (w 0x374325839901c2 0x193401580330cda 0xcc355402b8026 0x1934011802b0f6e) (w 0x4432d800b0026 0x1b0c1cc820a8047 0x8943d6866f0706 0x193401180630cba)) (q (w 0x196c00586650026 0x14401b40138022 0xae15e891a8047 0x3ec261879b0329) (w 0xe0c2ed806b03ee 0x4e0d680128067 0x23c201bc2010dbd 0x183c0c880ff060e))) (q (q (w 0x11c3da8785025a 0x1f2402981850bb6 0xcbc05a40558022 0x13c31f86d70306) (w 0xbd40138a490d66 0x14c02a86dd0052 0x19641c186d904f2 0x443e483dd0daa)) (q (w 0x1ac1c4802a804f 0x201c3b08043082a 0x1b541c183390ac6 0x28420a40298022) (w 0x1a3c1ee8029004e 0x1912013c339006e 0x1da419082650082 0x25b41a886d7023e)))))) (q (q (q (q (q (w 0x70c47e8303075e 0xf2c1e783d9038e 0x196440c84350832 0xa600886cd0daa) (w 0x14c07480ff0259 0x99402683cb0146 0xa429b84150af2 0x1b342828185008e)) (q (w 0x4432a86d50f5a 0xa40ac86dc8053 0x1fc06e87f70cee 0x1b5432c83390dbe) (w 0x260c01740298022 0xcc36e80dd0142 0x4c36c80270052 0x2e32d800b0672))) (q (q (w 0x218c00586d30f52 0x2c36887df0017 0x62c01a81368017 0x74c00c806101f6) (w 0x32009c097027a 0x19bc00d800b06a6 0x6b400581ff0016 0x34104800a801b)) (q (w 0xbb435a8414804f 0x109c42d86a303ca 0x1b52014c3d508ca 0x147c3bb402b8022) (w 0x196436386d50052 0x442be83d50ada 0x9e013800b001a 0xa6005801b0cdd)))) (q (q (q (w 0x1842017c01b0ded 0x192a019c00b0036 0x216a01ac01304c6 0x197403181890342) (w 0x80c1ea866d006a 0x24ca01ac0110cb2 0x6b401a40378a9e 0xd601380330016)) (q (w 0x4c32c82630ced 0x3fc01b40418c52 0x4409e80970032 0x1b340498676806f) (w 0xdc013800b0087 0xd4c01a804106f6 0x9e019800b004e 0x6d401340358356))) (q (q (w 0x712013c0350caa 0xd60058323018a 0x7f43674041804e 0x10401d81ad07aa) (w 0xa2013c00b004e 0x5a4005802f034e 0xd4c0a3800b0646 0x147c36340298016)) (q (w 0x117c2c284130f3e 0x1a8c0af849b11ce 0x15b4238866b10b6 0x156432c857d07aa) (w 0x9c005802b0956 0x248a006c00d0052 0x1e7c0fa82ed0a72 0x239c22f85850826))))) (q (q (q (q (w 0x216c351815f0936 0x15b437c84710cd6 0x15642be859307aa 0xa601580110956) (w 0x6b4015c2110ca9 0xa4006800b0066 0x34013800b0056 0xae01a800d8066)) (q (w 0x44332827b0cbd 0xbc0d68028805f 0x2c013800d0056 0x2c36987a90017) (w 0x11c02d89b88017 0x1c42ec83750626 0xeac09a400d8022 0x29c006817907e2))) (q (q (w 0x6b40088664801b 0x61a013c0110daa 0x17a014c313008e 0x1764006402b83a2) (w 0x1b7c1c181bc801b 0xea44a1402f8d8e 0xc6c2a080311366 0xdc419683f5010a)) (q (w 0x11c00640318022 0x24ec5238692801b 0x225c2cb40338c4a 0x196a01ac57d0b6a) (w 0x195a01dc00b01d6 0x1e005866f000e 0x20ec4b285030a41 0xdc42d8832b0772)))) (q (q (q (w 0x106008800b003e 0x10431c842311ed 0x177c43181850892 0x10600880030016) (w 0xc9c08c83870255 0x83402086670af2 0x1a2c0c285df012a 0x136005837110c6)) (q (w 0x3a40c984d90071 0x116419688631266 0x44005801f06e2 0x26415582e08073) (w 0xe4001800501fe 0xdc432688630892 0x12ba001c00b003e 0x6040018667064e))) (q (q (w 0x7c42be8593009a 0x218c0c2802b0c9a 0x16c4345800b0bbe 0x228c01440038022) (w 0xc32f85130cba 0x1a2c326864b03e2 0x2c43180070afa 0xec11885630caa)) (q (w 0x92420e4003804e 0x9f404f83210f56 0x20e405b843d01ee 0x3b4040863f0092) (w 0x3436683830d9e 0x218c01386df005e 0x1cc0d681b30016 0xf2c08f893c800b))))))) (q (q (q (q (q (q (w 0x8340f1885b0082 0x6140158563003a 0x164c2d885df10c6 0x2c1b8832d0afa) (w 0x7b447a891e800f 0xcac010879f1076 0xe241c984a9096e 0x6043b6865302a6)) (q (w 0x1643ee80070382 0x1164076863f0092 0x66c36786cd06e2 0x196436c80270ac6) (w 0x218c03981850bbe 0x6b434780050016 0x78c01a40078022 0x1b340e08313041a))) (q (q (w 0x1c1d18513086a 0x19dc2ef8185000a 0x158c005886300e6 0xc0d680270aaa) (w 0x39432d40038076 0xe26d80030016 0x177c0c282650399 0x1aac00f83750626)) (q (w 0x1184431865d0d16 0x1623a800b0022 0x177c0c281b10a6d 0x7c1ba831300e6) (w 0x11d400281ad0d9a 0x11840058863004e 0x18a426d80110006 0x1609786108007)))) (q (q (q (w 0x28da003c3530822 0x149431c84cf0c8e 0x2c2d88313008e 0x3940c2802b0022) (w 0x3600585b10bbe 0x196c072884b0c99 0x2c00386550016 0x1b5c1938800803f)) (q (w 0xf9c351875b09a2 0x1f4c347802b0d9a 0x177c0728185001a 0xd4c2d881ad00e6) (w 0x442c9800b10c6 0x88400f800b000e 0x104400f83630006 0x884005800306a6))) (q (q (w 0xc36e861f0007 0x441e187328007 0x66c1b88024801b 0xe0c0868411029e) (w 0x4436386df0bba 0x961568002803f 0x20dc1f8818f00f5 0x54405680530066)) (q (w 0x15e4197817f04ca 0xdd400185050b62 0xb6c36740298016 0x1b340ac867708e6) (w 0xbe26c864c8057 0x15ec44384a907a1 0x5401681e902aa 0x134c21380250272))))) (q (q (q (q (w 0xc23885630822 0x40200ac00b0bba 0xa402b880710a2 0xe0c34780150dae) (w 0x104436f801f01ca 0x34001847110c6 0x4fc0d686d90442 0x36008865b0016)) (q (w 0xc269819f1135 0x342b1857d0f8a 0x6dc1d740158006 0x29a417688e70722) (w 0x12ac2a985630afa 0x109c001846909a6 0xb6c0ac8676803f 0x5436c801f0d9e))) (q (q (w 0x1964001800d0016 0x13640194015804e 0xcbc0a8864d015a 0x2c431837502fe) (w 0xbc49e401f801a 0xcb41b884590062 0x442bc800d0016 0x94239865e804b)) (q (w 0x6b4333801f0cba 0xc0138015001a 0x74c21a8676803f 0x218c014819b0382) (w 0x195432d800d0016 0xac00a801f0dae 0x1964013801f0db2 0x136c001800d0016)))) (q (q (q (w 0x2c0d48006801b 0x341a98147001a 0x212c3398656802b 0x1044334865502b2) (w 0x196400a800d0016 0x3ac33b400d8006 0x2c0d6807302b2 0xc0138659002a)) (q (w 0xe1108027001a 0xc36c81ad0cd1 0x198400486708007 0xc043400b8006) (w 0x2ec06689b0801b 0x7e200ac4ab0c56 0x7e1068051014a 0x19740238083012a))) (q (q (w 0xda012c1850baa 0x72009c01306f6 0x17540238083003e 0x196c01283e3030a) (w 0xc3148171001a 0x3c0d6800a803b 0xf5c391400b8006 0x4f432688dd01ee)) (q (w 0x1edc255821301ba 0x212428286650caa 0x3e008801b0c22 0x25c2a780f70451) (w 0x662388019027a 0x229c2fb8017011d 0xe7c14c86850966 0x640d686d90cee)))))) (q (q (q (q (q (w 0x3c01384710956 0x196c005801b0c22 0x5c400680091476 0x3e001801d0cb2) (w 0x28a44b882070c79 0x2426d864b073e 0x5c0d68042802f 0x196c308837b006e)) (q (w 0x3400484db0036 0x5c400782790822 0xf943ad400f8006 0x4c394401782ba) (w 0x16400b401381d6 0x18f433388dd0172 0x199432a864b0c9a 0x5e00880030cb2))) (q (q (w 0x9c0d6804b0dad 0x3b40728223002e 0x2426d86590fce 0x18a4001800d0be6) (w 0x7432d86110026 0x3400484db0036 0x4e001800f02e2 0xada00bc4b30155)) (q (w 0x6e03b83c1018e 0x3ac30880190e49 0x46008800d134a 0x53200cc00f0fcd) (w 0x24ac0114007800e 0xcc4074805304d2 0x5a00ec32f0042 0x109c00a8111074a)))) (q (q (q (w 0xf9453f835e803f 0xe941a4820f0642 0x7a011c21f0712 0x13cc545401f8172) (w 0xe241b5841b1046 0x28e403240258aea 0x46413480cf007a 0x84198805301d2)) (q (w 0x7c333832f004a 0x2cc32e83770cd2 0x2432580e5151a 0x9c23885530bae) (w 0x7e0d680ed0016 0xbe400b89010a1d 0x12ac31580150046 0x1a6c34240158172))) (q (q (w 0xcbc00e83890846 0xfc02280150dae 0x1944116801b016e 0x1b3433b863f06ee) (w 0x11c400f86d90caa 0x1c2a9800b004e 0x196c008801901da 0x4c00781710442)) (q (w 0xc00680091476 0x560e18598800f 0x543cf83e506ad 0x4cc1c9864d11ba) (w 0x4ec0b984d1002e 0x111443e80590a12 0x198c32580ed0c7a 0x141432c86690caa))))) (q (q (q (w 0x11e401384ab04f2 0x97200bc00b0aa6 0x4ec0b9824f0496 0xbfc43e882d0a12) (w 0x1b4c00a80ed0c7e 0x12ac00b81ad0cee 0x142a9800b004e 0x1c23c865b0022)) (q (w 0x5c400682210012 0xe0018013001e 0x3400183390001 0xe32a81ab0003) (w 0x181b50001 0x0 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h60 h64 h76 h80 h81 h91 h122 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2724838 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1605 u91 91),Z2425,Z3524⟩,⟨Z472,(R (R Z1844 u44 44) u164 164),Z2676,Z3952⟩,⟨Z924,Z2031,Z2856,Z4100⟩,⟨Z1223,(R Z2299 u173 173),(R u57 Z3112 57),Z1223⟩⟩,⟨⟨(R u65 Z69 65),Z1723,(R u80 Z2474 80),Z3668⟩,⟨Z516,(R u101 Z1892 101),(R u101 (R u85 Z2736 85) 101),(R Z3985 u91 91)⟩,⟨Z989,Z2064,Z2909,Z4131⟩,⟨Z1358,Z2346,Z3193,Z1358⟩⟩,⟨⟨Z146,Z1758,(R Z2589 u122 122),Z3906⟩,⟨Z657,(R u101 Z1933 101),Z2793,Z4044⟩,⟨(R u21 Z1085 21),(R (R Z2143 u44 44) u170 170),(R u121 Z2937 121),Z4155⟩,⟨Z1500,Z2374,Z3258,Z1500⟩⟩,⟨⟨Z336,Z1797,Z2647,(R Z3930 u76 76)⟩,⟨(R u80 Z811 80),(R u101 Z1995 101),Z2829,(R Z4064 u91 91)⟩,⟨(R u21 Z1145 21),Z2214,Z2999,(R u21 Z1145 21)⟩,⟨Z1550,Z2398,Z3317,Z1550⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u80 Z1646 80),Z2431,Z3611⟩,⟨Z478,Z1858,Z2683,Z3959⟩,⟨(R Z930 u81 81),Z2044,(R (R Z2880 u64 64) u184 184),Z4106⟩,⟨(R u57 Z1239 57),Z2329,(R u121 Z3137 121),(R u57 Z1239 57)⟩⟩,⟨⟨(R u1 Z102 1),Z1728,(R u121 Z2516 121),Z3752⟩,⟨Z529,(R u101 Z1898 101),Z2753,Z4022⟩,⟨(R Z1039 u92 92),(R u57 Z2076 57),(R u57 Z2916 57),Z4137⟩,⟨(R u60 (R u28 Z1401 28) 60),Z2356,(R Z3206 u122 122),(R u60 (R u28 Z1401 28) 60)⟩⟩,⟨⟨Z159,Z1765,Z2594,Z3914⟩,⟨(R u80 Z698 80),(R u101 Z1938 101),Z2799,(R Z4051 u91 91)⟩,⟨(R u85 Z1108 85),(R Z2164 u122 122),(R u121 Z2941 121),Z4164⟩,⟨Z1521,Z2380,Z3262,Z1521⟩⟩,⟨⟨Z402,Z1801,(R u60 Z2652 60),(R Z3934 u76 76)⟩,⟨(R u80 Z818 80),Z2011,Z2838,Z4068⟩,⟨(R u85 Z1166 85),Z2219,(R u60 (R u57 Z3003 57) 60),(R u85 Z1166 85)⟩,⟨Z1562,Z2402,Z3325,Z1562⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 (R u1 Z1672 1) 37),Z2435,Z3635⟩,⟨Z495,Z1867,Z2692,Z3969⟩,⟨Z954,Z2051,Z2886,Z4112⟩,⟨Z1288,Z2335,(R u121 Z3150 121),Z1288⟩⟩,⟨⟨(R u65 Z117 65),Z1735,Z2560,Z3820⟩,⟨(R (R Z559 u76 76) u91 91),(R u37 Z1906 37),Z2767,Z4030⟩,⟨(R u85 Z1060 85),(R u121 Z2100 121),(R u57 Z2922 57),Z4144⟩,⟨(R u60 (R u28 Z1410 28) 60),Z2365,Z3211,(R u60 (R u28 Z1410 28) 60)⟩⟩,⟨⟨Z177,Z1774,(R Z2619 u179 179),(R Z3922 u76 76)⟩,⟨Z724,(R u37 Z1960 37),Z2806,(R Z4055 u91 91)⟩,⟨(R u85 Z1112 85),(R Z2169 u122 122),(R (R u121 Z2945 121) u122 122),(R u85 Z1112 85)⟩,⟨Z1537,Z2386,Z3294,Z1537⟩⟩,⟨⟨(R u65 Z441 65),Z1811,(R u60 Z2658 60),(R Z3939 u76 76)⟩,⟨(R u80 (R Z825 u76 76) 80),Z2020,Z2842,Z4072⟩,⟨Z1182,Z2250,(R u57 Z3013 57),Z1182⟩,⟨Z1572,Z2413,Z3488,Z1572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3661⟩,⟨Z505,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2710 21) 37),Z3973⟩,⟨Z972,Z2057,Z2903,Z4122⟩,⟨(R (R Z1338 u92 92) u122 122),Z2342,(R (R Z3180 u64 64) u190 190),(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z129 65),Z1752,(R Z2567 u178 178),Z3866⟩,⟨Z622,(R u37 Z1911 37),Z2776,Z4039⟩,⟨(R u21 Z1077 21),Z2117,(R u57 Z2926 57),Z4150⟩,⟨(R u21 Z1462 21),Z2369,(R (R Z3235 u64 64) u191 191),(R u21 Z1462 21)⟩⟩,⟨⟨Z262,Z1787,Z2643,(R Z3926 u76 76)⟩,⟨(R u80 Z753 80),(R u37 Z1972 37),Z2814,(R Z4059 u91 91)⟩,⟨(R u21 Z1133 21),(R (R Z2193 u44 44) u171 171),(R u57 Z2951 57),(R u21 Z1133 21)⟩,⟨Z1542,Z2390,Z3304,Z1542⟩⟩,⟨⟨Z460,Z1818,(R u60 Z2664 60),Z3947⟩,⟨Z904,Z2027,Z2852,Z4087⟩,⟨Z1215,(R (R Z2272 u76 76) u124 124),(R u121 Z3039 121),Z1215⟩,⟨Z1583,Z2418,Z3501,Z1583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1606,Z2426,Z3525⟩,⟨Z474,Z1845,Z2677,Z3953⟩,⟨Z925,Z2034,Z2858,Z4103⟩,⟨Z1225,(R u101 Z2304 101),(R u57 Z3117 57),Z1225⟩⟩,⟨⟨(R u65 Z70 65),Z1724,(R u80 Z2476 80),Z3670⟩,⟨Z519,(R u101 Z1894 101),(R u101 (R u85 Z2742 85) 101),Z4017⟩,⟨Z1028,(R u57 Z2067 57),Z2910,Z4132⟩,⟨(R Z1367 u155 155),Z2348,Z3200,(R Z1367 u155 155)⟩⟩,⟨⟨Z150,Z1760,(R Z2591 u122 122),Z3907⟩,⟨Z660,(R u101 Z1934 101),Z2794,Z4046⟩,⟨(R u85 Z1104 85),Z2156,(R u121 Z2938 121),Z4158⟩,⟨Z1510,Z2375,Z3259,Z1510⟩⟩,⟨⟨Z343,Z1798,Z2648,(R Z3931 u76 76)⟩,⟨(R u80 Z812 80),(R u101 Z1996 101),Z2830,Z4065⟩,⟨(R u85 Z1156 85),Z2215,(R u60 (R u57 Z3000 57) 60),(R u85 Z1156 85)⟩,⟨Z1553,Z2399,Z3318,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u80 Z1648 80),Z2432,Z3612⟩,⟨Z479,Z1859,Z2685,Z3960⟩,⟨(R Z932 u81 81),Z2045,(R (R Z2881 u64 64) u184 184),Z4107⟩,⟨(R u121 Z1268 121),Z2330,(R u121 Z3138 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z103 1),Z1729,(R Z2537 u81 81),Z3756⟩,⟨Z531,(R u101 Z1901 101),Z2764,Z4026⟩,⟨(R Z1040 u92 92),(R u57 Z2080 57),(R u57 Z2917 57),Z4139⟩,⟨(R u60 (R u28 Z1403 28) 60),Z2358,(R Z3207 u122 122),(R u60 (R u28 Z1403 28) 60)⟩⟩,⟨⟨Z161,Z1770,(R Z2615 u179 179),(R Z3918 u76 76)⟩,⟨(R u80 Z700 80),(R u101 Z1939 101),Z2802,(R Z4052 u91 91)⟩,⟨(R u85 Z1109 85),(R Z2166 u122 122),(R u121 Z2942 121),Z4167⟩,⟨Z1527,Z2382,Z3263,Z1527⟩⟩,⟨⟨(R u65 Z434 65),Z1808,Z2653,(R Z3935 u76 76)⟩,⟨(R u80 Z819 80),Z2016,Z2839,Z4069⟩,⟨(R u85 Z1168 85),Z2220,(R u57 Z3010 57),(R u85 Z1168 85)⟩,⟨Z1566,Z2408,Z3327,Z1566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3644⟩,⟨Z502,Z1868,(R Z2694 u124 124),Z3970⟩,⟨Z957,Z2054,Z2888,Z4113⟩,⟨Z1331,Z2339,Z3158,Z1331⟩⟩,⟨⟨(R u65 Z118 65),Z1737,(R Z2562 u178 178),Z3823⟩,⟨(R (R Z561 u76 76) u91 91),(R u37 Z1907 37),Z2768,Z4033⟩,⟨(R u85 Z1062 85),(R u121 Z2102 121),(R u57 Z2923 57),Z4146⟩,⟨(R u60 (R u28 Z1413 28) 60),Z2366,(R (R Z3232 u64 64) u191 191),(R u60 (R u28 Z1413 28) 60)⟩⟩,⟨⟨Z183,Z1775,Z2626,(R Z3923 u76 76)⟩,⟨(R (R Z749 u16 16) u143 143),(R u37 Z1961 37),Z2811,(R Z4056 u91 91)⟩,⟨Z1129,Z2170,(R u60 (R u57 Z2947 57) 60),Z1129⟩,⟨Z1538,Z2387,Z3298,Z1538⟩⟩,⟨⟨(R u65 Z443 65),Z1813,Z2659,Z3940⟩,⟨(R u21 (R u1 Z836 1) 21),Z2022,Z2849,Z4073⟩,⟨Z1192,Z2251,(R u57 Z3014 57),Z1192⟩,⟨Z1573,Z2414,Z3491,Z1573⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 (R u65 Z1703 65) 101),(R u80 Z2465 80),Z3663⟩,⟨(R Z506 u76 76),(R u101 Z1889 101),(R u37 (R u21 Z2716 21) 37),Z3975⟩,⟨Z981,Z2060,Z2906,Z4123⟩,⟨(R Z1339 u122 122),Z2343,(R (R Z3181 u64 64) u190 190),(R Z1339 u122 122)⟩⟩,⟨⟨(R u65 Z130 65),Z1753,Z2579,Z3868⟩,⟨Z645,(R u37 Z1913 37),Z2790,Z4040⟩,⟨(R u21 Z1078 21),(R (R Z2138 u44 44) u170 170),(R (R u57 Z2929 57) u185 185),Z4152⟩,⟨(R u85 Z1475 85),Z2371,(R (R Z3236 u64 64) u191 191),(R u85 Z1475 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1788,Z2644,(R Z3927 u76 76)⟩,⟨(R u80 Z756 80),(R u101 Z1985 101),Z2815,(R Z4060 u91 91)⟩,⟨(R u21 Z1140 21),(R (R Z2194 u44 44) u171 171),(R u57 Z2952 57),(R u21 Z1140 21)⟩,⟨Z1544,Z2391,Z3305,Z1544⟩⟩,⟨⟨Z463,(R (R Z1839 u44 44) u164 164),(R u60 Z2665 60),Z3948⟩,⟨Z920,Z2028,Z2853,Z4090⟩,⟨Z1217,(R (R Z2274 u76 76) u124 124),Z3105,Z1217⟩,⟨Z1587,Z2420,Z3505,Z1587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u80 Z1635 80),Z2427,Z3545⟩,⟨Z475,Z1846,Z2679,Z3955⟩,⟨Z927,Z2042,Z2859,Z4104⟩,⟨Z1226,(R u101 Z2310 101),(R u57 Z3118 57),Z1226⟩⟩,⟨⟨(R u65 Z71 65),Z1726,Z2482,Z3689⟩,⟨Z521,(R u101 Z1895 101),(R u101 (R u85 Z2745 85) 101),(R Z4018 u91 91)⟩,⟨(R Z1036 u92 92),(R u57 Z2070 57),Z2911,Z4133⟩,⟨(R u60 (R u28 Z1398 28) 60),Z2349,Z3204,(R u60 (R u28 Z1398 28) 60)⟩⟩,⟨⟨Z152,Z1761,(R Z2592 u122 122),Z3908⟩,⟨(R Z665 u69 69),(R u101 Z1936 101),Z2796,Z4049⟩,⟨(R u85 Z1106 85),Z2158,(R u121 Z2939 121),Z4160⟩,⟨Z1515,Z2377,Z3260,Z1515⟩⟩,⟨⟨(R Z350 u69 69),Z1799,(R u60 Z2649 60),(R Z3932 u76 76)⟩,⟨(R u80 Z813 80),(R u101 Z1998 101),Z2832,Z4066⟩,⟨(R u85 Z1157 85),Z2217,(R u60 (R u57 Z3001 57) 60),(R u85 Z1157 85)⟩,⟨Z1557,Z2400,Z3321,Z1557⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1654 u92 92),Z2433,Z3613⟩,⟨Z491,Z1865,Z2686,Z3964⟩,⟨(R Z934 u81 81),Z2048,(R (R Z2884 u64 64) u184 184),Z4108⟩,⟨(R u121 Z1271 121),Z2332,(R u121 Z3143 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u1 Z104 1),Z1732,Z2541,Z3810⟩,⟨Z551,(R u101 (R Z1904 u69 69) 101),Z2765,Z4027⟩,⟨(R Z1041 u92 92),(R u121 Z2093 121),(R u57 Z2919 57),Z4140⟩,⟨(R u60 (R u28 Z1404 28) 60),Z2361,(R Z3209 u122 122),(R u60 (R u28 Z1404 28) 60)⟩⟩,⟨⟨Z173,Z1771,(R Z2616 u179 179),(R Z3919 u76 76)⟩,⟨(R u80 Z709 80),Z1958,Z2803,(R Z4053 u91 91)⟩,⟨(R u85 Z1110 85),(R Z2167 u122 122),(R u121 Z2943 121),(R u85 Z1110 85)⟩,⟨Z1530,Z2383,Z3292,Z1530⟩⟩,⟨⟨(R u65 Z437 65),Z1809,(R u60 Z2655 60),(R Z3936 u76 76)⟩,⟨(R u80 Z823 80),Z2017,Z2840,Z4070⟩,⟨(R u85 Z1170 85),Z2221,(R u57 Z3011 57),(R u85 Z1170 85)⟩,⟨Z1569,Z2409,Z3328,Z1569⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 (R u1 Z1678 1) 37),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3645⟩,⟨Z503,Z1869,(R Z2697 u124 124),Z3971⟩,⟨Z968,Z2055,Z2889,Z4114⟩,⟨(R (R Z1336 u92 92) u122 122),Z2340,Z3178,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z125 65),Z1749,(R Z2563 u178 178),Z3825⟩,⟨(R (R Z563 u76 76) u91 91),(R u37 Z1908 37),Z2770,(R Z4034 u91 91)⟩,⟨(R u85 Z1066 85),(R u121 Z2106 121),(R u57 Z2924 57),Z4147⟩,⟨(R u60 (R u28 Z1414 28) 60),Z2367,(R (R Z3233 u64 64) u191 191),(R u60 (R u28 Z1414 28) 60)⟩⟩,⟨⟨Z186,Z1782,Z2641,(R (R Z3924 u76 76) u91 91)⟩,⟨(R u80 Z751 80),(R u37 Z1969 37),Z2812,(R Z4057 u91 91)⟩,⟨(R u21 Z1130 21),(R (R Z2191 u44 44) u171 171),(R u60 (R u57 Z2948 57) 60),(R u21 Z1130 21)⟩,⟨Z1539,Z2388,Z3299,Z1539⟩⟩,⟨⟨Z455,Z1814,(R u60 Z2661 60),Z3944⟩,⟨(R u21 (R u1 Z842 1) 21),Z2024,Z2850,Z4075⟩,⟨Z1203,Z2254,(R u121 Z3036 121),Z1203⟩,⟨Z1574,Z2415,Z3495,Z1574⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 (R u65 Z1704 65) 101),(R u80 Z2468 80),Z3665⟩,⟨(R Z507 u76 76),(R u101 Z1890 101),(R u37 (R u21 Z2719 21) 37),Z3979⟩,⟨(R (R Z983 u81 81) u91 91),Z2062,Z2907,Z4124⟩,⟨(R (R Z1340 u92 92) u122 122),Z2344,(R (R Z3182 u64 64) u190 190),(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨Z139,Z1754,Z2586,(R Z3895 u76 76)⟩,⟨Z651,(R Z1931 u166 166),Z2791,Z4042⟩,⟨(R u21 Z1080 21),(R (R Z2140 u44 44) u170 170),(R u121 Z2935 121),Z4153⟩,⟨(R u85 Z1481 85),Z2372,Z3255,(R u85 Z1481 85)⟩⟩,⟨⟨(R Z323 u5 5),Z1791,Z2645,(R Z3928 u76 76)⟩,⟨(R u80 Z806 80),(R u101 Z1986 101),Z2823,(R Z4061 u91 91)⟩,⟨(R u21 Z1142 21),(R (R Z2195 u44 44) u171 171),(R u57 Z2954 57),(R u21 Z1142 21)⟩,⟨Z1545,Z2392,Z3306,Z1545⟩⟩,⟨⟨Z466,(R (R Z1842 u44 44) u164 164),(R u60 Z2667 60),Z3949⟩,⟨Z922,Z2029,Z2854,Z4096⟩,⟨Z1219,(R (R Z2275 u76 76) u124 124),(R u57 Z3106 57),Z1219⟩,⟨Z1588,Z2421,Z3517,Z1588⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u80 Z1642 80),Z2428,Z3598⟩,⟨Z477,Z1850,Z2680,Z3957⟩,⟨Z929,Z2043,Z2862,Z4105⟩,⟨Z1227,Z2325,(R u121 Z3132 121),Z1227⟩⟩,⟨⟨Z88,Z1727,(R u57 Z2490 57),Z3746⟩,⟨Z522,(R u101 Z1896 101),(R u101 (R u85 Z2746 85) 101),Z4019⟩,⟨(R Z1037 u92 92),(R u57 Z2074 57),(R u57 Z2915 57),Z4135⟩,⟨(R u28 Z1400 28),Z2354,(R Z3205 u122 122),(R u28 Z1400 28)⟩⟩,⟨⟨Z156,Z1763,(R Z2593 u122 122),Z3911⟩,⟨Z690,(R u101 Z1937 101),Z2797,(R Z4050 u91 91)⟩,⟨(R u85 Z1107 85),Z2161,(R u121 Z2940 121),Z4163⟩,⟨Z1520,Z2379,Z3261,Z1520⟩⟩,⟨⟨(R Z352 u69 69),Z1800,Z2650,(R Z3933 u76 76)⟩,⟨(R u80 Z817 80),Z2009,Z2837,Z4067⟩,⟨(R u85 Z1159 85),Z2218,(R u60 (R u57 Z3002 57) 60),(R u85 Z1159 85)⟩,⟨Z1560,Z2401,Z3322,Z1560⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u37 (R u1 Z1666 1) 37),Z2434,Z3632⟩,⟨Z492,Z1866,Z2689,(R Z3965 u91 91)⟩,⟨Z936,Z2049,(R (R Z2885 u64 64) u184 184),Z4110⟩,⟨(R u121 Z1280 121),Z2333,(R u121 Z3144 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z116 65),Z1734,Z2553,Z3816⟩,⟨Z556,Z1905,Z2766,Z4028⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2096 121),(R u57 Z2921 57),Z4141⟩,⟨(R u60 (R u28 Z1407 28) 60),Z2362,(R Z3210 u122 122),(R u60 (R u28 Z1407 28) 60)⟩⟩,⟨⟨Z174,Z1773,(R Z2618 u179 179),(R Z3920 u76 76)⟩,⟨(R u80 Z710 80),(R u37 Z1959 37),Z2804,(R Z4054 u91 91)⟩,⟨(R u85 Z1111 85),(R Z2168 u122 122),(R u121 Z2944 121),(R u85 Z1111 85)⟩,⟨Z1533,Z2385,Z3293,Z1533⟩⟩,⟨⟨(R u65 Z440 65),Z1810,(R u60 Z2656 60),(R Z3938 u76 76)⟩,⟨(R u80 (R Z824 u76 76) 80),Z2019,Z2841,Z4071⟩,⟨Z1180,Z2222,(R u57 Z3012 57),Z1180⟩,⟨Z1571,Z2411,Z3390,Z1571⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u101 (R u65 Z1692 65) 101),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3651⟩,⟨Z504,Z1870,(R Z2698 u124 124),Z3972⟩,⟨Z969,Z2056,Z2901,Z4115⟩,⟨(R (R Z1337 u92 92) u122 122),Z2341,(R (R Z3179 u64 64) u190 190),(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z128 65),Z1750,(R Z2565 u178 178),Z3854⟩,⟨(R (R (R Z587 u16 16) u44 44) u140 140),(R u37 Z1910 37),Z2771,Z4035⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u121 Z2109 121),(R u57 Z2925 57),Z4148⟩,⟨(R u21 Z1449 21),Z2368,(R (R Z3234 u64 64) u191 191),(R u21 Z1449 21)⟩⟩,⟨⟨(R Z189 u76 76),Z1785,Z2642,(R Z3925 u76 76)⟩,⟨(R u80 Z752 80),(R u37 Z1970 37),Z2813,(R Z4058 u91 91)⟩,⟨(R u21 Z1131 21),(R (R Z2192 u44 44) u171 171),(R u60 (R u57 Z2949 57) 60),(R u21 Z1131 21)⟩,⟨Z1541,Z2389,Z3300,Z1541⟩⟩,⟨⟨Z459,Z1815,(R u60 Z2662 60),(R Z3945 u91 91)⟩,⟨Z883,Z2025,Z2851,Z4077⟩,⟨Z1213,Z2260,(R u121 Z3037 121),Z1213⟩,⟨Z1582,Z2416,Z3496,Z1582⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1712,(R u80 Z2471 80),Z3666⟩,⟨Z512,(R u101 Z1891 101),(R u37 (R u21 Z2720 21) 37),Z3980⟩,⟨(R (R Z988 u81 81) u91 91),Z2063,Z2908,Z4125⟩,⟨(R u28 Z1346 28),Z2345,(R (R Z3184 u64 64) u190 190),(R u28 Z1346 28)⟩⟩,⟨⟨Z141,Z1755,(R Z2588 u122 122),(R Z3902 u91 91)⟩,⟨Z656,(R u101 Z1932 101),Z2792,Z4043⟩,⟨(R u21 Z1081 21),(R (R Z2141 u44 44) u170 170),(R u121 Z2936 121),Z4154⟩,⟨(R u85 Z1482 85),Z2373,Z3257,(R u85 Z1482 85)⟩⟩,⟨⟨Z333,Z1796,Z2646,(R Z3929 u76 76)⟩,⟨(R u80 Z807 80),(R u101 Z1987 101),Z2824,(R Z4063 u91 91)⟩,⟨(R u21 Z1144 21),(R Z2196 u171 171),(R u57 Z2956 57),(R u21 Z1144 21)⟩,⟨Z1547,Z2395,Z3310,Z1547⟩⟩,⟨⟨Z469,(R (R Z1843 u44 44) u164 164),Z2674,Z3950⟩,⟨Z923,Z2030,Z2855,Z4099⟩,⟨Z1221,(R u37 Z2278 37),(R u57 Z3111 57),Z1221⟩,⟨Z1589,Z2424,Z3521,Z1589⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
