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
private def s2723982 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469859356) (lf 57349) (lf 57349)) (lf 7449485359) (lf 16040714439) (lf 1007723)) (node (node (lf 918828892453707908) (lf 125356405981236) (lf 918828892453707908) (lf 918828892453707908)) (lf 450601) (lf 531476438915268630) (lf 9445818464107210014896)) (node (node (lf 10134659209) (lf 139651399532616) (lf 10134659209) (lf 10134659209)) (lf 17248559295) (lf 139103053717661) (lf 563017031416119356)) (node (lf 99517145063557) (lf 44535120453701) (lf 4280131071041755430980) (lf 3309867))) (node (node (node (lf 2483200005) (lf 125354929586206) (lf 2483200005) (lf 2483200005)) (lf 26941055115281) (lf 62128917192721) (lf 110016824868412175078228012)) (node (node (lf 10403094675) (lf 876598) (lf 10403094675) (lf 10403094675)) (lf 35738221912093) (lf 14564384969) (lf 2056439)) (node (node (lf 120407194820755) (lf 138552827412566) (lf 120407194820755) (lf 120407194820755)) (lf 46734412161093) (lf 69825498701855) (lf 572024230804963390)) (node (lf 127005338443943) (lf 8560226109437932765320) (lf 4353927054535982596166) (lf 3342667))) (node (node (node (lf 10134560903) (lf 15033172003) (lf 10134560903) (lf 10134560903)) (lf 106114751766673) (lf 1728595) (lf 62129856897071)) (node (node (lf 99516339626131) (lf 138551351017536) (lf 99516339626131) (lf 99516339626131)) (lf 103915996946589) (lf 16846119067) (lf 8389566549)) (node (node (lf 10671579287) (lf 15772467302) (lf 10671579287) (lf 10671579287)) (lf 125908377247941) (lf 123710025097375) (lf 141304358772929)) (node (lf 8560081976655523119240) (lf 5436448837) (lf 57731273498665) (lf 85771570872336))) (node (node (node (lf 11342520455) (lf 123156577386536) (lf 11342520455) (lf 11342520455)) (lf 33538661720085) (lf 522464291522641940) (lf 140203773255855)) (node (node (lf 47830836371475) (lf 1925315) (lf 47830836371475) (lf 47830836371475)) (lf 69823216607263) (lf 51132995575837) (lf 17114783959)) (node (lf 15101075613) (lf 98531217821735768159698950) (lf 6510329936) (lf 3326223)) (node (lf 7315267629) (lf 15906480269) (lf 128108608659625) (lf 138548129792016)))) (node (node (node (node (lf 1106053) (lf 139648446742556) (lf 1106053) (lf 1106053)) (lf 12819243183) (lf 8781650092566125265038) (lf 2056427)) (node (node (lf 113810124972175) (lf 131953475846196) (lf 113810124972175) (lf 113810124972175)) (lf 1405158271735988264) (lf 122609976533143) (lf 9445818463007429755056)) (node (node (lf 14563860617) (lf 126458065109076) (lf 14563860617) (lf 14563860617)) (lf 17248559281) (lf 9298167940976811278492) (lf 141304224653501)) (node (lf 125906229502117) (lf 468418346611146760) (lf 4280131071041755185188) (lf 3326269))) (node (node (node (lf 11074084997) (lf 131951999451166) (lf 11074084997) (lf 11074084997)) (lf 35737416572945) (lf 114912858284177) (lf 139104396091597)) (node (node (lf 12013756563) (lf 17046683702) (lf 12013756563) (lf 12013756563)) (lf 68723570745373) (lf 15101272265) (lf 2056419)) (node (node (lf 981886983952629915) (lf 15033262176) (lf 981886983952629915) (lf 981886983952629915)) (lf 55530236715013) (lf 69825364418639) (lf 140203773386943)) (node (lf 126455515512999) (lf 12175328519692063703106) (lf 131407277777095) (lf 3211615))) (node (node (node (lf 11208351879) (lf 1925155) (lf 11208351879) (lf 11208351879)) (lf 132504104607913) (lf 6107619411) (lf 69826438291503)) (node (node (lf 12147990677) (lf 14227767363) (lf 12147990677) (lf 12147990677)) (lf 7084401006900703232156) (lf 68725987057755) (lf 7852433461)) (node (node (lf 1302685) (lf 16107044971) (lf 1302685) (lf 1302685)) (lf 7822338331541218279556) (lf 140202699579599) (lf 141303419248833)) (node (lf 385059) (lf 7315497029) (lf 7047274569) (lf 98965710602256))) (node (node (node (lf 92918464454789) (lf 15771959336) (lf 92918464454789) (lf 92918464454789)) (lf 103366241173668) (lf 121510330671253) (lf 1974385)) (node (node (lf 47832447049751) (lf 16913031292) (lf 47832447049751) (lf 47832447049751)) (lf 140200686117039) (lf 123709890978005) (lf 8389615707)) (node (lf 1008911880251736208) (lf 127008023060679) (lf 17248821471) (lf 3227927)) (node (lf 11879686309) (lf 6376005711) (lf 132506789388489) (lf 92369446043676)))) (node (node (node (node (lf 1597575) (lf 10603642910) (lf 1597575) (lf 1597575)) (lf 11745419407) (lf 62128917192783) (lf 62129722662957)) (node (node (lf 927837191354310790) (lf 548918) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819341499) (lf 9076770979996205891734) (lf 1007735)) (node (node (lf 118757323341960) (lf 138552693194836) (lf 118757323341960) (lf 118757323341960)) (lf 581699) (lf 53332690034775) (lf 1153060609606910140)) (node (lf 1026915284316102788) (lf 114912455614601) (lf 130307497435301) (lf 3211591))) (node (node (node (lf 13221666949) (lf 12080021539) (lf 13221666949) (lf 13221666949)) (lf 106114751783081) (lf 132505178579145) (lf 139104127590573)) (node (node (lf 46732801122323) (lf 116561118134336) (lf 46732801122323) (lf 46732801122323)) (lf 103916399665309) (lf 4501428942933745877018) (lf 1859763)) (node (node (lf 10537361557) (lf 139653010145376) (lf 10537361557) (lf 10537361557)) (lf 97926681079912863791333380) (lf 105785658228184424664121374) (lf 9445881521099197104318)) (node (lf 97318121824421) (lf 1925325) (lf 8781695141208057757862) (lf 3178861))) (node (node (node (lf 13356032135) (lf 98967321215016) (lf 13356032135) (lf 13356032135)) (lf 8855301943827497320592) (lf 14295916691) (lf 140203907735783)) (node (node (lf 14295670933) (lf 15033172035) (lf 14295670933) (lf 14295670933)) (lf 35738356211743) (lf 68725718605853) (lf 974903)) (node (node (lf 1581215) (lf 17046683755) (lf 1581215) (lf 1581215)) (lf 47834058006599) (lf 8265145767599913156766) (lf 3162371)) (node (lf 1925293) (lf 14832771277) (lf 62129454227529) (lf 13087408144))) (node (node (node (lf 11342585993) (lf 12080037940) (lf 11342585993) (lf 11342585993)) (lf 103366241058964) (lf 990909030104334484) (lf 508967238281003056)) (node (node (lf 14429642899) (lf 117661166649416) (lf 14429642899) (lf 14429642899)) (lf 864796144299262110) (lf 139103053766813) (lf 17114833147)) (node (lf 811043) (lf 118211393151111) (lf 9445746397716005191888) (lf 3227941)) (node (lf 11611185293) (lf 5302181903) (lf 1080992019110461640) (lf 10469531676)))) (node (node (node (node (lf 1409359877) (lf 109961766567966) (lf 1409359877) (lf 1409359877)) (lf 16040452239) (lf 53331750395921) (lf 68726792429645)) (node (node (lf 7674638247921714299016) (lf 14362001462) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35738222026781) (lf 119311441764553) (lf 1007667)) (node (node (lf 87421711769747) (lf 126458199326806) (lf 87421711769747) (lf 87421711769747)) (lf 1630403) (lf 69825498701911) (lf 2089087)) (node (lf 56628540203047) (lf 119310502109321) (lf 1062975421309026468) (lf 3195211))) (node (node (node (lf 2617319431) (lf 1597475) (lf 2617319431) (lf 2617319431)) (lf 132504104607919) (lf 132505178546321) (lf 9298226494919463764140)) (node (node (lf 10182836931262867980292) (lf 126456722931776) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 106115557138589) (lf 14967070931) (lf 958565)) (node (node (lf 14832607389) (lf 131956697071716) (lf 14832607389) (lf 14832607389)) (lf 112713432342661) (lf 123710025162959) (lf 141304359002337)) (node (lf 128104984289445) (lf 1794243) (lf 1908841) (lf 3342703))) (node (node (node (lf 40134926016521) (lf 13087604776) (lf 40134926016521) (lf 40134926016521)) (lf 12550840499) (lf 1744981) (lf 140203907735727)) (node (node (lf 117110136283269) (lf 15435874371) (lf 117110136283269) (lf 117110136283269)) (lf 69823216705591) (lf 68725987057741) (lf 7986798679)) (node (node (lf 1286289) (lf 139654889193596) (lf 1286289) (lf 1286289)) (lf 56630687948871) (lf 53332622934096) (lf 3252619)) (node (lf 128655344124076) (lf 15906480325) (lf 7584161833) (lf 123154966773776))) (node (node (node (lf 7379454313395251101828) (lf 109963242962996) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4353710854812276670486) (lf 531476438915366982) (lf 141303419363505)) (node (node (lf 118208171532435) (lf 13422649416) (lf 118208171532435) (lf 118208171532435)) (lf 4362575921) (lf 139103322218701) (lf 17114816699)) (node (lf 88253503491431971867082756) (lf 7896134315035445444742) (lf 15504023779) (lf 3227943)) (node (lf 15906218125) (lf 14027448519) (lf 1925227) (lf 117658213859356))))) (node (node (node (node (node (lf 155653) (lf 15771861020) (lf 155653) (lf 155653)) (lf 7449468967) (lf 16040845519) (lf 1941739)) (node (node (lf 9961593105863934074886) (lf 126455917625396) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 532533) (lf 122610110881943) (lf 8892402629997261095088)) (node (node (lf 14563860629) (lf 117661971955796) (lf 14563860629) (lf 14563860629)) (lf 12953559217) (lf 139103053652125) (lf 563017031415988284)) (node (lf 125906229469349) (lf 468418346611163204) (lf 4280131071041755430948) (lf 3326251))) (node (node (node (lf 4630683653) (lf 126454441230366) (lf 4630683653) (lf 4630683653)) (lf 35737416605713) (lf 101553901283135817486237712) (lf 139104396091621)) (node (node (lf 12013707411) (lf 1925174) (lf 12013707411) (lf 12013707411)) (lf 68723839311917) (lf 123709622493385) (lf 2023651)) (node (node (lf 120409073901723) (lf 139652339056726) (lf 120409073901723) (lf 120409073901723)) (lf 55530505183301) (lf 69825364451415) (lf 572024230268092478)) (node (lf 127004935774343) (lf 8560262138234951729288) (lf 4353927054535982596134) (lf 3178833))) (node (node (node (lf 11208302727) (lf 15301640227) (lf 11208302727) (lf 11208302727)) (lf 132504104607917) (lf 5839167571) (lf 69826572574799)) (node (node (lf 117108525670547) (lf 139650862661696) (lf 117108525670547) (lf 117108525670547)) (lf 139100905971885) (lf 9224371956933029675162) (lf 8389566517)) (node (node (lf 12819095703) (lf 131956831289446) (lf 12819095703) (lf 12819095703)) (lf 117111747289221) (lf 140202699612375) (lf 141304224686305)) (node (lf 1044928033423917192) (lf 6241787981) (lf 7584161895) (lf 86871082516496))) (node (node (node (lf 13490004103) (lf 125355600674856) (lf 13490004103) (lf 13490004103)) (lf 4279914870218672078868) (lf 522468140014665748) (lf 9372026984762366017742)) (node (node (lf 47832446984211) (lf 16107044931) (lf 47832446984211) (lf 47832446984211)) (lf 106115691405471) (lf 68725718556701) (lf 16577781975)) (node (lf 1581201) (lf 118211393167559) (lf 6510313552) (lf 3178773)) (node (lf 4094009381) (lf 8707854109071898083468) (lf 132506789404873) (lf 139647641436176)))) (node (node (node (node (lf 1204357) (lf 10603487262) (lf 1204357) (lf 1204357)) (lf 11879702671) (lf 1712209) (lf 1941613)) (node (node (lf 96217938911367) (lf 138550545711156) (lf 96217938911367) (lf 96217938911367)) (lf 4228358203) (lf 9076798002144061571270) (lf 1007733)) (node (node (lf 1220745) (lf 14227955796) (lf 1220745) (lf 1220745)) (lf 1153027620231151792) (lf 9298154428528259072156) (lf 141304224522429)) (node (lf 125905692565637) (lf 114912455614661) (lf 125909316706469) (lf 3350935))) (node (node (node (lf 13221568645) (lf 138549069316126) (lf 13221568645) (lf 13221568645)) (lf 62126769446953) (lf 132506252353743) (lf 139104396091565)) (node (node (lf 7748434236364146507923) (lf 12885450816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 95507501207548606221221916) (lf 1008925627905638600) (lf 2056403)) (node (node (lf 981886983818403986) (lf 15772418144) (lf 981886983818403986) (lf 981886983818403986)) (lf 55531042086981) (lf 52232641437727) (lf 9445881521099734106334)) (node (lf 126455515504774) (lf 1695949) (lf 131407277777063) (lf 3318163))) (node (node (node (lf 13355835527) (lf 16107044899) (lf 13355835527) (lf 13355835527)) (lf 132503030800529) (lf 5839151123) (lf 69826438094895)) (node (node (lf 14295474325) (lf 14228676692) (lf 14295474325) (lf 14295474325)) (lf 9298023808194401632412) (lf 53332555816989) (lf 1040503)) (node (node (lf 10671595665) (lf 16108052592) (lf 10671595665) (lf 10671595665)) (lf 8412634141899923931268) (lf 122609976598687) (lf 1157564759124345056)) (node (lf 10994736881380318609442) (lf 7315628109) (lf 7047274537) (lf 9664118800))) (node (node (node (lf 11342520453) (lf 131952670539816) (lf 11342520453) (lf 11342520453)) (lf 103366241173652) (lf 990910679573217476) (lf 62129856946257)) (node (node (lf 47832446984199) (lf 17046683715) (lf 47832446984199) (lf 47832446984199)) (lf 140200686117023) (lf 139103322218715) (lf 8389615675)) (node (lf 303139) (lf 118210990497927) (lf 15101305041) (lf 3326231)) (node (lf 12685025453) (lf 7449747535) (lf 132506789388457) (lf 98966515908636)))) (node (node (node (node (lf 1597587) (lf 105563719991326) (lf 1597587) (lf 1597587)) (lf 16040452263) (lf 53331750395977) (lf 68727060930637)) (node (node (lf 44533509398543) (lf 1597494) (lf 44533509398543) (lf 44533509398543)) (lf 12685107355) (lf 9076798002144061472918) (lf 974931)) (node (node (lf 32437673631771) (lf 139652204838996) (lf 32437673631771) (lf 32437673631771)) (lf 680003) (lf 69825498701915) (lf 1153060609606779068)) (node (lf 1026919682631049348) (lf 128107132035269) (lf 1062977070778040516) (lf 3227975))) (node (node (node (lf 13221798021) (lf 442403) (lf 13221798021) (lf 13221798021)) (lf 97318524493969) (lf 114912724066449) (lf 139104127393965)) (node (node (lf 46731190509573) (lf 117660629778496) (lf 46731190509573) (lf 46731190509573)) (lf 139100906021045) (lf 14967087323) (lf 1728691)) (node (node (lf 12684861595) (lf 126459138850916) (lf 12684861595) (lf 12684861595)) (lf 97926681115943859833552900) (lf 105785658223678075989245982) (lf 9445881518900173848766)) (node (lf 92919941079177) (lf 1695939) (lf 9076843046387410583718) (lf 3309933))) (node (node (node (lf 7305658333200028598407) (lf 11274731560) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1466419) (lf 14698602707) (lf 132507192058063)) (node (node (lf 99516339626117) (lf 15033983072) (lf 99516339626117) (lf 99516339626117)) (lf 69823350956087) (lf 53332555767885) (lf 8523800679)) (node (node (lf 1843359) (lf 17047576702) (lf 1843359) (lf 1843359)) (lf 56630151028807) (lf 9371954918371161129118) (lf 3187075)) (node (lf 1532079) (lf 15906513101) (lf 7047258185) (lf 109960827043856))) (node (node (node (lf 13490069641) (lf 105565196386356) (lf 13490069641) (lf 13490069641)) (lf 4228309031) (lf 990910679573102740) (lf 508967238012370992)) (node (node (lf 10671546503) (lf 123158724870216) (lf 10671546503) (lf 10671546503)) (lf 1144019871287689390) (lf 123709890928845) (lf 16980599003)) (node (lf 1351717) (lf 127007486173319) (lf 1859683) (lf 3309861)) (node (lf 15906218149) (lf 7449862223) (lf 1080992019110461608) (lf 13087506460)))) (node (node (node (node (lf 2483101701) (lf 116558836432926) (lf 2483101701) (lf 2483101701)) (lf 8781505959783715618958) (lf 62128917192777) (lf 68726792429613)) (node (node (lf 1543675923) (lf 15033172022) (lf 1543675923) (lf 1543675923)) (lf 68723839311931) (lf 14564384981) (lf 811091)) (node (node (lf 102815008792731) (lf 14362173526) (lf 102815008792731) (lf 102815008792731)) (lf 1728707) (lf 53332690001951) (lf 69827243663423)) (node (lf 56628540137479) (lf 128107668971721) (lf 1062977070777794724) (lf 3244363))) (node (node (node (lf 2617434119) (lf 13422362659) (lf 2617434119) (lf 2617434119)) (lf 132503030849681) (lf 8265082710607389065360) (lf 1957999)) (node (node (lf 10537312403) (lf 12885778496) (lf 10537312403) (lf 10537312403)) (lf 139101174472885) (lf 16846151899) (lf 958549)) (node (node (lf 1302559) (lf 138553766936676) (lf 1302559) (lf 1302559)) (lf 125908377215173) (lf 140202833862871) (lf 141304359002305)) (node (lf 128104447385737) (lf 1925339) (lf 62129454243941) (lf 3252619))) (node (node (node (lf 9740061023700435124228) (lf 109962437656616) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12148170899) (lf 51132995510293) (lf 132507191861423)) (node (node (lf 7822230220957683957892) (lf 15436636262) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 69823216705567) (lf 53332555702301) (lf 7986798647)) (node (lf 1581213) (lf 56630687883271) (lf 53332622934096) (lf 3326211)) (node (lf 1417261) (lf 13758931085) (lf 7047028777) (lf 125353990062096))) (node (node (node (lf 42333143965709) (lf 116560312827956) (lf 42333143965709) (lf 42333143965709)) (lf 450613) (lf 423386199232135190) (lf 132507191877809)) (node (node (lf 118208171532423) (lf 15772221512) (lf 118208171532423) (lf 118208171532423)) (lf 35738289143856) (lf 139103322218653) (lf 16846119099)) (node (lf 99517413531813) (lf 8486430125394151096454) (lf 1053968771944571074) (lf 3326247)) (node (lf 1433647) (lf 14966989007) (lf 893035) (lf 123155772080156))))) (node (node (node (node (node (lf 286727) (lf 131951865233436) (lf 286727) (lf 286727)) (lf 7449600047) (lf 14966972559) (lf 1958123)) (node (node (lf 113809185431687) (lf 12080472116) (lf 113809185431687) (lf 113809185431687)) (lf 434217) (lf 122609976631495) (lf 9445818464107209818288)) (node (node (lf 1237129) (lf 123159530176596) (lf 1237129) (lf 1237129)) (lf 141300197728433) (lf 8265136760400524181660) (lf 563017030879117372)) (node (lf 125905424130181) (lf 468414498119122952) (lf 4280113054993776934948) (lf 3326265))) (node (node (node (lf 4630814725) (lf 10604077086) (lf 4630814725) (lf 4630814725)) (lf 62126769446957) (lf 123709085573321) (lf 132507057823949)) (node (node (lf 10403111059) (lf 16107044918) (lf 10403111059) (lf 10403111059)) (lf 68723839311901) (lf 15101272277) (lf 2023635)) (node (node (lf 837756402579759250) (lf 125359358771296) (lf 837756402579759250) (lf 837756402579759250)) (lf 55531042054213) (lf 52232909938719) (lf 572022031244836926)) (node (lf 127005338427527) (lf 8560262142083443769480) (lf 4353900032388126785574) (lf 3211601))) (node (node (node (lf 13355786375) (lf 15435874339) (lf 13355786375) (lf 13355786375)) (lf 132503030833297) (lf 6107603027) (lf 69826572574767)) (node (node (lf 117110136283283) (lf 13422362691) (lf 117110136283283) (lf 117110136283283)) (lf 139100905971869) (lf 1810525) (lf 7852564565)) (node (node (lf 122608365592719) (lf 138553901154406) (lf 122608365592719) (lf 122608365592719)) (lf 125907840311429) (lf 122610245099679) (lf 141304224686273)) (node (lf 1044931881915957384) (lf 7315529805) (lf 62129454243913) (lf 9663963152))) (node (node (node (lf 110512261111943) (lf 126455112319016) (lf 110512261111943) (lf 110512261111943)) (lf 103915996995749) (lf 121510599237829) (lf 8855513644349823500462)) (node (node (lf 30238650327047) (lf 16107724912) (lf 30238650327047) (lf 30238650327047)) (lf 140200686117051) (lf 68725718491165) (lf 2056315)) (node (lf 1843345) (lf 127007486189767) (lf 15101321437) (lf 3227925)) (node (lf 7315234853) (lf 1695823) (lf 132506789404841) (lf 86871887822876)))) (node (node (node (node (lf 1597573) (lf 92369580261406) (lf 1597573) (lf 1597573)) (lf 16040468655) (lf 53331750412361) (lf 68727060930661)) (node (node (lf 113811198697607) (lf 139650057355316) (lf 113811198697607) (lf 113811198697607)) (lf 4094124083) (lf 8191327264458147414166) (lf 958563)) (node (node (lf 1777813) (lf 15772319828) (lf 1777813) (lf 1777813)) (lf 1597507) (lf 9298167940976408625308) (lf 139104127525053)) (node (lf 125906229436549) (lf 119310502125765) (lf 130307766132901) (lf 3178821))) (node (node (node (lf 11074117765) (lf 139648580960286) (lf 11074117765) (lf 11074117765)) (lf 62125695639569) (lf 132505178595473) (lf 132507057627309)) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (lf 106115557187765) (lf 1794139) (lf 2056371)) (node (node (lf 1286173) (lf 131956428636256) (lf 1286173) (lf 1286173)) (lf 55531042021381) (lf 69825364418591) (lf 9445881521099734106302)) (node (lf 1384489) (lf 1679555) (lf 9076870068535266394310) (lf 3309923))) (node (node (node (lf 11208417415) (lf 16912449571) (lf 11208417415) (lf 11208417415)) (lf 132504104607889) (lf 14430150867) (lf 110620845065368920025317422)) (node (node (lf 12147925125) (lf 14362001475) (lf 12147925125) (lf 12147925125)) (lf 1564735) (lf 68725718605909) (lf 974951)) (node (node (lf 12953313437) (lf 16912449643) (lf 12953313437) (lf 12953313437)) (lf 8412670172895966150788) (lf 140202699579551) (lf 1157564758318907584)) (node (lf 1433773) (lf 3984911095072614285324) (lf 57731273269289) (lf 105562780467216))) (node (node (node (lf 13490004101) (lf 138549740404776) (lf 13490004101) (lf 13490004101)) (lf 99517749035156) (lf 990910679573217428) (lf 62129856716849)) (node (node (lf 10256632915856606773254) (lf 17047249022) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 140200551866527) (lf 139103053766869) (lf 8523833435)) (node (lf 319523) (lf 127007083520135) (lf 17248821469) (lf 3326235)) (node (lf 15906250925) (lf 6375989319) (lf 128108474212521) (lf 10469425180)))) (node (node (node (node (lf 106662426886276) (lf 10603749406) (lf 106662426886276) (lf 106662426886276)) (lf 12819226767) (lf 44535388905489) (lf 68727060930605)) (node (node (lf 216182128902242312) (lf 13422362678) (lf 216182128902242312) (lf 216182128902242312)) (lf 9224227824150620029082) (lf 9076798001593970114710) (lf 1007715)) (node (node (lf 50029859676187) (lf 123159664394326) (lf 50029859676187) (lf 50029859676187)) (lf 811075) (lf 53332690034719) (lf 1139548160517701820)) (node (lf 1368103) (lf 114912455598217) (lf 1062977070778040484) (lf 3342663))) (node (node (node (lf 7231862348606289805445) (lf 12885426211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132503030849705) (lf 132506252353741) (lf 8855504637150434525356)) (node (node (lf 46732801187861) (lf 123158187999296) (lf 46732801187861) (lf 46732801187861)) (lf 139100906021021) (lf 16846135515) (lf 1126035161941164210)) (node (node (lf 121508719730843) (lf 15301697636) (lf 121508719730843) (lf 121508719730843)) (lf 117111747322053) (lf 123710025195735) (lf 9408965512754617893054)) (node (lf 128104447402149) (lf 1794255) (lf 9076870068535266164902) (lf 3211631))) (node (node (node (lf 1122313) (lf 105564391079976) (lf 1122313) (lf 1122313)) (lf 3691421747) (lf 14430134419) (lf 132507192058031)) (node (node (lf 117108525670533) (lf 15301640259) (lf 117108525670533) (lf 117108525670533)) (lf 69823350956079) (lf 68725987057749) (lf 8523800663)) (node (node (lf 12953313425) (lf 138554572243056) (lf 12953313425) (lf 12953313425)) (lf 56630687899719) (lf 9371950412022486253726) (lf 3195139)) (node (lf 1925295) (lf 14027432077) (lf 7047258153) (lf 116557896908816))) (node (node (node (lf 110512261177481) (lf 12080144436) (lf 110512261177481) (lf 110512261177481)) (lf 34638307680279) (lf 1761367) (lf 508966138500743216)) (node (node (lf 14429708439) (lf 125357748158536) (lf 14429708439) (lf 14429708439)) (lf 1144019321196232862) (lf 139103322218709) (lf 16980598971)) (node (lf 55528357437477) (lf 127008023044231) (lf 6913040483) (lf 3326245)) (node (lf 12684992653) (lf 7449731087) (lf 1049465172316979368) (lf 109961632350236)))) (node (node (node (node (lf 4630585349) (lf 117658348077086) (lf 4630585349) (lf 4630585349)) (lf 1450033) (lf 53331750363153) (lf 110016382146554406048989228)) (node (node (lf 3422740499) (lf 15301640246) (lf 3422740499) (lf 3422740499)) (lf 68723570860061) (lf 123709622509769) (lf 811059)) (node (node (lf 120407194837147) (lf 15772336214) (lf 120407194837147) (lf 120407194837147)) (lf 1859779) (lf 69825498701903) (lf 572024230805094494)) (node (lf 88858040197222780681601030) (lf 8560262142083443769540) (lf 1892455) (lf 3260747))) (node (node (node (lf 4764917767) (lf 14227767331) (lf 4764917767) (lf 4764917767)) (lf 106114751766697) (lf 8855378520966094717072) (lf 69826572574823)) (node (node (lf 12147925139) (lf 15772155968) (lf 12147925139) (lf 12147925139)) (lf 139101174472877) (lf 14967070875) (lf 958517)) (node (node (lf 34636696838159) (lf 139653278580836) (lf 34636696838159) (lf 34636696838159)) (lf 117111478853765) (lf 123710025162911) (lf 141304358904033)) (node (lf 792726454291169416) (lf 1053962173398220994) (lf 7047274597) (lf 3187075))) (node (node (node (lf 9731907719) (lf 116559507521576) (lf 9731907719) (lf 9731907719)) (lf 12550824083) (lf 522468140014780484) (lf 140203773452495)) (node (node (lf 1237015) (lf 1925187) (lf 1237015) (lf 1237015)) (lf 69823216672815) (lf 68725987057693) (lf 7986667575)) (node (lf 1843357) (lf 98530627489893313900199942) (lf 6510329948) (lf 3350935)) (node (lf 3288703013) (lf 15906611405) (lf 132506789404901) (lf 15771762704))) (node (node (node (lf 774704907479523460) (lf 117659824472116) (lf 774704907479523460) (lf 774704907479523460)) (lf 4362526761) (lf 531476438915366934) (lf 141303419117745)) (node (node (lf 963857191810515078) (lf 131954818023496) (lf 963857191810515078) (lf 963857191810515078)) (lf 12953575613) (lf 139103053717709) (lf 2072701)) (node (lf 95119098552453) (lf 8486466157489704943750) (lf 1876069) (lf 3162411)) (node (lf 3288719399) (lf 16040730831) (lf 909419) (lf 125354795368476))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138548935098396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702695) (lf 16040714383) (lf 1925347)) (node (node (lf 96217938927759) (lf 15772057652) (lf 96217938927759) (lf 96217938927759)) (lf 532521) (lf 118211661586583) (lf 9445818464106941382832)) (node (node (lf 1777815) (lf 125358553464916) (lf 1777815) (lf 1777815)) (lf 17248559293) (lf 9298167940976811344028) (lf 563013732344234044)) (node (lf 99517413499013) (lf 468418346611163144) (lf 4280131069392286416932) (lf 3178813))) (node (node (node (lf 10000343173) (lf 15771877406) (lf 10000343173) (lf 10000343173)) (lf 62125695672337) (lf 132505178595529) (lf 132507057823917)) (node (node (lf 12013723795) (lf 16912449590) (lf 12013723795) (lf 12013723795)) (lf 68723570810909) (lf 14564368585) (lf 2023603)) (node (node (lf 981871590655615122) (lf 126458870415456) (lf 981871590655615122) (lf 981871590655615122)) (lf 46734143692805) (lf 69825364451359) (lf 141304358887647)) (node (lf 95668787273862) (lf 8560262142083443753096) (lf 4353927054535982366758) (lf 3277149))) (node (node (node (lf 10134610055) (lf 876579) (lf 10134610055) (lf 10134610055)) (lf 106114751733905) (lf 5704933395) (lf 69826438291535)) (node (node (lf 10537312389) (lf 13423370312) (lf 10537312389) (lf 10537312389)) (lf 139100905906333) (lf 53332555817045) (lf 7852564533)) (node (node (lf 8191210140077751713934) (lf 139653412798566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 125908377182341) (lf 140202699612319) (lf 141304224555201)) (node (lf 1044931881915941000) (lf 6241755205) (lf 62129454243881) (lf 92368640737296))) (node (node (node (lf 9731907717) (lf 11275165736) (lf 9731907717) (lf 9731907717)) (lf 103915996881045) (lf 121510599237781) (lf 9372026984762365821102)) (node (node (lf 47830836371463) (lf 16912449603) (lf 47830836371463) (lf 47830836371463)) (lf 106115691307167) (lf 105181121531399715726917660) (lf 8523849851)) (node (lf 1843393) (lf 113812943986823) (lf 15101321433) (lf 3211543)) (node (lf 7315365933) (lf 5436465223) (lf 128108608430249) (lf 10469269532)))) (node (node (node (node (lf 1204359) (lf 98966650126366) (lf 1204359) (lf 1204359)) (lf 12819226791) (lf 62127843434569) (lf 62129722662989)) (node (node (lf 927837191354318991) (lf 12885426230) (lf 927837191354318991) (lf 927837191354318991)) (lf 4501284810151336230938) (lf 9076798002144061571222) (lf 958547)) (node (node (lf 1777801) (lf 131955623329876) (lf 1777801) (lf 1777801)) (lf 565315) (lf 1826911) (lf 1153060609606910172)) (node (lf 810742502202318980) (lf 128106595147973) (lf 128108474179749) (lf 3227973))) (node (node (node (lf 11074183301) (lf 11274616867) (lf 11074183301) (lf 11074183301)) (lf 62126769446929) (lf 123709085556937) (lf 139104127590605)) (node (node (lf 46731190509587) (lf 109964048269376) (lf 46731190509587) (lf 46731190509587)) (lf 139101174472891) (lf 6376104027) (lf 1859795)) (node (node (lf 51131384569877) (lf 138553498501216) (lf 51131384569877) (lf 51131384569877)) (lf 97926090784102505085681668) (lf 69825364353055) (lf 9445881521099733975230)) (node (lf 3837138962656239321096) (lf 1794253) (lf 9076870068535266394278) (lf 3342691))) (node (node (node (lf 13355901063) (lf 17046683683) (lf 13355901063) (lf 13355901063)) (lf 8855234388183685070992) (lf 14698586323) (lf 110621361578709332567638062)) (node (node (lf 14295408773) (lf 14362894422) (lf 14295408773) (lf 14295408773)) (lf 69823350956091) (lf 51133398294557) (lf 974935)) (node (node (lf 1302673) (lf 16913358972) (lf 1302673) (lf 1302673)) (lf 1630279) (lf 140202699514015) (lf 1157563658807279808)) (node (lf 1532077) (lf 14027432133) (lf 7584161893) (lf 9664225296))) (node (node (node (lf 110512261111941) (lf 139649252048936) (lf 110512261111941) (lf 110512261111941)) (lf 846776247694688404) (lf 972894631594852500) (lf 508967238281003088)) (node (node (lf 10671546515) (lf 116561655005256) (lf 10671546515) (lf 10671546515)) (lf 140200551768223) (lf 121510733455517) (lf 8523833403)) (node (lf 417827) (lf 127008023109831) (lf 17248821457) (lf 3178789)) (node (lf 12684992677) (lf 7449731143) (lf 132506789159081) (lf 105563585773596)))) (node (node (node (node (lf 1089541) (lf 13087522846) (lf 1089541) (lf 1089541)) (lf 16040583343) (lf 62128917192781) (lf 62129722466349)) (node (node (lf 14027202705) (lf 14227767350) (lf 14027202705) (lf 14027202705)) (lf 1548349) (lf 123709622509781) (lf 1007699)) (node (node (lf 10404369013426366930962) (lf 125358687682646) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1614019) (lf 53332690001999) (lf 1153060608667254972)) (node (lf 56628540153895) (lf 128107668906181) (lf 1044961022799544484) (lf 3162443))) (node (node (node (lf 1105927) (lf 548899) (lf 1105927) (lf 1105927)) (lf 106114751783057) (lf 132506252353737) (lf 9298240007368015970476)) (node (node (lf 46732801122309) (lf 125357211287616) (lf 46732801122309) (lf 46732801122309)) (lf 106115557138605) (lf 14832853147) (lf 1024117)) (node (node (lf 12684861589) (lf 15772450916) (lf 12684861589) (lf 12684861589)) (lf 125907840344261) (lf 140202833862875) (lf 141304359002353)) (node (lf 128104984289447) (lf 1925327) (lf 9076870067985174806694) (lf 3285391))) (node (node (node (lf 40133315338245) (lf 11274838056) (lf 40133315338245) (lf 40133315338245)) (lf 3959873587) (lf 14698569875) (lf 140203907735759)) (node (node (lf 117110136348821) (lf 15302418532) (lf 117110136348821) (lf 117110136348821)) (lf 69823350956063) (lf 53332555767837) (lf 8523800631)) (node (node (lf 15101075615) (lf 139654083887216) (lf 15101075615) (lf 15101075615)) (lf 47833655336967) (lf 1843297) (lf 3227907)) (node (lf 1925307) (lf 14832738501) (lf 7584161865) (lf 117657408552976))) (node (node (node (lf 13490266249) (lf 13087703092) (lf 13490266249) (lf 13490266249)) (lf 34638307581975) (lf 52232641470535) (lf 132507192107185)) (node (node (lf 14429642887) (lf 126457259802696) (lf 14429642887) (lf 14429642887)) (lf 1581121) (lf 123709890928797) (lf 17114816731)) (node (lf 55528894308389) (lf 8486466157489772093634) (lf 106993846205060452603936802) (lf 3211559)) (node (lf 15906349229) (lf 4058707078566841466894) (lf 1080992019110232232) (lf 116558702215196)))) (node (node (node (node (lf 1409392645) (lf 123155906297886) (lf 1409392645) (lf 1409392645)) (lf 62126769446959) (lf 62127843385361) (lf 110016824881924623630434348)) (node (node (lf 10134659219) (lf 15435874358) (lf 10134659219) (lf 10134659219)) (lf 68723839311925) (lf 15101272279) (lf 4501537042519412064306)) (node (node (lf 120407060603027) (lf 131955757547606) (lf 120407060603027) (lf 120407060603027)) (lf 1613893) (lf 53332689936415) (lf 572024230805094462)) (node (lf 96218610196615) (lf 7969930299079227113608) (lf 61029808136231) (lf 3293515))) (node (node (node (lf 4765048839) (lf 14362001443) (lf 4765048839) (lf 4765048839)) (lf 132503030833321) (lf 8855446076609906966672) (lf 62129856897103)) (node (node (lf 14295408787) (lf 131954281152576) (lf 14295408787) (lf 14295408787)) (lf 139101174472861) (lf 14698569883) (lf 8389566565)) (node (node (lf 423372451913875470) (lf 15435915366) (lf 423372451913875470) (lf 423372451913875470)) (lf 125907571875973) (lf 140202833862863) (lf 141304358904001)) (node (lf 1044931881915957412) (lf 1679437) (lf 57731273498697) (lf 3219847))) (node (node (node (lf 110510650499207) (lf 117659019165736) (lf 110510650499207) (lf 110510650499207)) (lf 1482805) (lf 522468140014780436) (lf 140203773452463)) (node (node (lf 30238650327059) (lf 1597547) (lf 30238650327059) (lf 30238650327059)) (lf 69823216672799) (lf 68725718556749) (lf 17114783975)) (node (lf 12953297041) (lf 98531217785703672605851654) (lf 53332622934096) (lf 3211529)) (node (lf 4094042157) (lf 14832738445) (lf 128108608659657) (lf 131951059927056))) (node (node (node (lf 918828892453732493) (lf 123157382692916) (lf 918828892453732493) (lf 918828892453732493)) (lf 532535) (lf 531472590289027094) (lf 9445818464107210014928)) (node (node (lf 1237141) (lf 138551887888456) (lf 1237141) (lf 1237141)) (lf 12953575601) (lf 121510330736797) (lf 563017031416119388)) (node (lf 125905692598437) (lf 1646665) (lf 59930162274341) (lf 3244331)) (node (lf 4228259887) (lf 14966972615) (lf 876643) (lf 126454307012636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x256e143827f10a5 0x22924aec35508f1 0x9c24afc89f0b86 0x1c82069c0d30302) (w 0x1b5c16f89618dce 0x2596221847c92c7 0x259e37f869708b9 0x25a617282e903b1)) (q (w 0x25ae34986970e41 0x11ea4b6c5e70741 0x9aa23dc4810d26 0x152424544818572) (w 0xd5423d496f8dc2 0x25ce290896292e3 0x25d635386b10b5d 0x2624bbc63d0e3d))) (q (q (w 0x2061de8081010a 0x21635286ab0e55 0x11b431180310695 0x113c379870f08d6) (w 0x4c4050812492f3 0x1c3c355846c8263 0x25f6378870e92f7 0x123a4bfc44308bd)) (q (w 0x260e07a89818dc2 0x524c2c6e70e05 0x11fa4c3c0ef01e6 0x1a94249498981d2) (w 0x14e41b1848d891a 0x262e19e846e8927 0x188c440498d81b2 0x241a4c7c8891116)))) (q (q (q (w 0x264648789110c46 0xb8e17182e703b1 0x21ea173c5750b41 0x1c4a4c9c879094e) (w 0x11b24cac6f10e76 0x1efc3cc499781a2 0x59c0a8881e9333 0x267637887129337)) (q (w 0x1c4a4cfc2bb1329 0x268639c86f10586 0x2234226854d1301 0x268e43e880f10f6) (w 0x24524d2c5c30ce5 0x23c24d3c8f30942 0x269e4d3849f0952 0x204a4d4c99b1169))) (q (q (w 0x26a64d4816702a6 0x16124d5c36b00a5 0x129c45849ad8d36 0x17b42c949af915e) (w 0x26ce1b485b29363 0x1c724dac3690921 0x14f424749b78dce 0x11e434b871c9373)) (q (w 0x26f628c85609377 0x11aa4dfc6bb08c5 0x12a445a49c1866a 0x1bc438849c3915e) (w 0x60c49b81d8938b 0xdac24649c782f6 0x225425388969393 0x273616987209397))))) (q (q (q (q (w 0x27224e7c19f03b1 0x1ce44ce49d18a76 0x2756365871e93a7 0x3b24ebc15b0fc9) (w 0x3443fb47678ece 0x8f40ec49d98fd6 0x24344b4891293b7 0x277e19a847293bb)) (q (w 0x13144f0c60b0e29 0x2174068885093c7 0x23bc068887893cb 0x21c4068889693cf) (w 0x27ae34a858493d3 0x1c5a4f6c6230e2d 0x34448949ef8576 0x1b2c39049f1911a))) (q (q (w 0x2224068890e93e7 0x27de31e89a493eb 0xea43c087ab0f3d 0x19640ec49f98396) (w 0xabc15e89fb8c0a 0x27fe12d826a93fb 0xfd44dd4a01818a 0x92418543f187e2)) (q (w 0x26ee1b5801487eb 0x188c501c6590d01 0x281e15d8712940b 0x1e0e0e5875d0f05) (w 0x70a504c44d08d9 0x110c2304a0b80a2 0x283e4b4830a941b 0x1c4a508c2bb02f6)))) (q (q (q (w 0x1bd40ec4a13858a 0x260e2a68982942b 0x21ea3b4c7bb0ed1 0x27664ec80c90196) (w 0x285e1d183cf0749 0x1c5a3b5c75d0ed5 0x286e2818a198c52 0xcd427f80c308e5)) (q (w 0x28764b584608187 0x21fc50fc16710e5 0x26ee18c89ba9443 0x2414511c1671161) (w 0x24540b388b2944b 0x28a612481c6944f 0x22d2515c5750b09 0x1c4a516c15d02b6))) (q (q (w 0x52440f45698ad2 0x182c38b4a2f82ba 0x283635d8a0c9463 0x1232519c5351391) (w 0x1bb4390453d8a7a 0x28de37984c2946b 0x15c251cc6b304d1 0x188c3404a3b89f2)) (q (w 0x1e063c081ca947b 0x71251fc63d0e49 0x284a520c5e70346 0x47c26144fb89f6) (w 0x18f42d0411f88ae 0x5ec0e34a438aea 0x8fc3444a45847a 0x25ac23e4a478c56)))))) (q (q (q (q (q (w 0x13411881c49493 0x29c12c80fd03b2 0x205c00a4a4b948a 0x3d407b80f1102f) (w 0x233c4c3881c949b 0x9240e24987949a 0xd944784a4d8bde 0xa9c3814a4f86de)) (q (w 0x18343834a5189ba 0x295625a86b494a7 0x165a52bc4ff13bd 0x26643da4a598676) (w 0x1bc43954a5b8752 0x297e3dd875694bb 0x18da530c0070efe 0x298e2c9859703e6))) (q (q (w 0x18dc0f681f3038d 0x299e16181d894cb 0x9c4359870b08e1 0xacc5334a6984da) (w 0x1c52f879a94cf 0x1eec3cd4a5f8752 0x29b634a858294d7 0x29be36a851908f1)) (q (w 0x29c608e84f10985 0x164a539c25903b1 0xa5c17d4a758c5e 0x29e6317859494ef) (w 0x97612e86f50d69 0xad615a82c703b1 0x2aa163c75d0eb5 0x1a6c2c0475b84b6)))) (q (q (q (w 0x27fa53dc45d0ebb 0x1b5423c40c18182 0x1b9c37f49ff8886 0x135c05a845e94fb) (w 0xc944574a7f8d92 0x18344524a81916e 0x106c2b14a83913a 0xfe431683bc950b)) (q (w 0x2a1e18c86870d02 0x2a2634381ed0cfd 0x762545c67f0c72 0x10842b04a8d8df2) (w 0x2a46192845c951f 0x1bfa549c40b0ac5 0x1d5c0034a958c16 0x81c18547578eb2))) (q (q (w 0xf4c31c4759841e 0x220254bc6810d0e 0x1ee254cc879064a 0xc9444a4a9b8f06) (w 0x2b44df4a9d913a 0x2a860d081d8953f 0x2a8e196832711e9 0x158a530ca610395)) (q (w 0x106c1c14aa5883a 0x1dfe3bf81ca954f 0xea2554c6950b01 0xab40ec479b8f36) (w 0xb0415881d89557 0x2ab634b87028583 0x17441c14aaf88ba 0x115412e4ab1864a))))) (q (q (q (q (w 0x2ace0f7826a84bb 0x1f4a50ec50f1439 0x165255ac41b0842 0x1d440034ab78c62) (w 0x135c22f47518ea6 0x2ae626b855c8ea7 0x2a324ffc51913fd 0x143c2ae4a8d8c12)) (q (w 0x2af6378872c9577 0x2a6a55fc4d70fd9 0x1c84102864d059e 0xd1c2cb4a9b8e3a) (w 0x2b0e30686fe9583 0x1a643814ac58d7e 0x2b262878980958f 0x2b2e42f851910dd))) (q (q (w 0x1cd208cc1190155 0x135c3f44acd85da 0x1b2426b897e959f 0x1b5c4e646c9816a) (w 0x2b46280846c939b 0x117a569c6dd08fd 0x2a0422e4ad5815a 0x2b66226848e95af)) (q (w 0x14cc1d489990f51 0x266637c8acc8a67 0xbea566c0dd08fd 0xadc5554adb845e) (w 0x2b760f782ca9557 0x294a56fc0e91035 0x11342374ae18d7e 0x14b416b872095c7)))) (q (q (q (w 0x2d4271897e95cb 0xf4c3404ae78d86 0x8440484ae98d0e 0x84634d85a08123) (w 0x7a41344aeb88fe 0x2bb60f687110d5a 0x117a577c63d0e39 0x197c0ec4af189c6)) (q (w 0x2bd629c848a95e7 0x2bde22985350915 0x159e24a85670921 0x2be615d894f1555) (w 0x118257dc31f0b31 0x22dc5408afd8d8a 0x2c062ba85a295ff 0x2c0e37384e30e05))) (q (q (w 0x6441344b058d82 0x9c2583c1cf04b2 0x142c2b84b0982e6 0x191c32489f89617) (w 0x2c3e34d85a4961b 0x4aa588c0330321 0x18f45804b13896e 0x2c5e31e85a2962b)) (q (w 0x168258cc52d12c5 0x18343804b1b8d2a 0x2c7e3068588963b 0x9b4135829115b9) (w 0x2c86064827095bb 0x1c4c591c6ad04d5 0x117423084c5015a 0x2c9e1aa85a4964b))))))) (q (q (q (q (q (q (w 0x1adc4c24b298aea 0x2c3e587847e9657 0xa52596c4c51655 0x1b2c4b0411b8236) (w 0x2b6624b8ad8965f 0x2cc6013802904e1 0x117a599c0ad1611 0x2cd627184430d6e)) (q (w 0xa044514b378fda 0x176c2e588f69673 0x83c02681a69677 0x2cfe3118710967b) (w 0x2d06487863d1211 0x23f251fc6cb147d 0x225a5a1c91f06aa 0xa0444c4b458502))) (q (q (w 0x2d261aa847e968f 0x2bc25a5c0450b65 0x1b3c4b24af18d76 0x2d3e068846e969b) (w 0x2d325a8c63d136d 0x1aa43964b538a5a 0x9a25aac6df0b6e 0x1b7c2d94b578d62)) (q (w 0x2d6e5ab859496b3 0x2d3a5aec6b104d9 0x8343964b5f889a 0xb1e163800696c3) (w 0x12325b1c5350919 0x1b8c2d94b658a76 0xe225b3c5790bba 0x107c33a4b6980b2)))) (q (q (q (w 0x17642ea893896d7 0x2294074882896db 0x2dc61aa85a696df 0x6425b9c6d515c9) (w 0x74c1654b758052 0x2de60c6826c96ef 0x11e25bdc42b0d0d 0x2dfe0298b7d869e)) (q (w 0x9b25c0c36d0749 0x14ec4c04ab39566 0x2c00480fc9707 0x2e1e31e8670970b) (w 0x1f7a584c2971611 0x2c12114c22b0452 0xa04447422b854a 0xa944c24b89850e))) (q (q (w 0x2e360b38b889717 0x2e3e30586e50e29 0x2b9636a86e715c9 0x1c5a594c6d91651) (w 0x2242044b9183e6 0x1026546872c8113 0x11bc5c9c33b0321 0x8b44874b9584da)) (q (w 0x178c1d24b978faa 0x18344144b99886e 0x2e7627a846c9737 0x2e7e15e82af03b1) (w 0x11ba5d0c5790b59 0x8b445f4ba38056 0xa044384ba58f9a 0x2e625d4c285174f))))) (q (q (q (q (w 0xd3c1cf4b9986da 0xa943f64bab88fe 0x19645464bad914e 0x1fd25d7c7330e5e) (w 0x1e3a5d8c8ff054a 0x29ae19883a914d6 0x23f25d9c60d0c26 0x229a5dac5db0bb2)) (q (w 0x16625dbc82b01d2 0xbb43974bb98d52 0x1cca5ddca8d03b2 0x227a398c7310d42) (w 0x3f2399c82301d2 0x7c40c840fd84b6 0x12404841f1805a 0x198e30286628123))) (q (q (w 0x19921bec31906f9 0xc641bb46658c0a 0xdee18c837a86ef 0xde22bdc31d0af5) (w 0xc5c1a643798632 0xd2618b8348869b 0x124a1a5c3170695 0x18143334493893a)) (q (w 0x18d630186348ccf 0x18e231bc6030c6d 0x126c5af46398c06 0x1206064848096bf) (w 0x187a310c5fb0c41 0x17ec30e461f8bf6 0x2ef6353826a8c3b 0xcca0cec16d0339)))) (q (q (q (w 0xc3c1984333861e 0xd76188835c8663 0xd7a1b0c31106c1 0x5ac0bc435f8622) (w 0x193e2fe864e82f3 0x1932197c30f065d 0x17fc2bb464d8bfa 0x274624e89d08aef)) (q (w 0x2ca2520c0651481 0x1b644ae4b298b7e 0x25de3698976977f 0x2a1a576c2c315d9) (w 0x180c5324a8783a2 0x2c562dd8b1494cb 0xfc24bcc3b912f1 0x13742ae43f18a52))) (q (q (w 0x2ece2fd8bb29783 0x202586c5fd1619 0x1b645a440818022 0x1e3aa80069693) (w 0xea20e5c77d0395 0x1e641d447558f2e 0x1e5e3ce83a88efb 0xea23ccc79f0751)) (q (w 0x1ebc2bb43a98f42 0x15de3d685768f3b 0x1d520e5c7bd0395 0x1efc00347558f7a) (w 0x1df63df877c800f 0x1dc23b2c7bb0ec9 0x1eec3bc47718f76 0x1e3e3dd878e8ef3)))))) (q (q (q (q (q (w 0x1e5a3c9c7bb0f25 0x1eac3cc47978f6e 0x1d863c587608f33 0x1db23bac78b0ee9) (w 0x1e2c3bd476d8f16 0x1e263c587888ef7 0x523c2c78b0f09 0xecc00a478b91c2)) (q (w 0xc6e18d80148767 0x5218bc3170029 0x237c00a479f9072 0xc3618680148f43) (w 0x5218cc3190029 0xeb400a431d863a 0xee61dc8014875b 0x523d5c8590029))) (q (q (w 0x231c00a47ad91ae 0x1ede46580148f5f 0x523ddc8ad0029 0x23b400a47bd91d2) (w 0x20e647280148f7f 0x5242cc8cf0029 0x236c00a48939126 0x231e4698014915b)) (q (w 0x5243bc8770029 0x1fcc00a47d18fa2 0x4e00983bc802b 0xef2006c00d0779) (w 0x5c43ce40118022 0x15de0b88576877b 0x25e23cec6d31629 0x1b541f847f3875e)))) (q (q (q (w 0x232e1878bb287e3 0xc6a040c0090101 0x195c467c011001a 0x1662469c451010a) (w 0x236e38388d78c16 0x18a4469853f119d 0x25ec228844f0c06 0x2e62467c4f508da)) (q (w 0xcf418d48d380c6 0x13d4236847308a2 0x176c2ea88f491bf 0x9b45598b7491c3) (w 0x23a635f8b1c91cb 0x165412c86270595 0x60c5ae827104da 0x14fc00848ed8bd6))) (q (q (w 0x7dc38949798a6e 0x9aa58ec635162b 0x1ab437c8ab30596 0x60c12d826c96eb) (w 0x8bc3068b6a9733 0x10dc2f783a49767 0x1aec35c89069787 0x9fc1418870978b)) (q (w 0x17943288680978f 0x1cbc10b82f09793 0x1d5a5e5c6f114ba 0x11f423d844b06ae) (w 0x1ec20a83cc979b 0x105630c84e50646 0x2f3e444863d1105 0x2f4649e83251201))))) (q (q (q (q (w 0xb4616b82d11151 0x22025e9c18104d9 0x255a5eac8890b9e 0x22925ebc93d0b9e) (w 0x24f25ecc89d0b9e 0x20625edc9010ba6 0x23d25eec8210ba6 0x22525efc5cf0bae)) (q (w 0x243a5f0c89d0ba6 0x250a5f1c9070b9e 0x1faa5f2c5bd0b9e 0x1c3a5f3c29f054a) (w 0x1ae449d4b1d963a 0x10ac2b8493b8d6e 0xc5a5f5c53f17d3 0x2fb6239899708a2))) (q (q (w 0x2fbe35c86bd1101 0x2fc623583d91639 0x2fce27a897d0de2 0x2fd643c85d31101) (w 0x214c5fbc0e912c9 0x2daa5fcc52d0d9e 0xc7c2384b6b8bae 0x2ff6017826897f7)) (q (w 0x1bfa583cb0704b2 0x2ffe35f85830d2a 0x297e223844514bd 0x158a600c41b0711) (w 0x5cc2c24c03882e 0x2b434d8271180b 0x301e36289bf08ba 0x30261ee81f30c69)))) (q (q (q (w 0x1a9c388871304d2 0x143c24a4c0b8d42 0x1c4c0f68a14981b 0x1bc43974a158e2e) (w 0xbc0f98190981f 0x1c4c356826904d6 0x2c1c1354c118e2e 0x8dc0ec4b0784b2)) (q (w 0x144c51a42378482 0x104420b83a88483 0x305635584909827 0x157260bc1971601) (w 0x96408d4c198a2a 0x18ec287872a8237 0x131437287129837 0x29c260ec5590e42))) (q (q (w 0x29c6379854508a6 0x18863cc87b30c41 0x157260fc4c708b9 0x308e2638c218a26) (w 0x3062612c6e1181d 0xf7431a4c27898e 0x30ae31d86729853 0x300a616c6f50e25)) (q (w 0xbac6124c0389a6 0x3082617c73b0a9a 0x65c2d24c218996 0xb7c29087249863) (w 0x30d61b3839e9867 0x30de28080d708d9 0x25ba61cc3dd0e25 0x13f44e04c3b86c6)))))))) (q (q (q (q (q (q (q (w 0x4400987ba987b 0x2e3c38e4c3f801a 0x443df4b8f8cde 0x303a620c953001a) (w 0x131422f4c438e76 0xb6e16d8720988b 0x5ac0b885831085 0x312635c8588988f)) (q (w 0x160207dc0fb1391 0x23544738c4b8c1a 0x158a626c30f062a 0x1b9c4744c4f89aa) (w 0x1e1e3c382aa98a3 0x314e30684d517fd 0x11b262ac6010dfd 0x152c2464c578932))) (q (q (w 0x316e375870298b3 0x1b8439a4c5d853a 0x3186259850898bf 0x318e0ff82010e3d) (w 0x3196189830f08b9 0x7fe0ff82010e49 0x1a12633c73b1389 0x187a634c71f0c76)) (q (w 0x31ae2fd87550f62 0x1e8e21187550f45 0x31b637183690915 0x31be2268499091d) (w 0x160a638c73714b9 0x1cdc6124c738bfe 0x18141098a6698eb 0x31562fd8c5498ef)))) (q (q (q (w 0x31e630c832b14f5 0x1bfa62dc29b18b5 0x31ee30c83c11552 0x160a63ec03d0b49) (w 0x320635c8c7f8aea 0xfb4641c3f30b41 0xaec15c8806990b 0x31f601d8c7c990f)) (q (w 0x1602644c6510d0d 0x1d144524c8b8aea 0x22aa646c8a7111e 0x323e47388e30e8a) (w 0x1c4a62bc44d18ad 0xaec648c26f0d5a 0x18042fe871c9927 0xb3c37789f2992b))) (q (q (w 0x22ec4cf8950992f 0x1cec45f4c99929a 0x1d144ab4c9b8e6e 0x256264ecc9b1186) (w 0x32744aa88c10e7e 0x327e1e58580993b 0x178c650c3690b59 0x15d463e4ca38ca2)) (q (w 0xfac38e4ca58d9a 0x31ca653c51d0ac2 0x77c3804c738bf6 0x2aa438041df8c36) (w 0x32ae01983169953 0x77a656c41d0711 0x6420efc61b14da 0x443d64caf8c56))))) (q (q (q (q (w 0x1d3a658c00d0026 0x32ce39787350ca2 0x32d637086510b69 0x32de22680d708e1) (w 0x162261fc8bd187d 0x17fc2c04cb982e6 0x1bbc38f4cbb8bf6 0x11bc1eb8508997b)) (q (w 0x330632b8a5c997f 0x330e161862b1389 0xc624cec7371339 0x1ecc30e4cc58026) (w 0x1ece0f3861d8f32 0x1a22326c7b90c99 0xa8c53047b98c16 0x331e26a855c94c3))) (q (q (w 0x305a664c6e90e05 0x1cdc6614c178da2 0x3400888589997 0x16b242cc91d0026) (w 0xda432884950d5e 0x1aa439a4ccd8bc6 0x32d466685ad167a 0x32d61b486e30ca2)) (q (w 0x96c0628ab31729 0x111422e4b95931a 0x1c943488722999b 0x1cfc4b48bae8e47) (w 0x8e44b484088e4b 0x32d2204c73f0486 0x11346364cb58bc6 0xda41d24c6d8932)))) (q (q (q (w 0xd2a668c5e3199f 0x334e236846f07ae 0x1c4266ac00b018a 0x85c5dd4cd78dea) (w 0x33666618c2514ba 0x1c4266dc6550b69 0x33760ec8a670c56 0x11bc66fc31f0709)) (q (w 0x338e290855c99c3 0xd2a672c0111955 0x11bc1eb8ce7801a 0x144c3cc4ce988da) (w 0x144c3cd4ceb8a3a 0x293c2da4ced8a3a 0x111460f4a4f8ca6 0x254c0098c40983f))) (q (q (w 0x33be31d87229883 0x19d2678c6db1861 0x13142ae4cf38c1a 0x90c11c81d899eb) (w 0x33e620e856099ef 0x1814304872b12a5 0x33f620e87d499f7 0x9b267fccc312d1)) (q (w 0x33dc1854d018d5a 0x25a432f87309a07 0x229a682c2b71556 0xa5c5574d0789aa) (w 0x183453d4d09980e 0x3312685c6c509aa 0x20e2662c36306d6 0x34364a580130022)))))) (q (q (q (q (q (w 0xc62687cc130ac5 0x11344c64d11818a 0xce619c83a69a27 0xe8a68ac6e90dfd) (w 0x69a68bca17069a 0x69e2d985ad0426 0x17e02f84390749 0x34661d28a17087d)) (q (w 0xe722bdc6070af5 0xe7268dc3a50056 0x3142374d1d869a 0x2ff65fe826a9a3f) (w 0x2974690c2170cc9 0x18ec5804d23984a 0x349e22a831a9a4b 0x25f2694c6571515))) (q (q (w 0x1cb2695c62909fa 0x9aa696c65905de 0x340a697c0d70582 0x32bc1344d03960e) (w 0x1a84353871117fa 0x34ce1fe86669a63 0x320a69ac65110c9 0x18642c0435386a6)) (q (w 0x2322641c6bf0646 0x8d40ec4d3798ca 0x34e63418999047e 0x158269dc3d90695) (w 0x194469c4c85990a 0x34f601f835c9a73 0x1afc30c832b12cd 0xfac1f385a092cf)))) (q (q (q (w 0x179469c4c85990a 0x1ed63da864e9a73 0x1582684c6bf1a11 0x182c3834d3f8a3e) (w 0x350e2a1848a9a83 0x328a6a2c1e502f1 0x10041bd4ca38dc2 0x352628d855c9a8f)) (q (w 0x141e28683af0a0d 0x1574286c51b1019 0x21ba6a6c1511a97 0x146c290885f0dc2) (w 0x354634b8bbe9a9f 0x214a5a8c6d316a1 0x15942b44d5384f6 0x35563a1870e8ad3))) (q (q (w 0x59c6abc95b10a9 0x356e27a84729ab3 0x21426aec6230e1d 0xc946844d5f84f6) (w 0x32a635f8ca89ac3 0x10226b1c3250c1a 0xe12204c6df0ca2 0x3d44dc4d65864a)) (q (w 0x10c5a549b9893e 0x359e31286889697 0x35a643185cf10d5 0x319a6b5c41d10b5) (w 0x19645cf830b0cee 0x14845e04677957a 0x35be39d8abc9adb 0x19d26b8c41b0ac1))))) (q (q (q (q (w 0x18c18d4d738842 0x35de6a5885e9aeb 0x217a6bcc15b1aad 0x35ee287851b091e) (w 0x217a6bec4210ac5 0x146c6a78d7b08aa 0x123c1ff837a9a9f 0xb5c2908a3e9aff)) (q (w 0x1cc4106824e9b03 0x188c4b481630616 0xaec63388690c62 0x35f44354d838e76) (w 0x361467f8d029b0b 0x12cc6c181630f8e 0x1cec4cf83dd0a0a 0x135c43482bb18ce))) (q (q (w 0x360e42e88610fd2 0x9c40988a390985 0x1bdc31c81cf03e6 0x195c0084a39875e) (w 0x1a9c35687ab0e56 0x9c413480cd017a 0x340c4b481f30c5a 0x18b60a88a3910d2)) (q (w 0x18b451cc50f1571 0x36164348d028c5b 0x16e42de8d350d01 0x361e0cc8b009a6b) (w 0x1a1465a863b10ca 0x147c205885f13f2 0x158c613885b0a36 0x342462e83251572)))) (q (q (q (w 0x1b4451c8d3512ce 0xbfc4b4885303b6 0x544316880d1b0a 0x219c42b882f10d2) (w 0x218c43686bb09ae 0xba455d873083b7 0x21a40ed8aab0cb2 0x76e6ac886109ae)) (q (w 0x217c316c51b1699 0x3bc0788967901a 0x3a45a64cb581ba 0x165414b8d409a6b) (w 0x2de40c686b104e2 0x3cc07b89669a83 0x1724432496781ba 0x272442d4d8590b6))) (q (q (w 0x1f1c28d841d10be 0x143c0a88163101a 0x35ae6b587c69393 0x20324b3c9671391) (w 0x353e6a789c982a2 0x4440b1806d1ad5 0x353e6a787ab019a 0x76c19f85e9074d)) (q (w 0x1074435885b0e7e 0x58c08287c70842 0x1eac2058d830a0e 0x158c4b38d4f196a) (w 0x35e43f48ab909ae 0x256c42a8d5310a2 0x259e6ac886110ba 0x272265ac0cd1a81))))))) (q (q (q (q (q (q (w 0x21bc55c8d418a42 0x35ae2908ab89a9f 0x215442e89671a9d 0x21846bc87e912b6) (w 0x34c460549679ab2 0x353e15d8d569a63 0x2c426c1cd5310a2 0x1c445a781f30b22)) (q (w 0x9ac13886ad0d66 0x21444b380d11b06 0x10844de4b119aa6 0x58c437886b0f8e) (w 0x2624dec73b0e8a 0x217c4de81690852 0x44407980f7008e 0x6441a581e900c6))) (q (q (w 0x7c6019886103e2 0x21543a28a8510d5 0x7c419d885b12b6 0x131427684fd0022) (w 0x2d3c4cb8c371956 0x9ac13886b304b6 0x3446ac886110d2 0x2c446a9885112ce)) (q (w 0x7c66a988511a9e 0x26f6019858f0321 0xc7c588c3550705 0x354c4288967169e) (w 0x1acc183826a986f 0x162c0c84d4f81a2 0x162e1368ab30d6a 0x16cc28d897110c9)))) (q (q (q (w 0x13c026885f101a 0x360e06e80f701e6 0x1f1c2e4841d186d 0x2d2c02e885f10ca) (w 0x216c6c18111091e 0x21844de81910676 0x21445a780d11ab2 0x35da61bc9671aa6)) (q (w 0x18c08880f701e6 0x62461b4d838696 0x9c261bcd5310a2 0x360c61b8d89860e) (w 0x162c358825b0f56 0x21b43f484dd01a2 0x142425a84b310c2 0x7c40ad8b4f07ae))) (q (q (w 0x355c6a789971ab2 0x162e6a9885112ce 0x162c6c1c0331b11 0x3446ab8d4f169e) (w 0x162e6a9885112ce 0x1a9c13583071aad 0x21444b380d10b16 0x2cac437458b9aa6)) (q (w 0x14360a8850c9a9f 0x353c3708d4d10bd 0x131414b895b10aa 0x1a94353899704d6) (w 0x259c0688d5910c2 0x7c44368d5310a2 0x2efc60d85a09a9b 0x3dc6a34c1b86aa))))) (q (q (q (q (w 0x143c6bd872b0916 0x11342ae8983101a 0x1b9434a8c1b10be 0x1b342e48aad0e06) (w 0x306e1bf86b710ca 0x21a42878d051aad 0x353e6a988510b16 0x35ee4ad815110a9)) (q (w 0x21b460d8d4f0ab9 0x259c2c58d4d03e2 0x306e14b8d5910c2 0xa5c60d898510dd) (w 0x306e0f8886d0d6e 0xf5c1a58c61186d 0xcc35881f11ab2 0x9c43598b4f1956))) (q (q (w 0x256c42a815b04b6 0x259c6a680d104d6 0x1acc4cb8d5310a2 0x21444b380d104d6) (w 0x35e43f44c379aa6 0x356443084dd18c3 0x30da6bcc1f110da 0x306e6bc837f1836)) (q (w 0x4440a880f71aed 0x256c655885500c6 0x9c4359825b169e 0x21444b380d104d6) (w 0x35e46ac88611aa6 0x21ba61bcc1b10b6 0x12cc25a82fd0e5e 0x2034284885519c6)))) (q (q (q (w 0x444079813912b6 0x2e541eb87ab00c6 0x3445a78997131a 0x162c6a68d5910c2) (w 0x7c46a9885112ce 0x30dc60d885b1af2 0x2e4e19e8b928b17 0x18c08880f31a95)) (q (w 0x353c1be839e9a97 0x15741d583d11596 0x1eac01481390a12 0x217c5c984731a96) (w 0x1144226826d1566 0x30dc2c586b3089e 0x7c46bc8c1b10b6 0x354c428896701a2))) (q (q (w 0x165a0f8cd5910c2 0x1b3c23e458b96ba 0x35642ae886092cf 0x146c6bd880c9597) (w 0x217c6ac88611596 0x3182565c1f10942 0x35644308acb09ae 0x2b2e0f884a710ba)) (q (w 0x2e4e3a8878d0661 0x9b4559cab30321 0x1aec056897e9837 0x2e1e2e18b86986f) (w 0x35c2630c6ef0e41 0x13742ac4d4b8a42 0x141c0c481da9a9b 0x4340ad82710fd2)))))) (q (q (q (q (q (w 0x7344288aab1986 0x1b8442e872504f6 0x7c46ac88690936 0x217a0edc73f10a6) (w 0x21840ed850d8a1a 0x21820edc50f1ab2 0x158a286cd590a1a 0x2174567c15b159e)) (q (w 0x21ac20d850d0936 0x7c46ac886103b6 0x16520edcacb10b6 0x301a0f8c6270312) (w 0x3504437450d864a 0x76e6ac886103b6 0x21b2661c5d710d5 0x354c42882bb1a9a))) (q (q (w 0x58c3f487c7083a 0x216c6ac886102b6 0x15623e3c1db1596 0x76c2ae4d418836) (w 0x1fa20edcd5910c2 0x354e26e8d4f82b6 0x11c401985911a75 0x9ac35686b30e2a)) (q (w 0x97c42e89e504e2 0x21ac20d8acf13cb 0x216c6a9886d0e8a 0x12043f44acf898a) (w 0x1c4c4f286ad09ae 0x354c43649e5898a 0x21840ed8acf13ca 0x357c3e38acb1ab2)))) (q (q (q (w 0x15820edcd5710a6 0x1b1454847c78a36 0x2a461a789fe93cb 0x3582565c5790b29) (w 0x1b544b04acf8ba6 0x355e22684909aa7 0x1a126acccff0ced 0x106c33a4d5f8816)) (q (w 0xafc28089949ac3 0x35e60f28c6a9aef 0x190c1a883f107ed 0xfde3698aee87e3) (w 0x11aa577c6bf1895 0xc942c24c4b889a 0x36264cf886c9af7 0x362e251833b08d5))) (q (q (w 0x26fa6c6c4971411 0x16ec2c14d8f864a 0x14442ae4d918aea 0x1b9c4ea4d938992) (w 0x23542e78c4c93ab 0x11ac018846c989b 0x13543608c649b2b 0x9ac12d8caa9b2f)) (q (w 0x366e2388d9984e2 0xc326cec0d70572 0x95434f4d9f8142 0x2ae26d0c3150626) (w 0x138c6324da38a32 0x19643984da58d82 0x367e0678d9e9b4f 0x7cc186818d0c69))))) (q (q (q (q (w 0x36a6135827104b6 0x2f46d5c0cd0619 0x1c4c38a87451b52 0xebc13d88750576) (w 0x130647384b70982 0x23226d4c15b0fe1 0x1c944754dad9b2e 0xcc1368b2b0d4e)) (q (w 0xd2c14b82b709ba 0x11c46cd84a70fe2 0x23746cf89971b3a 0xebc62688e31b5a) (w 0x12dc26086b70dfa 0x9ec43a84bf097a 0x4846a48814989b 0xd1c46684dd061a))) (q (q (w 0x3674238849b0fe2 0x365c4648d9f132e 0x12fc25b84c1189a 0x2342090c27b10ea) (w 0x486448812102ce 0x265a25fcda50fe1 0xcf423944c1894a 0x175c55340d581aa)) (q (w 0x1602626c30f0622 0x188c46a86b90ba6 0x367618a830f0c16 0x262618983111311) (w 0x4846d2c27f1155 0xd942d641219122 0x36c636f865d1b5f 0x9c26d9c5d50b09)))) (q (q (q (w 0x19443954db58306 0x9fc4484db78dbe 0x20526ddc8ab1b73 0x126c4c14dbd9312) (w 0x1b8c6504dbf889a 0x370e3688dbc9b83 0x16ba69cc6df1a71 0x341864dc58362)) (q (w 0xcfc1cf4dc78026 0x370e6e188cc9b93 0x372e14982b90255 0x235442b86b91b65) (w 0x9c40b9818d0302 0xc54187830d1b96 0x5440944db39b3e 0x2a413584810526))) (q (q (w 0x2332054cd9f1b66 0x126c4688d9f9a92 0x49a6d9c4c5094a 0x12426e6c15b02a2) (w 0xafc38b4dcf8dc6 0x1fc40a688149ba3 0x234446684d71312 0x12aa0a6c4a90942)) (q (w 0x135c6d44dd382ce 0x5346e9849f11a2 0x53636888c91a6e 0x26264c481511029) (w 0x1b440a6849b119a 0x4440528dcc829b 0x374e03b81109b53 0x34da6d4c0771b51))))))))) (q (q (q (q (q (q (q (q (w 0x23443f8c7f109ae 0x34de464816702b6 0x30c24dac6e31369 0x36aa618c3150622) (w 0x2e646e54dab8142 0xae425f4dcb9b6a 0x12840a88dc2897f 0x174c2c24da99b52)) (q (w 0x9c40b98da9118a 0x232418a830f097e 0x36ac6e588d50152 0x96c0c0830c897f) (w 0xaec6d4c26b04e2 0x21d46d584bf11ce 0x224414081db04f6 0x21d225fcdbb0242))) (q (q (w 0x1aec35e88c90152 0x2a60908dbb097e 0x1cc2090c33b08dd 0x347225fc6570a9e) (w 0xaf43884d1d9a36 0x12426d5c6310de2 0x2b4a6ddc48f07fe 0x154a569c3130622)) (q (w 0x370e247849107fe 0x372e23683d708dd 0x25ba65fccbf08d9 0x17346184dd586de) (w 0x1b9c4e645cd8db6 0x122c027848e939b 0x375e1b8848c9863 0x12426ecc6230b29)))) (q (q (q (w 0xf643874ddb809a 0x34843974ddd8696 0x14644e64d218e56 0x377e03081c4939b) (w 0x9fc45586d11311 0x152c00849899122 0x113424c8c3c9bc3 0x2b460658ad09bc7)) (q (w 0x37326f2c44d0936 0x12842468de7897a 0x3c62688c506d6 0x37840934de981ee) (w 0xdac6f1848d097a 0x37a46474de1801e 0x36826f5c8ab0dfa 0x12dc6e64da18da2))) (q (q (w 0x37b6226849b132e 0x1b9c6d088751b5a 0x22ac6f588e70d6e 0x23ac466800f04fe) (w 0x3dc5688de09b5b 0x37a44714de1889a 0x36b413f88ab0e7e 0x22440548989119a)) (q (w 0x1aec22c8d369b5b 0x126c6f389809bd3 0x3c6f488c9089a 0xa4c5894de781ee) (w 0x238c6ce87110e1e 0x37946f088c5189a 0x368437286e711ce 0x126c6f688750d7a))))) (q (q (q (q (w 0x379c475800f11ba 0x232435d8d3691d7 0x22440548da511d6 0x53445540a99b5a) (w 0x544455414d84fe 0x23346de88eb84fe 0x2a644886d10152 0x2d62589c40b0ab1)) (q (w 0x2d661b685790346 0x367635086ab1861 0x23326d0c27b10e9 0x37407b8dad95a6) (w 0x17362e688569b7b 0x37862178337073d 0x22aa4eac63d13a9 0x23446f2cdb902ce))) (q (q (w 0xae46da40a98152 0x37a612486889bcf 0x37ae068833b08e5 0x17ac46c85cd1189) (w 0x2fb22e6c5dd0bd2 0x34419e8111009e 0x96c22a80aa9bdb 0x42055c0f1017a)) (q (w 0x15c2519c4931466 0xa0442b4def8a76 0x371e0088dc69be3 0x371a66bc62319ad) (w 0x8243424dc791ba 0x375e07b8dd69be7 0x37845194df58a72 0x28ce03180f706d6)))) (q (q (q (w 0x4826f0c1f90c6d 0x15e42cb4df788a2 0x37ee29a8a369bf3 0x130a6fec747140d) (w 0x1cc26ffc5370dee 0x2242700c3fb07fa 0x1aac3874e0384f6 0x38161e783d308d6)) (q (w 0x381e37183690b69 0x30c2704c1f70c6d 0x11544da4e0b88a6 0x383e03b88e49c1b) (w 0x384637882c5167d 0x3362709c4270d0d 0x143c6184cd98e6e 0x17a419d839c9c2b))) (q (q (w 0x1a0270bc363084e 0x6b42fa4e198cb6 0x38761b283a49c37 0x20546d98dbd0221) (w 0xaec6d488eb00c2 0x215c455887501a2 0x2244140827f04f6 0x18c1fd839e91d7)) (q (w 0xc326d4c0f7091a 0x1d6a6d9c0f701e2 0x1ac1864dbd88a2 0x3a44664e1f80c2) (w 0x4440a8849b102a 0x21d4068827f1156 0x388606e889104f6 0x3747108dbd1c3d)))))) (q (q (q (q (q (w 0x34414088570152 0x36f6448827b10ea 0x2a444880ab1b59 0x6046d98dac8153) (w 0x22426d6c89104da 0xdec2454ad395a6 0x14241da84b31c43 0x6843598e239b96)) (q (w 0x344c18181bd1556 0x36cc0ad8cab1b32 0x233424d8b5f01ee 0x23746d686a715a6) (w 0x387c06888eb1bca 0x9ec43a8dbd0152 0xa0442b827f1156 0x367c40a48eb9122))) (q (q (w 0x23ac08881510936 0x3446de80a91c3e 0x9ec42b88ab10ea 0x3794468828104fe) (w 0x1a12054c4c51122 0x1aec22e48159c02 0xc4c26280a91192 0x68c0e140a9861e)) (q (w 0x71c5cc8e1e91d7 0xff46e34ad38306 0x1abc22785ad074a 0x265c6f683350d4a) (w 0x236403b84a708e6 0x2a42e985bd118a 0xc3246cc0d10b72 0x2b0412c81c3139e)))) (q (q (q (w 0x2d7413681eb1c3e 0x60c6da8ad31732 0x232406888d911aa 0x379446888dd1b2e) (w 0x37aa46cc5b911ce 0x235446489cf894e 0x176c2ea8d97118a 0x379446888d910ae)) (q (w 0x224242bc8e70152 0x92c56948d99be2 0xe0c20e87cf11b2 0x231462688e30b9a) (w 0xc3c18880d1139e 0x379446880a91122 0x1f3e26a845c8b9b 0x23666f28d9711a1))) (q (q (w 0x9b4359814d132d 0x16140b980d10152 0x173446a830f062a 0x236446486b71122) (w 0x22446d088e710ae 0x34424d8a08829b 0x36e40ad88aa8b9b 0x21d42e688c90fe2)) (q (w 0x234446a86b91c06 0x262446680a91bca 0x323c4f788748fe3 0x224413f827b1156) (w 0x238c31186fd0152 0x312a0a6c14d0fe2 0x173443a48578676 0x2a435d86bd1192))))) (q (q (q (q (w 0x34da46ac989119a 0x313446284a110ae 0x379446888d5029a 0x2a44c488cd0fe2) (w 0x123a054c8911b4a 0x1abc2c9414d88a6 0x224605e8b988fe3 0x37da462c437074d)) (q (w 0x1cdc38748d1817e 0xe9a46ac6f10c46 0x13d423548d980ee 0x13d439c897c91c7) (w 0x2626068826c91cf 0xc408849ef980a 0xebc2a94a098056 0x312e707811095a7))) (q (q (w 0x34a2626c53f1981 0x323e39e83ab0856 0x1eda08dc2ed0235 0x349a660c0bd019a) (w 0x1b8c246848f06ea 0x2ec06387b69a4f 0x31e10686668177 0x60c694c25904d1)) (q (w 0x276e11889da9a6f 0x365e0d082350389 0x367e01884690699 0x16d26d0c6df0b59) (w 0x63a6d2c6510dbe 0xb143f74dad8066 0x71c10381c29b67 0x6726dcca6704ce)))) (q (q (q (w 0x36f62d085a50406 0xb1a044c4290111 0x2aba058c0b1016e 0x3143ad4dc789aa) (w 0x114c6fd475b88a2 0x10bc0084de589d6 0x175c4a14deb884a 0xa440ec4ded8b92)) (q (w 0x37c6389870f03ee 0x34364a5800d1a19 0x350e37084531a85 0x29426fbc0bf08dd) (w 0x13cc4e04a518dce 0x37ee1f3835e9383 0x1e7a701c25b0f3d 0x383e030806b1732))) (q (q (w 0x11ea5a4c4431691 0x1b645934e1f869e 0x311a593c17102da 0x389e4218e258c1a) (w 0xc7c1928b4f1079 0x38a60b8816b0b0a 0x9ac14b8b2d08e1 0x2c5c4254b2d81a2)) (q (w 0x2f4e06c8bd29c57 0x35ea689c4991a25 0x1e7a716c17102d6 0x2ffa717c0bd019a) (w 0x38ce4218e318c1a 0x25fa71ac4a71319 0x188c426497f8d76 0x182c34586e7188e))))))) (q (q (q (q (q (q (w 0x38e613f88349c6f 0x2b2a71dc4f50b99 0x210c42281830c46 0x38f62dc85d30b92) (w 0x20d471fc27f1065 0x390e359826c9c83 0x20ba722c183173a 0x20d2723c8330502)) (q (w 0x3926419827f02ce 0x392e5338e2f1b31 0x2d745ab80771b71 0x188c71e85951076) (w 0x392a6dcc1831092 0x70c2cb81a10346 0x20ca726c5791c97 0x38f44254e4f8502))) (q (q (w 0x176c4174e3d8bae 0x6840df4e3d9c7a 0x60c69b81d913b6 0x17642e1882f108a) (w 0x212431186311096 0x2ada728c5b90576 0x12640904e538312 0x1b7c55e4e55889a)) (q (w 0x36e44214e578ca2 0x340a6dcc5b90b7a 0xaec1858b3f0492 0x1bc44248cff1092) (w 0x340e419884f1c72 0x38bc0ec825904d5 0x1dc5208d97148a 0x39662f282491092)))) (q (q (q (w 0x1c843728e370e21 0x544405852105be 0x340c41986d10576 0x38f4681ce491082) (w 0x38de419827f106a 0x20ec1408e59105d 0x9fc41a82bb1c6e 0x36e44224e379066)) (q (w 0x20cc140882f1c6e 0x210c0688db49b73 0x20bc35d86b9107a 0x340a71bc8330502) (w 0x340e4198e391b72 0x210c03b81831c99 0x173c41d882f108a 0x16e471e85d90b86))) (q (q (w 0x36e6681884b1092 0x212403b81831c95 0x20ec62385790bbe 0x18f420d866b108a) (w 0xb7c2908c33183a 0x5444058281105e 0x39244208d031096 0xaec71b86d11b72)) (q (w 0x3076419827f106a 0x34dc6d589db141d 0x213c4e2860b188e 0xaec6dc8e37183a) (w 0x9fc1408835105e 0x2d6a507c8331092 0x29ca5adc1830bda 0x2124138826b02f6))))) (q (q (q (q (w 0x20cc39d8e3894e7 0x15e46504c1d941e 0x5b43a28e2a9943 0xf241c14d0382e2) (w 0x340e6818e389b73 0x6840d18e2f14e5 0xdd44ff883e9c57 0xd3c0688e2f107a)) (q (w 0x21044ba85b504d6 0x13142ac49ff9c92 0x20fc35685190e2a 0x20f40688b5f04d6) (w 0x1614716860b063e 0x20ec4218c470836 0x5c40b585e70bc2 0x20f271cce491082))) (q (q (w 0x3442d8883f1522 0x27fc13586a30dc6 0x20bc7158e3912ea 0x392442088330502) (w 0x1d1442582bb0c76 0x340c422827f106a 0x283c4198c1d109e 0x2a460a8880a93ff)) (q (w 0x9fc41a89ff1866 0x21044198c1d109e 0xaec71b49ff9c92 0x2d6a4ffce4113fe) (w 0x20bc41d88431ca2 0x212c2ec85d70b9e 0x390450782bb0e8a 0x27fe41986d113fe)))) (q (q (q (w 0x1a7a507c3d90691 0x5c40b786c10886 0x5c40b68b1696b7 0x107426e8562962f) (w 0x20f459a87e6983b 0x213405680d10192 0x6840de4d0393fe 0x6041388aab0606)) (q (w 0x2124078879f00d6 0xdd47178e3f106a 0x58c67c87c49c57 0x59c420848f0a1e) (w 0x2aaa3e2ce3f106a 0x60c70781c30342 0x2b3c42185e11b6a 0x1f1424d883d09aa))) (q (q (w 0x21240b388411c56 0x20d437189ff109a 0x38bc1b4883b1c7e 0xd223e2ce4706ea) (w 0x16542cb884b0c4a 0x15e40c18cb50836 0x135442185590bc2 0x213435b883d1c5a)) (q (w 0x210a715c37f13fe 0x38a425985091bce 0x34424d85cd1b96 0x213435b850f1c56) (w 0x20bc71f883513fe 0x32d26f3c5571c9e 0x38b426a88430bc2 0x3c424d879f107a)))))) (q (q (q (q (q (w 0x379c24a848b01ee 0x20bc4ff884d0d6e 0x32d637187c51c9e 0x143c29d8963109d) (w 0x127c4dc848b1016 0x202e4ff884d1066 0x1b8c4058cb51081 0x38bc70749b98f8a)) (q (w 0x60c0e381a3196b 0x212c421824916ce 0x26e42dc85d70ba6 0x38fc41a8e4f105e) (w 0x2ae442049b98f8a 0x56c41e81670fce 0x3c4287879f1a26 0x12844da848b01ee))) (q (q (w 0x1b8c3e289b91076 0x423e2ce3f106a 0x18c2468a170806 0x2aac1358e2f01ee) (w 0x21242d685b30426 0x1acc71f88350dc6 0x12843e284530d5e 0x38cc42549b986d2)) (q (w 0x26e42dc85e30bbe 0x12043f384e302d6 0x20f471f88350d66 0x27fc42687c5089a) (w 0x393c0c1882e9373 0x210c57880ad04da 0x12043f384e3159e 0x27fc4268e3f106a)))) (q (q (q (w 0x113441e89b91076 0x1f163e286b30882 0x26e65558d3703b1 0x6fc2ca81a10c4e) (w 0x20bc12485790306 0x174c2ed884b1086 0x20d442485b90bae 0x6844dc4b679c7e)) (q (w 0x21241248627037e 0x60c2ca8e3f106a 0x380a4dcc5e10af2 0x68455582691662) (w 0x21240df81c70346 0x336a598ce3f106a 0x173c7124cdb8342 0x2e526f3c6b71086))) (q (q (w 0xf645324b9588a2 0x16542cb8e0f14cb 0x165453285969c07 0x17840c18e0294cb) (w 0xa0441789ff0af2 0x212c6818e271066 0x20fc4ff884d0d6e 0x29ca701cb670f8a)) (q (w 0x38fc41a88491556 0x29ce4198281105e 0x1cfc2288b2d109d 0x377c4ba86810f3e) (w 0x60453981a10caa 0x182c41e831f1662 0x5ac6238e2d0b0a 0x27fc42686b702e2))))) (q (q (q (q (w 0x38fc41a824916ce 0x380c4dc88430bca 0x340c4198281105e 0x2a5a3cfc7c5107e) (w 0x2a424bac73f0ca2 0x26e44ba884f1632 0x27fc42688490492 0x1dc52287c5107e)) (q (w 0x20d43cf883b0bce 0x20cc140882f1c7e 0x1f146f3884a8f8b 0x29924dcc9ff109a) (w 0x1f144dc85790306 0x1e7c41d85e700ee 0x27fc4198281105e 0x1f161568d368f3f))) (q (q (w 0x60c2f68077038d 0x38fc41a87c513b6 0x106c6a6482f9092 0x202c39a88410a1e) (w 0x169441f884f069e 0x5c40b68b27162e 0x27fc42688330da2 0x1f9c3cf88450b86)) (q (w 0xae435386ad0d66 0x84c7178db504da 0x60c71f8835033e 0x32d2427c82f1076) (w 0x83c42749b980c2 0x276c0c189b9037a 0x212471f88350f8a 0x143c1c08558909f)))) (q (q (q (w 0x12544df85a51082 0x2cd4271883f1016 0x1a9c359883d0fce 0x14405680d10192) (w 0x6ac6da8269009a 0x26e40de884f1556 0x20cc368817102da 0x20d43e289db0306)) (q (w 0x27fc42688491c7e 0x20ec3cf88450b86 0x26e40e347e7905e 0x276c3f3884b0bd6) (w 0x20d442481830f8a 0x1a7a3f3ce471c7e 0x1e443be86e9088a 0x2d7c41e832506ba))) (q (q (w 0x20dc002816f08ea 0xc7c6238619108e 0x213435b816b0b0a 0x16942d183ef13fe) (w 0x16f441986d102e2 0x1e7c42287e71086 0x296c327400582da 0x20dc0e486e70dd2)) (q (w 0x311c3068619108e 0xfbc4ff884d0d6e 0x1b440b885a50b46 0x1f9c42185bd1066) (w 0x7260b6879f108a 0x110441e84a7169d 0x20ec0e4869f16b6 0xc7c002883f06aa)))))))) (q (q (q (q (q (q (q (w 0x210c2de85850b4a 0x1adc3cf88450fce 0x20cc4ff884d0da2 0x5c40b5816f02da) (w 0x5ae32b8e12800b 0x5b60d1836d0b65 0x16002827b1061 0x15720b7c659173d)) (q (w 0x102c2b041718a32 0x38321aec50f0393 0xcc1a4461981e2 0x18a421a86888c9f) (w 0x1f9e25089b48f3f 0x20ca405c2bf1435 0xc542bb4005800a 0xef618a83bc8aef))) (q (q (w 0x367a417c3e11bc1 0x1cec6d5483187ae 0x20d639b8e569067 0x215a41bc0d11981) (w 0x129c468483b8932 0x18662508618907b 0x234a405c7451015 0x1cf45f5483f8952)) (q (w 0x210e2de8ca49083 0x3842422c3d11c09 0x17946cb48478e6e 0x212e24c8e169093) (w 0x1fca426c5e519b5 0x1b5c61947f389da 0x215e25188de909f 0x2eca468c5bb1485)))) (q (q (q (w 0x1bc45ba48d38ba2 0x26e62de8c8091bf 0x323a4ffc4a11465 0x1b0c5284a1b876e) (w 0x284639d8a108d87 0x2fca467c73d119d 0x3445f64a338e72 0x29463608aae9487)) (q (w 0x29ea310c5fb0c41 0x1b0463c4a5b8d8a 0x29ce3478aac94cb 0x360a53dc6e11a45) (w 0x1cfc67f4a918062 0x2bae36c8aea955f 0x31ea577c5cf15dd 0x7740ef4b178d7e))) (q (q (w 0xfc629483f083bf 0x3562593c6df1965 0x1cec33b4b2d8e7e 0x16c435185b48cef) (w 0x16d62e08c168b63 0x3352468c6d311a1 0x137c5324b3188a2 0x2c5e1e18b1694cb)) (q (w 0xfc20efc6bf03bd 0x1b8466c43f1881e 0xe8c0188d1696b7 0x172c2ea893296cf) (w 0x131c26983a896eb 0x2fae0098ce49767 0x1a7a5f6cb3b1b09 0x38c13a82c7077a))))) (q (q (q (q (w 0x11f46a9835706aa 0x1436b80a908f2 0x110c3608325064e 0x9d622186c108ba) (w 0x2de05b80b30555 0x2972155c0051725 0xf6438b43bd8e72 0x2fce1eb864e9727)) (q (w 0x372c019858f0695 0xc6a2c7c0d1169e 0x1acc01488e500c2 0x305e1aa85a091cb) (w 0x24dc6584c338aea 0x18ac1618716988f 0x10dc25185708587 0x31ee39d8dd098f3))) (q (q (w 0x1a3634d868d08bd 0x18d2640c0390339 0x17544374c8f87a6 0x3c00480da994b) (w 0x1df43d485309963 0x1ea626285628a63 0xc8c659c60f0b01 0x344265ac69b0d1e)) (q (w 0xe342364cc181b2 0x4aa1c6ccc108e2 0x2982095c1470292 0x117c22e87030046) (w 0x1d8c05c4a61800a 0x369a3a8c0050ea2 0x1d8e15b8aab12d2 0x2ace0688ab31311)))) (q (q (q (w 0x388a66acb291229 0x335406885cd0936 0x6f40ca81a1124e 0x24944798aab13b6) (w 0x964353806b1256 0x60413882b90576 0x2f4c3598e3501a2 0x2aac0d08e2299ab)) (q (w 0xc0c1dd8b85037a 0x36540888cbf02a2 0xaec353806b0012 0x3440c082710572) (w 0x33665e986b31c6a 0x119401a83df00fd 0x20746b6892287bf 0x2062232c7f91242))) (q (q (w 0x23fc3fa89011ada 0x251c6b6882299b7 0x336c58887ff128a 0x17c4342840b08ca) (w 0x16e40d082130e5a 0x200c60e87dc99cb 0x33945558af911f6 0xc7c1a383430c72)) (q (w 0x6f40e383df08e2 0x54417e8303060e 0x1ab4353806b02c6 0x9c415c82bb056e) (w 0x1acc71a80d10302 0x6f21efc49b17a6 0x2aac4ed8ce58426 0x17ac4174cff8c0a)))))) (q (q (q (q (q (w 0xd1c5608599006a 0x340c1ef8cd49a07 0x9c45ae82bb19b2 0x344004806b0302) (w 0x3356284847087bf 0x33661d683b9062e 0x25c2681c34b08e1 0x35c44ab4d118a36)) (q (w 0x146c4914d23965e 0x14644164d4d8a42 0x24026a6cd4d103a 0x23fa691cb2f1a46) (w 0x348e69189551ae2 0x22a26a9c51b1ae1 0x247a6acc6cb0da2 0x157428d891714a6))) (q (q (w 0x1a6c23e4a5389ba 0x1b7428d860d0b06 0x1ff43f687f9100a 0x13747184a5394a6) (w 0x294c41087e51052 0x23fc6a9892094a7 0x23f26a9c9551056 0x2f7e5ef89390ba6)) (q (w 0x24ee49d8d5314a6 0x2aac4b888490ffd 0x294e15c88030ff2 0x2aac57c8bc11005) (w 0x1cb40de8d4d033e 0x54417e8303060e 0x1acc66c806119fe 0x60c13686a70d5a)))) (q (q (q (w 0x126c1ef80d11122 0x354e15c82ad0576 0xedc301843b0d09 0x67c2f88aab0762) (w 0xc1c0de81c70346 0x18467f81630606 0x9b4359825b19b2 0xaec25383df01a2)) (q (w 0x1cb267fc2b9055a 0x254c17e8d6d860e 0x13742388b2b0d4a 0x253c401834b0a12) (w 0x182430283b10776 0xaec14b84a701a2 0x3a45294d838572 0x157426e87e50fda))) (q (q (w 0x25c44a24a538572 0x353415d8a53176e 0x12c2db85f1128b 0x1cb410d846519b6) (w 0x294e0cf82b90576 0x14c2d4840106ed 0x67c6ef8a530432 0x1a9435586af0636)) (q (w 0x196c1bb80528b53 0x12cc6814a538432 0x336a6c2c551075e 0x36143988465128a) (w 0x17c4529821b011a 0x2360cf82b90576 0x119466d8d7116dd 0xffc6c244659a9a))))) (q (q (q (q (w 0x119432f873116aa 0x377c04688491276 0x129c2d48cd9033e 0xae415d82970936) (w 0x360c4ed8aab02e6 0x354c67f82ad07be 0x41c18382fd02a2 0x12dc681408d81a2)) (q (w 0x11443ad8129075e 0x3440a8808d08cb 0xae415684a707be 0x3362046cd53020e) (w 0x33522d4c0d111ca 0x10743ef48e58696 0x226249dc5630836 0x36424a2c6cf0da2))) (q (q (w 0x13743f04cd58c1a 0x43c0464cdb8f82 0x8c408781c4811b 0x1ebc262893a9a07) (w 0x129c0cf81631b36 0x344135825b0d66 0x354e32f87349277 0x35344b4850f1a9a)) (q (w 0x1d2a6c1c1d50aba 0xeac38a8d851aa6 0x1314238834b07b2 0x17c40a883011b06) (w 0x129c1ef893b1a06 0x1ab43538db50936 0x9c40bd826b0d66 0x11c23a5c0d1011a)))) (q (q (q (w 0x252c1a5841b0f52 0x1d2c0ec83b111f6 0x1acc6da84a707be 0x9c40bd826b04b2) (w 0x23923a5c0d1011a 0xec41dd86030e22 0x13145038d229277 0xb344b48d4d0aba)) (q (w 0x54449d89db0616 0x36d425383df02b6 0x9ac12c86b30d5a 0x344046827102f6) (w 0x24ea3a5c74b0936 0x1ab46da83df02b6 0x24ee068826b0d66 0x24ec3a2815b0a11))) (q (q (w 0xec41dd834b08e2 0x1acc6da84a707be 0x1d2c068808d04d6 0x23fc26e87f49277) (w 0x157466d8561083a 0x1cfc6a6815b02c6 0x54424d84a70e8a 0xed44724d038e96)) (q (w 0x14c1bb88e58756 0x35342ae4d2399b2 0x348c50384c51b07 0x43c4b482151092) (w 0xc2c3ac815b020e 0x24ec0ec81511a06 0x9640bd874b0492 0x9c435686b304b6))))))) (q (q (q (q (q (q (w 0x3440468db504d6 0x23624d84a707be 0x24c4029852d1c3d 0x67c4958969042a) (w 0x14b416f8a488e97 0x12c2db493b81d2 0x1cfc2f8865f0436 0x1b3c185893b1262)) (q (w 0x340c083874a9a07 0x377c0a8881f01d2 0x276c0ec8061033e 0x96444d817b118e) (w 0x9c435386b104b6 0xf7c0688db504d6 0x126c48a84a71256 0x19842a8474b811a))) (q (q (w 0x1ad4396872f089e 0x34145d785f09a07 0x23946c24baf856e 0x1aac3578d0291cb) (w 0xae415d8baf11ca 0x294c3984baf9556 0x1a9436f88e50be2 0x377c58c8931175e)) (q (w 0x119413288c7033e 0x129c1ef80d119fe 0x2aac15c849b122a 0xab44ed82bb125e) (w 0xbf4046881f1256 0x99608781070e96 0x231c232c19f0379 0x43c13288910306)))) (q (q (q (w 0xab44ed8aab07be 0x226c046892b0e96 0x29b4474408d811a 0x1d2c183808c84cb) (w 0x2f9458f408d82a2 0x24c43b18d05125a 0x32fc35b84b31656 0xaec183831f125e)) (q (w 0x24942628173052e 0x290c4c4826b08de 0x3c12d84511122 0x2340ad892b01a2) (w 0x3354492474b87be 0x5cc0c1892d124e 0x6f435b86590cbe 0xbf4181892f0436))) (q (q (w 0x1d8e49582bb1556 0x24bc2ba860d0b0d 0x29345088927125a 0x163c4ed831f1482) (w 0x292c0b986b908de 0x9c449286b304b2 0x24ac3b18db504d6 0x3dc026804702a2)) (q (w 0x23406880610222 0x11e1ef874b118e 0xc7c5208a2b124d 0x11bc2c789db0b72) (w 0x96452581730d72 0x9ac13889250d66 0x54407b892b1b6a 0x23406880610222))))) (q (q (q (q (w 0x161e1ef874b118e 0x161c15d8b19125d 0x54440f80471262 0x44444d80f7122a) (w 0x231c04680d100c2 0x16a2023c3df0e96 0xaec1ef81c51bbe 0x2cc22c3c1830572)) (q (w 0x60c0e2858700ee 0x34622c3c08d0606 0x11940ec45a986fa 0x33641dd806113b6) (w 0xae4359825b197e 0x9b415b82bb055a 0x2341ef80d104e2 0x1d2e18d8cd888cb))) (q (q (w 0x84c0d08a970b51 0x32fc1dd83b503b2 0x1d2c2288b3101e2 0xf7c15d82ad060e) (w 0x6d40d8817b0306 0x444026816302b6 0x23406884650366 0x36645af80fc8b53)) (q (w 0x54402685a904d6 0x23406881b30222 0x38c448f45a988ca 0x146c5cd8bfe8ec7) (w 0x24823b1c7630aba 0x2082472c82b1a92 0x1d8c48b8a539a92 0xeec52585b911ca)))) (q (q (q (w 0x13140b98047197e 0x60c1a58a4d132e 0x5440ad85a91b96 0xc5c030811101ee) (w 0x96c04686b308de 0x34423283df04d6 0x23946338d8291cb 0x544088863501ee)) (q (w 0xd2c2628061149a 0x372c2378997062e 0x34413586b304b6 0x60c023808d07be) (w 0x23962d4846502f6 0x1d8e48b87631241 0x146c3e184211051 0x1d8e3b1855d0ac6))) (q (q (w 0x1a94287872f1a99 0x13744904a4b8d56 0x1104525847d0ff2 0x25143b184c5132e) (w 0x1fe45e0892094db 0x163c2208a4b08fa 0x3dc4a28a6d149a 0xaec15c8173008e)) (q (w 0x5440b185b90306 0x44406e830705fa 0x16a447285870376 0x163e04680d108ca) (w 0x2cc40788a4d0ec5 0x163c521874b098a 0x6ec088816302a2 0xaec15c85870b72)))))) (q (q (q (q (q (w 0x5cc0c185a911ca 0xf7c046804708ca 0x1814579404781a2 0x1f4a046c6df0b6e) (w 0x106c21088fb046e 0x108420e88fc8377 0x16040f2861e846f 0xf7e34d868f0b0a)) (q (w 0x4400680130fa1 0x80c33944658fba 0x125c47141fd83fa 0x19cc0f086208b0f) (w 0x144246458f8cde 0x11424645a9809a 0x18444fc468f8082 0x142c285830792))) (q (q (w 0x1b8c1b48af68e97 0x1bb4291871c8ec7 0x2c74318870e8a47 0x290e357847091cb) (w 0x292e2b083c30ab9 0x2c32536c0051535 0x140034a9b800a 0x297e0028a5e800f)) (q (w 0x1d5a163c005058d 0x143c04757800a 0x1e0e00287828f03 0x72a3bfc0050efd) (w 0x145e641cb800a 0x27e600289f895e7 0x1542002c0050161 0x16f444f40b18966)))) (q (q (q (w 0x12cc2a94af7913a 0x2e6e2ef8ca0961b 0x1e8e3d1822313f1 0x1f825d7c5611496) (w 0x67247fc8ff083a 0x19ca5e6c77f0ef2 0x15d46bd4ca18836 0x3400888c699ab)) (q (w 0x19fa66cc92b0026 0xea267fc6290862 0x106c5354d03858e 0x10dc31186889a0b) (w 0x2e4e1eb8b929a33 0x1c4438b86f30a09 0x5be0b78d6e9a47 0x35ee0e28029037d))) (q (q (w 0x26aa6c2caa10b61 0x365e07b85a90d1e 0x190c38e83e90cdd 0x14a41a884789b3f) (w 0x1c3b345298d96 0x7340e982c88ecf 0x68c1ba85b29b57 0x26c3a84dd18dc6)) (q (w 0x117c2068a5e9bc3 0x379e19083270ac6 0x380e28b85110f35 0x33ea702c1f900fd) (w 0x33ee0068c410dc2 0x11ca706c3211a05 0xcf40678e0f894e 0x252c12488689c23))))) (q (q (q (q (w 0x164c32785949c27 0x193e30386030762 0x385e2ed85d71c25 0x228a711c4d508bd) (w 0x9344a54e2584f6 0x1141bc424d8fba 0x38a62ee85ae9c4f 0x3712715c6b3169d)) (q (w 0x6e630386050372 0x37162d780510b59 0x11bc65581b9137a 0x9ac35386b304b6) (w 0x181c30281d104e2 0x26f659c88688373 0x1e4c1af41b7836e 0x65c5944e2d8f36))) (q (q (w 0x180c30487109c5f 0x16f44e388689c67 0x38de0eb81d50b96 0x9d6373851904e9) (w 0x221a71cc27b110d 0x172c7094e3d9c4a 0x149c54d4e138b86 0x158a71fc71f12c2)) (q (w 0x33644018e4189ae 0x24341dd83b1076e 0x392630a89f89c8f 0x2aca725c0bf0f15) (w 0x18346b94ab39c6a 0x1d046b98cd89c9b 0xedc1238465043a 0x183470983b10776)))) (q (q (q (w 0x384e4de82491296 0x336402384211c8d 0x59c1dd83b70762 0x384c39686a70902) (w 0xeec1db824708ca 0x26f4124894b0762 0x221c304860505fe 0x1cec7194e139c4a)) (q (w 0x384c0ea894f15f2 0xd22709ce25110e 0x16642f6803101a2 0xec40c1826d0b2a) (w 0x228c71c86070c06 0x181449b872d0d4e 0x11c71c4e338c12 0x26f41848e329c8f))) (q (q (w 0x24aa709ce1305fe 0x8744d2842102ce 0xeec1db824708ca 0x9244a5863d0762) (w 0x91e7098953137a 0x1cb2232c167008d 0x107412649a58dbe 0x6ee47d81d70376)) (q (w 0x23ea126c0310691 0x36b42c94e139b82 0x1b7c6b74e338b2a 0x1cd43a085509c9f) (w 0x24ec4a986df0e5a 0xedc30286090276 0x1e2a728c4750776 0x4aa72bc0bd019a)))))))))) (q (q (w 0x4ae007804f0096 0x394272ccb8d03b5 0xbfc48e88a30dba 0x54441382471282) (w 0x17840b1824e9cb7 0xc9449b864f0bba 0x59c49581bb0706 0xd3c0ea81d108b2)) (w 0x396c1b488fb1c2e 0xddc2471282 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(3,1769950938648330244),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(35,1008923427472842921),(47,72846340893919642727358599),(64,38884340957047103400135936313234882695),(66,1153061708313116883),(68,71939277553794800009076881),(70,77077544414117043620905126),(72,113260906135695),(84,67),(85,118209647952019),(88,8265145769249180598430),(91,782403796863485137507091390469),(93,954849442665644116),(96,103366241001619),(97,7969952819276588228755),(99,1144046262788145329),(105,846776247090651269),(106,8117540287063193264261),(125,8191327264457543114887),(126,7896021713497137275014),(140,63475173286816934754680979),(141,77078245219249011094184093),(143,9224371956933029240979),(144,8449581680390569533588),(149,67103426665348848495616135),(152,102265185853589),(166,9076798003793396162710),(181,77380661380308926490812592),(182,74357498236005667703169159),(183,631425893670518145924963221693),(184,69825498677335),(188,10773132750418941878276),(206,10846928735012546469894),(211,74357498236005667501834374),(219,129208254079143),(220,581901641900164283966825046164),(221,1058455326792491093),(228,14026547294),(229,1751958533056086060),(237,1376296),(239,563007134804353069),(248,8892375604550803300525),(254,508963937866604583),(255,572022030170726447),(264,4353927054535982473286),(276,1080943079768596521),(277,572025877857574941),(283,1080973868241920017),(288,572022030372397118),(291,129205569724519),(294,954875284611965077),(302,9335160511064610136211),(306,309520072839564499570345345060),(314,314474552489432276285918879799),(341,247610980104290664207699984388),(346,1139539361270186141),(352,1053946228801650845),(353,9445872508950931742893),(355,1842008532686258180),(360,139642339319839),(365,4686022498754260066335),(369,1053948428495978655),(371,4353927054535982620742),(390,80273342496835),(395,108311694327940),(396,109411205955716),(397,116008275722372),(398,124804368744580),(407,11953868503918762827780),(408,11953940561512800755716),(409,11953940565911115702276),(412,70125667467949770584162437),(420,954875284611965060),(421,1026932878649892996),(422,1026937276964839556),(425,35667149065323536305479753),(430,14966988897),(431,12027736546106405347334),(432,12027736550504854511622),(443,1035945575865450695),(444,963883583378350214),(445,1035941177416278150),(446,1035945575865442438),(454,66498779337646440900370566),(468,15053020595190753755202),(470,112709740839044),(473,113809252466820),(476,120406322233476),(478,9408979023553500029150),(495,901257829432703996034072281156),(504,572019280922140745),(506,9445818439365111021737),(507,572024230469492830),(516,9408924973760431792305),(522,4612140924325849178129),(562,117110941851817),(573,51682885550102),(576,106115020243101),(582,999917878962077846),(585,1013428127551529110),(607,9445881516149314142367),(608,1013430876733325493),(637,9445872513899069612189),(643,1135030266232471708),(646,56826191711672146827321417),(657,572022031244812375),(660,572004986935435337),(664,2555846082366163931527589801771038),(665,2555846082063747991168796903096350),(670,8302007728899599098006),(691,9076811512392852226198),(692,1139548159779528892),(699,222108194734179),(701,15436906723),(707,9335065929424987373764),(709,8560320682280187363476),(711,20605326119329653072614739004164243522),(724,999917878961823879),(728,1071984270166769830),(730,495452590638030889),(742,120960709206197),(780,127008023060627),(782,2271899778577775274351287710793772),(783,13429788193594314162220),(784,307042076661112988414421516332),(790,436896998315253782),(794,1080994217999302828),(795,1135039063399170220),(796,1135037413527748780),(806,15053047628335000698926),(817,1144046262788341966),(818,1080995317645164718),(819,1144046262788145326),(827,77078356160951922109980862),(838,54432000286740),(839,999917878961578119),(865,572025878662783005),(868,436896998315434013),(913,69826371108926),(914,77078097884013042943402156),(920,1153061708313116862),(921,1035914782559625239),(933,1293597046759004971236982133828322460260745252),(936,19949194611137382822494212),(937,4280081520999218257940),(938,14352044320389790793794),(939,1787965337157812228),(940,1153027620096827559),(941,959366236768223379),(942,4280131071041755308100),(944,3350799),(945,8523409192380991725769),(946,3252501),(947,19949268407121976427069444),(948,3252503),(949,3350807),(950,3350811),(952,3252517),(954,3350821),(956,3252519),(957,3350823),(958,14499618272979467206722),(959,1783483730447679532),(960,1819512527466643500),(961,1842030525603495980),(962,3350841),(963,117268165960611931365933084),(964,3350845),(965,129202415255684),(967,3252549),(969,3252551),(971,14794766178158820032578),(972,14942340130748496445506),(973,14610298737421724516418),(974,572019281996062758),(975,77380587593332632860598448),(976,80273342496875),(977,1248986025796747394734326425294449235749904430),(980,14831853648),(981,756685010740740136),(982,1026900988382969956),(983,900800198816596040),(985,2271899778577775274351287710793789),(986,14462814868921438027822),(987,954843394345042004),(988,9445818460806795624557),(989,864771401797632064),(990,1134987379439861884),(991,1143994578694602878),(994,1031430430090764457),(995,53332153073695),(999,4612208489316181753924),(1000,657604719426961424),(1011,1040449725517078678),(1016,1062977070777917636),(1017,77380587593325485431103688),(1029,1139543210634780829),(1034,633902378027517763353822347440),(1035,711649014467035166),(1047,138554573168781),(1048,125359158239381),(1049,1148557008569901229),(1050,1148557009375518910),(1051,99515802632276),(1052,1080944183911415920),(1053,1031445275377049801),(1054,125908377215123),(1055,1085494518890438791),(1056,9408924968811891458255),(1057,56631627014151),(1058,9445872495206566863053),(1059,9408979020804116619421),(1060,1085494515534733448),(1061,8892362086054467592393),(1062,9076883578782177681577),(1063,572017632325591071),(1067,9335065928324669931654),(1068,981902380337037398),(1083,810728206269186100),(1096,125906229469331),(1097,80273342496822),(1110,1035908187637710950),(1122,72846340934460285912645768),(1123,1008886589873487968),(1125,309519165997544756919897989124),(1127,77078356138425126672310420),(1128,572019281996062790),(1129,4612194980715517452305),(1130,1148557009375502556),(1131,1031448572636463213),(1132,8560262142083443753129),(1133,567044849533374728412464906300),(1135,9408969986663605567636),(1136,125357748199465),(1137,9335065929974743187652),(1138,77380587633869427217891501),(1139,1148557009039925461),(1140,563017031214735420),(1141,8560329674634894049415),(1142,623994626029937016361509421204),(1151,9298059812248247607377),(1181,572022029701013535),(1186,1753207),(1197,1376321),(1198,4353895523839958990921),(1199,131956831232054),(1200,572025880072405054),(1201,572025878461472799),(1202,531476438915391510),(1203,51682885648406),(1204,1148546560793501868),(1205,69825297276990),(1206,69823140833611887920095368),(1207,9408812373322977894598),(1208,463922444504735766),(1209,572025878662799391),(1210,42374254129622143326086140134291800236),(1211,572024230469492798),(1212,9408893443614701092999),(1213,77380587570808037050065044),(1214,1153061709319864540),(1215,50583374045204),(1216,9408839395470833500310),(1217,1148536666665402527),(1218,572025879938170940),(1219,83021986971678),(1220,117110136520868),(1221,7969952822025367224453),(1222,7969952822025367494789),(1223,8744567407048492089396),(1224,8744711522236567945300),(1225,977380080823631924),(1226,1148557007965921468),(1227,990910679573217461),(1228,9408947493956987871391),(1229,12952797214),(1230,1148557009375428796),(1231,1148557007965921461),(1232,9408979012007419617453),(1233,534844504167757660019835174942),(1234,9445881521099197178046),(1235,119303454769224),(1236,6442975262),(1237,64987179143083960426365063),(1238,4280113054992770301988),(1239,977386677893398592),(1240,8707894651363880632489),(1241,74357498236005668642955430),(1242,8523368657784919367830),(1243,572025880072536158),(1244,59380540940324),(1245,968384434159108228),(1246,1925288),(1247,50583239688212),(1248,8302007727800893153481),(1249,977386678698704960),(1250,1153061709319864508),(1251,6863004042621361627236),(1252,106114146697246),(1253,119302649348150),(1254,4686035998007800373303),(1255,1031445275242733749),(1256,9408852905719019782279),(1257,1148557008301686972),(1258,572025879736934462),(1259,106113475526684),(1260,81919253839900),(1261,1053948428160475305),(1262,7822288786995836600404),(1263,8117540287063462060180),(1264,1139548159443697773),(1265,1139548157295566941),(1266,454914145604223049),(1267,900801844728102964),(1268,81919253856308),(1269,4538421516870707871780),(1270,9445872508951536042172),(1271,527417167196472924055941169220),(1272,1143996227424780340),(1273,69827176415294),(1274,1080945831702069300),(1275,572019281995890736),(1276,262470492037476332793191841836),(1277,1148550412171165868),(1278,9408979020804787806397),(1279,8634107674520226177159),(1280,117110606307475),(1281,77380661380311127191584943),(1282,633902378470253129724186722479),(1283,9445872513898734166197),(1284,118760477474949),(1285,8560185559446818193543),(1286,47834460618772),(1287,1067469673342738564),(1288,631425893227580086235621040293),(1289,9445872513898734067869),(1290,77380587561800835915980974),(1291,8560262140434176327816),(1292,9445872508950931939516),(1293,77078319244940828349309135),(1294,67402300438974589299048468),(1295,123707138244660),(1296,98962489475124),(1297,123709285892160),(1298,116554675683392),(1299,117654187327552),(1300,8892375584755768656008),(1301,4280113056093489889316),(1302,10536878144),(1303,10536878110),(1304,1153060607593250925),(1305,631425893449098665299034153170),(1306,572022030171070526),(1307,9335052421375286984858),(1308,122602056753181),(1309,77380587521269540660576461),(1310,77380587593335931865440432),(1311,572019281996005438),(1312,1040442026653720711),(1313,1022438075987951764),(1314,8560158544446727987336),(1315,77380587593332631719485609),(1316,4686004471161141313558),(1317,6510329933),(1318,8892235973167320187016),(1319,609139345669368572183893950536),(1320,563000536661000252),(1321,8412426921334771777623),(1322,9076816019291618558130),(1323,7969952819276588228756),(1324,8560320698775009566884),(1325,3984965149814021595204),(1326,9445881522749001547998),(1327,262468981064678267941168398340),(1328,11419342045013421804929676744779144666375417643014),(1329,623994323983129723818510745796),(1330,563007134804648013),(1331,1139539361270243502),(1332,77682818922115706425475220),(1333,2150183033198643116711202311913476),(1334,21103969179244888091607775610390716460),(1335,572010484829143110),(1336,1139531116677685405),(1337,68725651431484),(1338,9335097462319832735940),(1339,103908211408944),(1340,9335097462319832735908),(1341,633902378470248625024578281678),(1342,572025879938302044),(1343,436895898602479645),(1344,8412616123095850721344),(1345,1080989263283986486),(1346,62128917282889),(1347,633898146676441616215547707565),(1348,9445818464106941382829),(1349,5192920853161189796119410466488524),(1350,140204578291884),(1351,62128917299217),(1352,1157533419083047045),(1353,14026547292),(1354,1067421839351775324),(1355,5192920853161189796119410466226348),(1356,8412616116498780954676),(1357,314470321470415540720478142508),(1358,1026930671908069430),(1359,81919790981188),(1360,8634116660276118233255),(1361,1026930671908069381),(1362,53332488560657),(1363,4169432588350818664516),(1364,4538421519069932724292),(1365,1053948428361834670),(1366,563013731270418492),(1367,77078356138430072930951349),(1368,4169419070955336572998),(1369,68916630976875698041798824),(1370,900799097895395409),(1371,9335097462319832473764),(1372,53332622876701),(1373,14966071388),(1374,9445881522749001547966),(1375,702614874425565238),(1376,8560320698775009263749),(1377,4612235521361185644636),(1378,563017031214735452),(1379,563013731270230067),(1380,9408812373322977427551),(1381,1062977070912282788),(1382,680108420758126662),(1383,6678284360167790911561),(1384,1139529467276443805),(1385,9371954918370355814558),(1386,671100122327326802),(1387,564561111289186329257218555968),(1388,9076811516241478590614),(1389,508942496182009873),(1390,76169411045732989051043988),(1391,7822131103828367826967),(1392,563012082607030332),(1393,972895731307806868),(1394,572025877991792671),(1395,562997787881807901),(1396,9445818464106941358256),(1397,4058752127208035762198),(1398,1153060604975915181),(1399,563012082607079492),(1400,562996688168656916),(1401,982960057972650308992139182084),(1402,74357239914028594649227462),(1403,126459138875446),(1404,869298644079460476),(1405,1062975421308764229),(1406,454910297112084500),(1407,68916151280401209981665300),(1408,4353927054535982620710),(1409,4686036008453026578461),(1410,572025877857533981),(1411,1026924081684324520),(1412,99515734925349),(1413,42540407589477549259031706479166587036),(1414,9371954918371362455710),(1415,35667149065317487313469462),(1416,3837386685927331012676),(1417,114905475432540),(1418,9445872513899875238061),(1419,563007134804615245),(1420,572025877991710751),(1421,4538430527368699109446),(1422,77380587633869427754893516),(1423,37783212016546201601605668),(1424,103366241058973),(1425,138001327235220),(1426,633901771608996313068376571972),(1427,631425591586592153365460287678),(1428,463926292795432998),(1429,69827377725500),(1430,77078356160951922109980853),(1431,69827377741886),(1432,8412688192242479177875),(1433,103366240018453),(1434,562997787881611284),(1435,5755947148785261920276),(1436,1925161),(1437,126457259827241),(1438,105014636109975),(1439,9445872513900143747260),(1440,8855473099851636269140),(1441,8855401035659521876039),(1442,14227767337),(1443,14362001449),(1444,463918596079820822),(1445,9076843046387410083975),(1446,51682885672982),(1447,972894631594852533),(1448,572025879736934494),(1449,572004987136368662),(1450,77380661366797577248817318),(1451,124807187701924),(1452,77077581330140232613699719),(1453,631425893486019173394882666655),(1454,124806717800596),(1455,118211795779765),(1456,77380661420849018577494191),(1457,8302021240249378193558),(1458,9408852906269715513494),(1459,574473094970082794893888102536),(1460,3837283095438514528273),(1461,508966136420106257),(1462,131956697014313),(1463,1080950779504418839),(1464,35667370430758768689618982),(1465,572024228724351007),(1466,126459138875433),(1467,9298023808193663434908),(1468,1031423832416747653),(1469,77380144857964064949264560),(1470,896281203341713490),(1471,3367251419139847623215925340856402),(1472,70126220906302428157116551),(1473,9408852906269715611798),(1474,117658348609669),(1475,572019282331623472),(1476,1572905),(1477,4686036008453496381469),(1478,1843241),(1479,42041297962314610368092483148483117136),(1480,9445872497403912102053),(1481,1153060606586691772),(1482,7969952817076222886035),(1483,8855391997672062066729),(1484,1031423831812767891),(1485,9076870067985376272585),(1486,9335065929974743187604),(1487,1139539361538744494),(1488,9076870068535266418886),(1489,7969952822021810364549),(1490,8855301925678172479529),(1491,12080021545),(1492,1474601),(1493,4381515518200857701633400834244630),(1494,1134992872366907446),(1495,1248986026960085592082140691559725639928258606),(1496,9298059818841827450941),(1497,123314344747336099095494722),(1498,131954817966121),(1499,1134993975838171159),(1500,1130533264211607716),(1501,633902378211967181993612247199),(1502,135802303979668),(1503,463922444504809545),(1504,68725987065885),(1505,72846082639502610793832584),(1506,15302557813),(1507,1474625),(1508,77380661380311127124476073),(1509,633902378470275642222282490014),(1510,262460819745340580137078677510),(1511,8855473082259450224692),(1512,9371972920119111884869),(1513,959366238378991749),(1514,1080989266974941236),(1515,1144046262049292393),(1516,131956697014326),(1517,1144039663100477545),(1518,1026930676807311390),(1519,131956697792617),(1520,125357748199478),(1521,1080989269122424916),(1522,131956831232101),(1523,810733703222796349),(1524,77380144799411771899838671),(1525,8634058124478226407589),(1526,126457260343401),(1527,15302295669),(1528,42540427933789595742189732397735125202),(1529,995412079304810661),(1530,1026930678283706420),(1531,4353854987594887520287),(1532,6198678013753545785375),(1533,990909030103941189),(1534,103366241173637),(1535,4612172464368527310884),(1536,4169432588350818648072),(1537,62128917225549),(1538,6087948019062310453316),(1539,56826191711672146827321412),(1540,1080994217999442085),(1541,77380587620358628872519861),(1542,9076766473646993752159),(1543,9445881522749001416894),(1544,77380587534779238151790760),(1545,123314603042287727034376258),(1546,9261373529272213880982),(1547,35667370430758769427931209),(1548,53332488708127),(1549,8412530547011919970436),(1550,563003284634443793),(1551,522470889196527684),(1552,69825498669085),(1553,69825498669141),(1554,9445881522747390746814),(1555,53332421550111),(1556,1080994217999442092),(1557,1076422440328495152),(1558,1153060607593251003),(1559,1148557007630377119),(1560,9076798002144061571207),(1561,35667370430758769629257801),(1562,65289669037080275546341511),(1563,81919790997589),(1564,9445872513899875115196),(1565,9408812373322977894601),(1566,9335025395928628043977),(1567,981897982156210240),(1568,1144034165945630846),(1569,9408979023552426025150),(1570,995359295028215828),(1571,1026940575633997924),(1572,486445941139210276),(1573,68916741616796748334940308),(1574,77380661434359820882550991),(1575,68725986992208),(1576,572025879736918076),(1577,37783101295547713162223652),(1578,68727262240860),(1579,990910129817329812),(1580,7969961827575153287318),(1581,563013731270271035),(1582,563013731270221853),(1583,9408965508355497582782),(1584,572022030170832955),(1585,572024230804594735),(1586,63777849122883),(1587,1148557009039663292),(1588,5192893616968061177324143782051902),(1589,307042983687519092713074475052),(1590,1040453574143418569),(1591,9076798001594171465878),(1592,9408979023553701462238),(1593,522476387627212836),(1594,9408979020803647135934),(1595,1139542110049312935),(1596,77380144799411771899814089),(1597,9408979018054733668509),(1598,4353900032388126400519),(1599,4280131071041889673252),(1600,10846928735012546469897),(1601,4612154448320548937801),(1602,4353900032388127006799),(1603,869298644079050780),(1604,77380661380308928101482672),(1605,4280131071041889673284),(1606,1157493281471856694),(1607,1080994217999343788),(1608,77380587498732848476881044),(1609,77380587498735597255950484),(1610,69826908086366),(1611,69825297129531),(1612,8117382613242311696448),(1613,1157565308946219072),(1614,1157494381789184064),(1615,35062686146509022329151556),(1616,4169459613798484222000),(1617,9408924972110828986569),(1618,1144006672785416293),(1619,572024230804987983),(1620,4612172464368527114300),(1621,108312969494662),(1622,3837359656632179630088),(1623,76473450488747290592059524),(1624,954862087519248519),(1625,35063018201414797586178116),(1626,4169432590550513066057),(1627,8117535783463230546077),(1628,6087948021261535060036),(1629,522476387627212868),(1630,572022031244574779),(1631,623989487689483388551901184148),(1632,959376134184804486),(1633,1080956276592681000),(1634,70730204196258027646017668),(1635,68725987065941),(1636,563013731270484028),(1637,1148557009375109293),(1638,522468140417458244),(1639,70126220906306276918108296),(1640,72846304000439192561197192),(1641,68916741670855888258367620),(1642,35062686155517870314430500),(1643,9445872508951535780027),(1644,1008926177124515936),(1645,9297861653862831333392),(1646,633901773896662859063968047278),(1647,887266306096152584),(1648,534854480019477858642341445640),(1649,69825498677279),(1650,8818336396986193051784),(1651,70730573144651400432124101),(1652,4746648413806832134428326526255252),(1653,122408425186410819356295234),(1654,119688342092277903713206338),(1655,131400163115070),(1656,3837386691973973729321),(1657,4612194982366664065072),(1658,14831853662),(1659,1085496166010273969),(1660,53332622778385),(1661,633892403540852115988185915518),(1662,7822068058931142991945),(1663,77380587593335931865243849),(1664,138000857333908),(1665,262470492037476332790507159556),(1666,153825244147689483557369369362417890902020),(1667,1134960438653132854),(1668,54708505492010290301804612),(1669,37783101295547713162223684),(1670,1080983771162443888),(1671,123314603042287727168667714),(1672,3800466176181677580310),(1673,968391031363379333),(1674,563013732344234075),(1675,574473094970082794893887996036),(1676,633901773564580930594388123824),(1677,8560262142083443769477),(1678,574473094970082798742581878982),(1679,7969952822025031950483),(1680,633902378359595187678180262094),(1681,633901773380077451713015414940),(1682,8818075149170713075750),(1683,8523395679932774531204),(1684,103366643851428),(1685,9445881522748665798861),(1686,77380661420849022000029855),(1687,8634035592734449189021),(1688,77380587620352029118341288),(1689,1144046262788169902),(1690,423386199433338911),(1691,1031427681311695017),(1692,5172611207365368985342241506926751),(1693,1067478469435760772),(1694,12027664488512367419431),(1695,53331683303455),(1696,508960090515800137),(1697,1148538315999994054),(1698,10773389459995748507652),(1699,1076486768202145926),(1700,53332488675359),(1701,572019281593180191),(1702,1144031963700273247),(1703,106114146697244),(1704,553999385324347465),(1705,77078245480481981489201327),(1706,9335178533710866424028),(1707,9076770979996407218326),(1708,2080887),(1709,9335065929974743072916),(1710,9445872513900143747292),(1711,9445818464107209556049),(1712,4169450606599229481008),(1713,37783101295547712356819004),(1714,3837377677628094857224),(1715,77380144830940816776732848),(1716,1080989266169634856),(1717,572010484694507549),(1718,77078245480485827833741501),(1719,9408979023553499766974),(1720,62128917299273),(1721,4169450606599229276177),(1722,950370032092782724),(1723,1148557007496159389),(1724,307042983687519092713074475045),(1725,1044931881915957381),(1726,62128917282833),(1727,4990042280206309504225034221305990),(1728,4685981958111477899295),(1729,1144031963700273244),(1730,589330189420618157237992784041),(1731,35667370430758769628995631),(1732,77077138437119287250354216),(1733,8449622216635707965641),(1734,1013430876867567764),(1735,454914145604149268),(1736,4280153591239049781284),(1737,68725987041367),(1738,990910679573217413),(1739,8191327264457542975623),(1740,887312492832915590),(1741,66498779337639292866560134),(1742,1130525566757953671),(1743,38387896309805347112812623),(1744,9408911461862038323398),(1745,572010484829167645),(1746,9408924972660920205478),(1747,9445881516150320775343),(1748,65289927291497307614773383),(1749,864795044384989340),(1750,887308094182588581),(1751,74357719601440902302261449),(1752,9408884439714182586569),(1753,9334917296341484306460),(1754,1031427680908943508),(1755,9445881521099398504670),(1756,4021858626415561875526),(1757,9076770979996205965462),(1758,5963320608758734235036160794886150),(1759,140202162692255),(1760,8781695141208057897161),(1761,5152341173534742346508954449985686),(1762,9076870068535266394247),(1763,4612208489316181639228),(1764,69218973103236599478550661),(1765,972894631594926228),(1766,119859720708242),(1767,8523368657784919343254),(1768,8560329705974398263431),(1769,972888031773245588),(1770,9408879927867479834831),(1771,999917878962151559),(1772,9335137996365948010660),(1773,74356907868128918665224327),(1774,633901773896604304573170491524),(1775,1044931881915957383),(1776,19949194611138482535448580),(1777,1139528917520589001),(1778,1139534415481462938),(1779,19275956114487443285660343825151983622),(1780,77380144848956864553558185),(1781,8634089656273023344775),(1782,131956831232073),(1783,77380661308244735987212496),(1784,77380587633866128682901678),(1785,77380144857966262831538351),(1786,1013428677844263047),(1787,972894631594852499),(1788,1044962122512498852),(1789,12027736547755672788998),(1790,9335178524913699397813),(1791,9408852908469007302810),(1792,1153061706366836926),(1793,119687567288493311217205314),(1794,1067465272343003277),(1795,8781695141207319584934),(1796,1135039063399170237),(1797,9076798003793396162695),(1798,17614096571487847391846150224063021060),(1799,990909029500354708),(1800,120960574890117),(1801,71939757281747201695604808),(1802,9076770979996205375583),(1804,77380144848956864486310063),(1805,1049465172316979241),(1806,70126220906302428560302216),(1807,109407715909654),(1808,4990042282019735149658621567631494),(1809,4612208489316181753876),(1810,1925173),(1811,963883583378350217),(1812,74357830308926942525276326),(1813,972894630655205555),(1814,2150187984958800258232302042628102),(1815,3800484190580187258921),(1816,4612194982366664163364),(1817,71335183677961894102401192),(1818,959382182841196677),(1819,1058445429308203111),(1820,15772057655),(1821,1139534415213011125),(1822,1925300),(1823,172884214058017035377327621474665242132511),(1824,53332018855965),(1825,116010624778388),(1826,626466879183583084418155487380),(1827,8670978638070962004023),(1828,20771479616327491572077834781940203566),(1829,1058463020420743300),(1830,37783101295547713161920529),(1831,9408979019154983493822),(1832,581901641051510435295539945503),(1833,9335097462319832539309),(1834,1031442526463664276),(1835,129204764188806),(1836,1843368),(1837,129206979141809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2723982,get4 s2723982 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2723982 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc1459589a512a5 0x6e4262829715f2 0x243441b849b0b9a 0x182471288870376) (w 0x396c17f81d50c0a 0xc620dcc2471282 0x54441341bb817e 0x228c36e8e5103a3)) (q (w 0x6e41ba891d05fe 0x16b20dcc2471282 0x18140dbc5b7036e 0x6e412389410c0e) (w 0x1374260892a849f 0x1b9c35b8703098a 0x254c14b8af91006 0x1a9c36f826b0902))) (q (q (w 0x221c068824f0d4a 0x91c4a081d51c4a 0xa5c5818af8849f 0x131438a894e8c9f) (w 0x9ac056845f166a 0x200c35d84430c9e 0x1b8c2408953123a 0x75430486a70dbe)) (q (w 0x389444381b70c06 0x91c4a086070c0a 0x6de127890d0372 0x6e607880bf0221) (w 0x28601880a10631 0x228c0db827f1179 0x91e1418886836f 0x1652127c27f1145)))) (q (q (q (w 0x75c0ea8937138e 0x161a327c6070c06 0x11346ca4587889a 0x33c72549c789ea) (w 0x385e12788bc966b 0x38960f181e70b05 0x1e52039c0730749 0x12840394e4b858e)) (q (w 0xd6c0758b0e80e7 0x5e43b8877e86b7 0x1ba426686fe8eff 0x39460748970961f) (w 0x9a272dc0f50919 0x1446ed4e5d8d4e 0xbea72fc1ab1bb7 0x19044fc4e61859a))) (q (q (w 0x399637387009cc7 0x35c2733c0d104d5 0x132454d4e698a32 0x39b628c85589cd7) (w 0x183c4fc4e6f8836 0x30140e3460f8c22 0x39c63278868980b 0x1602739c4d5159d)) (q (w 0x1c726a2c5851a8a 0x3332323c51d0c8e 0x72c3d84ccd899a 0xc8c64f85629ceb) (w 0x190c33943238826 0x15d41928aee9cef 0x19cc0f0866e95df 0x39e618f8a0c83c3))))) (q (q (q (q (w 0x184c37f83c30cdd 0xfa41f683829cf7 0x39f6015847287db 0x24ae49581671c2d) (w 0x39c273fc4e308b9 0x39c62dc85db0ba6 0xfdc740c6950b45 0x1d144a74e838c7a)) (q (w 0x6f42f281aa9d0b 0x3a43164e87838e 0x11c4868151104e 0x221c70b8b3910d2) (w 0x18b6451892b0aae 0x18b20cdc19b06b5 0x3a121adc8a304f6 0x252c486868509aa))) (q (q (w 0x131420584210b9a 0x180c302855d0ac2 0x1f72316c92b036e 0xd6c48e862d02c6) (w 0x374e2508dd28c5b 0x18b671e862d1c2d 0x317a4d6c3251359 0xd6c48e86050c12)) (q (w 0xbc4304c62d0a1e 0x385e413852112a6 0x18b40eb81d50292 0x75470b4e859256) (w 0x385e316892b03ae 0x23ec250836b073d 0xdc030831f1bce 0x17e40568e57137e)))) (q (q (q (w 0x1aec1ad891d11ba 0x1ec41ef4de79256 0xc944f287551a12 0x17ac41389370a2a) (w 0x252c3ee8683029e 0x23ec209841b083a 0x102c1f48de71ba6 0x180c2fc86050ac6)) (q (w 0xd6c48e81b711ba 0x200c26b89bd0c5a 0x91c4958e8507bf 0x24ac1ef815b117a) (w 0xdea123c8a31c72 0xf7e1db8b351ba6 0xf7c095815105e5 0x1b8c4a98521104e))) (q (q (w 0x126c246848f1302 0x26f4123890d089a 0x24ac1dd81d703aa 0x18b4287835b123a) (w 0x33ec18086088257 0x385c3c5852112a6 0x3d407b80f1104e 0x2474316850f0256)) (q (w 0xeec1db83b106b6 0x374c47d412b9256 0x75e0958e710192 0x253c4a984d51cd9) (w 0x1a0420587450e7e 0x18142ec894b0d06 0x4ac2dc81b70c06 0x56c45e42479256)))))) (q (q (q (q (q (w 0x2c640e842f3849e 0x1cfc451894f12a6 0x173c4a586810e8a 0x6dc30186050c9e) (w 0x91c434812b0b72 0x74612788bd123a 0x110c4018a7f110d 0x247417981d11256)) (q (w 0x175c341894a83a3 0x1c403b88fb0876 0x176c709894085e7 0x16e430386050b96) (w 0x75c71e435b8256 0x6aa0ebc35b10d2 0x71c4a08e371962 0x1dc6e08dd3038a))) (q (q (w 0x6dc30381d50c0a 0xd6c434812b0b72 0x23ec7388e3c8777 0x4ac0e881d70776) (w 0x91c45e41d188b2 0x209a0ebc86912b6 0x1a0c077840b0f8e 0x1340c0894b0f16)) (q (w 0x193c0e281c70b9e 0x16e40db86030c0a 0x24ac0eb81d10256 0x18140eb82f31c7a) (w 0x6dc30183b70762 0x4ac2dc892b0aae 0x24dc2e988fa83af 0x71c0d581851b82)))) (q (q (q (w 0x21a43c5806b1af6 0x24741ad80f701e2 0x75430281d103ae 0x4ac2dc81b70c0e) (w 0x93c72388bc8257 0x21a4451892b0aae 0x4ae095890d1672 0x19ca0dbc4cf0ef9)) (q (w 0x37820e8c3f307d2 0x392c6fd41d5807a 0x91e39c8c0e83af 0x93e1958c9f08b9) (w 0xbce3cb87a709cd 0x33221adcdfb08f1 0x1e6a1d8c6bb099a 0x292c2ae83e7098e))) (q (q (w 0x110c367856108f2 0xeee30d8700876f 0x148a1efc2bb1b65 0x1bac38043f38d9e) (w 0x229c4cf88a889cf 0x148e1f385608a2b 0xe72151c2a30775 0x12a41ddc5e3086e)) (q (w 0xa6e14d84e68bf3 0x139e19383511a05 0x29ac3b5800301d9 0x131c1e380a91766) (w 0x201c4cf88088007 0x58c3e0460382b6 0x56c3f6460582b6 0x2ea4301888e8c0f))))) (q (q (q (q (w 0x223c26b86068c07 0xa04316c89b0c13 0x193e4bf8b8d12b6 0x1c5c648860b1971) (w 0x133c2708d028e03 0x1ce427d478b8166 0x1e5e378889b0fda 0x19ba3d3c5e31b49)) (q (w 0x226a3d8c3e707de 0x200e5c687dd8502 0xb6a413c3210751 0xfbc17942db8dde) (w 0xbce4f987230dda 0x1c82434c2d918c1 0x2eca443c6ef0516 0x1dac5d948a38a46))) (q (q (w 0xb6c38e80ed07de 0xf464a80a90dde 0x325405488a2917b 0x7fc10181ae9147) (w 0x20e041813e83ff 0x8841af859f035d 0x7fc3c0808319f2 0x252041cc950e46)) (q (w 0xb8409e87810442 0x1e643be87910106 0x148c01e8c950152 0x1dac08b80ed0c0a) (w 0x22f445187610eda 0x117460f84d3111e 0x64011801f0042 0x193c55c809b0ea2)))) (q (q (q (w 0xf44ad82850502 0x1aec4018b4d08f2 0x7e05484430d9e 0x177432885791b41) (w 0xd543cc85768107 0x13343cd409586a2 0x17e4441413d89be 0xc7c43f88891532)) (q (w 0x7fe5c6889a835f 0x24ba110c82708b9 0xd7e498887f133e 0x2222266cc991109) (w 0x2234440888b11aa 0x11e401181d489bf 0x1b3c35d8b4d08ba 0x2ae40eac0a90886))) (q (q (w 0x167e57c82708aef 0x15dc26284d70c05 0xa143278803003e 0x15da00fc28112b6) (w 0xa14327801f09aa 0xd5c273401f9006 0x54c3f243578642 0x1d0c3a288b48aef)) (q (w 0x180e3a389308bf3 0x181639d87391169 0x180e30286031185 0x2692302c0e308fd) (w 0x1944714464f8ca2 0x1c1a3a8c6df0af2 0x1d0c444426184c2 0x1aa42c9476190fe))))))) (q (q (q (q (q (q (w 0x1e2e057878a9007 0x146c5c481511021 0xef200fc01f03fe 0x7fe53386df0cbe) (w 0x22e2413c5dd0b25 0x4ac4cf89d303fe 0x6600c838883ff 0x24c41c4c1671185)) (q (w 0x22f6318818e9147 0x25a2413c579104d 0x4ac0ec48dd8256 0x206095808083b3) (w 0x2842171c12b05c5 0x4ac54b48fb8256 0xad609582b4921b 0x298a160c12b0581))) (q (q (w 0x4ac555491d8256 0x24de0958a8a9257 0x299a4a0c12b173d 0x4ac5dd494b8256) (w 0x36095800c929f 0x424a9c12b1429 0x4ac00940118256 0x25a609589788027)) (q (w 0x33724bcc12b16b5 0x4ac67449bd8256 0x1c9609587249423 0x34ba50ac12b19cd) (w 0x4ac5964a638256 0x19de095867694cf 0x33da545c12b1a71 0x4ac5574a978256)))) (q (q (q (w 0x102609584089557 0x27fa557c12b1989 0x4ac6f849ff8256 0x276e09589da95f3) (w 0x2faa596c12b1bd5 0x4ac4ba4b358256 0x2ce60958d8492eb 0x5ba550c12b1541)) (q (w 0xf0c00c412b8256 0x6b4140801e8033 0x5be62a894c803f 0x1f3a5adc1630f95) (w 0x26c3b347cf8d76 0x59c3fd4b9f8152 0x13544bf4bbb82b6 0x3186006887697d7))) (q (q (w 0x1c1a648c151101d 0x2c263068bff1612 0x1c1a3c3c1cb0f0d 0x22d264cc6bb09c6) (w 0x1e2c230435f86be 0x32c60a48810993f 0x1c3c21b842f0c69 0x1ce437889a10ae2)) (q (w 0x3400988929973 0x4c00888ac998b 0x7c0ed4cc9801a 0x339e2f3839c99bb) (w 0x314c38381e302f1 0x196449541e38c1a 0x1d0439f892c99d3 0x272600f89c88e83))))) (q (q (q (q (w 0x208a67bc1511051 0x25d40ca890d1a4a 0x1dc2f78a4d148a 0x1cfc12481511032) (w 0x15f43678e7319ee 0x33ee0a8882a99ef 0x78c67d4cf799ee 0xcb41958e030ee2)) (q (w 0x1aec2218cf708ba 0x7c4e4825f0152 0x9ec4524cf79336 0x275a681c88919f7) (w 0x544684c80f016a 0x314c13081e29a4b 0x9ec45341e38c1a 0x25fc67b8d2484c3))) (q (q (w 0xd3c075847e98a7 0x102c05783a10eae 0x110c0a485630fde 0x7c42a80770152) (w 0x17bc409888f0d9e 0x223a67bc01f10aa 0x34e64398d2f84f6 0x1dc40f18cf7117d)) (q (w 0xcb41958a811c06 0x110c3e78beb063e 0x7c054857d0d76 0x54c45a41e39182) (w 0x314c0f1832d9026 0x1dc64f2890083c7 0x78c41681511185 0x7c0b3886083c7)))) (q (q (q (w 0x25d432c81aa98a7 0xdc5228a4d121a 0x23cc16380770bde 0x15f453289e50752) (w 0xc2a4bac2490152 0x2bc4ba4ce999d2 0x59c5dd892d0166 0x2c243a08c530886)) (q (w 0x24ba4bac6bb015a 0x25fc4ba8cf782ce 0x28845738bba92eb 0x14944ba8cf70a36) (w 0x25d60f1851b0a56 0x25d4573c1671261 0x23124bac1e30a36 0xc7c67bc0770bde))) (q (q (w 0x279422e88af1386 0xd3c5664d85916a 0x12a403b8bc30222 0x2c246c288be959b) (w 0x230442a86bb0886 0x1fba6c2cc37003e 0x25fc6d2c0b5145a 0x146c4ba8d8510e6)) (q (w 0x300c68241e383c6 0x162a4bac30f0ac6 0x1c922c5c1830bd6 0x36d413682b70d4e) (w 0x446304d058306 0xc1c3974c618026 0xadc35386ad11ba 0x24e40c18db504da)))))) (q (q (q (q (q (w 0xc7c2c54d858a1e 0x146c41588210f9e 0x34144924db38886 0x8c4ba4d0582ce) (w 0x379e28b851108ba 0x236a6f5c6bb0886 0x2d7414b845d063e 0x249449781831b6a)) (q (w 0x59c35d84431bd6 0x5446d94deb815a 0x143c6f58d851a0a 0x56c4024d05815a) (w 0x54428d8d089b0b 0x288405a8bba9a13 0x2f2403081aa9b67 0x5fc31381c7037e))) (q (q (w 0x1cfc44085eb11ba 0x36ca174c2e90492 0x78c66e8d051a12 0x341613d88929793) (w 0x17ac0bf86270b35 0x342613d88a88c4f 0xc7c2c58deb911a 0x24f405684430f9e)) (q (w 0x25646f3895715ce 0x110c5e481e319ba 0xa5c46d47cf8d76 0x236e0c18db516ba) (w 0x25fc5e487cf15cd 0xc7c46d8d388f9f 0x22dc056844308ba 0x1aec00f88551182)))) (q (q (q (w 0x78e4bf81e30f9e 0x272203dc07b0799 0x9644ed43cd8a36 0xaec138826b11f6) (w 0x2b41e68d250f9f 0xfd21e6c51b03c6 0xf344bf48fb9556 0x3400987aa879b)) (q (w 0x2b43e78db29393 0xaec39d88fa9793 0x19942d581bc91f7 0x73411e817b148a) (w 0x23ec60586350e56 0x59c0858505076a 0x1f3c63380c907ba 0x1cec37882bb133e))) (q (q (w 0x314c5e4845e847b 0x78c35d8443079a 0x16ae0a889d6879b 0x20cc4ed88dd0615) (w 0x1cec15d823d0f8a 0x275e0a88d4c847b 0xf361e68ae708ea 0x253a5e4cd7d1939)) (q (w 0xbbc6d3494f9a5a 0x9ac692c94b18a7 0x1bc4665894f0d4e 0x253c6be88be929f) (w 0x1bf40a787cd1792 0x25fc0568d391186 0xbbc0ec4bc99026 0x143c28d8bc89a5b))))) (q (q (q (q (w 0x2f2a5e4c3cd03c6 0x2eaa6d9c6a704b2 0x32e427c856b069a 0x2d2445789c300ee) (w 0xacc5e586df1172 0x9b413581830302 0x54c40980e91b66 0x143c367844308b2)) (q (w 0x7c42a888f116a 0x36944394de7815a 0x180c461897f1bce 0x78e1e68bc903c6) (w 0x1ab412c89fb0e69 0x1c1c3058a8a879b 0x2e442182a5113e 0xd3c23f809b173e))) (q (q (w 0x2a7403b85ef0742 0x110c40888a7113a 0x8c18f86cf0d76 0x2b40ed858b04fe) (w 0x2e63b2825f063e 0x25d21d0cc7d1b79 0x102c05c88a51612 0x8c056801f0ac6)) (q (w 0x25fc35d844308ba 0x143c701827f114e 0x319428885170a36 0x227205cc1e30d76) (w 0x9fc23fc8a711b6 0x25fc05680b90656 0x110c0f1845d063e 0x78c5e38cdd0d76)))) (q (q (q (w 0x162e13f88a88173 0x223205cc1e30172 0x2b3445247658506 0x11fc2be8b09153a) (w 0x2b400f88531136 0x1b3c22e831f12fe 0x9fc23fc6bb0886 0x229a05cc0b903c6)) (q (w 0x78c05c884384fe 0x236e2f08df88173 0x2e60f180b9178d 0x25d625480771785) (w 0x166a4fdc27f03c5 0x253a545c5eb0c46 0x1084452894f8e6e 0x20442b1814f0f96))) (q (q (w 0x27ec454897f015a 0x27ee28d80b90a1e 0x4442b580dd1755 0x2a7425480771972) (w 0x1b3c221889b1152 0x8bc3ec4acd863e 0x207c496814f03a2 0x2b413f8acc83a3)) (q (w 0x27ec05c81e30a1e 0x33da5cfc57d19ba 0x2e7c4bf4bab8952 0x2e7e35d844308ba) (w 0x36cc5e4c2ef181d 0x36d4136894b0d4e 0x1ce461b8c658306 0x22a4429889b113a)))))))) (q (q (q (q (q (q (q (w 0x2e7c13f82f7003e 0x2e40f1850f13f6 0x1b7c1778d528173 0x2e7e1b3831893f7) (w 0x15de51785770ff5 0x2e605c8bc703c5 0x1c5a0f1cd7d0f91 0x87461542b5856a)) (q (w 0x31f613f88c09857 0x33de4158149100d 0x354e40981490fdd 0x9fc6584da5933e) (w 0x32c413f87ec9963 0x131467b851b1b4a 0x2e426b84d50a36 0x1cdc692899c9963))) (q (q (w 0x34960a9881099ef 0x37c66588de79136 0x7426fcccb10aed 0x24bc1af881f19ee) (w 0x9fc40941d18a1e 0x21526fdc16702a6 0x37ec0e84d899b12 0x37e427184e10a62)) (q (w 0x2e425784c51be2 0x28b20e8c0a91962 0x9fc45a44af84fe 0x226c25787fa8a63) (w 0x138c13f835e895f 0x2e4262889b095e 0x5743f6435f9962 0x57413f87ee895f)))) (q (q (q (w 0x236a6f8c4e302ce 0x37c42574df98306 0x37c61af80b909c6 0x446fdc2091c01) (w 0x37fc0cf83d3037a 0x99c09888930ae2 0x2f4066810b021a 0x2b340b98a2a9c27)) (q (w 0x1aec632826d113a 0x227c6d9801f10a6 0x274c1598bcb0dbe 0x143c09d80b9098a) (w 0x2f2c3528e130e72 0x274c38782b31296 0x229c28a86f10e72 0x1314287801f10a6))) (q (q (w 0x74409d8cb10172 0x362228acdf106be 0x2e4262801f04fe 0x22bc4e18cb8959b) (w 0x1ce40ff8c651692 0x30fc6fd81bc83ff 0x15c46ff819f07a6 0x42c08681310f76)) (q (w 0x7fc05e80cd04ce 0xacc4a58bcb0d4a 0x1bc439c89d30e1e 0x143c13f81671182) (w 0x3a409d80b9098a 0xd7c6f88515159a 0x4420e8ccb103a2 0x21ca0ffc0770952))))) (q (q (q (q (w 0x21fc28d8c9104fe 0x9fc510435f83a2 0x21c40e8835f0aae 0xa0c51641d183a2) (w 0x145613d889a86bf 0x270e11a823f03b1 0x223a566c5ef0382 0x31962d58b498506)) (q (w 0x16ac658c1491025 0x135c13d8c649973 0x226c0e880b90a36 0x223a632c1d104f6) (w 0xa0c6328d8982ce 0x7460e8827b03a2 0x5244044c659152 0x11d46a68df189ae))) (q (q (w 0x230a05cc1d10172 0x31940b38dfb84fe 0x2e60e880b91262 0x214a0e8c1531261) (w 0x100c2a84c65803e 0x1f32709cc0f157a 0x18242ae4e178842 0x2d3407485aa8c13)) (q (w 0x2e4304855d09ae 0x1a24106894a9c53 0x18a42188cff0e22 0x151c2a78c3e9c6f) (w 0x270c32c86849c73 0x1c441e882b31296 0x38f637886290e1e 0x3692723c0b90ab9)))) (q (q (q (w 0x9ec4394da59a6a 0x13544608da51c97 0x2e430484c509ae 0x1f2a304ce291c8e) (w 0x56445285610842 0x21c43788a130e6e 0x14a509c8a70fda 0x52045c19f0116)) (q (w 0x369600680130022 0x1354262827f1425 0x2e4304855d09ae 0x160a304c6090506) (w 0x362444d4a1382e6 0x2d3407489a89c53 0x38a605c86091c52 0x226a723c6e90961))) (q (q (w 0x1bf423f4e5784fe 0x18341ac81af04fe 0x139c15583a90afa 0x1c1c38183c90dd2) (w 0x75405982a5058e 0x2a422f845d0136 0x1aec23c803d069e 0x6be5a684430d9e)) (q (w 0x1fec5178d351135 0xaae27184ae83ab 0x1ac3ed88910fa1 0xaaa23fc06100e2) (w 0x6bc27181d504fe 0x2d742f08596835f 0xd540c1889f03ab 0xaae18f8895153a)))))) (q (q (q (q (q (w 0x1aec221845d08f2 0x30dc06e81ff0d9e 0x2032257cb4d18ca 0x27944104a2f82a6) (w 0x7543994c379032 0x206461b83550306 0x28bc0ff81530886 0x117423c80ad063e)) (q (w 0x37425780e908be 0x1aec2218e57169a 0x1824714801f0d9e 0x54c40741d58172) (w 0x21c45a684af81d2 0x2e430481d510fe 0x10dc2f7868683ab 0xd441558c9e8e67))) (q (q (w 0x54c40880e708f2 0x7fc4538797112a 0x2a436786bb0886 0x395c5a680dd18ca) (w 0x182471481af03aa 0x82c5bf40e78172 0x224c030819f037a 0x229c4e982671296)) (q (w 0x37407380bd019a 0x1b3c2218c65169a 0x6bc0ea8e57098a 0x39e05c86091c52) (w 0x327a105c153176d 0x1384267835109ce 0x7fc0a987e51032 0x13ec05486bb0886)))) (q (q (q (w 0x22a155c7390de2 0x133c1ab408b80c2 0x139e0a987e51032 0x1bc427d80a91756) (w 0x323a3cbc31f0e72 0x12a41d1839f0bda 0xc7c3cb84e700ee 0x13ec15580ad08c2)) (q (w 0x1bc439c89a10e1e 0x11e41a78a2f0416 0x37407480e301d6 0x110c72b80e7169a) (w 0x2a400f86cf0d76 0x2e43048e29035e 0x327a071c1d5098a 0x1aec221835106ae))) (q (q (w 0x38c43840e7899e 0x38c43f8b4d095e 0x10fa071c6090172 0x3ae1d1839f0bde) (w 0x27220d7c27b1b11 0x4466241d58022 0x38c1418e288417 0xaae26b880881c7)) (q (w 0x20b40e88df10ab9 0x38c05c8b4d01d2 0x160a05cc0e31152 0x3a45a940e38c16) (w 0xaec5918a0683a3 0x1e2c163822086af 0x17b44ed81c68443 0x266a163c1830f8a))))) (q (q (q (q (w 0x12be05c852d0a32 0x2be05980af0441 0x14b428c84af0659 0x34d43f642218172) (w 0x56c2ae84d70b56 0x266c0e8889a865b 0x2e40b3832d095f 0x1840de432d8442)) (q (w 0x3a46a944e7833e 0x22d42ae8b4d09ae 0x54c69a881289f7 0x223a27dc88f09f6) (w 0x18264098b4d01d2 0x886196822109f5 0x3832196cab90fd5 0x191438f44fb864e))) (q (q (w 0x14b428c8de68f2f 0x1a544bb49a18172 0x68c2f081c29393 0x25dc16a819c945f) (w 0x36f431e86950b4e 0x2294517889f06aa 0x60c01b80611516 0xdfc54e88a71126)) (q (w 0xc7c06680bd003e 0x1b3c22180ad08c2 0x9fc4d049778d76 0x4f45304a2f8442) (w 0x2cbc07682d50ed2 0xc4464b8ae50dce 0x1aec2218479007a 0x4f605c8b4d0d9e)))) (q (q (q (w 0xc443b380b30aed 0x2d3404d8479007a 0x15de51786cf0886 0x11746f0801905e5) (w 0xb5c37684fb015e 0xf4188857716e6 0x2d3404d813d08f2 0x1b3c35d84430a52)) (q (w 0x661108a2f0172 0x10745b989eb08fd 0x444010856101da 0x12ac6f0845b0ed6) (w 0x155c6d1855d1766 0x11d422c809b0032 0x11e401e831101ba 0xdfc66e8a2f169a))) (q (q (w 0x1aec11084430a52 0xbca00cc0b90d9e 0x2b9416b80e101ce 0xf4188889b1a4a) (w 0x11841e383810ac2 0x110c23c801912fe 0x28bc5a686cf0d76 0x1dda00cc0b90442)) (q (w 0x2cdc4bb87ed036e 0x25fc1e380c90a52 0x2e422180ad08c2 0x110c23c83110d76) (w 0x368c3f640af8d9e 0x28bc057801881c3 0x225200cccdd0442 0x3374057c89b03fe))))))) (q (q (q (q (q (q (w 0x28bc5a6801901ba 0xa5c6da889c81cf 0x1614049813d85f6 0x45c2118695027e) (w 0x1e946c08b7305ae 0x1df471680ed0eda 0xedc1f387691766 0x378422d80210ac2)) (q (w 0x368c2ae84d3098e 0xc4464b809b01ce 0x1aec2218479007a 0x8845178b4d0d9e) (w 0x24e00c8cdd0172 0xbea057c0dd015d 0x2a6c5d780e79c4a 0x45e2ba87230c92))) (q (q (w 0xb5438d819d1601 0x4fc51f8116827f 0xc04e85750d3e 0xe26383c701da) (w 0x45c3248baf0279 0xc6c082d70e46 0xf9c3b487791c5a 0x2bc2638561076e)) (q (w 0x24c4bf8461078e 0xf41888c97003e 0x1b3c35d844308f2 0x2e41108a2f169a) (w 0x1f7a001c01919ba 0xd3c0b287d312ea 0xa8417d82231136 0xfbc7168a3f1536)))) (q (q (q (w 0xb5c376872305e6 0x325c6f38ae516e6 0x110c23c803d0622 0xf1c05c8b4d0d9e) (w 0x3244bf846101c2 0x337400c8003015a 0x2e41108443145e 0x21c4110827f0d76)) (q (w 0xa0c001c22104fe 0x1d243a188c08033 0x27632286708127 0x1fea057c84d15f1) (w 0x56c44740b986be 0x17ac311880281c3 0x2eac45f40ed9aba 0x56c3fa4117915e))) (q (q (w 0x646c4413d915e 0x2e200cc0190c5a 0xc4bf855d016a 0x25fc05a87ed02ba) (w 0x6600180191342 0xa05cc3c30705 0x22ea001c01904f6 0x1464169892902ae)) (q (w 0x24ec38e871f104a 0xc2fe86010d9e 0x160200cc0031142 0x2284001413f864a) (w 0x58449441b784fe 0x1bfc27184d51002 0x1f3a0b0c6010bf6 0x13344a684c515aa))))) (q (q (q (q (w 0x110c0db88bb02c2 0x221400f88670d76 0x66001801912a2 0x1b3c34f82551141) (w 0x17fc35d84430c02 0xd2001c0030032 0x1e1a00cc59b105e 0x586102801f83ce)) (q (w 0x16ba0dbc17f156d 0x2a3408d41e78caa 0x146c4b2411b83b2 0x8d40e341ff81d2) (w 0x67c0e242218bde 0x33a43984223846a 0x9a212ac73f0492 0x196c34241b18362))) (q (q (w 0x252c386823505a7 0xbee3a18d5c85e7 0xd7e31185eb0b29 0x7621c0c2c51641) (w 0x17bc50543b7956e 0x23aa1e1c07712ea 0xebc2aa43e78bce 0x10dc2b8834d07fe)) (q (w 0xfbe3a18bab12ea 0x2eac1f784f90699 0x179c1b68b6687df 0x2eac71e834c8847) (w 0x2d5c1db445b8e72 0x71c103894b1a6e 0x1dc2f683b78386 0x1a9c5e4447f8306)))) (q (q (q (w 0x1336138826d1296 0x2b0a294c0ef1125 0x135413a45779552 0x1806507859484eb) (w 0x18b606482c104e1 0x2f2a338c0510355 0x9c415982bb099a 0xeda266c26d0d4e)) (q (w 0x318c04e43b78306 0x16540188a0e813b 0x1a9c136871b8b2e 0x1941f346a38d46) (w 0xeac1a6896c87cf 0x16c410680c71a66 0x1940d18a4106da 0x9640bd81d8818f))) (q (q (w 0xb043b3c26b04e2 0xdb433c85b08ed3 0x388a33cc1a31482 0x6642d1476b8d82) (w 0x184c72441998c82 0x1e1e360845c8edb 0x21ca3a5c6950e95 0x1cd23d2c7eb057e)) (q (w 0x10ac17948018cc2 0x1ac030831c85e7 0x22442f583b706be 0x2e14504482f8306) (w 0x197436f83bc91d7 0x189419b859a929b 0x25de2bc835e92cb 0xf744bfc4b30a09)))))) (q (q (q (q (q (w 0x36d45ab871a9343 0x282e0c18e5c93d7 0x2432507c10d0f9d 0x13e46304a2f8cb2) (w 0xd544684a6189d6 0x2b0e0308892956f 0x6aa294c0f30a51 0x71c0e18b01840e)) (q (w 0xd6e1ad85589643 0x380a591c42b1c4d 0x17b45ac47798ef2 0x2d661178d72966f) (w 0x2dfe17d86a906bd 0x1c3a5c2c2d7147d 0x200e31783371006 0x2ebe07780f30f75))) (q (q (w 0x82a4aec6d512b9 0x2da25d9c5470a9e 0x5dc2c14b69883a 0x20cc46e41778aea) (w 0x26525e4c72f176f 0x100c6074c37857e 0x1f32632c6f10e5a 0xc3c27d4c8f99f2)) (q (w 0x305e36c8c1689f7 0x16c264bc2130cc9 0x18ac46e4c9f8ca6 0xc2c31582e2998b) (w 0x7bc0c74cdd8e22 0x20d466289c4831f 0x33a6329868683df 0x36b41a482bd1725)))) (q (q (q (w 0x17742c985950066 0x348a699c5790c46 0x1d2a69bc593066e 0x1c8c39086450c86) (w 0x81c2d8474b85b6 0xdb40d285b29ae7 0x22f42cb4d8183b2 0x331434048bd8b26)) (q (w 0x10262048651106a 0x34de2bc86231a6d 0x165a6d6c0771489 0x16ca6dec33f031a) (w 0x2e4c1a44de1809a 0x1e526f3c18d0693 0x110c22f835b000a 0x38b2002c6bb0d9e))) (q (q (w 0x1426984c70a46 0x14645378b4d007a 0x109c34440058886 0x1bcc54b8337166a) (w 0x23821adc5950b26 0x2492291c85b1a66 0x76a3cac8610baa 0x2fe44064b35850a)) (q (w 0x59c69b8794901b 0x35a25fcc5b902b6 0x2ed442d4b6d96da 0x1fa42ec88049a6f) (w 0x37c653f87ec9ad3 0x2a40b38005095d 0x110c0ad8df0800b 0x12be0b384ae9c1b))))) (q (q (q (q (w 0x388e40c81d11129 0xd6a714c9db0389 0x188c59f8cd70d52 0x1ffc53f892686b7) (w 0x74444f47ff82ce 0x38f60a888231c5b 0xd6c2048ca51279 0x255a291c5b90a46)) (q (w 0x22f2652c86f0bb2 0x44009800d062e 0x2edc6078c650966 0x1b7c4ca89c507ba) (w 0x148c5b68579194a 0x188c49e45238b72 0x21bc32a85d50d02 0x16e454b84091282))) (q (q (w 0x197c7274e49855e 0x32945db89411cbb 0x148e2918e4916da 0x20b449881ff1151) (w 0x1b3c204815102ce 0x110c53f880483ff 0x173c53f87fc9c93 0x2492724c4431c92)) (q (w 0x3924736c92d0b9e 0x22a2724c15b02ce 0x11d44168d4d17ee 0x12cc7094bf78d9e) (w 0x1b7c5db8995181e 0x11d42ab8bf71ce3 0x59c4964bf782a2 0x5440b38e709d0b)))) (q (q (q (w 0x39245fb8ae71ce3 0x2b9e2dc81ff08ea 0x1b7c5fbc65f0b5d 0x64c03b85791202) (w 0x2a846bd81bf038a 0xaf4157894113b6 0x16e422c852315ce 0x2a5c5014ae784be)) (q (w 0x188c59f82af1282 0x16e45ba85d91286 0x56c3ff4a038de2 0xc221800515ce) (w 0x22042ea8850800b 0x59c5fc88f28fff 0x1ffc60884c502e2 0x379c43c4ae788b2))) (q (q (w 0x188c1ad85950b26 0x16e422c8ae70af2 0x2142573c0050006 0x35a25fcc8890bb2) (w 0x2d4a6bdc15b1b46 0x55c5a9c82916de 0x55c4064e49925a 0x35ec72485d910c2)) (q (w 0x1a02406c00315ce 0x188c573ca970caa 0xaec3ff8bf91282 0xc2dc880d055e) (w 0x135c6a4480d800a 0x203c3f58a211af7 0x52724c15102b6 0x2f4086810b0846))))))))) (q (q (q (q (q (q (q (q (w 0x135c1ab813d019a 0x108e22c8171098a 0x96446380bd04d5 0x21240e382f50302) (w 0x108c47980771482 0xc2c0b3815102b6 0x1400185b91c92 0x108e40682490e32)) (q (w 0x108c4bbc18312ed 0x108e40680051c92 0x203c0ad8d7b0fd5 0x2a840df4e8982a2) (w 0x1f140c181b713b6 0x2ae44024e8b8af2 0x173c55c87fc9d1b 0x56c73685191d1a))) (q (q (w 0x16e47248e8b02ce 0xc40680050846 0x21e403b8e288847 0xaf415782bb1542) (w 0x16e440684231c93 0x108e71e80050006 0x21bc1ad85d51279 0x20362dc84091202)) (q (w 0x31940b381510161 0x2edc36f899f181e 0x148c4068b6d194a 0x251c5018864901b) (w 0x148c15d880c9407 0x39c45ea45239406 0x26844e2480d911a 0x3a2c5eb899f047a)))) (q (q (q (w 0x7fc406816702b6 0x7fe2dc847508b2 0x11fc47d8be51265 0x8f64a388f71106) (w 0x7fa406c0770389 0x108c291823d1c92 0x16e423a8459000a 0xaec6f340058006)) (q (w 0x188c69985950b26 0x2fb443588630af2 0xd242c941ff8b72 0x15e41af8623030a) (w 0x7446f88924847b 0x5440ad8bdd02ce 0x16e42218459047a 0xd240a88b528693))) (q (q (w 0x24946d187fc8693 0x116411e816702b6 0x22247458bde8847 0xd262dc83490846) (w 0x16e4204823d17b5 0x2f7c73889568847 0x11d422c83490846 0xf441fe843a8693)) (q (w 0x1a24340816702c6 0x24cc124862313da 0x7fc2dc83491bda 0xdfc2ed85d70ba6) (w 0x377c1bc434988b2 0x19543438b3907f2 0xaf455082491282 0x29fc7424423855e))))) (q (q (q (q (w 0x11d421188051112 0x108e15d82bf0886 0x1a0432c8e2d128d 0x5444a086231046) (w 0x108c6f689330492 0x175c2e981ff0692 0x1164002837f0bb6 0x3612002c0030b72)) (q (w 0x1d14221892d14fe 0x29fc6a741ff8e8e 0x110c0ff85d910c2 0x360441c41ff8e8e) (w 0x120406086a704b2 0x2cc01e81d68693 0x29bc5a685590136 0x146435d844308be))) (q (q (w 0xd246b4803d89ae 0x1cec6528747125a 0x15e469b8dbd1ca6 0x26e2dc874516da) (w 0x75e430803d1a9d 0x2fe40eb85d90135 0x1cec652874703fe 0x17644a1409b8e8a)) (q (w 0x1c2471941d790ca 0x15e404d82bd0576 0x16e40548b6d03ae 0x26e00287450006) (w 0x7fe19f818511b5 0x1d1c13d8e0d1135 0x5446a4880e8693 0xd24744887e8a47)))) (q (q (q (w 0x353469a43498e8e 0x1eb2416c475105a 0x31c05e88390b9e 0x2f7c2dc8bfd04d6) (w 0x236e5508e28818f 0x1dc52280c704b2 0x11641a48e8b17be 0x26c002873b0e8a)) (q (w 0x227a063c0030b72 0xb1c441834984f6 0x23dc5f280771266 0x21e436487f49343) (w 0x2a840e2807711e6 0xc1415782bf0576 0x26c4d080c7057a 0x1d1c3a280030b72))) (q (q (w 0x1b246c2409b800a 0x21ac4968e8b1112 0x176c2eb8ded17be 0x1d143a3809b06fe) (w 0x1600185b9000a 0x176449a835b1291 0x24a204dc5b90baa 0x25440b388a1109e)) (q (w 0x54441285fd0812 0x12bc0e88e0c818f 0x39c47458951110a 0x31c4a485cf126a) (w 0x26c4338151104a 0xc2dc893f08ea 0x325204dc00511f2 0x1cec49489510a32)))))) (q (q (q (q (q (w 0x14367809b0e8e 0x31e03b88da8137 0x2524311874515cd 0x219c2ea85d9126a) (w 0xaf41578941018e 0x16e449f88f90136 0x8f204dc0050006 0x252449a87450846)) (q (w 0x176c2eb85d310ce 0xc2dc809b06fe 0x1622c8005127e 0x218a04dc20d0cc9) (w 0x8f642d886b06b6 0xc1640c835b1041 0x27b469183d10d11 0x2ae449244238c46))) (q (q (w 0xc1429684230ffa 0x1164124815b02ce 0x12be0a880030b72 0x2d4a412ca7f1259) (w 0x2272257c151095e 0x24f455582e904f6 0x56c18581670846 0x2d32174c4590492)) (q (w 0x20a4742851b16de 0x54425782e90847 0x8f600185b9047a 0x110c0e88a7f0b55) (w 0x32343a28747125a 0x21ac49c847f1112 0x8f43a28c9d11fa 0xc2e585c30b7a)))) (q (q (q (w 0x1a0211ec0050dfa 0x188c174ce290426 0x1ff44ed80771282 0xabc3f48805027a) (w 0x346443044af857e 0x24923f4c85b10c6 0x84c39986810c46 0x388c42dc0771c52)) (q (w 0x2a5c36487e902a2 0x257a3f4c0030b72 0x1fa40a8882903a2 0x12bc00182af1282) (w 0x172c2dc823d0b3a 0x1400185bd0b86 0x218c502886e8fd3 0x236e0b388f290cf))) (q (q (w 0x2a5c43386c910b6 0xc2de85cb0b72 0x108e0a884228d93 0x170c15789410d92) (w 0x8f43f484af0006 0x16f42e185cb0b72 0xba2257c0050006 0x263c03b894113b6)) (q (w 0x12bc43c88511112 0x8f415d82af0dfa 0x16f42e185cb0b72 0x2222174c0050006) (w 0x1d143a38805104a 0xaec00185c305d2 0x14221823d057e 0x8f42e48002847b))))) (q (q (q (q (w 0x237472e4005800a 0x1c5211ec941057a 0x17a41ad42e98c6a 0x3400887ae86b7) (w 0x170c49944af8026 0x335c54b46c99272 0x20960c189ea8fd3 0x1444780051c95)) (q (w 0xd961b28c9e90b7 0x2fda304ce390c11 0x219e36f81d91542 0x25b24a4c33714e9) (w 0x16c433d89531062 0x1eec1b681a31482 0x21243b380cd017a 0x33a24a8c85500ee))) (q (q (w 0x18a4344498f884e 0x270c4c78c3f0862 0x25424c7c6f30dea 0x17542de88b90afa) (w 0x174c457885b0b72 0x22d24a8c0050006 0x195411a8733007a 0x22ac4a8894b07be)) (q (w 0x22bc2ea885510b6 0xc2de88b90ba6 0x143c3044951800a 0x38dc4a888c31b6e) (w 0x215445788b9131e 0x16e42ea85d30b7a 0x182642d80050006 0x30fc32a84270cfd)))) (q (q (q (w 0x2cfc66b86f303b2 0xe2c6b949518c46 0x252c32a867f0d02 0x394c2c9833712a2) (w 0x172c45788b90af2 0xe2e31185b90bb6 0x1a2463b83951599 0x172411a88af0d02)) (q (w 0x2cfc45c894b0566 0x2a2c2ca86a90af2 0x188c1c588550306 0xc2dc8609116e) (w 0x21521c5c85b000a 0x22dc457860988fe 0x17644a8c5cf0bae 0xc42d838b117e))) (q (q (w 0xf46a9438b800a 0x17e42ed88ab03a2 0x22fc37e838b193a 0x1400185cb0bb2) (w 0x1eea0e8c005111e 0x1d9c06680bd0cf2 0x16e442a80771092 0xc45b85bd1172)) (q (w 0x19e401e83de8cf3 0xc45588b70b7a 0x32742fc81d110b6 0x22bc37e838b0cd2) (w 0x216c4578609000a 0x22e201ec00503a2 0x174c2e488b712ee 0x215442d8003007a))))))) (q (q (q (q (q (q (w 0x22fa01ec00503a2 0x216c0e8803d12a2 0x762002c0050006 0x194c6d7403d8c56) (w 0xe2e103868083a3 0x19fa33cc5c118fd 0x84c1c5485b8cb6 0x25461768d2c8717)) (q (w 0x2af24bbc5dd1595 0xf4c58e46658cca 0x19966328664931f 0x1c3a4d0c2910591) (w 0x1b94387498f931e 0x280e31f8e6293d7 0x3812502c3730b65 0x32c05d43e187c2))) (q (q (w 0x1d8e24e87628177 0x271a537c6e31735 0x4b465c49c7892e 0x25962f4896494eb) (w 0x31321b2c5e306c9 0x174465a4a8b8e72 0x1e7e3a1879e9597 0x6e2566c4a11b2d)) (q (w 0x1b2c4db41b98936 0x29f635b8a7c936f 0x297a0e8c5e303a1 0x15344bc4a5f8626) (w 0x2b9e36c8c3292f3 0x2c7a323c6d30c8d 0xb0408d4b1f8d7e 0x66636d81988237)))) (q (q (q (w 0x31a204c73f0811 0x148454740c78bce 0x2d363608dc68db7 0x29aa49dc6d51275) (w 0x1b740cd430f861e 0x25618a80948337 0x1db218ac6a70799 0x17ec30743cd8bf6)) (q (w 0x1b763698e828c1f 0x1c0a3b6c5fd1405 0x1b142c24a038d6e 0x93e362824e94d7) (w 0xbca0bbc5c102ed 0x325453642f38e86 0x29b635c8b088b83 0x3021f7c4a907dd))) (q (q (w 0x88c31a40c1858a 0xf641a58399072e 0x64412c81d908da 0x16446cd800903e6) (w 0x1ab438a86b308e2 0x35c138850104d6 0x16fc5734223858a 0x2562ff8094872f)) (q (w 0x29b20bbc6c702ed 0xc9457e43998b9e 0x1c5c37a803c8a03 0x196c343403d8e26) (w 0x14b45c24591884e 0x29b603183a48d8f 0x2b9e21784250019 0x2eaa57ecc391389))))) (q (q (q (q (w 0xfba22dc45b11d6 0x116a1f7cbab11d6 0xacc583445b88fe 0x153c17788009613) (w 0x82425987309003 0x17a471b86810a0a 0x19644238d5d0c46 0x1cdc3788b3f1296)) (q (w 0x2d4e05a87ec908f 0x36ac332829105e1 0x89410f8782970b 0x1d9e4a58766843f) (w 0x21921f7c45b07dd 0x116e5ba88630b7a 0x219643085cb124d 0x2dd62e185cb10d5))) (q (q (w 0x2e6e5da8cc31a6d 0x10dc4a586590cfd 0x1bc439b8847167e 0xdb418c48478c46) (w 0x303e4ad800497ef 0x219e4e18a8710cd 0x12091c1230985 0x16f44a34a87978e)) (q (w 0x16f44414c33927a 0x3243b44c399102 0x1dc4048c4d9092 0x24c45ed845f09ae) (w 0x31de35d80030886 0x11e4262834f015d 0x1aec367844308be 0x143c36f8835181e)))) (q (q (q (w 0x31dc37887371b6e 0x12057cc0f150e 0xffc71348358b16 0x1d9c424884d00ee) (w 0x2b45438c0f08ea 0x1b7c37887371b6e 0x2bda057c0af106a 0xc057883584fe)) (q (w 0x1dc62640af800a 0x368c13f8be10fda 0x19f44b64c4d8006 0x231c520836d12a6) (w 0x252c3b380cd017a 0x117c26280771092 0x174c4798a0d063e 0xc2218c4d124a))) (q (q (w 0x2bc5438c0f0d76 0x9fc5f040af800a 0xc3b3884900ee 0x2b40028a87181e) (w 0x1dc42487668cfb 0x20d433e80ae92a7 0x303c41780050006 0x30b40ec40af950e)) (q (w 0x16f447b467d9296 0x1724499496d8ba6 0x31124b6c96d11ea 0x389c59c4a0d8d76) (w 0x29060e986551092 0x2ce434387331645 0x74c11a86551092 0x11d450682c30cfa)))))) (q (q (q (q (q (w 0x2bc3a185b90886 0x28360018c0f150e 0xfbe254815307dd 0x8d432a8b7b1481) (w 0x28340568767039a 0x116423a83ef12da 0x2a1c60780030b72 0xc721f7c0af0e86)) (q (w 0xbcc0088013001a 0x13ac27c86a9167e 0xfbc0c18b7f06be 0x303c54380af0e86) (w 0xbce5f286c8815f 0xc057827f17b1 0x170c441435f800a 0x39e46fc43ef9112))) (q (q (w 0x1b26607835f150e 0x257a506c07711f9 0x143648a4184fe 0x2b0a364c0af0006) (w 0x9fc1db8b990056 0xc2dc80051bf2 0xd7c54386c9015a 0xc0028a41181e)) (q (w 0x170c47b4005815e 0x329c2e0402b91fa 0x4662288118815f 0x7521afc34f19bd) (w 0x26522e0c4ed09fa 0xbc23946c9847a 0x25f2543c3471582 0x762561c6f1162a)))) (q (q (q (w 0xa0c45842098412 0x15e40c28ac0962b 0xa6415087809647 0x1124565879a96f7) (w 0x3552579c47d15e6 0x2dfe3148c3d0d56 0xd040088013062d 0xc6c2384be5868e)) (q (w 0x440068a150026 0x303e3c68332942b 0x1542524c6d51491 0x3182616c3ab075e) (w 0xb22622c4ed09fa 0x101c0294c4d8526 0x204a1b9c3730b6e 0x31de0b388c30a5a))) (q (q (w 0x223c461893b1025 0x4263fc16702a6 0x6ba64ac3cf07fa 0x288264fc515178e) (w 0x327e64f8ca5978e 0x1932653c2831a5d 0x9ec44b464d8f06 0x2bee3058afa8f07)) (q (w 0xcec2f68e01074d 0x1a9c5594cb5976e 0x1fc40904ab38d4a 0x1fc6311833b0bd2) (w 0x2c7265cc19104dd 0x211421f4cc389da 0x32d619d8cb5074e 0x337e276844f08d5))))) (q (q (q (q (w 0x20a428d8b6f08f5 0x7be11e81ee96df 0x33166338cc50615 0x151c4ca89fd0e61) (w 0x12fc69581d50b82 0x92466241d585d6 0x1c346af855a8b83 0xc7c645455b898a)) (q (w 0x11ac44e89fd8c16 0x156e2ad88d512fa 0x28f62dc8a3d15ed 0x13b438688150aa1) (w 0x42c11048158e62 0x36542368d3b0326 0x205446a897d08d6 0x250409586590d4a))) (q (q (w 0x92466282fd057a 0x4ac352855a99d3 0x250446e8a970cb2 0x5da2adc2bd055e) (w 0x2cfc633889d0c16 0x33a442985cb0ab6 0x155c23a88110a36 0x227c35e86f104be)) (q (w 0x2ecc629417784f6 0x13b4105455b9282 0x12fc695855b132a 0x223c13d817705d6) (w 0x1dc526417784f6 0x227c645889c90a7 0x182c4b6831f04f6 0x20544be88d508e2)))) (q (q (q (w 0x11d433b86590d4a 0x250425386bd0aae 0x43415789db11ba 0x2d0c5b74677857a) (w 0x11d433b89439286 0x11d44a14677894e 0x2cd433b84a70b82 0x19dc0f78cfa8cef)) (q (w 0x156e13d855a8cef 0x2654276827b0415 0xbac25f8d2b0ab6 0x21c472889928ab7) (w 0xaec40788830a36 0x203a4a1c1ef000a 0x2c0c8859f1ca2 0x384c3538295024e))) (q (q (w 0x23741248239152e 0x2cfc23a86fd198a 0x49e633862b0de2 0x49c7098bbd1105) (w 0x18ac23a81ef11ba 0x2ef44c9412798ce 0x18ac47d8cb88b3f 0x167c709499398ce)) (q (w 0x18ac23a800511ba 0x49e2ab812718ce 0x227413781731371 0x167e3538871113e) (w 0x203c32b800d1325 0x49c287851b0e62 0x237470986a70b3e 0x13b4233860b0c56)))))))) (q (q (q (q (q (q (q (w 0x250c4ca8c67167e 0x34ac6bb86f10aae 0x27f2093c47503de 0x25f42358bef1872) (w 0x205435288d509be 0x76446e86590256 0xaf41578883152e 0x119e0f786fd0576)) (q (w 0x119c14085c110a1 0x34c226fc4750aae 0x384c26f859f91f6 0x13b43788b3f11ba) (w 0x119c633862b132a 0x21c226fc4750aae 0x167e3788b3f0b3e 0x137c2cf88dd1c25))) (q (q (w 0x265463384ed0c56 0x155c23a812708ce 0x119e2ab8046824f 0x2234233828110dd) (w 0x1a944d7899688cf 0x11d455e88151ca2 0x215411a8659000a 0x137e4a588130502)) (q (w 0x20322cfc0e91a21 0x83c2cf88af0bde 0xa0442a823509be 0x252c409851b0aae) (w 0x2ce226fc8bf10e6 0xa0442a85e51c3e 0x252c32c84df1172 0x146c45f8ccb0566)))) (q (q (q (w 0x137e40980e910e6 0x15d40688a1304e1 0x1ae44e2860b0b7a 0x21cc3788b3f116e) (w 0x1a1c35881b08b3f 0x21542f28da10b62 0x36dc1ff83fb0502 0x30fc32b859f1172)) (q (w 0x1bc426f899d09da 0x6c643988bf1a56 0x31840ec854718a5 0x12fc15d82bd055e) (w 0xa0444944df85d6 0x4c00688fb03aa 0x2654276801118c2 0xbac69584bf09be))) (q (q (w 0xaec2be8c0a83ab 0x151e140886a89bf 0x24e441981d90f8a 0x2294398866109be) (w 0x13f4686854f18ca 0x754444899f09da 0x5ec13441d585d6 0x337417186ad09bf)) (q (w 0x153e15d824907ea 0x26f461f82ed097d 0xaf446e812a85db 0x7340e782f08257) (w 0x3b43798be4897f 0x1bcc6ae40ed9aba 0x2c741ec84728b3f 0x36da2e0c6f112fa))))) (q (q (q (q (w 0x2fec380462b8a6e 0x1c0650386ab0576 0xf2406c51510fd 0x11245df403d9282) (w 0x20ce72b88b4902b 0x762435c4270749 0x1bd40db89c31c32 0x1bd62f586230d52)) (q (w 0x1fcc4bd86291429 0x233c4b481ba91ab 0x113c1498dfe8377 0x274c5618c610592) (w 0x13d4446815d1a56 0x34ac105493984f6 0x155421a85709287 0x54c3f989431882))) (q (q (w 0x22a24a1c4f5094a 0x2eac70883350376 0x12944a18c7912ea 0x24e627a84751272) (w 0x13d425280d111a9 0x310422784c091ab 0x17bc399879f0cb2 0xb0c33e823511aa)) (q (w 0xf0c18c479f89ea 0x64c227846d017e 0x54c4ba8e110aaa 0x1d9446149438946) (w 0x1d9627a84a51082 0x356c3598bd30695 0x13d425284c101a2 0x1d961d587650697)))) (q (q (q (w 0x1d9463c83ff12e9 0x1bd4076476589ea 0x1bd62538c3c81db 0x25a644d828110c1) (w 0x17024bdc2bb1415 0x264e27a84a501a2 0x3132471c31b11c5 0x113c6ff84c115a2)) (q (w 0x267625284f513a6 0x380404284c11341 0x12942b8815d07fa 0x37b401549c38a7e) (w 0x68c12881bc8057 0x5946d58193170a 0x2fc08586a50636 0x170451980cb019e))) (q (q (w 0x2b0c4e984a502a6 0x15c24e2c99309ea 0x1a9423849fd884a 0x284e2208bbe9417) (w 0x4dc4d08dab0cc9 0x4de27a89d31586 0x19f24a6c53f1299 0x75409342c38586)) (q (w 0x230c23388a8824f 0x34467a870083ab 0x268614081da8e03 0x136e20984db0ac5) (w 0x218e44e828110c5 0x21ca2adc55b0ced 0x19a459a81d5024e 0x6c471c8cf6942b)))))) (q (q (q (q (q (w 0x34ac12f8669133e 0x49e3348126963b 0x13b471c8c5305d9 0x1bc43348b1d0362) (w 0x223c12f81271a56 0x285412f81d5024e 0x223c380887083ab 0x75428c8b350502)) (q (w 0x75635c81db0baa 0xbb616f80e91491 0x7564b481d510c5 0x752380c4a714d9) (w 0x19a42ad41d592b6 0xaf415d8e328ab7 0x188c6ae89ed0d52 0x76c15d8ba890c7))) (q (q (w 0x29b65d481da942b 0x285459f86ad1cce 0x7560ea81db1712 0x11ca11dc23b03b1) (w 0x2e2250ac0d1135e 0x2c760ed8ba90576 0x2ce6452893b1051 0xc46188831308f1)) (q (w 0x22a2189c3df0f49 0x1a5c4ae43df8502 0x129c71547a587ee 0x129c235495d9cce) (w 0x8b433a4b438676 0x1c445ad860b0842 0x17645d48e670d5a 0x7540ed8281114a)))) (q (q (q (w 0x2e2442a41d5963a 0x129c09041d583aa 0x7564ad81d48243 0x25a242ac0d108e1) (w 0xd6417341d583aa 0xe8423d4b1d8c7e 0xe865df83550d36 0x32325b7c33b1c1d)) (q (w 0x1bf40ed82810cd2 0x2e164ad855703aa 0x2eae0ed873b1711 0x76c1408d711149) (w 0x33d44cb4bb3970a 0xaec73386b31396 0x2eac3a68bb314da 0xa042ab81d5000a))) (q (q (w 0x223a536cb8503b6 0x29b428c88a90e76 0x7544ad81db0502 0x156c0bb41d58aae) (w 0x1a1c32a803c82ef 0x29b60a888228ab7 0x157420584c50ab5 0x5da2adc7450ac2)) (q (w 0x34240bbc74505ee 0x1d140938466970b 0x15742658c1288cf 0x6c44614bab8ac2) (w 0xe861d0889e8363 0x2bca5d9c5ef038d 0x1d146f4435186a2 0x26bc19d88d895e7))))) (q (q (q (q (w 0x17ac3118af3115e 0x2fee2f683a6977f 0x283447e833b094e 0x129c03b8bfa9817) (w 0x119c4444bfb8676 0x24ec64e81b1008e 0x7542ab86fd0276 0x32420d8c27f04f6)) (q (w 0x53c3e64467808e 0x22da609c4671026 0x10746094c3d808e 0x9fc6b881b10ac2) (w 0x304e0ea855704f6 0x1584447841d16b5 0x21241d04c419826 0xea403887670ef6))) (q (q (w 0x22843e5887113d2 0x1b3c05481ad000a 0x31041418c1303aa 0x158420e840d1496) (w 0x21c411187ec8743 0xa0c60983a10996 0x106c452855d1882 0x1faa1d0cc130ac2)) (q (w 0x1dee02384cb82b6 0x1dec43982230fdd 0x1dee23388be8447 0x11c424c1630f91) (w 0x265c4394c138aae 0x10842208c13135e 0x1407481b108fa 0x9ec1d081d50d9e)))) (q (q (q (w 0x2ebc08841b184fe 0x21cc03b8e1101a2 0x11f645789af1026 0x157426281b108ce) (w 0x7542ab80050ac2 0x6c613f827b0742 0x304e43c8047115d 0x1dc70881930441)) (q (w 0x1d1401e81cd112a 0x22942108b5a9883 0x6c41d081d51882 0x1574262856104be) (w 0x32365fd8894989b 0x22144528bab0445 0x2a42ab80471882 0xe84447855d098a))) (q (q (w 0x7540d682890f0a 0xedc43842238362 0x304c03b82230bda 0x6c41d081d50aae) (w 0x32340d8888f189a 0xe840ea85610816 0x6c444a42238362 0x3744b341b18742)) (q (w 0x265c088844101bb 0x129c03b8bc701a2 0x33d411181d50362 0xc7c50587348363) (w 0x158c1c1863b098a 0x22e420d8355072e 0x253c4fd82ef0ef6 0x204c06887670de2))))))) (q (q (q (q (w 0x119c43988b71186 0x143c0ea855704f6 0x88e0d8851b0a32 0xa262fe8397127d) (w 0x2ca43be82030f69 0x88a144c289072e 0x54445f422384fe 0xe0c00e83328743)) (q (w 0x2ebc0454333870e 0x20041a3831706ee 0x1d9c3538a6913f6 0x2244378826d099a) (w 0x230c409818301a2 0x9ec233827f10e6 0x7542ab84750446 0x6c428d85190a1e))) (q (q (w 0x544447408b86fe 0x6c428d82239022 0xc8c3bc8c808ef7 0x2ca42ba8641070e) (w 0xc8e20d8355072e 0xe5e04582830ef5 0x314c43889e90ecd 0x227a3bcc7371022)) (q (w 0x22844fd86b90646 0x21c40688767113a 0x22940d686f10152 0xe5c40880050ef2) (w 0x6c4287851b0116 0x6c428c88a903aa 0x146c40843238116 0x224a3bcc08b0362)))) (q (w 0x1cd41a3820d09ce 0x133417786a714d2 0x60c448876704da 0xe5c378887113d2) (w 0x143c0ea80050ef2 0xc8e191808b0362 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6980034645),(2,16979255381),(3,1769950938648330244),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(12,5111761501465224958596606862622853),(15,269902967459890680502558244892),(21,131956832010345),(30,9445872508950931841198),(35,1008923427472842921),(47,72846340893919642727358599),(57,8560257638483816398993),(61,32644391690834856225513489),(64,4422080338314117699579800034803847),(65,1148550411634647238),(66,1153061708313116883),(68,71939277553794800009076881),(69,76472416872028388968702007),(70,77077544414117043620905126),(72,113260906135695),(73,1157557610485874752),(74,30226798351064124178899015),(77,1080995317645164721),(78,38387896309805347112812591),(80,896324638145159302),(84,67),(85,118209647952019),(87,2576168112700791985352942507532332),(88,8265145769249180598430),(91,782403796863485137507091390469),(92,3837341644433029382212),(93,86321663098964),(96,139100368904339),(97,7969952819276588228755),(99,8523301091694270054569),(105,846776247090651269),(106,8117540287063193264261),(110,83019436843090),(112,10536615990),(113,8744279165676485885988),(115,287233524912201895526239961133),(117,37222765392544992020978127761417830536),(118,633901773933556344464890044585),(125,8191327264457543114887),(126,7896021713497137275014),(139,68009309341783829925920832),(140,64381867651527906635710611),(141,9408654724793481027741),(143,9224371956933029240979),(144,1031441426750709908),(145,75566055071195379099197599),(147,42540468506036744627096372388876181556),(149,9408979023553701093565),(152,102265185853589),(155,348491518001465399547181123792765938204821),(158,109955995140124),(159,35062833733974060490727497),(166,9076798003793396162710),(176,2251617368972795316747496375877660),(181,77380661380308926490812592),(182,74357498236005667703169159),(183,138546250604636),(184,69825498677335),(187,5172640919437321453953792216850485),(188,10773132750418941878276),(199,851279296895164548),(204,4169432591651031146543),(205,468430991934283783),(206,10846928735012546469894),(211,74357498236005667501834374),(215,15100018741),(216,9335011825198778007639),(219,9335097462319832473769),(220,118211795378312),(221,42374274412029026562553475599118688388),(228,14026547294),(229,1751958533056086060),(232,9076883578784056991945),(234,1139527814988177495),(235,1080990365681262694),(236,12483674284),(237,1376296),(239,563007134804353069),(240,508967238012370989),(241,6641476447010697216052),(243,74357830281905344559308966),(247,9445881522748665946305),(248,8892375604550803300525),(254,508963937866604583),(255,1040457421494231173),(260,105015844151468),(261,119860593524790),(264,4353927054535982473286),(271,15089945617330784911409),(272,8892235963271715520648),(273,4295409694),(276,1080943079768596521),(277,572025877857574941),(283,1080973868241920017),(285,1085469776657350801),(286,1148557008704118973),(288,572022030372397118),(291,9408979023552627589310),(294,954875284611965077),(295,3837377684775725842509),(298,77077913330981370791895209),(302,9335160511064610136211),(304,16912449589),(306,309520072839564499570345345060),(314,38388006895679902000422967),(324,313080715180081920597080500675855549800514),(333,563013732344012859),(337,4612235521360380043309),(341,9371648620262064889941),(346,9445872506202152616093),(352,103915996954781),(353,9445872508950931742894),(355,8449514115399096279176),(360,139642339319839),(361,77380144848943670346776751),(365,572022030170808351),(369,106115691282591),(371,4353927054535982620742),(372,626473226597592430477972045996),(374,572008835561480223),(377,131956832239721),(381,9335178533710396661980),(386,42540427911504255559920001627019870238),(390,80273342496835),(391,262473514794756239832910438404),(392,64877494984771),(393,1139514613868953628),(394,77077913330979720920457388),(395,108311694327940),(396,109411205955716),(397,116008275722372),(398,124804368744580),(401,77078356012257808665469001),(406,6641530481409931255860),(407,11953868503918762827780),(408,11953940561512800755716),(409,802216581217963559589350285382),(412,70125667467949770584162437),(420,15435874357),(421,626466576952114665015452541097),(422,1026937276964839556),(424,160632054682308926979397115950880272859140),(425,35667149065323536305479753),(427,9445872497404247711892),(429,77380587593330981982445756),(430,14966988897),(431,896324634721984520),(432,12027736550504854511622),(434,1085494517682479270),(441,609136323133350497794323972231),(443,1035945575865450695),(444,963883583378350214),(445,1035941177416278150),(446,1035945575865442438),(448,139100368961693),(452,139653077254208),(453,9445818463007429484711),(454,66498779337646440900370566),(460,6678387956154769383516),(464,131952066560064),(468,15053020595190753755202),(470,112709740839044),(472,68725584339004),(473,113809252466820),(475,9335097462316812542088),(476,120406322233476),(477,72846304040972138493558980),(478,9408979023553500029150),(481,8892344063956423573639),(486,309519165997544756919495245870),(495,17046683689),(496,130302598054029),(499,1040442026183917703),(502,468426593351049284),(503,1080990366486569012),(504,572019280922140745),(505,69826371084375),(506,9445818439365111021737),(507,572024230469492830),(516,9408979020804318355649),(522,4612140924325849178129),(529,1080970020957904981),(557,126459139391593),(562,117110941851817),(563,8265100717856722944030),(573,51682885550102),(574,4462657533294777784606571937300510),(575,1139536613296480425),(576,106115020243101),(582,999917878962077846),(585,1013428127551529110),(599,981897982156275784),(607,105565935476894),(608,1013430876733325493),(613,106114952101916),(614,77380661434346622715986068),(621,53331481927709),(623,846776247694762153),(627,792729753027379335),(637,262470492295739760873408970758),(640,454910297112125460),(643,1135030266232471708),(646,56826191711672146827321417),(650,15033172021),(657,7121253913717302288436),(660,87421308928054),(664,123158187999287),(665,2555846082063747991168796903096350),(670,8302007728899599098006),(675,131952670539831),(679,77380587593311189430771871),(685,626470506219363888336571474014),(691,9076811512392852226198),(692,1139548159779528892),(699,309520072839564499570345607236),(701,15436906723),(707,1139534415213011140),(709,17046683713),(711,20605326119329653072614739004164243522),(712,77380144830928721678827695),(719,9445872508951536042203),(724,999917878961823879),(725,12952256540),(728,1071984270166769830),(730,495452590638030889),(736,5192928284428276727193046584303764),(742,120960709206197),(764,1157564208629153856),(768,574473397570472579475550011524),(769,1157564200911634496),(770,4353823459647710224403),(771,12952453148),(772,76473007604740144639770664),(775,279807395833728110513388732462),(780,127008023060627),(782,2271899778577775274351287710793772),(783,13429788193594314162220),(784,307042076661112988414421516332),(787,1085493417432424617),(789,77380661420846272550281435),(790,99517480599709),(794,1080994217999302828),(795,1135039063399170220),(796,1135037413527748780),(803,572024229798355023),(806,277332120402588641210264829996),(807,9445881521099398504638),(817,1144046262788341966),(818,633902378470275652120437309614),(819,1144046262788145326),(824,126457193283751),(827,348491518001393590863287928479913605783605),(828,4280131070491999150116),(830,9445872497403442348204),(838,54432000286740),(839,999917878961578119),(849,74659729681894429093699748),(865,572025878662783005),(867,4685981958110806810655),(868,1148557008704340161),(877,572019281592836113),(878,4685981958661636603942),(890,1139527817807634633),(896,8560248631284561657991),(909,70126147164364328548991125),(913,69826371108926),(914,9408947495606255362220),(920,1153061708313116862),(921,77380144857960215047700649),(928,1157565304919687264),(933,11601985148190550966955947994867929396000946683935),(936,1148550411634647206),(937,4280081520999218257940),(938,14352044320389790793794),(939,1787965337157812228),(940,1153027620096827559),(941,959366236768223379),(942,4280131071041755308100),(944,9482765963555997745204),(945,1040455223679312073),(946,42540427911503047814804624650150420606),(947,1139510223205376148),(948,815247201408360596),(949,563003285440184340),(950,279808000370424893023302664236),(952,76774168810667520975085650),(954,3350821),(958,14499618272979467206722),(959,262460819671553603842240454660),(960,1819512527466643500),(961,14227767349),(963,563000536661114948),(964,3350845),(965,262471398990104467994314973190),(967,3252549),(969,3252551),(970,1026943871617933408),(971,4686022498755535159343),(972,14942340130748496445506),(973,14610298737421724516418),(974,572019281996062758),(975,42540427911503047814804624099656409214),(976,80273342496875),(977,1248986025796747394734326425294449235749904430),(978,4685981958111276752969),(979,9408924972109151125670),(980,14831853648),(981,756685010740740136),(982,1026900988382969956),(983,900800198816596040),(984,508966138500735047),(985,2271899778577775274351287710793789),(987,954843394345042004),(988,9445818460806795624557),(989,864771401797632064),(990,1134987379439861884),(991,1143994578694602878),(994,1031430430090764457),(995,53332153073695),(999,9408978994412616229012),(1000,657604719426961424),(1006,15033172009),(1011,1040449725517078678),(1012,77380587593330981445533873),(1016,76473450452711899523522708),(1017,77380587593325485431103688),(1023,1026919682362122292),(1025,77380587552798586611278025),(1029,1139543210634780829),(1030,15033860192),(1034,463922444773285961),(1035,711649014467035166),(1042,70126147101307335890870441),(1043,1085497268072390852),(1046,76772619284163130013950007),(1047,1139543212245295273),(1048,125359158239381),(1049,15033958496),(1050,126459138875457),(1051,99515802632276),(1052,1080944183911415920),(1053,1031445275377049801),(1054,125908377215123),(1055,1085494518890438791),(1056,9408924968811891458255),(1057,16912449601),(1058,9445872495206566863053),(1059,631425893486010170043717460149),(1060,106114952101904),(1061,8892362086054467592393),(1062,9076883578782177681577),(1063,572017632325591071),(1065,1085478024068276390),(1066,990909030104334517),(1067,9335065928324669931654),(1068,981902380337037398),(1069,77380144848956864553672879),(1073,633901773564580930594052513960),(1074,1035951070872674400),(1075,348491517758056674844917771386238482727081),(1076,572022030170808375),(1077,72846340893922941464002696),(1083,810728206269186100),(1091,572022030170824763),(1096,125906229469331),(1097,80273342496822),(1105,139646433230912),(1110,1035908187637710950),(1118,626467786025566774630070681732),(1122,72846340934460285912645768),(1123,1008886589873487968),(1125,309519165997544756919897989124),(1127,77078356138425126672310420),(1128,572019281996062790),(1129,4612194980715517452305),(1130,5192923329040899391455642590445749),(1131,1031448572636463213),(1132,8560262142083443753129),(1133,109964115574856),(1134,140200686117036),(1135,9408969986663605567636),(1136,125357748199465),(1137,626465669925708556315128807556),(1138,77380587633869427217891501),(1139,1148557009039925461),(1140,563017031214735420),(1141,972895180477939845),(1142,623994626029937016361509421204),(1149,9408979020801700700329),(1151,9298059812248247607377),(1158,633901471333153050184327233708),(1166,76171182117838041390874820),(1173,106115557138606),(1179,633901471333153050184327495884),(1180,348491185451025536431607992030871912693847),(1181,69824827285535),(1184,139101174472878),(1185,23204026042799414459371481127944570687232398426281),(1186,1753207),(1188,9335097462319832735945),(1189,139100905971886),(1190,1148557008704381135),(1191,77078356138423475055616148),(1192,140200551743647),(1193,76473450461710850293309588),(1197,1376321),(1198,959377234703384757),(1199,131956831232054),(1200,572025880072405054),(1201,572025878461472799),(1202,1085493418036633764),(1204,15033761888),(1205,69825297276990),(1206,126459139653737),(1207,9408812373322977894598),(1208,463922444504735766),(1209,572025878662799391),(1210,1085491218744918185),(1211,1085497268072390820),(1212,9408979020803177095327),(1213,9335165016312028504233),(1214,1153061709319864540),(1215,8265145769249046364316),(1216,9408839395470833500310),(1217,1148536666665402527),(1218,572025879938170940),(1219,83021986971678),(1220,117110136520868),(1221,7969952822025367224453),(1222,7969952822025367494789),(1223,77380587633869427754893521),(1224,8744711522236567945300),(1225,633902378470248623925267964085),(1226,1148557007965921468),(1227,990910679573217461),(1228,9408947493956987871391),(1229,12952797214),(1230,77078356066364233898000556),(1231,1148557007965921461),(1232,1376311),(1233,534844504167757660019835174942),(1234,9445881521099197178046),(1235,119303454769224),(1236,6442975262),(1237,64987179143083960426365063),(1238,35062686146501874832449572),(1239,977386677893398592),(1240,8707894651363880632489),(1241,74357498236005668642955430),(1242,8523368657784919367830),(1243,69827377872990),(1244,59380540940324),(1245,968384434159108228),(1246,77380587633869974691815598),(1247,50583239688212),(1248,8302007727800893153481),(1249,5192928275965058052566551132348588),(1250,5192928284428276727195795161874601),(1251,1139534415213011077),(1252,572019281996046398),(1253,119302649348150),(1254,4686035998007800373303),(1255,1031445275242733749),(1256,9408852905719019782279),(1257,1148557008301686972),(1258,572025879736934462),(1259,1144031966049083487),(1260,81919253839900),(1261,106115355779241),(1262,7822288786995836600404),(1263,8117540287063462060180),(1264,1139548159443697773),(1265,1139548157295566941),(1266,454914145604223049),(1267,900801844728102964),(1268,81919253856308),(1269,1153060608667254907),(1270,9445872508951536042172),(1271,527417167196472924055941169220),(1272,1143996227424780340),(1273,69827176415294),(1274,1080945831702069300),(1275,572019281995890736),(1276,262470492037476332793191841836),(1278,77379554490089514531938505),(1279,1031448024156020871),(1280,117110606307475),(1281,68727664771132),(1282,74357498236005668105797767),(1283,9445872513898734166197),(1284,118760477474949),(1286,1080956828496298056),(1287,9408979007607561167017),(1288,564566552341255224669725327508),(1289,950316152532951113),(1290,544757999817450267493207179328),(1291,8560262140434176327816),(1292,9445872508950931939516),(1293,77078319244940828349309135),(1294,67402300438974589299048468),(1295,123707138244660),(1296,98962489475124),(1297,123709285892160),(1298,116554675683392),(1299,117654187327552),(1300,8892375584755768656008),(1301,4280113056093489889316),(1302,10536878144),(1303,5192928284126082183796330581057708),(1304,1153060607593250925),(1305,631425893449098665299034153170),(1306,572022030171070526),(1307,9335052421375286984858),(1308,122602056753181),(1309,77380587521269540660576461),(1310,633901773564607952738619039798),(1311,572019281996005438),(1312,131956831232065),(1313,1022438075987951764),(1314,8560158544446727987336),(1315,77380587593332631719485609),(1316,572008835561537558),(1317,6510329933),(1318,8892235973167320187016),(1319,609139345669368572183893950536),(1320,563000536661000252),(1321,8412426921334771777623),(1322,9076816019291618558130),(1323,7969952819276588228756),(1324,8560320698775009566884),(1325,3984965149814021595204),(1326,9445881522749001547998),(1327,32039670540121858879045636),(1328,9335065932723052249140),(1329,959366238379032733),(1330,563007134804648013),(1331,9408979023553701093557),(1333,3837377684775725727780),(1334,126456790040606),(1335,1071983720276877513),(1336,1139531116677685405),(1337,68725651431484),(1338,10536615966),(1339,103908211408944),(1340,9335097462319832735908),(1341,633902378470248625024578281678),(1342,69827377856604),(1343,436895898602479645),(1344,8412616123095850721344),(1345,1080989263283986486),(1346,62128917282889),(1347,70126147164368727669645445),(1348,9445818464106941382829),(1349,9408979023553701355727),(1350,140204578291884),(1351,62128917299217),(1352,1157533419083047045),(1353,14026547292),(1354,1067421839351775324),(1355,132504104681649),(1356,8412616116498780954676),(1357,314470321470415540720478142508),(1358,1026930671908069430),(1359,81919790981188),(1360,1040433780048076967),(1361,1026930671908069381),(1362,53332488560657),(1363,4169432588350818664516),(1364,4538421519069932724292),(1365,9408979020801700782261),(1366,563013731270418492),(1367,8043748802220925706372),(1368,4169419070955336572998),(1369,9113718510239037694120),(1370,900799097895395409),(1371,4685981958111746515017),(1372,53332622876701),(1373,14966071388),(1374,9445881522749001547966),(1375,702614874425565238),(1376,8560320698775009263749),(1377,1153061709319733421),(1378,563017031214735452),(1379,563013731270230067),(1380,9408812373322977427551),(1381,508962288800735305),(1382,999917328266281095),(1383,6678284360167790911561),(1384,1139529467276443805),(1385,9371954918370355814558),(1386,671100122327326802),(1387,564561111289186329257218555968),(1388,9076811516241478590614),(1389,508942496182009873),(1390,76169411045732989051043988),(1391,7822131103828367826967),(1392,563012082607030332),(1393,972895731307806868),(1394,572025877991792671),(1395,1013429776953188485),(1396,9445818464106941358256),(1397,4058752127208035762198),(1398,1153060604975915181),(1399,4612194981816908292169),(1400,562996688168656916),(1401,76473450484245892672528553),(1402,74357239914028594649227462),(1403,126459138875446),(1404,9445872513898734149806),(1405,1031448570488528965),(1406,9445881522749269713084),(1407,68916151280401209981665300),(1408,126455716831366),(1409,4686036008453026578461),(1410,572025877857533981),(1411,1026924081684324520),(1412,1139536062601142440),(1413,42540407589477549259031706479166587036),(1414,9371954918371362455710),(1415,563013732344225877),(1416,3837386685927331012676),(1417,114905475432540),(1418,116561118134325),(1419,563007134804615245),(1420,572025877991710751),(1421,4538430527368699109446),(1422,35667481111223211886567503),(1423,4612194982366663966756),(1424,8560325171035266678918),(1425,8560329707623531487365),(1426,633901771608996313068376571972),(1427,631425591586592153365460287678),(1428,463926292795432998),(1429,69827377725500),(1430,1013429776953188487),(1431,69827377741886),(1432,8412688192242479177875),(1433,103366240018453),(1434,1376309),(1435,9408879935013365555335),(1436,1080950780511256663),(1437,126457259827241),(1438,105014636109975),(1439,9445872513900143747260),(1440,8855473099851636269140),(1441,1031445275242807497),(1442,14227767337),(1443,14362001449),(1444,12885344309),(1445,9076843046387410083975),(1446,563003285440069692),(1447,972894631594852533),(1448,572025879736934494),(1449,702608274738290709),(1450,77380661366797577248817318),(1451,124807187701924),(1452,4169450606599229415441),(1453,12952453136),(1454,124806717800596),(1455,118211795779765),(1456,77380661420849018577494191),(1457,8302021240249378193558),(1458,9408852906269715513494),(1459,574473094970082794893888102536),(1460,3837359656632179826705),(1461,508966136420106257),(1462,131956697530473),(1463,1031445275242733716),(1464,35667370430758768689618982),(1465,572024228724351007),(1466,131952670482535),(1467,9298023808193663434908),(1468,1031423832416747653),(1469,14905446628856040898589),(1470,896281203341713490),(1471,626470505961059944355604308169),(1472,70126220906302428157116551),(1473,9408852906269715611798),(1474,5132046386343901980631737593159733),(1475,572019282331623472),(1476,1572905),(1477,4686036008453496381469),(1478,1843241),(1479,42041297962314610368092483148483117136),(1480,9445872497403912102053),(1481,1153060606586691772),(1482,7969952817076222886035),(1483,8855391997672062066729),(1484,1031423831812767891),(1485,131954818482281),(1486,9335065929974743187604),(1487,932355637140144260),(1488,9076870068535266418886),(1489,7969952822021810364549),(1490,8855301925678172479529),(1491,12080021545),(1492,1474601),(1494,1134992872366907446),(1496,9298059818841827450941),(1497,8892235963821471334536),(1498,131954817966121),(1499,1148557008569901247),(1500,1130533264211607716),(1501,12952797212),(1502,135802303979668),(1503,5132046386041670593305713337499712),(1504,68725987065885),(1505,72846082639502610793832584),(1506,15302557813),(1507,1474625),(1508,633902378470293669817414828225),(1509,633902378470275642222282490014),(1510,262460819745340580137078677510),(1511,8855473082259450224692),(1512,9371972920119111884869),(1513,959366238378991749),(1514,1080989266974941236),(1515,1144046262049292393),(1516,131956697014326),(1517,1144039663100477545),(1518,1026930676807311390),(1519,131956697792617),(1520,125357748199478),(1521,1080989269122424916),(1522,1031444175731146949),(1523,810733703222796349),(1524,77380144799411771899838671),(1525,563003285574426644),(1526,126457260343401),(1527,15302295669),(1528,42540427933789595742189732397735125202),(1529,995412079304810661),(1530,1026930678283706420),(1531,1040442028197036164),(1532,1080962877890568244),(1533,1031441426616492201),(1534,103366241173637),(1535,4612172464368527310884),(1536,4169432588350818648072),(1537,62128917225549),(1538,4705954834023149907793396577878084),(1539,56826191711672146827321412),(1540,1080994217999442085),(1541,72543998745044590638530632),(1542,9076766473646993752159),(1543,14315123807345938309124),(1544,77380587534779238151790760),(1545,67707705112207473091543092),(1546,9261373529272213880982),(1547,4058752127208774099017),(1548,53332488708127),(1549,8412530547011919970436),(1550,563003284634443793),(1551,522470889196527684),(1552,69825498669085),(1553,69825498669141),(1554,9445881522747390746814),(1555,53332421550111),(1556,1080994217999442092),(1557,1076457625304760400),(1558,1008928926440464542),(1559,1148557007630377119),(1560,9076798002144061571207),(1561,1144040764491153513),(1562,65289669037080275546341511),(1563,1148557007965921437),(1564,1035953270701236276),(1565,9408812373322977894601),(1566,68917036818745122611822656),(1567,981897982156210240),(1569,9408979023552426025150),(1570,9335047913926496256052),(1571,1026940575633997924),(1572,486445941139210276),(1573,68916741616796748334940308),(1575,68725986992208),(1576,572025879736918076),(1578,68727262240860),(1579,990910129817329812),(1580,7969961827575153287318),(1581,563013731270271035),(1582,563013731270221853),(1583,9408965508355497582782),(1584,981897982156111924),(1585,572024230804594735),(1586,9445881522749001294014),(1587,1148557009039663292),(1588,5192893616968061177324143782051902),(1589,307042983687519092713074475052),(1590,1040453574143418569),(1591,9076798001594171465878),(1592,9408979023553701462238),(1593,522476387627212836),(1594,9408979020803647135934),(1595,9371959386228405231680),(1596,77380144799411771899814089),(1597,9408979018054733668509),(1598,138551351017527),(1599,139653076934720),(1601,4612154448320548937801),(1602,4353900032388127006799),(1603,869298644079050780),(1604,77380661380308928101482672),(1605,4280131071041889673284),(1607,7084198295983431950400),(1608,106114952101918),(1609,77380587498735597255950484),(1610,1076480171736342663),(1611,1080995317645164711),(1612,563009332753956893),(1613,1157565308946219072),(1615,1474656),(1616,4169459613798484222000),(1617,9408924972110828986569),(1618,12080382004),(1619,1572917),(1620,4612172464368527114300),(1621,108312969494662),(1622,3837359656632179630088),(1623,76473450488747290592059524),(1624,105563652882462),(1625,35063018201414797586178116),(1626,191585238111952045798677282174227264891467223188766856),(1627,8117535783463230546077),(1629,522476387627212868),(1630,572022031244574779),(1631,623989487689483388551901184148),(1632,959376134184804486),(1633,633901773896658352168020648140),(1635,68725987065941),(1636,1035947774888738918),(1638,563013731203326020),(1639,70126220906306276918108296),(1640,72846304000439192561197192),(1641,68916741670855888258367620),(1642,35062686155517870314430500),(1643,9445872508951535780027),(1644,1008926177124515936),(1645,9297861653862831333392),(1647,1139531116745236676),(1648,534854480019477858642341445640),(1649,69825498677279),(1650,8818336396986193051784),(1651,69823436013043914066395305),(1653,122408425186410819356295234),(1654,119688342092277903713206338),(1655,131400163115070),(1656,3837386691973973729321),(1657,4612194982366664065072),(1658,14831853662),(1660,53332622778385),(1662,7822068058931142991945),(1663,77380587593335931865243849),(1664,138000857333908),(1665,16107602032),(1666,80273342496821),(1667,1134960438653132854),(1668,17046683701),(1669,37783101295547713162223684),(1670,1080983771162443888),(1671,123314603042287727168667714),(1673,968391031363379333),(1674,563013732344234075),(1675,574473094970082794893887996036),(1677,8560262142083443769477),(1678,574473094970082798742581878982),(1679,7969952822025031950483),(1680,633902378359595187678180262094),(1681,633901773380077451713015414940),(1682,15099936798),(1683,8523395679932774531204),(1684,103366643851428),(1685,9445881522748665798861),(1687,12885426229),(1688,77380587620352029118341288),(1692,12886376512),(1694,12027664488512367419431),(1695,53331683303455),(1696,508960090515800137),(1697,1148538315999994054),(1698,5922750837791199965689772211765252),(1699,1076486768202145926),(1700,53332488675359),(1701,572019281593180191),(1702,1144031963700273247),(1704,553999385324347465),(1705,105557411479580),(1706,9335178533710866424028),(1707,9076770979996407218326),(1708,2080887),(1709,9335065929974743072916),(1712,4169450606599229481008),(1713,37783101295547712356819004),(1714,3837377677628094857224),(1715,77380144830940816776732848),(1717,572010484694507549),(1718,77078245480485827833741501),(1719,9408979023553499766974),(1720,62128917299273),(1722,950370032092782724),(1724,307042983687519092713074475045),(1725,436896998315253789),(1726,62128917282833),(1727,4990042280206309504225034221305990),(1729,1144031963700273244),(1731,35667370430758769628995631),(1732,15100018742),(1733,8449622216635707965641),(1734,1013430876867567764),(1735,454914145604149268),(1736,4280153591239049781284),(1737,68725987041367),(1738,990910679573217413),(1740,887312492832915590),(1741,66498779337639292866560134),(1742,1130525566757953671),(1743,38387896309805347112812623),(1744,9408911461862038323398),(1746,981897982155915292),(1747,9445881516150320775343),(1748,65289927291497307614773383),(1750,8560194579841353621673),(1752,9408884439714182586569),(1753,633902378470167539337812926622),(1754,1031427680908943508),(1755,9445881521099398504670),(1756,4021858626415561875526),(1757,9076770979996205965462),(1759,140202162692255),(1760,8781695141208057897161),(1761,5152341173534742346508954449985686),(1762,9076870068535266394247),(1764,69218973103236599478550661),(1765,972894631594926228),(1766,119859720708242),(1767,8523368657784919343254),(1768,8560329705974398263431),(1769,968384432145875092),(1770,9408879927867479834831),(1771,999917878962151559),(1772,9335137996365948010660),(1773,9076770979996205637767),(1774,633901773896604304573170491524),(1776,74357498236005667501695111),(1777,1139528917520589001),(1778,1139534415481462938),(1781,17047126142),(1783,77380661308244735987212496),(1785,77380144857966262831538351),(1786,1013428677844263047),(1787,972894631594852499),(1788,1040457421158785193),(1789,139650862661687),(1790,9335178524913699397813),(1792,1153061706366836926),(1793,119687567288493311217205314),(1795,8781695141207319584934),(1796,1135039063399170237),(1797,9076798003793396162695),(1800,120960574890117),(1802,9076770979996205375583),(1803,7084198304779726364736),(1805,1049465172316979241),(1806,70126220906302428560302216),(1808,4990042282019735149658621567631494),(1810,4280113054993776877613),(1811,963883583378350217),(1812,8560158547195238596744),(1815,3800484190580187258921),(1816,4612194982366664163364),(1818,959382182841196677),(1820,9408843892471847182400),(1821,1139534415213011125),(1823,172884214058017035377327621474665242132511),(1824,53332018855965),(1825,116010624778388),(1826,626466879183583084418155487380),(1827,4612109407376003186714),(1830,37783101295547713161920529),(1831,9408979019154983493822),(1834,1031442526463664276),(1835,15033172033),(1836,1843368),(1837,999917878962077855),(1839,74357424381469331744473255),(1840,105007723020336),(1842,572025879938302012),(1843,117110606307506),(1844,572019281593294921),(1845,21104030009139818081447655068085469228),(1846,1080989269927731296),(1847,4685981954812607651913),(1849,6678284360168126455881),(1850,1643872141999194156),(1851,4685981958660092977200),(1853,37783433390990833404936269),(1854,8117540287059636330629),(1855,4612208482718910545949),(1856,4538430527368699109414),(1859,72844274669414608440197254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2723982 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c19185191151 0x112c302408b8362 0x7402d875f000e 0xd540cd8383070e) (w 0x1abc4a440078152 0x53c70b856280b7 0x3444a784c50742 0x119c439881308fa)) (q (w 0x7542ab800504f6 0x22c0d8851b0a1e 0xc8e30786748337 0x37ea0cdc27f0335) (w 0x11d40cd8d4d02a2 0x88a0cdc1b10a32 0x146c0cd82238506 0x1acc5e943978362))) (q (q (w 0x14a419e8871169e 0x129c03b89e90222 0x141cb8811112a 0x22c0d8851b03aa) (w 0x1d142a7408b8336 0x6c62f683b68337 0x16221cbc5ed14b1 0x49a1dbc01b003a)) (q (w 0x32d2093c71902ee 0x28340b183a10cee 0x49c44482f30056 0x170c2ce85571936) (w 0x75404585c90b72 0x22345c2895682ef 0xe8604585c30b3a 0x29341d182130ce1)))) (q (q (q (w 0x272c51e833b00ee 0x16742dc8af7112a 0x112e12487450b92 0x250403b838b1499) (w 0x208418288190c46 0x140a8844b05da 0x17242de85b903aa 0x5dc1d087450116)) (q (w 0xbcc0e48c0a860b 0xe2e2e485c30b3a 0x10c43dd8cdf0021 0x20f419d80cf084e) (w 0x22dc45787f1177e 0x141c58305135e 0x22c2e485bd03aa 0x34e40bb83a0860b))) (q (q (w 0x49a0bbc3050a32 0x1b22093c73b03de 0x380421f41ef99ea 0x2fec5db84a7108a) (w 0x58c39d82f30056 0x22c0ea855703de 0x2edc41041ef824e 0x310c17588290b9e)) (q (w 0x143c28d8a6d0dbe 0x5dc045812703de 0x208c1768946824f 0x35342ad81ef913e) (w 0x16e423a824902a2 0x340c175c1d50116 0x2fea182c177024e 0xe2e5eb89010392))))) (q (q (q (q (w 0x20820f7c15103dd 0x20621d0c2ed02a2 0x2fdc1d142ed85da 0x129c03b883d0676) (w 0x2a3c3e9444b9646 0x112c0a882ec88cf 0x173c0ea85b90742 0x2252176c08b0bae)) (q (w 0x7bc1768bd90896 0x75418285d70716 0x49c175808b0b72 0x11d409389d702ee) (w 0x5de2e988b6824f 0x175c45b844b115d 0x34e20f7c5b90b9e 0x175c44a4127824e))) (q (q (w 0xf3c2c942eb914a 0x2f1c09342ed87a6 0xc164178c3c824f 0x20bc1c5c27f1139) (w 0x16f40ea8557060a 0x22e21d0c1270116 0x3444a943cf808e 0x174c1e78c1308fb)) (q (w 0x22c0ea8557060a 0x9fc1d0812704be 0x20bc23e8be0860b 0x22c0ea8305113e) (w 0xe5a182c3a1024e 0x22fc0c182bb16ae 0x16742e182f30056 0x11c0f788be872f)))) (q (q (q (w 0x7540458397079e 0x7be18281270aae 0x37e42eb833b1129 0x9fc4af88a517b2) (w 0x754093830503de 0x16f445b408b8116 0x174c45741279172 0x16c37a41d5916e)) (q (w 0xe8c1fc837d0022 0x129c03b8bfb19be 0xbcc015805b8676 0x3418d41ef8b72) (w 0x220c2e48878860b 0x22fc2e188b8872f 0x22fc2e788b68743 0x1c041b38554879f))) (q (q (w 0x54c42b88cf089e 0x10dc25180d10982 0x11f63a184f518f2 0x14a65b9852d1aa1) (w 0x153e25184f516fd 0x18bc4e1899d187d 0x13d447389d31586 0x264c35281368aab)) (q (w 0x13d439c8a330b82 0x156e0458968826f 0x17061d380450739 0x20322adce590ab5) (w 0x156c04588b5008e 0xd2c1d588d48c0b 0x59c04585f91a72 0xffc0dd89428ce3)))))) (q (q (q (q (q (w 0x25d4708847d148e 0x17bc21b854f18f2 0x13d423a84a50ce2 0x156c0ddc08b0bf2) (w 0x2adc461447d8c0a 0x22fc45b8137115e 0x1814252847d02ce 0x1acc18f89ee8a9f)) (q (w 0x6bc43984c1142a 0x59c45b86b90aea 0x13d4002854f06fe 0x6be23e82f30c0a) (w 0x22c44d847d84fe 0x1d0c3b289388a9f 0x1d0c3b2879e8ce3 0xb5c40846718ce2))) (q (q (w 0x25d41a588788cef 0x11e46aa834f0c52 0x2dcc4b582830dca 0x13d4367852d0a52) (w 0x54c0d7855b1022 0x19c40a981af0cee 0x153c0d782f70ab6 0x4dc454452988fa)) (q (w 0x153c0d782f7094a 0x229209bc52908fa 0x14a409b8d250d8e 0x4de2a781af08fa) (w 0x6be21384310019 0x3b627a80ed05f5 0x155223ec08b0a29 0x11f41c4852982ce)))) (q (q (q (w 0x16a1c4c08b0c06 0xa0c1c4454f8bda 0x2f946ad4389826e 0x1ce425289c3133a) (w 0x239c31884f513a6 0x445f288e28aab 0x270c4ce80bf019e 0x274c39c84a50aaa)) (q (w 0x239c318862f09ea 0x2bac13b85a68aab 0x17e407642778c7a 0x18c60a98b388bf3) (w 0x18c233bc1531031 0x153c33b835504ee 0x4dc2fc86cf08ea 0xe2416f808b0ab6))) (q (q (w 0x9de23e8d8908fa 0x19da318c167117d 0x1c7c2968695182e 0x1b3c318863d147e) (w 0x4dc2fc84750a9e 0x11f413b808b0ab6 0x3b213bc2830712 0x185c5c340ed8e86)) (q (w 0x2f343bb82250efa 0x2bac2d3803b033a 0xfcc367835507e2 0xee16a82cf0c7a) (w 0x1724076805b11e5 0x305a0cec5b903de 0x11c41941ef9392 0x4dc0ce827710fe))))) (q (q (q (q (w 0x89623a808b0ab6 0x22c30185291145 0xfc60b388ae8713 0xfc43d2815318ed) (w 0x3b41c487190c62 0x156c09b854f044a 0x3914446438988ea 0x7ba1f8c4a513e2)) (q (w 0x390c26041ef8c7a 0xfce43c89e70306 0x18f460b85ff0075 0xfcc13f88a503de) (w 0xe2417b855507e2 0x2a40d680050a9e 0x11d4045819d04ee 0x4dc11280ed09ea))) (q (q (w 0x59c45c403b8ab6 0x3b601d808b124e 0x227a09bc7391389 0xee01d80ed04fe) (w 0x1812076c35108f5 0x327a0cec08b1cae 0x19c409b408b8116 0x5b20f7c19d0e32)) (q (w 0x5b635786a50bce 0x1aac31a8b9308e1 0x324c6fe871703e6 0x89627a87470576) (w 0x9de4a58b910cf9 0x6ec112813718fd 0x156c045819d01a2 0x6ee0e982c2826f)))) (q (q (q (w 0xbdc2ad81ef0b15 0x9fc09b41d3826e 0xb5c2968cee83df 0x54c02788110b6e) (w 0xeb40d080610222 0x1d9c35286af0686 0x13041a58b311ab6 0x67401d84f5094a)) (q (w 0x74c09b855b0116 0x4de04580d103de 0x128c5ce816d10ad 0x22c2ad813701a2) (w 0x231a09bc19d0076 0xd1c2cc416d80c2 0x68c50241d3831a 0x1144227831b17ca))) (q (q (w 0x15e45ce8d5b0d4a 0x129406885e11646 0x4dc0ce855b0116 0x28d43a5403b8076) (w 0x17441928d0a8117 0x14ec24e848a826f 0xda42f385b2833b 0x8961928a6a83df)) (q (w 0x122a161c4d51405 0x32ea1a5c44d092e 0x2e821a8c6b9064a 0x346c18b43898ca6) (w 0xc2c14a8a9687e3 0x11ee26e8ae087e7 0x29ea23ec6d71b0d 0x4cc09245298e72))))))) (q (q (q (q (q (q (w 0x4ce0a080a50526 0x1fcc21e41418e26 0x263a296c3af076a 0x1bcc29684371b16) (w 0x442296c44f09d6 0xe4438982930262 0x1bcc6f28141091a 0x4c6275857102a6)) (q (w 0x14159828310f9 0xb2423f8e588283 0x1c4c4c788e50282 0xebc17b815d0262) (w 0x13ac2b884370de6 0x155c0988a268283 0xdea098c0050282 0x4cc092848d001e))) (q (q (w 0xe0a099c7130526 0x5065e388af1502 0x5045f0827b17e9 0x2941a781250376) (w 0x4cc371814d0916 0x54c20584531bca 0x10f417d815d02ce 0x1bcc1da857102ca)) (q (w 0x29609883af09d6 0x22cc098c27f1131 0x140b380a50267 0x50613f8896814b) (w 0x59429681bb9162 0x294275857102ce 0x22c401d88b2814b 0x21ec002887c8593)))) (q (q (q (w 0xec00287b685f7 0x10f61b1848a8723 0x322a23fc53913f9 0x1004342452d864a) (w 0x14e424e843c8a9f 0xc5c55783ba887b 0x4c0068d0d1992 0x16da2aac49d0022)) (q (w 0x156e371848b0d5e 0x21da2fcc6e10779 0x2922ffc89304f6 0x1b840ce46038a6a) (w 0x1aec35e887a833b 0x185e3508c148c0b 0x1a2c38346358e1e 0x12e42a946718e0a))) (q (q (w 0x1c8a33bc48d0922 0x2c4233ec51d0c86 0xdbc6d045c58b8a 0x101404746c78cba) (w 0x91a0a2c1450deb 0x1d32123c6e10a76 0x1c0638b87150de2 0x1c1604180510ea1)) (q (w 0x1d2e5f284f308d5 0x36323a8c60b0ce1 0x1acc245475f81ae 0xc6c24547658d4e) (w 0x32dc00a47678632 0x131426a84dd0f6e 0x226400288968eef 0x1dee00188b28ef3))))) (q (q (q (q (w 0x1ac0b642c98592 0x1401d890482db 0x276c3e285f08f0b 0x17c60de81c30492) (w 0x1e7e2a4854318c1 0x12841ce8ddb07e1 0xfc61b486e30c32 0xbee43e803b05f5)) (q (w 0x25da3d2c3370c6d 0x9fc44947b58c46 0x2e61e380b88fa7 0x19c22fcc53b0bf1) (w 0xc7c2bf8473098a 0x1d4e35d87528aff 0x1fc63788737167d 0x117a3f9c2a70029))) (q (q (w 0xb6465e480194e6 0x168c69e85a0901b 0x215e2648d14908b 0x2b62451c4f708e5) (w 0x29cc57848cf8a76 0x1aec40048d589c6 0x1d7e27b875e9003 0x1a6c2628a310b01)) (q (w 0x127c07a853c91c7 0x122c1ae839e8a7b 0x23966138d0e86bb 0x261c24f852119b1) (w 0xc641dc84950ece 0x11d418d83ad0766 0xb7c0a8881691cf 0xecc3e98c3f1126)))) (q (q (q (w 0x199a40bc3ad0772 0x24e62d985ad0426 0x11aa49fc6e71589 0x33643db8943892e) (w 0x2cac262877709c6 0xaec15c87bd002a 0x30fc18d8317052e 0xeb41dc83b30fa6)) (q (w 0x173c48e8c46929f 0x239a4a9c6690b72 0x143c4ea88ad0dc6 0x259e40b87bd165e) (w 0xecc3e98167187d 0x4fa4bbc3ad0772 0x1edc3d687af0c1e 0x1eac5af8df90bce))) (q (q (w 0x16b42dc88930502 0x22b431d86450dc6 0x1c8c34586950dde 0xc3418e8721147e) (w 0x90433e83170632 0x25dc66c86cb102e 0x4fe1dc83ad0766 0x1a9c28284df05d1)) (q (w 0x2d7c0ad897b0d42 0x224c14087ab11ce 0xc5c334813f0a1e 0x259c4a787d3187e) (w 0xee41d683b312ee 0x1ddc3de413f8bfe 0x1eac20d8a0f0ab2 0x224c25082810f5e)))))) (q (q (q (q (q (w 0x30fc18d83190922 0x21dc28786e10fa6 0x1efc29d8cd91a0a 0xc5c1d983ad027e) (w 0x143c6b842e98772 0x4fc3df853b19b2 0x137e1dc83b3075a 0x137c257807706b9)) (q (w 0x120c44982810f56 0xc6c18c831705d2 0x1efc29d8cd90dc2 0xeb41dc83b3027e) (w 0x1f3c62787bc85d3 0x9ec14088770f56 0x1ebc3db88930836 0x128424d810319b2))) (q (q (w 0xba42458495093e 0x1f4c61f831b0632 0x1b841d683b90766 0x1eda081c13f0f7e) (w 0xc5c4a98003094e 0x40c42c8391063a 0xeb41d983b9095e 0x254c00187b7169e)) (q (w 0xc6c18b831d0722 0xecc1dc810310b2 0x4fe6828877075a 0xa74154809d13f1) (w 0x11ca04ec4e509a2 0x33646d284a50176 0xba626284c909a2 0x2d3c27b87f310ed)))) (q (q (q (w 0x15621aec4a508d6 0x3364241c41b0a22 0x1ba4174870306ba 0x1edc35b831b062e) (w 0xe443de85d70006 0xeb41d9810310b2 0x21da174c13f0772 0x7ec0ec8189166a)) (q (w 0xa3435a83cd0df2 0x1a7c2f086df04a6 0xd5423b8095115a 0x24742cc878f0666) (w 0x184c3df85171c06 0x39bc2ac8c470c16 0x19a456287030dfe 0xc5c18687a1063a))) (q (q (w 0x175c00186b70636 0x216436783910f7a 0xee41d683b30206 0x25609f841b05d2) (w 0x13746d280bb08e1 0xc6c18b8095098a 0x1ef42eb80030f6e 0xecc08188590722)) (q (w 0x25609f83b9075a 0x25466c84a508d5 0x175c00187b70636 0xecc0818859027e) (w 0x94e18b83b9075a 0x131427b87f30e05 0x12945a7887704a6 0xc6c18b809519b2))))) (q (q (q (q (w 0x175c00187b70d6e 0x40c42c83910f7a 0x4fc1dc83ad0766 0x11c40b38508812b) (w 0x98c14180ad187e 0x1834623859902e6 0x5415386710c16 0x1adc18d8317063a)) (q (w 0x1ef42eb80030f6e 0xecc08188590722 0x1a6409f83b9075a 0x2a1409f4015812a) (w 0x336425288a2812b 0xc5c00a80bb012a 0x4fc2eb80030f6e 0xeb41d9810310b2))) (q (q (w 0x2a1466c40158772 0x5443b8b4f094a 0xc3db831b062e 0x40c42c813f0bae) (w 0x561dc83ad0766 0x5426288550bfd 0x4fc2eb80030f6e 0xeb418d810310b2)) (q (w 0x561dc83170766 0x1bdc37c88671b41 0x36dc32885e50d52 0x1ce405240958e7a) (w 0x2ee067846e814b 0x29f46cf809d11d1 0x2b3a04ec60d0dce 0x2b1c131410389c6)))) (q (q (q (w 0x13544ac413f8d82 0x1172131c00504a7 0x2022146c6c5135a 0xdbc1c442e989ba) (w 0xcce2a2814c861b 0x2f921aeccad0fc5 0x349c24884b307fe 0x12321c4c6e3089a)) (q (w 0x69a1d6c4010806 0x13bc00641a79bc2 0xdbc57a43ff89fe 0xf7c43744038dc6) (w 0x11de2288d1e87bf 0x12be15486150ce1 0x244c0b380471bd5 0xf7e1ef858b1186))) (q (q (w 0x53226fc4dd1a91 0x9240df44e58a6a 0xeee1b483ba89ef 0x11b205dc33d0175) (w 0x31423645ff89de 0x1cf4644461388a2 0x19f607884908c2b 0x1a2e1d583b50a11)) (q (w 0x3234cc3fb087d 0x2a8234fcaaf06c6 0x6dc0f7887704ba 0x15e40ff8dd10dc6) (w 0x16e45ea8bf907de 0xfbc6368878836f 0x31820f7c6690bae 0x97625983fb07a2)))))))) (q (q (q (q (q (q (q (w 0x131426e89d908d9 0x13a463046e988b2 0x3dc07888768eef 0x1e861e883a68f1f) (w 0x203a3d5c21703b1 0x1bb41fb47d381ea 0x1e443c9877d19da 0x1fce290880e87ef)) (q (w 0x318428186290c69 0x18d6538848d0a96 0x1a2434381f70f55 0x11fc63047ab8522) (w 0x205e5d3885088ff 0x18445c381dd1b21 0x234444148598d72 0xc2a433c34f06d2))) (q (q (w 0x211204dc72d0136 0x19442fa43f787ee 0x10c46b3486f8d12 0x8e44a087e89147) (w 0x1d8c19a8c608473 0x1fa622684030776 0x20ec42589c10eed 0x125c22687e91872)) (q (w 0x1d2e3a58c608eef 0x13a4272809f08d9 0x374459188770e96 0x1b8c2bc840310a2) (w 0x21e41cb8bf50bb6 0x16e422684970eee 0x123c25d86b489cb 0x1ad204fc09f0146)))) (q (q (q (w 0x11bc25a8389014e 0x1b8c226809f08da 0x1b8c186409f8af2 0x2f9431288268147) (w 0x21dc04f80a318c2 0x21444448dd11646 0xe5c2ed85d70af2 0xe72053c5b910f2)) (q (w 0x976636836904ba 0x20ec186c4c51525 0x220c2e5885117f6 0x29c19d883b04ba) (w 0x1dc66840a78b72 0xe26708878e84bb 0x31b428781c904b9 0x2fd45ea8c390ffe))) (q (q (w 0x1d2a053c49b014e 0x2f540f784030a6a 0x125c272888907de 0x29e22680a710fe) (w 0x124204fc00b013d 0x1b8c43b83750f1e 0x7be3cf89808393 0x9766a18e0b06f5)) (q (w 0x21ca1cbcc1d0f91 0x126c24543ef978e 0xc3443f44b5889a 0x20c3828378861b) (w 0x12ee0ad88728107 0x12d2186c56b0619 0x1cfc6db44e58dc6 0xfe4042896e8ad7))))) (q (q (q (q (w 0x1b44438408587fa 0x14843e9848c8e0b 0x28fc444474b8a1e 0x30123e9c8830eef) (w 0x92444088830aea 0x10e45d4885102d2 0x151440782df0fa6 0x29c5f78c610a6a)) (q (w 0xc7c19a83950726 0x11ac44688710196 0x143c1fd86e108da 0xe244da848d0922) (w 0x1264226830d1076 0xe942f78776872b 0x14d64418077072a 0x16042c2866b1af1))) (q (q (w 0xfac262846b063e 0x29c2b0855d1496 0x220443a849b089a 0x1dde44582fb17de) (w 0x31ac30f864b1ce9 0x21ec2c3887e8c3f 0xf1c1e0832b0ab2 0xf0618f888b05f6)) (q (w 0xcbc2c3841b10fd 0xc7c44582fb10f6 0x219c2508ce6865f 0x19d4205832f1532) (w 0x1e340ba81dd10a2 0x941e0875513f2 0x2f3c3078581063e 0x19a404586450c86)))) (q (q (q (w 0x1c8c434888510ea 0xb7c39086ed0d2a 0x1b5c4b1888b05f6 0x17bc46c41758afa) (w 0x2224205881703bb 0x222c17d84a10ac2 0x924439432f92c6 0x2ea4428873304fe)) (q (w 0x2a64197887f0ec2 0x222c16f87230c76 0x5d4444857d12c6 0x1ddc43f432f863e) (w 0x1bb434a87230b0e 0xbec16f86d70e42 0x205a1e3c9631116 0xcbc43d45878bde))) (q (q (w 0xcbe2be831f078e 0x16042c281e50c3d 0x21a44428875065e 0x1c8437686950e46) (w 0x5d436b896305be 0x21fc27a8d54865f 0x182c1e283cb0ab2 0x93c1e0887b0b02)) (q (w 0x25ac0ba8889065e 0x1c8434a86e51116 0x5d636b896305be 0x130c407811d0fd5) (w 0x158c287852109ae 0x1e7c6db411d8ac2 0xcbe3c787e6849f 0xf063a2894106b5)))))) (q (q (q (q (q (w 0x1cdc3288cff049d 0xbec0db85b90de2 0x114c379811c849f 0x21fc205830d035e) (w 0x25d403b83a51a2e 0x21ec0db85b90942 0xbec1b487ff014e 0x47661c824f111a)) (q (w 0x1644186859f18c1 0x93e1e088a30d12 0x188c2dc87450472 0xfbc17d81b7023a) (w 0x15142a58c60823b 0x3e607c8876836f 0x8e21e0c24907dd 0xf044ad42398e8a))) (q (q (w 0xc3a1e0c23910e6 0x1d14127430f8046 0x17a41e08bc710e6 0xc1c387424f8c46) (w 0xc3443986f30e2a 0x163c5e7888c8783 0x135c3f58c7b078f 0x21fc2b184d3098e)) (q (w 0xf941fe842514de 0x15f408e887518c2 0x21ec205824f1112 0x1bf417d830d1076) (w 0x1c5472083128797 0x252421786a910fe 0x102c43983c10796 0xbec186883b10f6)))) (q (q (q (w 0x1fac61b83c68783 0x158c26984c709ae 0xff42128a6f10fe 0x47443a8c6107ca) (w 0x102c12788890afa 0xbec186883b10f6 0x29bc5e743c78dfa 0x14845c783cb8c76)) (q (w 0x29c4446880f0d96 0x4743f58313186e 0x93c44482fb10e6 0x22343648882898f) (w 0x131a269c6cb0d9a 0x20ec43d84c79c82 0x1d1c30144f585f6 0xf1c27a887f093a))) (q (q (w 0x102c18683c107a6 0x11fa1e0c87305f6 0x12743a386031006 0x2edc63243c785f6) (w 0x554407447f8dc2 0x1c4c372871d0a42 0x1fcc2ae44f589a6 0x13d418984d702aa)) (q (w 0x89c31044f590e6 0x19cc3378c031846 0x13d43e485858842 0x21d423f888d0796) (w 0x21fc12788890afa 0x20ec08e887b078e 0xf9443986fd05f6 0x47443a858489eb))))) (q (q (q (q (w 0x93c1e588890afa 0x21c22c2c6fd05f6 0xf2c0aa880f109e 0x22342c287c90b23) (w 0x93c1f284f50e76 0x21ec43983c710fe 0x13d663082fb1076 0x1f40ca80751c51)) (q (w 0xafc157863d0b46 0x220c0c7817f111a 0x166c39d802d0e2a 0xf8c35485730af2) (w 0x18bc4a483371006 0x134c08e824f1112 0x22343648a7a805b 0x203c55c850f0a42))) (q (q (w 0x93c189830702aa 0x21cc17d883b10f6 0x26542c8888c80fb 0xed4439824f00fa) (w 0x1084263407d85f6 0xb427a807d0f92 0x20ec43d83c710fe 0x21cc127888905f6)) (q (w 0x1f63d4802d8782 0x5563a9830f08b9 0x1b8c1b485791271 0x14cc1e588451106) (w 0xbec23a813b185e 0xed4127811d06fe 0x2214256877d0f22 0x1b845e4418f90ea)))) (q (q (q (w 0x63c55c42af8e76 0x105c20881550d36 0x1b2c671807d101e 0x21ec30282af111a) (w 0x13c427684b30fd6 0xbec44284ad0de6 0x1314439857d06fe 0x1f61278889005a)) (q (w 0x15cc2bc83f71105 0x21d422c85051292 0x4741bf8475110a 0xbec1e586cb0aae) (w 0x93c4448411082e 0xcec34f839c82ab 0x158a0c7c4991bc6 0x21ec262812d02aa))) (q (q (w 0x1f220aac2fb031e 0xf942c2815f82be 0x5543f5850318c2 0x55617d818f10f6) (w 0x143c3cf85030659 0x55444686f1055e 0xbec03e818f10f6 0xb601683c110e6)) (q (w 0xb403ec16710fd 0x17b440b402d90e6 0x1cec23f402d805a 0xb65e3802c82ab) (w 0x1a6c245834f0b41 0x84c2d9418f8882 0x1b8c1b485790bbe 0x7ba127c6630cce))))))) (q (q (q (q (q (q (w 0xbec22684991bc6 0xf0629d8528857f 0x12ea1e3c06d1ae9 0x58c0f143cb978e) (w 0x21cc1e587eb09ae 0xbec226887b178e 0x95e12b828e83c7 0x2f1c43981e300f9)) (q (w 0xa3e5e38a1e83c7 0x3d40db83ad0111 0x5d4547880f0f92 0xb45f78881023a) (w 0x318461d888d0e96 0xa3c43f869f03c6 0x6dc246408985f6 0x22443843e381ea))) (q (q (w 0x105e26588728113 0x11fe3798cc310f5 0x12b66a1874b1119 0x219c25dca7b1119) (w 0xbec28784ad06d2 0x21fc334802d1102 0x105a256c3b5051e 0x11fc5e384ad1572)) (q (w 0x21fc01686690112 0x33d438b4089851e 0x237428782bd0c66 0x18ec3708abd14f6) (w 0x1b3443382e7111a 0x4741a783691106 0x21cc334802d1102 0x21fc17d83ab178e)))) (q (q (q (w 0x148425d42bd851e 0x1f2220bc2fb0a1e 0xe7c2f98075151e 0x2e4c38b83d3073a) (w 0x2ae43f583130a06 0xeac5e38669082e 0x378c43d802d057a 0xa3c43f82fb0112)) (q (w 0x135c189871680eb 0x1ec42ac860b098a 0x2f3c1fb84110a3a 0x203c617888d11a2) (w 0x21d4441857500ea 0x19a41bf8475110a 0x4741df8bc710e6 0x378c43d802d1102))) (q (q (w 0xa3c43f82fb0112 0x1d407a89b480eb 0x57a1dfc2fb03c6 0x35bc31d866f0842) (w 0x1c5c305863311ba 0x2ae411e87eb0a06 0x122c28783bf0aa6 0x21cc08e80750dc6)) (q (w 0xebc1d581e3178e 0x21fc17d8de310f6 0x1c1404482bd051e 0x2260ba887080eb) (w 0xb45f78881023a 0x1cec446852102bf 0x21fc5e3887300ea 0x5444394075851e))))) (q (q (q (q (w 0x203c0f1cbc702eb 0x31146ca407580ea 0xbec2508074857b 0xebe1d58ad280eb) (w 0x31c21dfc80b07dd 0x29842b843f78dc2 0x21fc3b08437093a 0x105e03a888905f6)) (q (w 0x11ac34f80a1146d 0xdac43d844d1bc6 0x131424c8c5705f6 0x11fe55c855d10f6) (w 0x143c0f1815f101d 0x2ae41df87ea895b 0x1e7c15f887f10f6 0x1224256888d0a76))) (q (q (w 0x1d444482fb0a1e 0x2a6c3d180e6857f 0xb6c52585610482 0xfdc446852105ae) (w 0x32142d2863b0406 0xdfc442887505ce 0x1d44448bef023a 0x220c2ba86cd069e)) (q (w 0x105c016888106d2 0x203c17d8363057e 0x13c438940e783c6 0xc4c405869f0de6) (w 0x21cc3a282fb025a 0x39e03a888901ce 0xfdc446852108fd 0x220408e82e70c76)))) (q (q (q (w 0xd3c03a8889005a 0x105c1b488830d9a 0x203c17d8363057e 0x39e07387eb03c6) (w 0x78e42885ef15e5 0x222407389751cb1 0x3962101c87f00ea 0xf1c1cf42bf8bde)) (q (w 0x122c630845507ae 0xbec37080e71a86 0x2be417d84a1061a 0xbec1fb8c75042e) (w 0x1d444487370de2 0x2ea40f142e7911a 0x1faa0f1c0751112 0x157455c84c5056a))) (q (q (w 0x1cdc3448cff041a 0x1d444486290862 0x80c17d8de310f6 0x8342f7895a841b) (w 0x10c431481e310e6 0x2234173850f0f3e 0x78e03a888905f6 0x3e2106c4a10e95)) (q (w 0x3e62a2848d01f6 0x3ee5d4853510a1 0xbea0afc15f03c5 0xad60af880f01ea) (w 0xbec15a86350659 0x2f1c439874501ce 0x203c10180751112 0x113415e42b582be)))))) (q (q (q (q (q (w 0xad617d82b510f6 0x378c405832d10f5 0x203c15a80f918c2 0x21cc07382fb02be) (w 0x80c03a8889178e 0x29c4044880e81f3 0x2ae43f5880b18c2 0xbec07c849910f6)) (q (w 0x22245e388731102 0x2fbc08e820300ea 0x78c10681e3005a 0x22617d80e70406) (w 0x12343c785871a35 0x22421380e70942 0x3e617d80751112 0x21442f785351a39))) (q (q (w 0x109c1d580e71752 0xb7c28780751112 0x223401688710942 0x3e42a5880f0a92) (w 0x293a07cc2fb0112 0x3e437185e307e2 0x109c1bf82fb08ea 0x3e603a88890112)) (q (w 0xb425085871a39 0x222421383ab01ce 0x3e4226808900ea 0x15241fb402d85f6) (w 0x177405140758cae 0x1254083848a8113 0x147420685588147 0x1bfc0b089b681cf)))) (q (q (q (w 0x1b9c5978b2b0516 0x41e55d8acc81f3 0x135c2d4849b10f5 0x107467c85630a1e) (w 0x21e208ec02d10f2 0x1374083815f983a 0x58c3e4811d1116 0x222a083c07d0092)) (q (w 0x41c43e82fb09be 0x132c0a8880f00fa 0x15e42f08dd080fb 0xbec60e888a820f) (w 0x158c2108888823b 0x222c43c84dd149a 0x11d408ec2fb023a 0x11ac5f28ddc82c3))) (q (q (w 0x11342a48543188a 0x222c39d89810de2 0x1134248836b02be 0x3dc370811101b6) (w 0x4b40308009001e 0x1f2417b8a210996 0x1f4030811d02c6 0x1f2417b8a210996)) (q (w 0xb7c438411d82c6 0x11340e48883147e 0x3c004812d01b6 0x58443e80f70222) (w 0x22340a8880f0a42 0x28840b187c9023a 0x18403e84cb05ee 0x293467c887881b7))))) (q (q (q (q (w 0x223429080db1112 0x288403e8061023a 0x203c0b187c905ee 0x135c55240db82a2) (w 0x126c250887b10f2 0x1f2406d816110fa 0x1f42658a2102c6 0x1c9203ec2f700c2)) (q (w 0xdd46e740db8dc2 0x203c16f80fa823b 0x143c19a888d036e 0x1244246839f0dc2) (w 0x18c19780f7072a 0x1134004836b10e2 0x2e8a07dc8790932 0x40473e415f819e))) (q (q (w 0x21e2080c49b0f1e 0x1b426287c9154a 0x4063c7810100ce 0x25cc4468abb1301) (w 0x22320b0c4c5089a 0x222c27e81ef19c6 0x131424d844d02c2 0x21dc05f8ce082c3)) (q (w 0x152c1f1868f069e 0x311427e887902be 0x29c02a844d005a 0x21da0e4c49b101e) (w 0xe140af831f1bee 0x6dc1f1868f069e 0x6de02a849b089a 0x6dc27f8be702e9)))) (q (q (q (w 0x203c26280a71656 0x116423a81011346 0x5d60e4888b0936 0x16941a78dcb07c5) (w 0x2fc0cb88810aea 0x214443b8883107a 0x3ec03b806d0fce 0x1134407817510f2)) (q (w 0x1b4405381010936 0x21c4080816110e2 0x21dc05f8c570203 0x3ee43c80fb00da) (w 0x21dc05f810108d9 0x33e2080c49b089a 0x17434787c90a1e 0x40207dc0fb0936))) (q (q (w 0x126c22680fb02be 0xe5c51040fb994a 0xf2c3f5887302c6 0x14844464101978e) (w 0x106c444855d00ea 0x21fc2628c450ac6 0x40444589c71b2a 0x203c3c7849b089a)) (q (w 0x38943bf410181ea 0x2b1433881990dd6 0x774444860d17fe 0x220c2ba8cf110a2) (w 0x2fbc1cf834f06d2 0x222c262830d1102 0xb41c48e55067a 0x21c4053810110f2))))))))) (q (q (q (q (q (q (q (q (w 0x22143c78017019e 0x21da053c0fb0936 0x214443980cf00fa 0x2ea45e381b90222) (w 0x29e05380fb0936 0x338a07dcaa50f91 0x2842614101898a 0x1adc73240a188d6)) (q (w 0x58637b8d2082bf 0x29720bac7371a55 0x1bc43978af9042e 0x6de2068d3e832f) (w 0x1fd20e4c737032d 0x14020eec8790192 0x78e192860d0eba 0x1dc1b485e71a2d))) (q (q (w 0xa440f5820883df 0x8262ce82888407 0x2952106c6bf10ad 0x5441c428988ae) (w 0x6341a28598856b 0x8a61148ba4857b 0xb9e05f80cf0765 0xe8a14fc29f1951)) (q (w 0xc6418b82b50bc6 0xcb621883a6861b 0xa2c00f432f866a 0xa2e49d881a803f) (w 0x188c4138bf30f69 0x16bc0d082c0870b 0x1c6c3518db511da 0xe262f285790306)))) (q (q (q (w 0x634135825b0029 0x1b84467401584e2 0xe5e1bd8490872b 0x2e453e83c51b71) (w 0x51610a81448173 0x2920ebcb7503ad 0x17b422540a58a6e 0xf8e25189c0877f)) (q (w 0x19f21fbc6d710d1 0x12741dd441788aa 0x112e36b880c8777 0x2c3a042c5490109) (w 0x1d141ad44578d82 0xf63a2803c86b7 0x359223fc6d91639 0x1b1429644ad8ba6))) (q (q (w 0x131e10187aa8977 0x193200fc5fb003d 0x17a442344cb8bfa 0x16e1df805a89a7) (w 0xa321dfc74510c5 0x1a4c0c7428d864a 0x2762e7809c831f 0x1a076c31101d9)) (q (w 0x31cc04540078db2 0x204457288a88117 0x229c29f854104fe 0x23b2188c27f000a) (w 0x21342bc862d0e36 0x175c351889f114a 0x2f8444a81830b92 0x2f82278c5b910e2))))) (q (q (q (q (w 0x70c27ac8710306 0xddc1bc8e270346 0x285a1bbc5b909e2 0x22a429b820b16fa) (w 0x2eb43f684e3130a 0x1dc25488a702ba 0x1164367847506ee 0x16e422186bb000a)) (q (w 0xa0c13f80031cb2 0x82e188850f05ee 0x1c6c32a876911d9 0x2294188c5790712) (w 0x13d42e485d7113e 0x11644388be1112a 0xbdc141827f0b72 0x7fe0ff830c86ef))) (q (q (w 0xf0c4af4379966e 0x71c10383790356 0x16e444881830386 0xde62548e5900ee) (w 0xde45ec809515ed 0x5743f6822b1152 0xa0c13f88a710e2 0x1472c83770416)) (q (w 0x16f441040958006 0x25469c420b9046 0x22e418888be8457 0x16e445785c90bae) (w 0xf9c0ff43118306 0x6ac1e183a083ff 0x71c0e1820703fe 0x60c18880770952)))) (q (q (q (w 0x1fba0ffc5b91122 0x45c18f815d1cfe 0xf3c45b86690ba6 0x1164460822b03fe) (w 0x110c35d80050006 0x227a04ac0951cb2 0x9ec08bc8950b92 0x2560b3809483ff)) (q (w 0x60c3e28aa109ed 0xc3a115c57903e2 0xc3e22e845f18aa 0x18aa188c60b104d) (w 0x16ba1bbc73d0dee 0x1b7c3548a8d040e 0xe2600682b486f3 0x15e46fc81830c01))) (q (q (w 0x1d8c19b85548787 0x19a42ce83bb0112 0xf9e0e68b768777 0x22ca278c005120d) (w 0x132a27ac8b1012a 0x2a6c102866b07d6 0xfae59789b70ab2 0x16e45ef83c30055)) (q (w 0x1fe460e87d68997 0x209227bc91511e2 0x106c3ed87df0bd6 0x14062b18acf183a) (w 0x117c2f884411bb5 0x2b3c4928183020e 0x1f02083c6c1118e 0x41e0838501154a)))))) (q (q (q (q (q (w 0x1d4c55c84411c29 0x41c0ee87af11e6 0x34406680ad04be 0x32400184f7017a) (w 0x32400184f70dc2 0x434085816302ce 0x1cfc46e83f4820f 0x16e42658a4503bb)) (q (w 0x42c06880cd020e 0x3c407b88c6820f 0x15e42ef89b28997 0x33413844f78dc6) (w 0x188c5dc8b3e8a03 0x14ec61845038e8a 0xec48445298dc2 0x1f1a296c919000a))) (q (q (w 0x13a46c545338842 0x210c4604535889e 0x20aa2a5c1670a83 0x56c0a888071af6) (w 0x210c4608095125e 0x1556140886c8aa7 0x1cfc6444573914e 0x1ce1b480728b0b)) (q (w 0x161e07b80f10f79 0x130622784e90981 0x24ba2c8c16718f9 0x11c2aa459f8a96) (w 0x167c2ab827f1182 0x161c6e94555914e 0x154c49080c901a6 0x24ba069c5551222)))) (q (q (q (w 0x143c55c85918b22 0x1ef41b588a7091a 0x24842c384a1017a 0x3342aa89110aa6) (w 0x161a069c0d3100e 0x34c6e982710302 0x155448885531242 0x71c33d8dc081a7)) (q (w 0x16962f78b211a36 0x230421081630fc1 0x16ce4aa827f0ac6 0x17bc2d283691641) (w 0x135c64388c08b4b 0x2d742d285b304fe 0x152c4538181125e 0x12846e980f70b0e))) (q (q (w 0x155448885531242 0x16ca069c0d300ee 0x229c064880709ae 0x229c2c885551222) (w 0xe9426b8b128a97 0x152c5e185ef125e 0x143c064880700ee 0x2f43de836b091a)) (q (w 0x248406685870942 0x34c2aa89110aa6 0x23fc720880681a7 0x34c2a0816302b6) (w 0x34e2cf85551222 0x117c222844709f5 0x34c2b94447937e 0x3c422a8b8281a7))))) (q (q (q (q (w 0x38940af44fb893e 0x13242ae415f8c36 0x1cf463c45418a32 0x155618f8b1e8a97) (w 0x8ea1a1c34308e5 0x100449b423b848a 0x21dc2188338848b 0x11541e3836b0d3e)) (q (w 0xce6247848d029a 0x11ea151c6bf0545 0x10342b0447b854a 0x29f400f87028ae7) (w 0x160a00fc6e70d6e 0x17bc19c45878d36 0x15641e286fe8673 0x143c5a843c589b2))) (q (q (w 0x1f242908cf88b23 0x167e0a88163101e 0x95e37782d904ad 0x9fc43989731921) (w 0x21fc016888b10e2 0x21e42cf887e8b4b 0x21c413f88730b4a 0xf2e1e587ea8b3f)) (q (w 0xbec445887f09ba 0x148c43f42fb88ea 0x222a17dc3ef05f6 0x21ec43f802d198e) (w 0xb617d887d014e 0xb443c8cf91091 0xb65e3887310fe 0xce2291c16307dd)))) (q (q (q (w 0x21f437088170942 0x143c2cf888d05f6 0x148c07d4339805a 0x29c43d83cb09ae) (w 0x21e443f82fb10fa 0x5f474340fb8672 0x73407d878f00d6 0x21cc03e824901b6)) (q (w 0x167c4468817178e 0xb428782fb10fa 0x21fc2108848805b 0xb4444856307de) (w 0x21ec43f83cb09ae 0xa3c17d887d014e 0x1f61da8160805b 0x217a053cd4d1571))) (q (q (w 0x2ae43fc40fb8502 0xa3e2878161922a 0xaec11c8b07152d 0x5446c142398492) (w 0xc2c5558167122a 0xbee3a282bb0472 0xbea19cc9ed1821 0xaec3a28339098a)) (q (w 0x11c55c890285f7 0x2aac0a88d4d05f6 0x24540ad830b0ff2 0xaec3a281670472) (w 0x248c6a6896085f7 0x42c5d981068797 0xf2c46e817b04e2 0x13741668249128a))))))) (q (q (q (q (q (q (w 0xbec06982f7144e 0x11c481815b0ff2 0x41e1fa815102ce 0x338c491828f04a9) (w 0x207402384dd1206 0x5440b38a2705fa 0x41c15c87f905ee 0x3e2083c2fb01a6)) (q (w 0x246c0a88d4d014e 0x1cfc49182f704be 0x11c48184d50d6e 0x1d2448a82fb01a6) (w 0x24ac01640a7820e 0x41e15d802c81f3 0x232147c03b01a5 0x17740f8408d86ea))) (q (q (w 0x1bdc39743cb8af2 0x135c48843ef8dbe 0x148e3a18a3a87eb 0xad2278c03b09e1) (w 0x11345ce89c7017e 0xd0e27983428b3f 0xb22d2c0f70239 0x154c48845b391be)) (q (w 0x150c03e45dd9242 0x17ee10781aa8be7 0x180601d8005121d 0x1bdc2a1811f1375) (w 0x1b842a1814c823f 0x186e27989de8c0b 0xe72254c4a901a2 0x108c48f461f86ce)))) (q (q (q (w 0x243c23285468847 0x108e13d802d0846 0xa52310cd9915c5 0xa560ec88dd151a) (w 0x18ae05e80f11ba5 0xdac07b8a390919 0x1b8439646338942 0xbf41098ce312ae)) (q (w 0x34040de83071256 0xad4066818104e2 0x243c26b862b0c66 0x24b40ad8465100a) (w 0x23f4506802d1052 0x544211816704f6 0x243c31982b48c6b 0x56c232862b100a))) (q (q (w 0x276c6948181125a 0xb447e86350606 0x108e211816704f6 0x319c4cf8c0904e1) (w 0x108c2a342bb8576 0x151e03b82c68847 0xa211c4231149 0xf7431c41d783ae)) (q (w 0x186e251861a8c67 0x18d648c80951211 0x1a1c34286250be9 0x192e6b589008beb) (w 0x2582326c2a71001 0x135467146558a42 0x199e4de802c8cc7 0xa3e490828f0bb9))))) (q (q (q (q (w 0x150453e83c507d5 0x1adc59582a9053a 0x14021f5c4dd0dce 0x13743fb4541830e) (w 0x19ee2ae867589aa 0xeca33ec5ef1b59 0x1e1448a4027804e 0x1a4e26c8e6a8d13)) (q (w 0x9921a2c3450019 0x1fb2132c60d0d7e 0x33e43ea46cf9782 0x145f585528dd7) (w 0x7de0fb86388ddf 0x1c1612d80c504dd 0x284238bc4dd0e0d 0x1afc2bb471d8806))) (q (q (w 0x2a4401645778c1a 0x16c464a83a48e67 0x174428647478746 0x1d26078848e8a1b) (w 0x349c3a5c0f70569 0x1886310802c8ea7 0x1d4e3a980f11a4d 0xb23aec0f518b1)) (q (w 0x3a40764761980e 0x113c2ff40ed8a36 0x32a42bf82648bff 0x2d2c5c042658c1a) (w 0x1da614b8b4c8aff 0x346a3bbc4d5180e 0x2cb4182478595ce 0x1d1a3c7c42f084a)))) (q (q (q (w 0x306a020c041009a 0xe223a3ccd30d66 0xeb21c4c0130022 0x22ca0d3c36f034e) (w 0x2cca3cfc8b1000a 0x358c0f18b1f052e 0x78e2e883250d8a 0x174632e854914b9)) (q (w 0xc1211bc2370fbd 0x13f41c443058022 0x1b2636487a389da 0x303a217c42f0711) (w 0xff458547ab8eaa 0x1f4690872b0756 0x15c40ae850a8f63 0x11b23dac3b50756))) (q (q (w 0x28637984ed0142 0x48e22985450245 0x297215cc2b90059 0x1b842a4896f0802) (w 0x1ef626a8aa48a8b 0x1cac34286e51529 0x1f1e0658a568f8b 0x11ba3e4cbfd0059)) (q (w 0xd8c3ae47d38d56 0x1f6e2f18e068ebb 0xefa3efc3631b51 0x1d7c01643bf870a) (w 0x35e06b802c8ebf 0x1cb2291c4350a45 0xb23f0c6591be6 0x150c12e40c98192)))))) (q (q (q (q (q (w 0x96c016425d876a 0x1294067834284b7 0x191463186728687 0x11d40b386888ce7) (w 0x1fa628d8cf88fcf 0x5440b1881b0faa 0x1f9e00187e70076 0xb8c5248adf112d)) (q (w 0x54440d42cd859a 0x20923f5c93b05c7 0x61c01647f38bc2 0x5ee0bd802c830f) (w 0xb2134c2690059 0x9ac016426d84da 0xab6156802c84d7 0xb215bc2b70059))) (q (q (w 0x9bc01640d181a2 0x9c6138802c84df 0xb205ec0bd0059 0x33401640c5818a) (w 0x36606c802c819b 0xb20c0c1810059 0xac4016425984b2 0xace159802c8563)) (q (w 0xb20c1c1830059 0x63401641898312 0x64e12f8192831b 0xb2133c2670059) (w 0x265c01642c5858a 0xb06160802c8fef 0xb23ffcb4f0059 0x2c94016480b96be)))) (q (q (q (w 0x203e576802c901b 0xb240bcadd0059 0x2de401648259296 0x20ae5ab802c904f) (w 0xb241ccb5d0059 0x2e6401640fd81fa 0x210e4bc802c9077 0xb2423cb310059)) (q (w 0x26340164849972a 0x21364cf802c9097 0xb2428ca630059 0x34c4016485794ce) (w 0x219e4e7802c90c7 0xb2434cd9b0059 0x3664016486d9b6a 0x21ce503802c90e3))) (q (q (w 0xb2055c0ab0059 0x20dc01648759c76 0x21de4c4802c906f 0xb243ccc4b0059) (w 0x344c016475b8eb6 0x21f671a802c90f7 0xb22e6c5cd0059 0x11c016438d871a)) (q (w 0x21fe567802c808f 0xb2440ccc10059 0x39cc016446588ca 0xe661cc802c9107) (w 0xb212ac2550059 0xc5401648859b66 0x1206240802c862b 0xb2163c2c70059))))) (q (q (q (q (w 0xd5c016411b8236 0x22265de802c86af 0xb23e7c7cf0059 0x283c016488b91f6) (w 0x18b6316802c911b 0xb2351c6a30059 0xe0401644cd899a 0x20be417802c8703)) (q (w 0x22f2304c6090059 0x304016425f84be 0x2246584802c8183 0xb2451ce670059) (w 0x2acc01644d389a6 0x6c60d8802c917b 0xb20cdc19b0059 0x2574016427784ee))) (q (q (w 0x74e0e9802c919f 0xb22f8c5f10059 0x215401646138c26 0x11de23b802c90ab) (w 0xb2468ca010059 0xaf4016422b8456 0xf0e1e1802c857b 0xb20f8c1f10059)) (q (w 0x13040164015802a 0x34e069802c8983 0xb246ccd010059 0x140401648df9c86) (w 0x40e081802c8a03 0xb217dc2fb0059 0xa3c01640a7814e 0x1c16382802c851f)))) (q (q (q (w 0xb22a0c5410059 0xce401642398472 0x18ae315802c8673 0xb233ec67d0059) (w 0x12a401645478a8e 0xf2e1e5802c8953 0xb215dc2bb0059 0x1ddc016450d8a1a)) (q (w 0x1d1e3a3802c8eef 0xb20f1c1e30059 0x127c12e402d8fe6 0x1936271864c8fe7) (w 0x239e27784ff0711 0x10ba474c27b1131 0x12746674425884a 0x964158826e885f))) (q (q (w 0x23b625b81288563 0x3a0247dc8390b2d 0x153472d46918d22 0x156c59e87348a9b) (w 0x12346d8865d0bce 0x1b8c24586af0d56 0x126461d455b86d2 0x11341f1465d889a)) (q (w 0x23f613f88b687c7 0x12742498b630021 0x11ac18b80f706d6 0x113424e8e11017e) (w 0x113424e846d07c6 0x23fe3738e3e87c7 0x13a400980f10925 0x9a488c3e309e6)))))))) (q (q (q (q (q (q (q (w 0x9e234839f0d1e 0x1d2a234c423117d 0x14e4013846f067a 0xe24212869f0926) (w 0x13cc274844d093a 0xeca237c91107c6 0xd8c22680271316 0xf8c24e85391bae)) (q (w 0x9e23784371222 0xc6418b82bf0739 0x10dc0138011001a 0x13a4279891108de) (w 0x1a7a013c49d07c6 0xc2a15fc4eb09f2 0xf8e48989dd0e76 0xf8a237c533121d))) (q (q (w 0x1d1433e830b059a 0x146c3f488ef08de 0x5440b1881b0faa 0xb360b38905020e) (w 0x11bc1f1c1630fa9 0x59c48244939206 0x19f424982e28cfb 0x124c12482cc8927)) (q (w 0x131413b42cd9206 0x71c290855d0eb2 0x2894429881b1226 0x66c44585ef00ee) (w 0xbdc14081db0472 0x140213bc745020e 0x7be25081ef0302 0x19141fb82410645)))) (q (q (q (w 0x21745cb87230c86 0x23244838be303de 0x243c3ea84210dae 0x29bc0d3893883df) (w 0x7bc2a385df0af2 0x41c38c83690dc6 0x148416f81630942 0x54440d82f7144a)) (q (w 0x24220d3c7eb1206 0xb7c29081a7147e 0xbdc0a8881b144a 0x943bf41a7921e) (w 0x18345ff857718ba 0x1cac1808734804b 0xf8415e807e83df 0x20e40ad8163056e))) (q (q (w 0x1b419f8271006a 0xa1c4584241831a 0x1bdc2a1872a857b 0x93413743018dc2) (w 0xd6c28183d70d5a 0x41c3a289ed167e 0xc8e01d8778849b 0x55c44743e188ea)) (q (w 0x229a0abc89b1022 0x142a943e187c2 0xb8416e815687ef 0x93c537415785aa) (w 0xb763b2826c85ab 0x30fa170c6a704d9 0x2452249c69f10d6 0x217a281c4d502ce))))) (q (q (q (q (w 0x22cc2328553968e 0x158c20e87d68cfb 0x1144669477f82c6 0x4fe0b9813e8fd3) (w 0x1fae16280c904d5 0x18da08cc25b0231 0x4c433e46378e1a 0x217e12d826a90bb)) (q (w 0x32415c886d01f5 0x4c40b188b281f7 0x29f43d9870290d7 0x247c17d89210dce) (w 0x144c2b184210832 0x1fe40b084d70a3a 0x245435d88cd1236 0x59c481857d01f6))) (q (q (w 0x226443587d710ba 0x187207dc1311166 0x1a5c38186ff0552 0x247c2698921061e) (w 0x35f428f88f10832 0x5843bf8563184e 0x207426b80fb1246 0x1f5c0ad81510ff2)) (q (w 0x22cc0b3891510d6 0x217448186bb0262 0x3ee2be88cd1236 0x22642a9827b014d) (w 0x4820b0c91f1166 0x7e401a40cb8196 0x2cd2090c18b0b32 0x18dc137418b97f6)))) (q (q (q (w 0x4840c5818d03a6 0xd9c173831916de 0xe7c35786b30756 0xf1c25383a70bd2) (w 0x442090c33b107a 0x4841be804f01a2 0xe7c1d385df089a 0x20f41e384a70676)) (q (w 0x1fb415388a68243 0x2fec59a81208317 0x74e1e885088243 0xe8c1e983f90609) (w 0x129c19d85ed1362 0x20f41e3844f0d5e 0xc3e59a81f98242 0x24b4498822913ed))) (q (q (w 0x12042b18861124e 0x1314205803b03a6 0x12043a7422990ba 0x256c33e803b03a6) (w 0xe8c2ef82290e56 0xff421483f907f6 0x219c1e88305084e 0x4843c781f9061e)) (q (w 0x1acc227844d078e 0x20f419d86a50d56 0x30d41c44121894e 0xcec29a84f3165a) (w 0x20f415a80631686 0x7e625381210176 0xe7c3d184b303a5 0x3dc1b587df091a)))))) (q (q (q (q (q (w 0x712114c063094e 0xf44028843f012e 0x16c5fd83a30d16 0x18c3ff8b350bda) (w 0x20f415a81f90452 0x32c5a184a70176 0xc6202dc33b0242 0x7e61d3839d00c6)) (q (w 0x26a2114c2831165 0xf7c11481710506 0x5a409d814712a2 0x1ffc22c862710a6) (w 0x10e421b84c50196 0xf4400884b70966 0x20f405d81f9084e 0x14402781211686))) (q (q (w 0x17a41d1836b0096 0xcec253806300b6 0x129c09087ff166a 0x1dc12f404b8676) (w 0xee418e83a30a12 0xf4421b804b0632 0x2ec02d85e903f2 0x4843ff80cb1686)) (q (w 0x12e19d883d094e 0x13e00884270c3d 0x13e02784310b81 0x16e228844f0609) (w 0x79a065c25b0d69 0x1d442cd4121834a 0x7e635b86fe8277 0x8a6385885b1049)))) (q (q (q (w 0x19c4381866b1635 0xd64108847884bf 0xfaa108c5170c7e 0xa5c132430f8a32) (w 0xd6621285708677 0x1b4c33981fd0d21 0x2a7c13741fd8c7a 0x6c1b084ac86fb)) (q (w 0x1dd43c88d450002 0x111436283a90efa 0xd62000c69b044a 0x127429d8739014a) (w 0x29627c8a188037 0x89647c83511269 0xd4659f8caf0e21 0x96c1acc10704d5))) (q (q (w 0xe760c0827086c3 0xbd21dcc62f0711 0x6041c843d3842e 0x20dc135827104b6) (w 0x238c4064391800a 0x1e7a1f5c3250ec2 0x10a60b3841984fe 0xec0b3827f1165)) (q (w 0xfc25644298852 0x30a438940398072 0x9d41fb403f8e22 0x10c614b882a84eb) (w 0x225a21fc5bf0975 0xfd4403444f9a0e 0x2afc44b43f58cea 0x244c002892288f3))))) (q (q (q (q (w 0x225c1758002895b 0x1a5c0fc44b79132 0x25444c41f98f0e 0x67225dc89b112e) (w 0xd1400c419d86d2 0xd1632f82f08033 0xed61d583b50a09 0x76c490822d1c99)) (q (w 0x19a406880470576 0x8b607d89170b9e 0x10841168e411205 0x56c0b187f90fae) (w 0x248c0b08167144e 0x29c2a9422d9166 0x245c281893f123e 0x11c2a940a781f6))) (q (q (w 0xbdc11680a71206 0x2a3c3eb40a78aae 0x1c640a881631a9a 0x29c49082fb123e) (w 0xbdc51382f7045a 0x132c1b58d56814f 0x21244258027062e 0x202c232804b117a)) (q (w 0x24b2116c44d0936 0x1b9c53e8c690c1a 0x10ec397893105be 0x1a2c49786d10966) (w 0xbf444d89250a12 0x7dc4cd81630606 0x56c46c82e1020e 0xcc399887102ce)))) (q (q (q (w 0x126c0688cd30012 0x202c1eb84c5089a 0x8b6053822d0b9a 0xae415688ed0155) (w 0x202c2e68871062e 0x142217dc0d102a2 0x355c2598889020e 0x56c0b380450d1e)) (q (w 0x126c06880f70222 0x11962e6880b07ae 0x119417d83470459 0x23ca116c0a71016) (w 0x1e74081892d0442 0x84c493872d1262 0x26840de81950342 0x3e418182fd01a6))) (q (q (w 0x9c446c82e1020e 0x2eec48280330e66 0x88649280cd1136 0xa5c0838b0301a5) (w 0x3343628bbb04e2 0x132c0c089a08997 0x132e48289251136 0xe7a281c8570575)) (q (w 0xa344794505835e 0x36c24485430a0a 0x24943ca8e31125a 0x61e0b981870302) (w 0x249c1cf8aef11e5 0x1cbc32f892d0912 0xc1c370872d0cb2 0x3e417e807f07aa))))))) (q (q (q (w 0x9c446c8035056e 0x140c06984e3030e 0x88426589310dc2 0x58c0ad8905124a) (w 0x61e06681111776 0x150c0de85f70031 0x1984109865f0cb2 0x76a00cc72d0e5e)) (q (w 0x2cac4984221838e 0xc1c06984e30032 0x41c07c830305fa 0x1a9c3568271052e) (w 0x61c1208827031a 0x6648280cd1776 0x2c00c816d12d1 0x23641098d6c8017))) (w 0x6040358231037a 0xadc07c88dd12d2 0xcc6e1019a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,79328117759340907537941711575931007920335086705606696),(1,6980034645),(2,16979255381),(3,257522661221307970811783872528),(5,554662427527164374058149871668),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,8449455543861774262324),(12,631417127814411609768301690932),(13,77078356133921527313391817),(15,314474552304838721562902642716),(18,1393954484703910895195010122429072670250565661),(19,123709488275657),(21,131956832010345),(22,69823915646403678597095476),(28,454910296507867143),(29,16980287575),(30,1139543211641413806),(31,77380587633869427754631340),(32,574474001738252496559116836999),(35,1008923427472744500),(37,15369674953),(39,72846340902935088521052295),(45,117112150016204),(47,72846340893919642727358599),(57,8560329699926614810769),(58,1148557009375387855),(61,32644391690834856225513489),(62,77380661402831324217852123),(64,4422080338314117699579800034803847),(65,77077913371533560258347208),(66,9445881502405955821775),(68,1085494519158989007),(69,172883050861813886856789872507386627129375),(70,631419243840523382536120090759),(72,113260906135695),(73,1157557610485874752),(74,15100207189),(77,42540468498610616544949466179386720444),(78,314474553264290113420328976413),(79,69823915677937673894011027),(80,626464763342037829934531534982),(81,1108007568553951430),(82,9445872508951267483836),(83,117660696887348),(84,67),(85,118207835955252),(87,2576168112700791985352942507532332),(88,8265145769249180598430),(91,782403796863485137507091390469),(92,4686036001855420047430),(93,972894631594893445),(94,10000425012),(96,139098758209588),(97,7969952819276588228755),(98,117107988783156),(99,8523301091694270054569),(100,10537312308),(101,9224480046622016954420),(102,10000310324),(104,14295408692),(105,16912449588),(106,8117540287063193264261),(107,117108525670452),(108,117107988668468),(109,9408924967162288283820),(110,83019436843090),(112,10536615990),(113,8744279165676485885988),(115,572010485164662857),(117,37222765392544992020978127761417830536),(118,19608405112586539048595151446905970692),(124,106115557081140),(125,125908443381812),(126,7896012694752540540980),(128,121504558489631),(129,4612140928723895877661),(131,139101174472756),(139,126457259827254),(140,64381166666242057993084980),(141,9408623198495705374772),(142,8523368657784918950023),(143,631415919036265033522105000068),(144,74357830281905344559308935),(145,9224362949183750496415),(147,1035953271506542656),(149,9408979023553701093565),(152,14362001473),(153,14362869846),(155,4612194980717128228937),(157,70126147029229946415054908),(158,109955995140124),(159,49872802159499779833765908),(160,14227767361),(162,122608365469839),(166,9076798003793396162710),(170,9408979014206107541697),(171,69825431330863),(175,38388006981257641843245101),(176,117655261069376),(181,77380661380308926490812592),(183,138546250604636),(184,69825498677335),(186,1148557009375371469),(187,1026926275203768384),(188,10773132750418941878276),(189,95119098552372),(192,92919806599220),(193,125905424130100),(196,125905692565556),(197,1134992872098414645),(198,125905155432500),(199,609133602681357481412095959123),(201,1026915284114505781),(203,9445881522749001416924),(204,4169432591651031146543),(205,9335137974921444188212),(206,9408879932815282159817),(211,5132043905023214499748136362631220),(215,1085487370991116421),(216,9335083936123962064948),(219,53331616145439),(220,118211795378312),(221,14228652116),(228,9408979023553701331164),(229,1751958533056086060),(232,9076883578784056991945),(233,9298167940976811319452),(234,1026930679089012800),(235,1080990365681115221),(236,12483674284),(237,1376296),(238,9408924951217557569705),(239,563007134804353069),(240,508967238012370989),(241,4612194980716322824244),(243,74357830281905344559308966),(247,9408965512754617893057),(248,8892375604550803234868),(251,1135037413527748797),(252,563009333223923780),(254,4685981958661636489263),(255,126457259827253),(257,12819341489),(260,20937612818534210775861838628795260994),(261,1035953269224841246),(262,563009333828001883),(264,35667481111223211618132047),(271,15089945617330784911409),(272,1044931881580167208),(273,3624312862),(274,1026930673384751189),(276,5132046388157991812474359244103732),(277,72846340961489029965357108),(278,959372829945151540),(283,8855337954478413062225),(284,1139543209829343284),(285,132503634845841),(286,1148557008704118973),(290,5192920853160968408155732638793927),(291,1148557008301646014),(294,76473450452709699157786676),(295,76775645059170552631640265),(297,9372080965826292457557),(298,77077913330981370791796788),(299,571990141984759834),(300,12550823988),(301,12013690932),(302,77078097834465200302645448),(303,20771581045708786517231036819491569724),(304,16912449589),(305,9371513496330056687701),(306,534854477731978015660810477628),(307,103914923008052),(308,103366039732276),(309,103366039601204),(310,97867541938228),(311,846774597487591476),(312,103365100077108),(314,4685909891720541708343),(315,626470505481359017393193934900),(324,9076816019291618295955),(325,7822131125818801946679),(326,3837377681477190885412),(327,138552827412532),(330,77076142290419659933319322),(333,563013732344012859),(335,37782916828106974120386613),(337,563017030409134125),(341,9371648620262064889941),(342,106115557187636),(343,77078356178959722744570049),(344,842263300809064500),(345,139100906020916),(346,131951194325124),(347,106115557072948),(348,106115556941876),(349,77078356133923174768345140),(350,116561118134313),(351,9335065932723656401095),(352,103915527053364),(353,563017030140862524),(354,139100905775156),(355,8449514115398290702388),(356,1139528366354661440),(358,76472454251958078204969012),(360,139642339319839),(361,77380144848943670346776751),(362,76775645023141755612676297),(365,572022030170808351),(366,67103352950434544265363508),(368,135800693096500),(369,116561185243166),(371,117111881113734),(372,9371648620263943970909),(373,131954817966134),(374,1044961022799651021),(377,131956832239721),(381,7933059324527602860084),(384,1153061708313092311),(386,981900731069595794),(390,69823435981488475943780484),(391,4686035998007800381469),(392,1085494519158833261),(393,1139514613868953628),(394,77077913330979720786182196),(395,108311694327940),(396,109411205955716),(397,116008275722372),(398,124804368744580),(401,139102582923318),(406,72846340893921841952358536),(407,72846340893926240267346056),(408,11953940561512800755716),(409,9076784491345179041942),(412,77380587593326033307500596),(413,534854479244714619094097002597),(417,123709353992325),(418,77077839584536922911359134),(420,15435874357),(421,9076811516241478590662),(422,1026937276964839556),(424,633901773896662833773992517764),(425,35667149065323536305479753),(427,9445872497404247441460),(428,1139516820543406132),(429,9335137994714801250492),(430,628917065935527240566311518216),(431,896324634721984520),(432,1139516818530132020),(434,1085494517682479270),(441,609136323133350497794323972231),(443,1148550411634614491),(444,77078282337941882249027756),(445,1035941177416278150),(446,56826081301418733940015156),(448,139099228053556),(450,76473450461726246140805320),(452,131956026753228),(453,15301640257),(454,66498779337646440899985460),(456,9334899270944704618548),(458,1148541614467752086),(459,4990042280206309504228332823298182),(460,5460799257900634308660),(462,846769648611401780),(464,1080990367291875392),(468,15053020595190753755202),(470,1076479072627450006),(471,1144037465621373086),(472,68725584339004),(473,113809252466820),(474,1008927826794635420),(475,4280131071041754701829),(476,9335133495515099644110),(477,8892371100951109099721),(478,9408979023553500029150),(479,5132046386949029135402578222784680),(480,77078356133924276428005582),(481,574474002144062851230515363892),(482,4612235521360111845453),(483,116011966808201),(485,1085494519158644788),(486,309519165997544756919495245870),(487,1080989267780247616),(489,1144045709810942110),(495,17046683732),(496,8322211894),(497,116561185243152),(499,1135012671898640540),(501,5192923313018499665892159401828404),(502,468426593351049284),(503,9445881510652762874046),(504,70126220901799928511668391),(505,633900866870040557794079686810),(506,1135023664799686749),(507,8322211925),(511,995412629462950021),(513,8523409190731657134287),(516,9408979020804318355649),(522,4612140924325849178129),(523,1108004270018969747),(524,1139528367697559607),(529,131954348261448),(530,1080987620258488521),(532,139103322161207),(535,70126220946838673564442760),(536,124805576106036),(542,9076811512392852299977),(543,486445391383535689),(547,287234129043011769866463117318),(549,69826370822199),(551,1135023660840230966),(555,68726725238869),(557,126459139391593),(562,968391030826131508),(563,7379346209959079297096),(564,131948912115776),(567,72543371033262001580400657),(571,972894630654926900),(572,954848889419833398),(573,4612194980717128065053),(574,38387453524891685272084527),(575,4169432591651232735311),(576,106114818744372),(577,4169401060405856100425),(582,999917878962077846),(585,40047699431855784914469329817591414848),(596,1013427027905683508),(598,1144053407936053374),(599,563012082002665501),(602,1108007568553976006),(603,1080981572541808694),(605,117661972037686),(607,105565935476894),(608,123709756710964),(611,9445818460806795747517),(614,77380661434346621575004212),(617,77078356138427325427032116),(621,53331481927709),(623,563003285573984285),(626,1040453574143418566),(627,792729753027379335),(632,139103522553943),(634,1013427578131185728),(635,1040457422434017446),(637,140202833797267),(640,103365099954228),(641,77078356160944772532568116),(643,1135030266232471708),(646,56823682940962375174004788),(650,15033172021),(657,9335137992517187469517),(660,9408852906269715611783),(662,139103657705574),(664,123158187999287),(665,508960090045538321),(670,123709488152735),(672,103365703934004),(674,77380661434343326463181007),(675,1031434828539830324),(677,77077913344508114606137545),(678,1148536666665304223),(679,77380144848943670346965168),(682,7268580177124371767332),(685,77077544396112542662516937),(691,9076811512392852226198),(692,1139548159779528892),(693,9408965510005369061569),(697,53332622827593),(699,4612194982366664163396),(701,15436906723),(703,609136625549358438073316745351),(706,77077913376038258994585776),(707,4280131071041755308068),(709,17046683713),(711,20605326119329653072614739004164243522),(712,1004372544281518183),(719,76473413541209353729253510),(722,1040450275608510599),(724,999917878961823879),(725,12952256540),(728,1071984270166769830),(729,9408969986661927780404),(730,495452590638030889),(736,8560262142083443753095),(738,4169428079254102941764),(742,120960709206068),(744,77380661434359820211380431),(750,138552828133500),(760,569512871483460069971717062708),(761,77380661402831324217827543),(762,5192893617573335888028775853981864),(764,1148557009174143191),(765,126456656355462),(767,986407079945412756),(768,139104327958615),(769,9445872500154771898583),(770,1148538315999994006),(771,12952453148),(772,76473007604740136787935272),(775,279807395833728110513388732462),(777,990910679572701236),(778,77077913376038260135559344),(779,1130522268155822230),(780,127008023060627),(781,1013427027905683604),(784,65289927318511755197464628),(789,968384432145850420),(790,95668518756404),(792,131956495745088),(793,1135037413527888044),(794,1035951623716372582),(796,1135037413527748780),(803,572024229798355023),(805,76774168680054334345699357),(806,562996686222499860),(807,9445881521099398504638),(810,4686036009553343528991),(814,1148536116775346377),(817,572025878663045151),(818,633902378470275652120437309614),(819,77380587633869974691758132),(824,68726725247036),(825,38387896309805346844180527),(826,954848891298914397),(827,5152341173534668555024111376777366),(828,4280131070491999150116),(829,954848891298914398),(836,139103255052384),(838,54432000286740),(841,2576175538225075449395465035399212),(844,8855446084306689687696),(847,981902929958609095),(849,74659729681894429093560372),(865,572025878662783005),(867,9408884439714182652111),(868,77078356133924825378439361),(871,702630267856863286),(877,572019281592836113),(878,4685981958661636603942),(884,65289853517990023437983796),(885,7822068058931814105161),(887,53332153114644),(890,1004398385019617423),(896,76473413590753348012212412),(898,959370085729984564),(907,4612208495364300832797),(909,70126147164364328548991125),(910,38386083324817990516506040708009361556),(913,69826371108926),(914,9408947495606255362220),(920,1153061708313116862),(921,1157533419082653748),(928,1157565304919687264),(931,564565947767606383024087793716),(932,9076798002144061571219),(933,1080982118203539588),(937,8855477608954795319428),(938,14352044320389790793794),(939,1787965337157812228),(940,1153027620096827559),(941,959351393092788276),(942,972895730905194655),(943,1013428127953821748),(944,56823350899569048402034740),(945,1040455223679312073),(946,999917878962077875),(947,74357129233564148096352388),(948,851249055560015940),(949,563003285440184340),(950,279808000370424893023302664236),(952,76774168810667520975085650),(955,37782769240641387679481908),(956,139102583947318),(957,963875880353570880),(960,1819512527466643500),(961,14227767349),(962,70125999554385140944257157),(963,563000536661114948),(964,3350845),(965,262471398990104467994314973190),(969,3252551),(970,1026943871617933408),(971,4686022498755535159343),(972,14942340130748496445506),(973,14610298737421724516418),(975,1139528367697559616),(976,70125851971419304699134088),(977,1139542661952872654),(978,76171182140356037849948332),(979,9408924972109151125670),(980,14831853648),(981,2150183033198864486649485104529412),(982,1026900988382969956),(983,900800198816596040),(984,2854842515301932198114110859174158771685064860),(986,633901470742785173434417152207),(987,954843394345042004),(988,9445818460806795624557),(989,864771401797632064),(990,563003285440110609),(991,1143994578694602878),(994,348491517859476152316468442728353120551004),(995,972894631259349149),(996,103366039478324),(999,9408978994411810750516),(1000,657604719426961424),(1001,1130522268021588116),(1005,8892402627247341117606),(1006,15033172009),(1007,7969961827575354916999),(1008,633902378359595188228338614447),(1011,1139516815576850505),(1012,68916741670850387210559620),(1013,139100167577652),(1016,1148557009375502524),(1017,77078097834468499038855368),(1019,990910679573217332),(1023,972894631594852404),(1024,563000536660934676),(1025,77380587552798586611278025),(1029,118211795779636),(1031,1153060604707446836),(1034,463922444773285961),(1035,76169411045731338307141684),(1042,139100905914420),(1043,1031422181135917108),(1045,124807187562548),(1046,76772619284163130013950007),(1047,1139543212245196852),(1048,125359158239381),(1049,15033958496),(1050,126459138875457),(1051,81922609545268),(1052,124805576818740),(1053,1031417233333706804),(1055,1085494518890438791),(1056,9408924968811891458255),(1057,9408979020803176914996),(1058,6612357717889013334045957464637512),(1059,8412688192242478899252),(1062,1148557007965921332),(1063,572017632325591071),(1064,959364588843016244),(1065,1085478024068276390),(1066,990909030104334388),(1067,9408979023553701093428),(1068,572019281996062765),(1071,103364026327092),(1073,77380587620352029118234676),(1074,1035951070872674400),(1076,66498779337639290651852852),(1078,1031427680103465012),(1079,42540468476325580070045336941196869800),(1080,887312490618208308),(1081,9445872513898734166068),(1082,1139534415213010996),(1083,117109935079476),(1084,68916741616795097188433972),(1085,968391031362986036),(1086,959382182840803380),(1087,4612140932572992053300),(1088,959376132037197876),(1089,4612140935321771122740),(1090,633902378470167539337678536756),(1091,572022030170824763),(1092,135802303709236),(1093,9408979020801700601908),(1094,9408979007607561068596),(1096,1139536062601035828),(1097,80273342496822),(1105,117110606282804),(1110,1035908187637710950),(1122,72846340934460285912645768),(1123,1008886589873487968),(1125,309519165997544756919897989124),(1127,959377234703384628),(1128,117110606028852),(1129,4612194980715517452305),(1130,562996686692261908),(1131,1031448572636463213),(1132,137999716352052),(1133,109964115574856),(1134,140200686117036),(1135,116009483796532),(1136,125357748199465),(1138,1010193228122421060965390368799),(1139,1080985420899664029),(1140,14362001461),(1141,972895180477939845),(1142,995397782834741403),(1149,8560320682279046381620),(1150,125357211287607),(1151,21104030026470977856558122933814657055),(1158,633901471333153050184327233708),(1166,76171182117838041390874820),(1181,69824827285535),(1185,8302025743299115630788),(1186,1753207),(1190,1148557008704381135),(1192,140200551743647),(1199,131956831232054),(1201,572025878461472799),(1202,1085493418036633764),(1206,126459139653737),(1208,463922444504735766),(1209,572025878662799391),(1214,1153061709319864540),(1215,8265145769249046364316),(1216,9408839395470833500310),(1217,1148536666665402527),(1218,572025879938170940),(1224,8744711522236567945300),(1228,9408947493956987871391),(1229,12952797214),(1232,1376311),(1234,9445881521099197178046),(1235,119303454769224),(1237,64987179143083960426365063),(1239,977386677893398592),(1243,69827377872990),(1244,59380540940324),(1245,968384434159108228),(1247,50583239688212),(1253,119302649348150),(1254,4686035998007800373303),(1256,9408852905719019782279),(1258,572025879736934462),(1260,81919253839900),(1264,1139548159443697773),(1265,1139548157295566941),(1266,454914145604223049),(1267,900801844728102964),(1268,81919253856308),(1269,1153060608667254907),(1270,9445872508951536042172),(1273,69827176415294),(1274,1080945831702069300),(1276,262470492037476332793191841836),(1279,1031448024156020871),(1284,118760477474949),(1288,564566552341255224669725327508),(1289,950316152532951113),(1291,8560262140434176327816),(1293,77078319244940828349309135),(1294,67402300438974589299048468),(1297,123709285892160),(1298,116554675683392),(1299,117654187327552),(1300,8892375584755768656008),(1301,4280113056093489889316),(1302,10536878144),(1303,5192928284126082183796330581057708),(1311,572019281996005438),(1312,131956831232065),(1313,1022438075987951764),(1320,563000536661000252),(1321,8412426921334771777623),(1325,3984965149814021595204),(1327,32039670540121858879045636),(1330,563007134804648013),(1335,1071983720276877513),(1337,68725651431484),(1338,10536615966),(1339,103908211408944),(1340,9335097462319832735908),(1341,633902378470248625024578281678),(1342,69827377856604),(1343,436895898602479645),(1344,8412616123095850721344),(1345,1080989263283986486),(1346,62128917282889),(1347,70126147164368727669645445),(1348,9445818464106941382829),(1349,9408979023553701355727),(1355,132504104681649),(1357,314470321470415540720478142508),(1358,1026930671908069430),(1361,1026930671908069381),(1363,4169432588350818664516),(1364,4538421519069932724292),(1366,563013731270418492),(1368,4169419070955336572998),(1370,900799097895395409),(1372,53332622876701),(1373,14966071388),(1376,8560320698775009263749),(1380,9408812373322977427551),(1381,508962288800735305),(1382,999917328266281095),(1384,1139529467276443805),(1386,671100122327326802),(1387,564561111289186329257218555968),(1389,508942496182009873),(1393,972895731307806868),(1394,572025877991792671),(1396,9445818464106941358256),(1399,4612194981816908292169),(1400,562996688168656916),(1403,126459138875446),(1405,1031448570488528965),(1406,9445881522749269713084),(1407,68916151280401209981665300),(1408,126455716831366),(1410,572025877857533981),(1414,9371954918371362455710),(1418,116561118134325),(1419,563007134804615245),(1420,572025877991710751),(1427,631425591586592153365460287678),(1428,463926292795432998),(1429,69827377725500),(1431,69827377741886),(1434,1376309),(1437,126457259827241),(1439,9445872513900143747260),(1440,8855473099851636269140),(1442,14227767337),(1444,12885344309),(1445,9076843046387410083975),(1446,563003285440069692),(1449,702608274738290709),(1450,77380661366797577248817318),(1452,4169450606599229415441),(1453,12952453136),(1456,77380661420849018577494191),(1458,9408852906269715513494),(1459,574473094970082794893888102536),(1460,3837359656632179826705),(1461,508966136420106257),(1462,131956697530473),(1464,35667370430758768689618982),(1469,14905446628856040898589),(1476,1572905),(1477,4686036008453496381469),(1478,1843241),(1485,131954818482281),(1487,932355637140144260),(1494,1134992872366907446),(1496,9298059818841827450941),(1498,131954817966121),(1499,1148557008569901247),(1501,12952797212),(1506,15302557813),(1509,633902378470275642222282490014),(1512,9371972920119111884869),(1516,131956697014326),(1517,1144039663100477545),(1518,1026930676807311390),(1519,131956697792617),(1520,125357748199478),(1522,1031444175731146949),(1524,77380144799411771899838671),(1526,126457260343401),(1528,42540427933789595742189732397735125202),(1536,4169432588350818648072),(1537,62128917225549),(1542,9076766473646993752159),(1548,53332488708127),(1550,563003284634443793),(1551,522470889196527684),(1552,69825498669085),(1554,9445881522747390746814),(1555,53332421550111),(1557,1076457625304760400),(1558,1008928926440464542),(1560,9076798002144061571207),(1561,1144040764491153513),(1565,9408812373322977894601),(1567,981897982156210240),(1572,486445941139210276),(1575,68725986992208),(1576,572025879736918076),(1581,563013731270271035),(1582,563013731270221853),(1583,9408965508355497582782),(1587,1148557009039663292),(1590,1040453574143418569),(1591,9076798001594171465878),(1601,4612154448320548937801),(1602,4353900032388127006799),(1607,7084198295983431950400),(1611,1080995317645164711),(1612,563009332753956893),(1616,4169459613798484222000),(1617,9408924972110828986569),(1619,1572917),(1621,108312969494662),(1624,105563652882462),(1625,35063018201414797586178116),(1631,623989487689483388551901184148),(1635,68725987065941),(1638,563013731203326020),(1641,68916741670855888258367620),(1642,35062686155517870314430500),(1643,9445872508951535780027),(1645,9297861653862831333392),(1649,69825498677279),(1650,8818336396986193051784),(1653,122408425186410819356295234),(1657,4612194982366664065072),(1660,53332622778385),(1662,7822068058931142991945),(1666,80273342496821),(1668,17046683701),(1675,574473094970082794893887996036),(1677,8560262142083443769477),(1680,633902378359595187678180262094),(1681,633901773380077451713015414940),(1682,15099936798),(1683,8523395679932774531204),(1687,12885426229),(1695,53331683303455),(1696,508960090515800137),(1697,1148538315999994054),(1699,1076486768202145926),(1700,53332488675359),(1701,572019281593180191),(1702,1144031963700273247),(1705,105557411479580),(1706,9335178533710866424028),(1707,9076770979996407218326),(1708,2080887),(1712,4169450606599229481008),(1717,572010484694507549),(1719,9408979023553499766974),(1720,62128917299273),(1724,307042983687519092713074475045),(1726,62128917282833),(1727,4990042280206309504225034221305990),(1732,15100018742),(1735,454914145604149268),(1736,4280153591239049781284),(1737,68725987041367),(1738,990910679573217413),(1742,1130525566757953671),(1743,38387896309805347112812623),(1747,9445881516150320775343),(1755,9445881521099398504670),(1757,9076770979996205965462),(1759,140202162692255),(1761,5152341173534742346508954449985686),(1762,9076870068535266394247),(1764,69218973103236599478550661),(1765,972894631594926228),(1766,119859720708242),(1769,968384432145875092),(1770,9408879927867479834831),(1771,999917878962151559),(1772,9335137996365948010660),(1777,1139528917520589001),(1783,77380661308244735987212496),(1786,1013428677844263047),(1792,1153061706366836926),(1796,1135039063399170237),(1797,9076798003793396162695),(1800,120960574890117),(1805,1049465172316979241),(1806,70126220906302428560302216),(1808,4990042282019735149658621567631494),(1815,3800484190580187258921),(1816,4612194982366664163364),(1820,9408843892471847182400),(1824,53332018855965),(1827,4612109407376003186714),(1831,9408979019154983493822),(1835,15033172033),(1839,74357424381469331744473255),(1840,105007723020336),(1844,572019281593294921),(1846,1080989269927731296),(1851,4685981958660092977200),(1853,37783433390990833404936269)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2723982 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e545dd84e30519 0xe740b9818d124a 0x34c00c816d84e2 0x6341384019819a) (w 0x1b8400c81070a06 0x278c2c44019819a 0x24943ca83250ec2 0xe743568173031a)) (q (w 0x334083826b04e2 0x3340b641878d76 0xae458287fa82db 0x61c069816d052e) (w 0x2c4d380191262 0x59c11680a7120a 0x76c11587ac8017 0x17242ed85d3115a))) (q (q (w 0x9c200cc2b50b72 0xfbc03e416d8572 0x24c203ec6e101b6 0x4a425e807d130a) (w 0xadc15682fd060e 0x2eec271826b052e 0xbdc35d8a2d02a2 0xd6406980ab120a)) (q (w 0x59c46380bd04b6 0x2e00580a7045a 0x1f6297852713f1 0x39ec0fe829d0552) (w 0x1aec20f8b2b136e 0x18f42e186e709c6 0xdac2c8848c830f 0x3dc054818711e6)))) (q (q (q (w 0x58c3ec899b1252 0x258c44d41879776 0x249c693818d8a1e 0x266c07b8009030e) (w 0x23cc43f8924830f 0x19dc35781d10112 0x1c64371811d06ea 0x266c0c6848c8113)) (q (w 0xaa447f411d81ee 0x2cac05c82df053a 0xdac47985c91136 0x224493811d069e) (w 0x2a42718187125a 0x2eec4cd815101ee 0x3672044c9050d96 0x2e64f68b3f161a))) (q (q (w 0xdc405c83eb1249 0x2e62e487190d76 0x185c1d7897f10e5 0x2e4493411d891a) (w 0x24143a2811d06ea 0x17c205cc1070e32 0x249402c81db0306 0x1140288ab1070e)) (q (w 0x175c20f834f06ea 0xc8403d405991e6 0x89c37689f909c2 0x2dac39086430c8a) (w 0x226c30582df0cde 0xebc16d897f0e2a 0x16424686170a1e 0x2e4496841f0bae))))) (q (q (q (q (w 0x1c64482892911e6 0x1f7a03dc1070d96 0x1b8c5378677069a 0x28fc39189270c76) (w 0x12341d7850f0012 0x2e638c80f706d6 0x6c41a687df01d5 0x3ae031836b0012)) (q (w 0x24b444d82df0171 0x1ec1b5811d0e8a 0x2a438c808901a6 0x54417b8a2d01ee) (w 0x58c3ec8bbb1336 0x21341ee8c6680f7 0x8640294089820e 0xc1c17e872d0426))) (q (q (w 0x237c134810b01f2 0x1844d040b98d66 0x9aa0c3c2670222 0x138c05c818715aa) (w 0x1104182808901a6 0x185c24885490d66 0x1b845dd86bb091a 0x3dc03d89310c0a)) (q (w 0x268205cc905001e 0x61e0f482950462 0x1661b580590e81 0x61e356818704d1) (w 0x26c1f98259152d 0x34a04dc30b030e 0x2eec14b810711aa 0x76c0bd81bc830f)))) (q (q (q (w 0x26c46e82ff0502 0x4440568059030e 0xdc41ba804500a2 0x181444d8dcd0172) (w 0x3c03d89310dc2 0x2414053800b01ee 0x3e0b187d9045a 0x1aec4368cd51249)) (q (w 0xbf41388173120a 0x1abc1b940599342 0x51410a80a3011e 0x1ee1ba80f700a6) (w 0x1ec04dc1a31341 0x58c0a88059124e 0x249202cc2fd1112 0x174c49381db005a))) (q (q (w 0x226a016c5c90bb6 0x8b417e802d00b2 0x269c05384a10016 0xb6007810f021a) (w 0x5cc2e486bb19a9 0x60c4d0405984e2 0x1661388059124a 0x249203dc8d90e59)) (q (w 0x139c0c18173051a 0x34c271828103b6 0x16408380f90606 0x226c5dd89270b92) (w 0x8645aa893080b3 0x69427180531656 0x41c07c830701a6 0x9aa051cbbb052e)))))) (q (q (q (q (q (w 0x86404740b98d62 0x26c02983730b6e 0x58c0a880a30172 0x226c02c86e306ea) (w 0x269c086810f005a 0x8b448280f7001e 0x76a005c0a70016 0x59c005400f8306)) (q (w 0x206c4b989128017 0x14e359826a805b 0x9b202cc0c902d9 0x1e2047c0bd04b6) (w 0x30743f6409b82c6 0xa403380590f96 0x3032033c8950136 0x12042ac88890d66))) (q (q (w 0x107460e87ed0192 0x307415c87ec8137 0x225422787cb0136 0x3dc232805d008a) (w 0x22a202ec6fd00ce 0x1fb43318ab91592 0x11540a8815b1022 0x1284449889701e2)) (q (w 0x174031806d05f6 0x17600580a71342 0xdac033cabb0919 0x44406680bd1126) (w 0xadc2a0409b8942 0x2ae428787250147 0x22a46be86e1114a 0x225c0b186630f96)))) (q (q (q (w 0x3c407b889310f6 0x1fb440884dd0136 0xe7a04dc15102b6 0x3c425082dd1956) (w 0x2cac49e414581ee 0x1744d0809a82db 0x19a02ec00b014e 0x1b3444f40679376)) (q (w 0x2aea0c3c6d10137 0x10342b1418d8cea 0x228401b86b7088e 0x3240688675015a) (w 0x33444941a58016 0x69444a41b1817a 0xf8a0d2c2810362 0x23bc4ec81b1983a))) (q (q (w 0x76c00581a501a2 0x119444b41a580ba 0x1cbc67188a883a3 0xbf417088d91022) (w 0x188417d80330e66 0x12cc24d880b03a2 0x56c0a88cbf0dd2 0x225c2e6849b089a)) (q (w 0x158a0e8c6fd0aae 0x7420f4c16319fa 0x8da0e8c1db0502 0x7cc4374219956a) (w 0x90c13887c50312 0x36c113c73f056e 0x15742b1850f0816 0x106c452422b8dc2))))) (q (q (q (q (w 0x13541158563112a 0x8ae4d081d10d6e 0x54445486631021 0x6940e889a10456) (w 0x17600580a700ba 0x1d845b484d70f81 0x35ac41041a5864a 0x1fd20e8c93d0ffa)) (q (w 0x7440d288190c96 0x174069810703b6 0x6960ad81510016 0x3904115c2810fd9) (w 0x2c0ad81db0432 0xf441e985f4845b 0x348c1858151070a 0x8e43118cd70672))) (q (q (w 0x6940ad822d0e8a 0x34c083800b0aae 0x255a0d2c45900ba 0x2062116c82919c6) (w 0x2f41b0423799c6 0x6960b181a48483 0x90e4878d4b1035 0x34424d84650c41)) (q (w 0xa545a281da852b 0x17406980a7020e 0x19e42908822853b 0xb6e35d81d10aba) (w 0xb6c49e89b9128d 0x5cc35687110c16 0x1f6c3b385010f92 0x1d6410a8217159a)))) (q (q (q (w 0x13141da82f5161a 0xce4185889110c6 0x76c3a2823906b6 0xa540ad84a10482) (w 0x8560a88557020e 0x202416dc4d71af9 0x1b6c3e042fb8fc6 0xbfe0b1815b0b56)) (q (w 0x158c67184210f85 0x11a417d82ff09ae 0x56c0a88163042a 0x2cea10ac2f706fe) (w 0x16e44708bb5077e 0x2c14e8215034a 0x34c083829503b6 0x1d4a0d2c0a700ba))) (q (q (w 0x237428180a3021a 0x25fc2f98c25055e 0x2240ad83b50712 0x215c39d884d0de2) (w 0x41c14a81a50dc2 0x155c053805d01a6 0x25fc0a6405d8016 0x56c07f83b50712)) (q (w 0x1f3c446884d0112 0x158a044c6e1008e 0x3fc033414d8432 0x5ec051827100cf) (w 0x128431588dd05fa 0x56c33a8163029a 0x155c023808901a6 0x18ac0668066834b))))))) (q (q (q (q (q (q (w 0x339439640678942 0x236407c83070606 0x3dc15a8181073a 0x1dc0d280671ba6) (w 0x19d40b1814d0c56 0x11c04480d302b6 0x345a044c6e10aae 0x28a416381811376)) (q (w 0x18ac25080770bde 0x56c0c680da834b 0x222c069817b031b 0x8562ab80470112) (w 0x17ec138810d0b51 0x1574287825505fa 0x1640de85e50cea 0x34c12482151452))) (q (q (w 0x11c05380891116 0x856005855700ba 0x1ebc3db87bd0fa1 0xb9437c864e8433) (w 0x18146dd812906f6 0x2ac0ad810f082e 0x1c410c80f108aa 0x544370821500c2)) (q (w 0x69444580d30e7e 0x2c2ab80470112 0x632094c0a700ba 0x222c06981290146) (w 0x17402380a70112 0x244a044c00b0aae 0x2cac539893d0ee2 0xa5c2f586750147)))) (q (q (q (w 0x6041ce8a2900b2 0x1662ab8047019a 0x168c62e82a91535 0x24f449984450642) (w 0x117c4df868d0ffa 0x2a40f486b710fe 0x2a8c52f41298cea 0x1b9c5328647006e)) (q (w 0x23dc3d7845f137e 0x4a44f3890111ea 0xa5c13880ad017a 0x6540c3816f0146) (w 0x28a40de85e50bd6 0x16435b86fd0492 0x19d404480a7034a 0x2c2ab805d008e))) (q (q (w 0x16611b8900806f 0x225a051c87f03a1 0x54402c80a3005a 0x69401b81830cea) (w 0x2240538557008e 0x2f72016c00b00ba 0x60c5ed815119c6 0x19d401685b9038e)) (q (w 0x29c0d282490112 0x2c2ab805d008e 0xa343ea402d82b6 0xde2e98563083a) (w 0x206202cc1d1120d 0x23bc480813d1ad6 0x69417b8059006e 0x11c417819b02b6))))) (q (q (q (q (w 0x5cc06981630aae 0x1aac3798dc280b3 0x21cc08680ff0d42 0x96433340a386ae) (w 0x6f4134820f0d5a 0xc2c05184c500b2 0x34c08387450336 0x2c2ab80a7005a)) (q (w 0xb602e82490112 0x9043a283190239 0x1f9460e87c280b3 0xd72086cce31032) (w 0x244c4808bdb17a2 0x20ec10c410d821a 0x43c02c80d3021a 0x56c0a8810b020a))) (q (q (w 0x1542ab8047034a 0x29c038806b00c2 0xb4044805d0016 0x1d140cd80a2805b) (w 0x28e0ad83f480b3 0x29c01684c500b2 0x2c2ab805d008e 0x90c489402d8112)) (q (w 0x23bc26b87f480b3 0x20146a585aa820b 0x41402c84d71012 0x5440ad8557008e) (w 0xe743a58dd280b3 0x3ac1d7848c820b 0x33407f82b51376 0x164250810501d7)))) (q (q (q (w 0x41c120815102c6 0x1662ab80470146 0x544082816301d5 0x90408380470942) (w 0x1640b1814c8147 0x28e2ab80a301d7 0x244c4878b411941 0xa5c1cc816c8217)) (q (w 0xb1c0338469020a 0x3ac1bf862b00ee 0xb402c80a301a6 0x29c17b805d0112) (w 0x2f442f400b8016 0x1664dd8490805b 0xe5a02ec6b304d1 0x444014806d11be))) (q (q (w 0x1242033c0cd0012 0x3dc088804500a6 0x14e11884e6808b 0xe62036c6ad04d5) (w 0x2414483890f07ea 0x11a41cc88208113 0x2f7c1fa837f1a92 0xbdc04480031cda)) (q (w 0x28e0bd81dc8113 0x220c2ea846903b6 0x206a053c2f70006 0x2c05381511a92) (w 0x29c0a88a52814f 0x29e069800b07ea 0x241400180a30f29 0x28e00580a7125a)))))) (q (q (q (q (q (w 0x23740ec8b610615 0x30b41fd843a814f 0x208a075c1ef0d0a 0x1adc2ae851b1456) (w 0x226c2da8926820b 0x2082082c105021b 0x47649287fd09be 0xc7c20588cf044d)) (q (w 0x28c0b981050ac6 0x1ca431d86b70cd2 0x194422d8a970616 0x6240bd81db023a) (w 0x1b412c873f014e 0x59c135815b02a2 0x222442b80d30016 0x1374115410584e2))) (q (q (w 0x29c0bd81db020a 0x56c03682590e7e 0x9ac444885701a6 0x18ec328810d04e2) (w 0x6240bd81db023a 0x1b412c873f014e 0x215c069815b02a2 0x9c40b3826b1112)) (q (w 0xe4c46741058016 0x414340868501d6 0x29c0c481f30146 0x1cfc54b815b02a2) (w 0x11d4334885702c6 0x59c03688890016 0x3ae135825904e2 0x24b440284df1051)))) (q (q (q (w 0x13142aa8470820b 0x38c2094c399021b 0x4740828089021a 0x5cc0c4817b16da) (w 0x21b4044410d8dfa 0x59c07586fd008e 0xfd42ae413d8016 0x5b637e8905029b)) (q (w 0x4746b8804b08cd 0x1764001816d0252 0x58c0b987dd02df 0x9ac00581670d66) (w 0x63609e81db04e2 0x237439a850f020a 0x1b4444800b021a 0x9ac359827102ce))) (q (q (w 0x2edc6b7419b81d6 0x56c08641a58576 0x34c0ad819a821b 0x54444480eb034a) (w 0x24741ee88548337 0x35f43e541a58b26 0x1314140889b038f 0x17dc0d28be50986)) (q (w 0x206a0d2c1db0096 0x6420e8c9050a36 0xe620d2c009034a 0x54434811d098a) (w 0x4140c681d1034a 0x56c092813d03ae 0x198439d872701a6 0x76405381630cbe))))) (q (q (q (q (w 0x59c03680b91112 0x964359800b04e2 0x66c075826b04b6 0x434069401582a2) (w 0x2c00a81890a06 0x1acc13881671112 0x560a880eb04d6 0x225c0d38e6911dd)) (q (w 0x11d4344803b0c02 0x34c1fb83df0016 0x8b2053c0150016 0x3ae496880509ba) (w 0x2db435981290239 0x5cc04480471146 0x29c07586fd04e2 0x207a044c00b002a))) (q (q (w 0x5ba086c89b1632 0x58c1ef87dd0a32 0x76c35985d90006 0x3ac044886d04d6) (w 0x9c40b9800b014e 0x225a044c15b002a 0x2c6440d40a78516 0x5440b3808881d7)) (q (w 0x207c49d889a8113 0x2f7458c8be0823b 0x225a092c00317b6 0x3ae09283df01d6) (w 0x4a635986e90ab9 0x11d408e8d4d02da 0xf7c005815102b6 0x33e43fa413d802a)))) (q (q (q (w 0x1bf42ae84dd19b6 0x11d41ef811d1a9a 0x540b1815102b6 0x4840ec411d8016) (w 0x6242dc8bed01fa 0x494001811110da 0x11d408e84590956 0x9c405c88890016)) (q (w 0x9640a88089002a 0x13c401b88ee81fb 0x131423a86890076 0xfdc3a28713167e) (w 0x5cc03680fd01a6 0x2c0b1808904e2 0x11c3a3403784d6 0x16e45a58bec81fb))) (q (q (w 0x9ac03c813d0006 0x2e4444800b10da 0xdc014810f02c6 0x3f4075407984e2) (w 0x2c0a8801500f2 0xdc08782710052 0xd44030839080f3 0xa403c80d30e8a)) (q (w 0x1b4138800b006e 0x43449840298112 0x129c09440378016 0x353466380a71146) (w 0x540148151006e 0xf7a03cc00b08ea 0xdc03c88a9105a 0x1e600a81510016)))))))) (q (q (q (q (q (q (q (w 0xd4443e82770ef1 0x96417a875910a6 0x8e41ac830b0d66 0x1e406983f70e8a) (w 0x2c23a802902a2 0x22400a827100da 0x643d7401582ce 0x16e45178bde8053)) (q (w 0x23ac273802880f3 0x1e40c1883b11f6 0x2c23a80030b72 0x3e400a82b7020e) (w 0x12ac00a81510606 0x1164005847502ce 0x1a1c700843a8053 0x58c54b865915d2))) (q (q (w 0x237407c85b91736 0xadc00580290006 0xa60b38015055a 0x151c06382f30005) (w 0x1e615682b70016 0x76c044c5d90005 0xdfc17b846900f2 0x19d438340798016)) (q (w 0x182c37b89a510ca 0x243434085510a8e 0xa5c07c86591b4e 0x11d408380d30572) (w 0x16e40b581510016 0xc54b82b711ba 0x1164360802900f2 0x41c06982ad0016)))) (q (q (q (w 0x5b2014c167002a 0x143c700843b0096 0x369c4868ae90d0e 0x3e446e81630cb2) (w 0x41c06982b70572 0x2a5c0148167002a 0x5b203cc015055a 0x10ec25c839b0fee)) (q (w 0x143c70080b10aa2 0xb8403d40a7985a 0x29c34286390b1a 0x58c32c8da7185a) (w 0x2c23a80f911ba 0x41c06982b70572 0x1e40148167002a 0x541568a9702a2))) (q (q (w 0x24140e8867a80f3 0x41c06982b90016 0x336c29987e480f7 0x29e3ee855d09ba) (w 0x16ac3e184dd1af9 0x41405387dd0a36 0x76c08380d30572 0x5440b1807b008e)) (q (w 0x59c00a802900f2 0xba42ae40298016 0x16ac49d87ec808f 0x34c15c817109ba) (w 0x3534023800b020e 0x34c15c800b08ea 0x41c0698037020e 0x540b381510052))))) (q (q (q (q (w 0x2a00ac015060e 0x3445a285c70006 0xa014c1db002a 0xde0ed800b0b96) (w 0x9dc06984df05c5 0x27644828897008f 0xbdc0148469006e 0x59c00a80d10016)) (q (w 0x7440a6402986fe 0x2c23a8905059a 0x5440b380d10192 0x30ca01bc029002a) (w 0x28c57b820b1632 0xdc1fb80050006 0x17bc514826702a2 0x32400582f708d2))) (q (q (w 0x59c2ce801501a2 0xa42a3807706fe 0x1e62e18002806f 0x225a03dc0370016) (w 0x15d425780250332 0xfd406986bf0b76 0x241448582cd120e 0x151c01b807b13b2)) (q (w 0x32423a8029035a 0x59c005801501a2 0x319c30680d28053 0x160c0ee860b121e) (w 0x17c40b9826702f6 0x2ca40ed819500c2 0x16742ba86b91c5e 0xa44f385c90016)))) (q (q (q (w 0x540688837112e 0x264410e8d60806f 0x319c5db830b0c16 0x241406981070e76) (w 0xa44f385c902ce 0x6c400a80d1120e 0x59c48289d9006e 0x5401489e701a2)) (q (w 0x14640b186ea806f 0xa44f380371226 0x59c00a80d1120a 0x60c51440378016) (w 0xac4b68bed00c2 0x2c3d780030b72 0x167400a80bd019a 0xc2e480370052))) (q (q (w 0x24ca014c00b006e 0x28a40e281830346 0xde03080290492 0xdc01583c317bd) (w 0x174c2ed801903b6 0x2f406880cd06fe 0x1fea00cc5b9002a 0x32405686ef15e2)) (q (w 0x25422183f7002a 0x1840ed40378016 0x206c23787d480c3 0xbdc0a88163144a) (w 0x5406880370016 0x6c4482407b8cd2 0x643f380d302ce 0x34400589d913ce)))))) (q (q (q (q (q (w 0x241200cc037002a 0x27d400c883f008e 0x20dc484889700f6 0x344005803713b2) (w 0x1c3a005c029002a 0x12c44a401597e2 0xa9c26e86708033 0x22940ba88a68053)) (q (w 0x1f2c44a8d71183a 0x143c4dd889b0fda 0x26046ab8dbb0022 0x224c07b86e10c0a) (w 0x11e67c8894806f 0x7340c980531669 0x20c402740538016 0x108c01e85ef09da))) (q (q (w 0x26ac0ca81a90dba 0x1b0c45380530dea 0x56c3f6889f0222 0x12340258af706fe) (w 0x2c29080471376 0x54440881630f96 0x224c07b81671136 0x59c01b88a90372)) (q (w 0x16940dc815b02c6 0x2a01bc1b91126 0x11e01b803d84f6 0xc32027c1c303b5) (w 0x15aa029c4a10c32 0x1ee2a486c70d52 0x1a7a01ec03d1135 0xdac2268de30142)))) (q (q (q (w 0x28e0ab87968143 0x2bf2052c7430149 0xc8c44c40a78de2 0x150c2a483888163) (w 0x3ae2278a84818f 0x182c5ac81590f95 0x2c162888f0e02 0x37ba07cc5570cd2)) (q (w 0x17bc0ed40fd8e7a 0x41e21b8424820b 0x48a086c4a10eb9 0x16ec23f410f8df6) (w 0x48637085f2823b 0x972091c6df0ba1 0x15242ad41258dc2 0x2ee25380ba8253))) (q (q (w 0x134a09ec6c11999 0x1bc4157414d8096 0x5b6252859e82af 0x11f20b7c6e10fe5) (w 0x1ae40af41838c92 0x62636c821082bf 0x8a204ec6cb0139 0x8fc0ed418d8e1a)) (q (w 0x5f60be81da8327 0x76a0bdc17b03b5 0x9240ed41958462 0x6962f581da8337) (w 0x76a0d3c5e103b5 0x17940ed41b18bda 0x70e2f381da8373 0x76a0e8c24b03b5))))) (q (q (q (q (w 0x8cc0ed41d7846a 0x1c603881da83bb 0x76a03bc07703b5 0x1a40ed406b80d6) (w 0x19603281da80d3 0x76a0c0c18103b5 0x6840ed419f833e 0x68e0d181da8343)) (q (w 0x76a0bfc17f03b5 0x1bc0ed4185830a 0x6ce0d981da80df 0x76a0dac1b503b5) (w 0x6f40ed41bf837e 0x7160e281da837b 0x6a20e0c1c103b5 0x6b40c841a9835a))) (q (q (w 0x9635f80248323 0x6b6005827f0f75 0x165a0edc4c91831 0x1dc1d141e9801e) (w 0x1ebc082820b8942 0x84618c82b5062e 0x6b6449827b0359 0x22dc457804b1161)) (q (w 0x194418c85ac842b 0x6e43df831d056a 0x8663df86df056a 0x117a113c437085d) (w 0x75c0ec42298b0e 0x4141d2422b8326 0x11344a1422d80ee 0x247c2eb88f08463)))) (q (q (q (w 0xbb418d86250b82 0x1abc2288593150e 0x8ce2dc834108d6 0x175c48c8083123d) (w 0x8cc25188f10b92 0x13cc1a082310756 0x8c627483888107 0x6b2023c061008d)) (q (w 0x93c1fe857f1a36 0x1b8c53785df0af2 0xffc06a423386d2 0x350c277811e81ab) (w 0x6b208fc65d01aa 0x16c2077c0f301de 0x5a2079c36d0346 0x26211ac11100e2))) (q (q (w 0x7141d3809107b6 0x10cc1d5810503a2 0x88204cc1690123 0x1acc02c423783a2) (w 0x9c413480cd01fe 0x35fc6ab4059805a 0x15e40c28ac08473 0x325c0de4185834e)) (q (w 0x348401781ef0612 0xd8c4dd84850222 0x115435586e1090e 0x242268046805f) (w 0xcdc2f4832c808f 0x9061a3880a847f 0x9c2121c0cd104d 0x26ea124c0cd0302))))))) (q (q (q (q (q (q (w 0x113411c424b88aa 0x96c007826c8473 0x2c04027424f908e 0x64c11042558442) (w 0x9ec00588b48327 0x99e44d825d84fe 0x153a034c069046d 0x1b84095426b87f2)) (q (w 0x20941e887e08257 0x1bc431480a70e1e 0x9de3f8857a814f 0xa2e314812b18cd) (w 0x36c0cd817d0381 0x3ca06dc06f020a 0x882079c1050ca2 0x67c02181d902f6))) (q (q (w 0x195c04286868087 0x6e40d081e682fb 0x150c1dc897c8383 0x5560aa81570f46) (w 0xfa091c1230d91 0xfe17884bf0522 0x2b341e38dc90359 0x4c0d6415788aa)) (q (w 0x13ac006c00d0022 0x14e45f4401189f2 0x79e0b388b68027 0x1bc40b38157007d) (w 0x101c2a28085042e 0x50c29d85f90022 0x6c15f849d16ca 0x10d461f401b848e)))) (q (q (q (w 0x1a1470d822a810b 0xb43dd41578cfe 0x210404242178492 0x21624f816f01fa) (w 0x166a07ec42b0f69 0x3882148c1a5001e 0xa56370853b0a52 0xdac4628cab04a9)) (q (w 0x1274082822d00ee 0xde214ec4fb086e 0xa9e32886151512 0xd2c39884010529) (w 0xaa629d844d092e 0x22042368dcb0461 0x10e02181be8463 0x2a120dfc42b0019))) (q (q (w 0x2254156c8a508f2 0x7cc11042af9136 0x143444e41ed83da 0xe0407c800f098a) (w 0x225c45282af058a 0x2d24015889b112a 0x7ce3bd88b081f3 0x3e444a80eb1149)) (q (w 0xc44c40eb9136 0x87c1d440f9912e 0xade13d80ea843f 0x18b215cc8d90e55) (w 0x9fc07542bb82f6 0x3c21f88b6857f 0x1fbc38a83810c16 0x158c26284d70626))))) (q (q (q (q (w 0x34a163c41b0de2 0x106c45c82c7189e 0xafc45888af117e 0x3ae075825d056e) (w 0x1aac6ce8d470915 0xade370872f0e62 0x2f2c35a82b304ed 0x342a18453110a)) (q (w 0x1d439b8843014e 0x88213bc6e10de2 0x69400781d100e2 0x158c20e889d0f96) (w 0x9dc06984d51106 0x225414180030262 0x1da208bc11701d6 0x3c47d8271063e))) (q (q (w 0x9fc08b42bf834a 0x88403581ac822f 0x18b415881d70086 0x3c04781a50192) (w 0x45e08b81408563 0x7cc0758d2f04ed 0x45c45788b90b92 0xb3608b8d2e858f)) (q (w 0x2b438d843111a9 0x3c15882bf0fde 0xb3444188b7034a 0x230445788b101d6) (w 0x3ae4198117058e 0x17e43308153007d 0x1ce437883c1048e 0x3c07f82dc807f)))) (q (q (q (w 0x17e401f8401075a 0x14ec24f80d30782 0x3ac04a8131007f 0x235c3384117994e) (w 0x2b4007831f1072 0x138c46a889d14a2 0x227c5d687ed15de 0x57413f86fd114a)) (q (w 0x45e0758117194e 0xc7c30588390b31 0x23545288671015a 0x22dc3f7800f09c6) (w 0x22fc01f81e302ba 0x14a4007805c848f 0x9240f181ad116e 0x22fc27d849f007e))) (q (q (w 0x45c27a8247052e 0x225201fcca701d6 0xfc457805d84fe 0x2a2c008403f8376) (w 0x9dc0694117832e 0x9de141803f048f 0x1bf43f68bad11a9 0x1acc40b80ad04fe)) (q (w 0x57415b80fd052a 0xa0c01f873d093e 0x9dc37e80eb0a76 0x9dc04a813084ef) (w 0x65a13bc89701d6 0x1cf408b41978022 0x9da08bc6e10a76 0xaec08d427784fe)))))) (q (q (q (q (q (w 0x11041488ad68237 0xa541eb83dd04f6 0x45c0ae80fd0a16 0x5bc04284c5111e) (w 0x1aec01f873d093e 0x22c407584f50a76 0xab444d403f84ee 0x9ec44a803f02b6)) (q (w 0x1932042c03f0016 0x363c44e40b5816a 0xc2c4538b53176e 0x3ae39f815b0016) (w 0x11e4075812b04c1 0x2140cd815b0016 0x9ec44d8895007e 0x1fb2042c03f0016))) (q (q (w 0x9ec0ad800b016a 0x216042803f0016 0x1e0c0428167007d 0x3e2042c03f0016) (w 0x3ae042802b04f6 0x19a40b081ff0005 0x21401f82f701d6 0xfe01f800b0f06)) (q (w 0x6a042c4111a7d 0x81c412401b8e72 0x3c1108059009e 0x3ae25080770362) (w 0x30412480450359 0x398207ec0c9058a 0x19043368c5f16f6 0x1e6c3c988450c76)))) (q (q (q (w 0x53c4088c270f32 0x35f42b1850f0f96 0x3f43f684791572 0x3ac44e8575190a) (w 0x1284054889b1806 0xc45086e106fe 0x150c1c440eb8de2 0x329c075803e822f)) (q (w 0x232a075cca701a6 0xec446a86710046 0x5645d687ed169a 0x158c1f484210f96) (w 0x1bf444d844f0aba 0x227c01f80eb06fe 0x91c45240238136 0x6b204dc023194e))) (q (q (w 0x3dc07882550302 0x3245d6880081d7 0x12840758111015a 0x226c22786fd00ee) (w 0x5ec0c940ad8dfa 0x229408280ac8257 0x8c653803f0136 0x19c1254023911e)) (q (w 0x43407a854d1306 0x8a033c4a10dc2 0x83c0de409b84fe 0x5cc02c88250406) (w 0x18ec3358c5f1b22 0x158c2878793108a 0x309c26b8ab90f36 0x15d43f78c03190a))))) (q (q (q (q (w 0x19c45b80fd1026 0xdfc30480770942 0x22ec35d86e10006 0x16646086f11172) (w 0x162056c32b1965 0x16645a86d10152 0x117438180b70661 0x63c34a85750ed6)) (q (w 0x12bc62e876d108a 0x1e343c981590fde 0x1e6c28787cd0f12 0x2146be88e50eaa) (w 0x204c601855d184e 0x1b841bf84a100ce 0x16426a88b91176 0x1aec36880a90006))) (q (q (w 0x2642494059916a 0x19c08886050192 0x41403b84a101d6 0x8c04d8059117e) (w 0x7ca011cca7007e 0xc01180598262 0x6e00d803e8047 0x5745d68c990fd9)) (q (w 0x3c4ff8254810b 0xdf204cc0770362 0x166c2ca831f0d62 0x27440d6409b8c16) (w 0x2de27d80cd01fe 0x6ac0fa82510379 0x9241c783e7006a 0x15bc10881450302)))) (q (q (q (w 0x4443d880f701d6 0x5740b280b70b66 0x1b841bf807709f6 0x6c01f849d0a76) (w 0x6e0118669194e 0xfc13f829d1149 0x2dc14e88be816f 0x164011801b007e)) (q (w 0x29041d0401b8006 0x3ac08840238036 0x16e403b84a10192 0x166653803f0036) (w 0x10e4048869f0459 0x19c075860502d2 0x16e402c80770942 0x329c01f80230036))) (q (q (w 0x1354556876a8047 0xa7404c82f280b3 0x8c01f801b194e 0x294418f813a8047) (w 0x6a048c2a500cf 0x16f448b40999482 0x329c1588834816f 0x2da075c0990036)) (q (w 0x2de002852d029a 0x964134829700cd 0x99c11083f50456 0x16e400785dd00ee) (w 0x26407580b7106a 0x8c00d8ca7007e 0xc5414982688133 0x2544024822b028e))))))))) (q (q (q (q (q (q (q (q (w 0x4ac0278221009a 0x204c03b82551c72 0x135400789651a92 0x22d446081270742) (w 0xfc04c879f1166 0x8c00d85b9194e 0x26627180668093 0x18d42de80fb122d)) (q (w 0x6c0118049012a 0x22c200dc1bb194e 0x14412a402384fe 0x84c0e24049809e) (w 0x2edc332872d032a 0x26ea028c73b0de2 0xe9419f802f0e92 0x1574205850f074e))) (q (q (w 0x14425083f50ac6 0xfc03b81b10dc2 0x6c0ad803d0036 0x1fe416d87d6805f) (w 0x146133815b02c6 0xdfc2118079005e 0xbe1a4801b007e 0x1cec61d850f14f5)) (q (w 0x29fc45384410aba 0x1fb444d8479016a 0x6c0ad84a104f6 0xbcc0018051007e) (w 0xfc1bf8423005e 0xbe00d81670036 0x2a028c2970135 0x2c3c1801b005e)))) (q (q (q (w 0x150c392402f8036 0x5ac11f817f001a 0x1b8439f81050336 0x102c3dc82288137) (w 0x26c57b889d0ac6 0x8845a9847902e6 0x226c03b815b0942 0x1cfc0cd803f020a)) (q (w 0x9ec35e801b005e 0x2d4c0c5813e8137 0x113c03b815b0442 0xfdc002827b1136) (w 0x19a417b809b02c2 0xbc0cd803f020a 0x1e0c00d81670036 0x14a002c01b0016))) (q (q (w 0x70c03b820b067e 0x6e27b81a306d2 0x350c0948a170711 0xda40e180770942) (w 0x1154020831a805f 0xda40ce8b650f0a 0x6ba01fc49d0ec6 0x12841f880531a86)) (q (w 0x1f6c07981b900ee 0x328c35783690ca2 0x1b1c21a800c8083 0x14ec6db86a9054e) (w 0x118a029c3770e7a 0x2a740ad8b5308f2 0xc2a04dcca70d76 0x2edc11e8e4f1856))))) (q (q (q (q (w 0x229c04d841b0e76 0x14452889505d6 0x181a04dc89b194e 0x9ec04d8ca7016a) (w 0x23a204dc005005e 0x16204dc09b07ee 0x99c0ad8b530316 0x26c37e8ca70d76)) (q (w 0x1ec006405984f6 0x1ee328873f0602 0x1564372850f0ad5 0x1ec2ee84d50dfe) (w 0x2ba4204840b0c16 0x6e401e85850d02 0x1640cd873f0ca2 0x59c65386bb000a))) (q (q (w 0x70c01f4059994e 0x6d40468218807f 0x92405c825902f6 0x3243f580c10702) (w 0xabc046c719058a 0x9c204dc059000a 0x3c2ca871b0e12 0x197c6e240b58af2)) (q (w 0x9640bd821903b2 0x3041c082490172 0x1c6416280c90fd6 0x26c15780b78dbe) (w 0xbc02c800501a6 0x220c44e409b800a 0x30644d88950173 0x1c6c1ec8e0904e1)))) (q (q (q (w 0x69c00785950b2e 0x1bf406080eb8af2 0x26e04d8059000a 0x165c305831f03f1) (w 0x3062bc800f0b2a 0x26e002802f0135 0x1cdc05383010019 0x96413640a780ea)) (q (w 0x3c0e0871b03b2 0x3f60dc85790796 0x10444d88950172 0x1b7c32880a7114e) (w 0x26e00280590136 0x1c6c53c81170999 0x69c00780b50d8e 0x96413440b58af2))) (q (q (w 0x45e13f809a8173 0x22bc3f7841b1c81 0x2340178117117e 0x974002805901a6) (w 0xfb4000408d8136 0x135c4f285591596 0x22dc54087ef0836 0x167413f88bf115e)) (q (w 0x2f7c11280a908ea 0x16405b802f016a 0x34c046825d000a 0x862000c09b00b2) (w 0x302046c06500de 0x4dc45b80b5834e 0xbc45740b789aa 0x1413f88bf016e)))))) (q (q (q (q (q (w 0x14c4000809b00b2 0x29c06940018136 0x22da017c6df0ca2 0x135445780b51106) (w 0x164017827f0082 0x600280010136 0x6e40eb81a10389 0x26c0008530805f)) (q (w 0x41fb81328003 0x2d45ec80f88083 0x7cc05a83ce8137 0x10426a809b04fe) (w 0x20cc0008059000a 0x29e5f080028137 0x29c4788883122d 0x1402c84d5016a))) (q (q (w 0x46c28786ce814f 0x13546a488111332 0x1dc095802f03b2 0x22640dc86510dbe) (w 0x402c8005014e 0x29e13f80410136 0x2de45780b502ed 0x143c28d89991025)) (q (w 0x76436f8651198e 0x6e403b812b005e 0x29c45981f3016e 0x164002804109aa) (w 0x6419809b0002 0x19440dc8ae900f5 0x2020c19b0e7e 0x65a000c0590016)))) (q (q (q (w 0x14ec36f8739129a 0x16400080d300f7 0xfc075409b800a 0x1402c800100f6) (w 0x223c5418084814f 0x1400080a700f6 0x3ac00240858136 0x2de13f88be814f)) (q (w 0x9fc45740c183c6 0x29c01f88fd0182 0xfc03d809b010a 0xfe0008059000a) (w 0xfc03dc13109e9 0x1ea01fc001012a 0xfc0dc8053012a 0x1640058001000a))) (q (q (w 0x86a002c7830003 0x684177808703ba 0x2c458403f8cbe 0x1ee000814080b3) (w 0x162042c3d91c11 0x6002800100f6 0x2e240004005850a 0x2e22000c0050016)) (q (w 0x2bec22b40058016 0xd143954059827a 0x1ee3568259164e 0x223a043c82b0e35) (w 0x2c45b409b8016 0x1ce21c8072814f 0x34438580450c41 0x3412022c49b0b9a))))) (q (q (q (q (w 0x1fdc060cd9501e2 0x143c262848f1862 0x225420d8d710ac6 0x126c22688a51136) (w 0x45c13d8044822f 0x45e00086e10e9e 0x143c2478c310181 0x1b842b18d71098a)) (q (w 0x106c000849b089a 0x3043d485cc8183 0x229444d88950836 0xae2060c27b0002) (w 0x12d461884011956 0xf5c12780c70712 0x30440585cd01a2 0x11343708125022e))) (q (q (w 0x12d2060c0010936 0x1b846f180c70142 0x9ec40540a18936 0xcd44058b49066a) (w 0x2843a781210712 0x30600080c10cba 0x26ec15a8065073d 0x11ac23b88e703a6)) (q (w 0xcd424c844d10f6 0x13b400640c78712 0x5d403a81c9022f 0x4e431040758dc2) (w 0x49461883d70a12 0x126c40585cd01a2 0xe0a090c44d0dc2 0x227c44a8bad04be)))) (q (q (q (w 0xac0c3827f114a 0x131406986b70ebe 0x344571831f08da 0x4960008497089a) (w 0x13ec0d68241116d 0xc7c09288bf0aee 0x3442368ae3098a 0xd3c1de8ca701a6)) (q (w 0xa54294834b0802 0x113437080c1092e 0xdea092c02b0002 0x424d84b5008e) (w 0x7ba094c1250dc2 0xb9c553831f0fa6 0x12d4023834f0802 0x229444d88950936))) (q (q (w 0x4094827b0dc2 0x4940b3802b024a 0x982092c1250016 0x4a600081250142) (w 0x56c54180290fd9 0x30413d80010096 0x4940948001004e 0x49400080270a2a)) (q (w 0x1bdc2bd80ca8053 0x21ec063804b1376 0x1974050848b0052 0x1b8409280270932) (w 0x3652014c001089a 0x126c3a98dd50f46 0x1cec09140a1889a 0x1fb40c587168183))))))) (q (q (q (q (q (q (w 0x1af413d88a71506 0x1d4c0ad81850182 0x1454000849b0052 0xa7c44e40c1994e) (w 0x9ec453888f1506 0xe242748473063e 0x1d4c1a180cf030a 0x100c294816702da)) (q (w 0x304014844d092e 0x27c68240c78002 0x2f7c04181850712 0x125c2948403018e) (w 0x31b422684750182 0x21da041c0010052 0x126c3a9807b0302 0x2843a786e11b7e))) (q (q (w 0x2c00080830052 0x100c118407b8106 0x1b8424b85290696 0xa4041807b089a) (w 0x30c34f40298002 0x126406a811f1376 0x30745ad407b8cba 0x56c13088950fda)) (q (w 0x9ec000802900ea 0x36c07889ba8107 0x1264637848b1cbe 0x1c9401e81cd0106) (w 0xa422686e1194e 0x104653403d8002 0x32fa01ec03d0052 0x1ec1c6825b0512)))) (q (q (q (w 0x122c2bd89bb1102 0x1264025887b1862 0x48403a844d0dc2 0x401e802900ea) (w 0x17fc034816880f7 0x93c00681ad1956 0x202c0688dd51b96 0x6e4226849b0b4a)) (q (w 0x463680290082 0x201ec03d00f6 0x12fa01ec03d1b7e 0x9ac0d2863302ce) (w 0x1cac37c822b02fa 0xaa432b88410286 0x9c03a844d052a 0x1b841a58497072a))) (q (q (w 0x6e402940418e7a 0x4014803d0082 0xa201ec2850053 0xa0404d40419712) (w 0xf402082f70052 0x1e8c0aa80148053 0x229c39d828b0de2 0xa0c13d849b111e)) (q (w 0x150c0068001089a 0x6b200ac0290a92 0x13f42e6403d819e 0xa42a48543001a) (w 0x5600a80d30002 0x226c287815b0d9d 0x329c00a80290a76 0x3446e5401584f6))))) (q (q (q (q (w 0x54020c44d0936 0xa42a48543001a 0x1dc19740158002 0xaac4894029820a) (w 0x382029c957150a 0x3422034c28304f6 0x9ec1114075802a 0x1fba03ac0750a42)) (q (w 0xa0c20e87c102c6 0x1a403a85611572 0x206c0a88b1480eb 0x1ee00a89130a42) (w 0x1f5414181631161 0x1d403d8561083a 0xa0c0a888ae80eb 0x1fd455c85211032))) (q (q (w 0x1a403a88ef1202 0x544544069802a 0x1ee356871480eb 0x6a2041c1a70b29) (w 0x4c006409f840e 0x2863a185230c06 0x30645a84d51181 0x94c48940c39162)) (q (w 0x13fc277800c818f 0x33e199800c8197 0x6c419b87a11005 0x36e1a7853c81ab) (w 0x128421383630459 0x39406f875681c3 0x39624f8df481bf 0x36ea08fc4f30019)))) (q (q (q (w 0x20a090c3b301ee 0x2fc01e40838af2 0x149408a8e46807b 0x2dc413989d4817f) (w 0x6b2091c63d0db2 0x6b2032c06f00ca 0x145c104406f8fd2 0x132424141258a22)) (q (w 0x1d603a88988253 0x4de4a380151231 0x16bc2d8835f1485 0x230c00a88b28277) (w 0x4fe21a81be827b 0x1e62058c0b1114d 0x136c6108ceb0ae6 0xe0c1e486708287))) (q (q (w 0x45a0a2c41309b2 0x41c217411789fa 0x53600084ac828f 0x288a0aac8db115d) (w 0x1a2451380950076 0x23c400a890082c7 0x5b6000891282d7 0x152c50d84e9023d)) (q (w 0x10f208fc1050096 0x1b8c16a823308aa 0xa0c6c4416f893a 0x6e403b822682eb) (w 0x1dc0e1814682ef 0x5d413341478ec6 0x22c413a88ae82eb 0x25cc409417d939a)))))) (q (q (q (q (q (w 0x61600088a882ff 0x128407a810d019d 0x1fb426f8810819f 0x99a086c15b02a2) (w 0x329c13d810d02ce 0x9ec44c827b0162 0x113405d8036821b 0x20442908ab9112e)) (q (w 0x1dc0ad81510fda 0x9ec4548ca70942 0x11b201bc10d002a 0x54401e88110202) (w 0x1a424d844d008e 0x9ec4548ca7006e 0x9ec0ba810d002a 0xb840904037850a))) (q (q (w 0x12c068800f049e 0xdc120844d0936 0x173408b8005007b 0x3ea023c03701a6) (w 0xdc02380d30076 0x7840a18780808f 0x106c31e81fd0896 0x6b42598e0a80d3)) (q (w 0x904170808f001a 0x34401e849b0b9a 0x2ee01b80fa807b 0x10401b800f0079) (w 0x7c4165403d806e 0x43601b81a50562 0x1840de804d0221 0xb2c1a381eb035a)))) (q (q (q (w 0x57404787ff04b2 0x129413888df04da 0x3c02386fd01a2 0x20ac2ca4121806e) (w 0x46601b811882a3 0x165a0adc0370015 0x1bf40d38083010a 0x21601b800f008e)) (q (w 0x5141c380570f55 0xd540c485c5000e 0x15e094841b0152 0x2fe22484d1017d) (w 0x22ec45f80571171 0x2c13f802b042a 0xa5c0868085006e 0x9c441c826704b2))) (q (q (w 0xf409080fb04da 0x2c0258b89001e 0x1bf422c857d01a2 0x9b2025c037008e) (w 0x15e01b825b018a 0x17140a2801d0f55 0x6240948355070e 0x2294175889f0836)) (q (w 0xa5c08688a1010a 0x9c441c826704b2 0x344005812110ee 0x11c37e84590afa) (w 0x2a401b837f001e 0x1401e80bb0032 0x10a00cc0370096 0x14453e401d83ae))))) (q (q (q (q (w 0x6b2023c067007b 0xc40eb8043017a 0x20ac41c88250566 0x3c3118dd90522) (w 0x5a2018c037034a 0x3402f822b021e 0x2594024822104aa 0x3c070801b00ee)) (q (w 0x128401b82b1034a 0x23bc5d880668087 0x2aec24a404b8032 0x964136871b0d5e) (w 0x3dc11080490456 0x1a8c07e867500c2 0x141c02181a5001e 0x642ab82f70562))) (q (q (w 0x1ac12a4051806e 0x244404405f835a 0x14402f40679226 0x141c02186a301fa) (w 0x3c00c82b1011e 0xdc2ab82f7034a 0xdc05d803101a6 0x21604b869880a3)) (q (w 0x88407b83a5091a 0x1dc06a805f0092 0x3c047801b0362 0x762048c4a1006e) (w 0x203c0cf88250172 0xdc0308221009e 0x13c0d08824812f 0x6b402f806b0492)))) (q (q (q (w 0x25e01b808f012e 0x308426d841b0b1d 0x225445280e70c7a 0x9fc23c889f0fda) (w 0x2e605480190afa 0x6405c805302d5 0x24404b85b9034e 0x2ec00780d30702)) (q (w 0x155c17b80510e9a 0x285c0424053806e 0x13c02485a9074a 0x6c403b805f0442) (w 0xdc007808f0036 0xdc023401b8942 0x21613f8074808f 0x19d4015810b008e))) (q (q (w 0x18b433a804b0032 0x884027821d033e 0x3c047805f00c2 0xdc00c86fd01d6) (w 0x2cac13f844e808f 0x1a541a9404b8dfa 0x1c0c3388d41079a 0x4dc4ab805918b6)) (q (w 0x12c48980c702d6 0x20e413881fb052e 0x2a400c80c90c5a 0xdc6ac86b70dfa) (w 0x2cac13f8bac8097 0x12c33a80850dfa 0x3ac02385b90032 0x3c00c80530dfa)))))))) (q (q (q (q (q (q (w 0x155c05d80510036 0x2e2400c8001006e 0x141c021404785ee 0xdc00c800b0562) (w 0x6412686088087 0x155c0218037001e 0x30c01e82c28087 0x1b9c2ab80191162)) (q (w 0x8dc3e6403d806e 0x1fbc02f8c1d00c2 0x2c158808f115e 0x69400786a301fa) (w 0xdc06980370032 0xacc00e805e8097 0x3764415808f104a 0x10c35180fd0096))) (q (q (w 0xdc0d2800f0032 0xdc005813c803b 0xa0400e80ba8087 0x22ca00ec0370136) (w 0x2752025c0370016 0x22e43398069003e 0x34c06180eb0dce 0x175c20d88bb0aae)) (q (w 0xdc4578019117e 0x1fbc03488b880a3 0x14404b8381034e 0x3c00d88af0bae) (w 0x356404d85570152 0x2c45f88bb0002 0x1d3414080370032 0x10c04d85570016)))) (q (q (q (w 0x12c00e80190002 0x1b3a00dc037008e 0x19c00ec519139a 0xac401880d307ea) (w 0x64000800f034a 0x11e14380370036 0x14600c83f70281 0x257c31681a1009d)) (q (w 0x3e400e81b100ee 0x6402889cd096e 0x7601b800f08ea 0x34c03c80b5128d) (w 0x534489895704c6 0x640008475003a 0x6c0238287006e 0x7ac0f68150803b))) (q (q (w 0x11e01b800f0442 0x16e43cf800f0079 0x4461847503e6 0x6400588b107ee) (w 0xc7c188403d806e 0x172c3c38a7d1172 0x446181f3007a 0x22c406083f70886)) (q (w 0x11d4005879f0aae 0x1e9201ec0370032 0x1dc0f48595008e 0xe840448579001e) (w 0x16e40be803d117e 0x1e7c0f988c307ee 0x423a800b1162 0x26c00d80370032))))) (q (q (q (q (w 0x9c200dc037003a 0x7601b8019010e 0xdc00c800b0045 0x8e01b82688017) (w 0x9ba01ec03704d9 0xdc1384047806e 0x14e01b80d680a3 0x33202cc0370179)) (q (w 0xdc06c4067806e 0x1e601b825a80d3 0x962043c03702f1 0xdc1594089806e) (w 0x2d601b82c48123 0x27a205cc0370fed 0xdc16040bd806e 0x31601b880a8183))) (q (q (w 0x2092063c037102d 0xdc3b040cd806e 0x35e01b85b281ab 0x21c206cc03710a1) (w 0xdc05540f9806e 0x3ee01b88788157 0x21ea085c0370eb5 0xdc2e6410d806e)) (q (w 0x48601b838c821f 0xe6209bc0371105 0xdc444413d806e 0x53601b862c828b) (w 0xe020a8c0370d45 0xdc304416b806e 0x5e601b88a282eb 0x1ba20bec0370c25)))) (q (q (q (w 0xdc4684187806e 0x7e01b801e8313 0x1882081c0370205 0xdc069418b806e) (w 0x63e01b828e81a7 0x12a20c9c0370e09 0xdc43a4195806e 0x66e01b84c0832f)) (q (w 0x3220cec0370eed 0xdc06840c9806e 0x9601b802481a3 0x1faa0d5c03705b9) (w 0xdc0c641af806e 0x3e01b800e831b 0x1b2016c0370059 0xdc0c0406d806e))) (q (q (w 0x5ee01b817a8303 0xac2047c037011d 0xdc12441b5806e 0x46e01b811a837b) (w 0x85a095c0370255 0xdc12141bf806e 0x3ae01b80ea8383 0x26a053c037014d)) (q (w 0xdc002409b806e 0x3f601b80fc800b 0x102022c0370089 0x27fc02f4037806e) (w 0x106007808f0362 0xc4496827f0c61 0x6c600280d30036 0x26600780990ff5)))))) (q (q (q (w 0x54438d86af0acd 0x13402480190082 0x23c02f8061009e 0x25405d404d801e) (w 0xf414b8099009a 0x88411580890046 0x6d4047805f00c2 0x694007859d0036)) (q (w 0x22d2011c00b0362 0x56c011801b04fa 0x2da011c023171a 0x8e011804d82b6) (w 0x3f2027c01b04b9 0xeec3718b8d0032 0x56c011827f1172 0x13c04a80bb009e))) (w 0x1c2400e400b8016 0x3c04181a7012e 0x3b 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2089172),(1,6980034645),(2,41),(3,257522661221307970811783872528),(5,132506519994423),(6,14631420108),(7,15369281576),(8,139103322218702),(9,77380144799410672119767247),(10,2089175),(12,1876181),(13,1876065),(14,1139537714687311912),(15,38388006873149258003234844),(18,20771479608899247279347149340200468509),(19,123709488275657),(20,8892303538159263227944),(21,131956832010345),(22,1540243),(23,1085494515534463016),(24,139104396025896),(27,14430150861),(28,454910296507867143),(29,16980287575),(30,11946721428),(31,9408879905323732836392),(32,8486533721930549764136),(33,8456421440),(34,1157564208965673173),(35,103366039732372),(36,8560325187527941095464),(37,14362001472),(38,16107044919),(39,15369764919),(40,12617810068),(41,14295474325),(43,14295531667),(44,1220755),(45,117112150016204),(46,13422362689),(48,9195020328),(50,110510717607976),(51,1220741),(52,14295408773),(53,9195003944),(54,16845865108),(55,68916741670850387210453124),(56,9731907624),(57,8892375605649576894609),(58,8456421430),(59,13490004008),(60,1466515),(61,1139540462862303411),(62,2576128491666883062675690609803295),(64,4422080338314117699579800034803847),(66,8456421441),(67,1315075283132653572),(68,1532083),(69,172883050861813886856789872507386627129375),(70,8523301065852458090536),(71,1343635),(72,16980091067),(73,1157557610485874752),(74,15100207189),(77,524342),(78,38388006967747942472499229),(79,126455716831273),(80,76473450434700800018809047),(81,4686022498755535437871),(82,1139543211977056444),(83,15301640256),(84,67),(85,14429667475),(86,35063018201414797586243661),(87,2576168112700791985352942507532332),(88,14362312758),(90,16980091037),(91,131954281152567),(92,120960776315090),(93,15369683030),(94,9999908918),(95,562999987039100957),(96,12685000861),(97,9298167936027263213632),(98,14430150852),(99,9298023809293376258196),(100,1286293),(101,121510330744989),(102,16980091054),(103,1108003719524982943),(104,1745045),(105,2064508),(106,6936444201607549853764),(107,1148555906574942356),(108,117109935161501),(109,123709487833159),(110,83019436843090),(111,14647012062339440762884),(112,1085485721589456936),(113,8744279165676485885988),(114,123709488226439),(115,572010485164662857),(117,76171182113334440823947304),(118,19608405112586539048595151446905970692),(119,10671546500),(121,9408924972109150609448),(124,108314513014918),(125,8412688185643932762260),(128,121504558489631),(129,563005484463366173),(130,132506789158952),(131,123709689569481),(133,117108324352147),(134,118211795820677),(135,14765711573),(139,139103053717710),(140,7859029134062751219859),(141,1148513573162688552),(142,508963389520404559),(143,631425591254523737340808601640),(144,8117526774615044055174),(145,314474553079782138636380217399),(146,20937612818534211034152289405550272578),(147,1035953271506542656),(148,4612194978517702336585),(149,1085495065156059176),(152,14362001473),(153,14362869846),(155,563005485268770889),(157,334877398289169072139296025474582815776776),(158,666601471911698524),(159,132506252427473),(160,14227767361),(161,122408425186410817879818269),(162,16577429652),(163,1040455223410761768),(166,11678285981),(170,109957605818432),(171,5192893617573557348049497091539130),(173,193),(175,4686036001857030864941),(176,117655261069376),(177,139102582997056),(181,16979886237),(182,14228111444),(183,76775645023141756283838665),(184,69825498677335),(186,9335083936125504978984),(187,8892371098751414640680),(188,14295728306),(189,11611185192),(190,120960776315027),(191,58034269084655371267080247),(192,11074052136),(193,4685941425715099918383),(194,14228111414),(195,7969952822020266532957),(196,14295728275),(197,7969961830873016991878),(198,76473450466225446849208509),(199,16913186940),(200,1026915284114505769),(201,117110606168211),(202,123709353992393),(203,139103322169557),(204,4169432591651031146543),(205,15101288661),(206,4612154448320481894468),(207,96218475716648),(208,127005338427432),(209,127004801294376),(212,126455515504681),(213,8191327264457341829268),(214,9798992004),(215,16980000925),(217,91820295004200),(218,132506520363048),(219,53331616145439),(220,132506789404712),(221,14228652116),(222,12617556008),(223,864794491541258280),(224,15369388165),(225,128108608430120),(226,1044931881714384936),(227,648580475258634294),(229,1751958533056086060),(232,132503030603816),(234,1026930679089012800),(235,132503030849576),(236,12483674284),(237,68725987041311),(238,97318524297256),(239,563007134804353069),(243,125359425880128),(251,1135037413527748797),(260,20937612818534210775861838628795260994),(262,563009333828001883),(266,864746109674258496),(271,2292174755704676234238833057022001),(272,1044931881580167208),(278,8892303535410215698472),(282,554662426678370931947808653352),(284,609136020532996767301737037958),(285,132503634845841),(290,5192920853160968408155732638793927),(299,571990141984759834),(306,534854477731978015660810477628),(307,1835104),(326,3837377681477190885412),(333,563013732344012859),(337,563017030409134125),(350,116561118134313),(356,1139528366354661440),(360,139642339319839),(361,77380144848943670346776751),(373,131954817966134),(391,4686035998007800381469),(407,72846340893926240267346056),(413,534854479244714619094097002597),(434,1085494517682479270),(453,15301640257),(475,4280131071041754701829),(482,4612235521360111845453),(487,1080989267780247616),(496,8322211894),(507,8322211925),(522,4612140924325849178129),(524,1139528367697559607),(532,139103322161207),(549,69826370822199),(564,131948912115776),(572,954848889419833398),(573,4612194980717128065053),(582,999917878962077846),(605,117661972037686),(611,9445818460806795747517),(621,53331481927709),(623,563003285573984285),(626,1040453574143418566),(632,139103522553943),(665,508960090045538321),(692,1139548159779528892),(709,17046683713),(722,1040450275608510599),(750,138552828133500),(767,986407079945412756),(769,9445872500154771898583),(775,279807395833728110513388732462),(779,1130522268155822230),(781,1013427027905683604),(807,9445881521099398504638),(810,4686036009553343528991),(824,68726725247036),(841,2576175538225075449395465035399212),(910,38386083324817990516506040708009361556),(937,8855477608954795319428),(946,999917878962077875),(965,262471398990104467994314973190),(973,14610298737421724516418),(979,9408924972109151125670),(995,972894631259349149),(1034,463922444773285961),(1049,15033958496),(1063,572017632325591071),(1068,572019281996062765),(1091,572022030170824763),(1129,4612194980715517452305),(1142,995397782834741403),(1186,1753207),(1208,463922444504735766),(1237,64987179143083960426365063),(1239,977386677893398592),(1243,69827377872990),(1245,968384434159108228),(1253,119302649348150),(1254,4686035998007800373303),(1264,1139548159443697773),(1269,1153060608667254907),(1273,69827176415294),(1276,262470492037476332793191841836),(1284,118760477474949),(1288,564566552341255224669725327508),(1289,950316152532951113),(1294,67402300438974589299048468),(1297,123709285892160),(1299,117654187327552),(1311,572019281996005438),(1325,3984965149814021595204),(1337,68725651431484),(1338,10536615966),(1339,103908211408944),(1344,8412616123095850721344),(1345,1080989263283986486),(1346,62128917282889),(1358,1026930671908069430),(1364,4538421519069932724292),(1372,53332622876701),(1381,508962288800735305),(1384,1139529467276443805),(1389,508942496182009873),(1394,572025877991792671),(1403,126459138875446),(1407,68916151280401209981665300),(1410,572025877857533981),(1419,563007134804615245),(1420,572025877991710751),(1431,69827377741886),(1452,4169450606599229415441),(1459,574473094970082794893888102536),(1476,1572905),(1477,4686036008453496381469),(1478,1843241),(1487,932355637140144260),(1494,1134992872366907446),(1506,15302557813),(1516,131956697014326),(1518,1026930676807311390),(1520,125357748199478),(1536,4169432588350818648072),(1550,563003284634443793),(1551,522470889196527684),(1572,486445941139210276),(1576,572025879736918076),(1601,4612154448320548937801),(1607,7084198295983431950400),(1624,105563652882462),(1641,68916741670855888258367620),(1649,69825498677279),(1657,4612194982366664065072),(1660,53332622778385),(1675,574473094970082794893887996036),(1682,15099936798),(1705,105557411479580),(1706,9335178533710866424028),(1708,2080887),(1720,62128917299273),(1724,307042983687519092713074475045),(1735,454914145604149268),(1736,4280153591239049781284),(1737,68725987041367),(1743,38387896309805347112812623),(1757,9076770979996205965462),(1771,999917878962151559),(1800,120960574890117),(1805,1049465172316979241),(1806,70126220906302428560302216),(1835,15033172033),(1851,4685981958660092977200)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2723982 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x132011c01901d5 0x59c409400b8016 0x1fb45d68b04809b 0x225c01881b501a6) (w 0x2e3400588a50032 0x26c005801b1136 0x6400581850016 0x3dc0e081ac8017)) (q (w 0x16841a7848d0eca 0x28fc38f850f0d2a 0x36c02640318c7a 0xc413982df0b4e) (w 0xac02fc8b90c7a 0x23c0ba849f003a 0x1b5c005866904fe 0x13c0698167001e))) (q (q (w 0x25e020804e8107 0x127c047827f00bd 0x3c02786d702b6 0x25c00586690056) (w 0xac0b780ea8057 0x19a400c80830dfa 0xae02787190016 0x13a02fc08903b1)) (q (w 0x95a015c02b171a 0x28743a940838226 0x5e00b80b3064e 0x133c22281150961) (w 0x39da04bc6ed0a4e 0x56c10a4099881e 0x2ec13f80950afa 0x2422059c02b009e)))) (q (q (q (w 0x3ac04a85d70246 0x6405d84290bba 0xdfc015800b0cd2 0xae0278b8d0166) (w 0x24c2020c16f0081 0x10a027c001012a 0x5b4027802b04fe 0xae015801b0032)) (q (w 0x400586690081 0x64015801b1136 0x19a400e80228083 0xb44692401d8016) (w 0xbac00e889f0062 0x46ac80750082 0x2c334800f011e 0x127c04d84750032))) (q (q (w 0x2e3400d802b1136 0x12ec00d802b1136 0x2e00c801b0056 0x6a404f81cd0101) (w 0x3e03189ab02d2 0x73c14981910325 0x2c08780ab11da 0x375c202800e8033)) (q (w 0x109c00c81ad01ee 0x632007c037021a 0x1a9c0b48047085a 0xcc0048e1b0472) (w 0x45c0078cd3018a 0x344226810f09da 0x10b40ab40098016 0x1c2c38681690cb6))))) (q (q (q (q (w 0x334c0de80cd0122 0x45c068844d01c2 0x5a200cc00b021e 0x386c0c5818d085a) (w 0x64004800f01ee 0x34408784ed022e 0x5fc04d40098016 0x334c09c81bc801f)) (q (w 0x126c068844d01c2 0x66005810f0196 0x2e2a00dc101021d 0x6c41087e50d72) (w 0x6e005810f098a 0x7638c82d10ca9 0x3a00ccb890031 0x3e06980190036))) (q (q (w 0xfec342823b02d1 0x62c27280910e1a 0x1694329836f008a 0x2b4408b80090dc6) (w 0x344087849b001e 0x2dc4524009889a 0x20cc0998009001f 0x662f180728013)) (q (w 0x3ea004c0090375 0x282466980cf0d4e 0x31401b849b01ea 0x6e005844d01a2) (w 0xcf401a40238282 0x53c077807f0302 0xa4088812b0292 0x3442538077020a)))) (q (q (q (w 0x8e01181308057 0x8c458801b1165 0x60401e40098012 0x4e40a2402380d2) (w 0x4e407c40319b76 0x1134065803101ee 0x126c062810f01a2 0x6b4086805c8063)) (q (w 0xc411a80f701e2 0x2a14068849b0036 0x245c4810f098a 0xc672b81310282) (w 0x1c842af866b1551 0x204c290884f05be 0x131400d800b116e 0x1b2c062831f021e))) (q (q (w 0x19a41e788b5111e 0x22cc00588b70d72 0x2600480311162 0x2d40b980e300f5) (w 0x131423c816b035e 0x27cc2ae80d30d2a 0x1c641688521003a 0x2d9a00dc00b113a)) (q (w 0x44402c80671376 0x2c250810500ee 0x39c26d8d78803b 0x11e43f68a5b051a) (w 0x225460f819d0292 0x204407a801d153a 0x1aec05484590036 0xc600588a5113a)))))) (q (q (q (q (q (w 0x3d40c0814d02d1 0x1dc00e8d17005e 0x2f8400c83690942 0x229401885b915ee) (w 0x1b2c22c8b8904fe 0x312200cc00b0012 0x1b40b984c513c2 0x32405a816b01aa)) (q (w 0x6600c8e568063 0x52423c814f038d 0x226c5ec801b1022 0x116400c866904fe) (w 0x2c00486bb0d96 0x5ac0618ce28033 0x3dc07881ad0302 0x1dc0a481111026))) (q (q (w 0x6e06488b50942 0x2a0409b803101a5 0x116400d81d5115e 0x2e2400588b7116a) (w 0x26ea00dc0190012 0x444246805900ce 0x143c290881301ea 0x22d425080771572)) (q (w 0x50c3b940318fde 0x363c01081e5010e 0x22bc540828d14b6 0x22ec45b803103aa) (w 0x2c45a87ef09ae 0x64054801b1712 0x142004c1330012 0x660d680690302)))) (q (q (q (w 0x6b200dccf90f95 0x56c00440218302 0x660c480188013 0x22dc27889cd01a5) (w 0x2e7c02d40318016 0x384411680b902fa 0x1062014c4a70052 0x34c01d800908ea)) (q (w 0x91400640358012 0x57c349801e807b 0xc3c4db818305b2 0x2428c8127165e) (w 0x2c2ba859d0152 0x240188035139a 0x4ac02f80d8803f 0x204a020c1b9005e))) (q (q (w 0x6b40848b190232 0x1ac030807700de 0x10e00580d10082 0x22e4021830f0fdd) (w 0x10e00480a9139a 0x244e680c302e1 0x22fa021c0430dfa 0x2401a8043139a)) (q (w 0xf84004401f803e 0x1a4c2ae4043803e 0x2cbc4db82cf02be 0x11628c85bd0aea) (w 0x2ba023c00b1139 0x223c44e80450546 0x1b9c28c86d50152 0x10c004801f0016))))) (q (q (q (q (w 0x10e01d80d2803f 0xec46040458012 0xfdc02282bc809f 0x29d2022c009003e) (w 0xa1c18787ef1632 0x11400480a9003e 0x7e00f8287111e 0x7a022c6b319a5)) (q (w 0xd4058401f82b6 0x354a01ac00908ea 0x273458c88bb013a 0x7c00480310152) (w 0xa8c4474031806a 0x83444383c513f2 0x26dc10285fd18a2 0x1b542e78d9f165e))) (q (q (w 0x1afc05486e70a32 0x7c00480470c1a 0x712004c031006a 0x56c004401f83ba) (w 0x3c4010400984ce 0x1dc00e836b0092 0x9c21b822d020a 0x66c38e401d893e)) (q (w 0x127c226802701a2 0x9fc05340218016 0x9e005889d0016 0xb400680e50359) (w 0x1d0c30180a5037a 0x5dc00e4031893e 0x1c3421582d2803b 0x4606687430022)))) (q (q (q (w 0xd60d580ff0919 0x1c8431486e51aa9 0x284009850f001a 0xc406681d70022) (w 0x11e24f86030d96 0x27aa024c15d0011 0x143c00689f30c52 0x75c00880a10026)) (q (w 0x204430180cd05ae 0x1d0c13f849f0062 0x55a008c009171a 0x7dc044856d0802) (w 0x14e40de8023006a 0x284466980330856 0x43c06280370042 0x225c22680138336))) (q (q (w 0x1fb444a8103017a 0x2e3413f849f003a 0x124004800b01a6 0x11a008c011004e) (w 0x34c049804d05be 0x34400940218012 0x22bc08188b1089a 0x56c24f801d0fde)) (q (w 0x8400586fd171a 0x4404d8009171a 0x22008c0270092 0x289a008c01102a6) (w 0x242ab80110262 0x440ad800e8023 0x204457280b0801f 0x2c6404d401188ea))))))) (q (q (q (q (q (q (w 0xb2406981531026 0x4e23a800902b6 0x11d42ab8163031d 0x860ad8812803b) (w 0x8b2011c15b0fdd 0x10dc0cd8195007a 0x2c2518b8d020a 0x10dc2b68028804f)) (q (w 0x10c37e8027804e 0x9fc0084031971a 0x460048153001e 0x240a98b190041) (w 0x3c004801d0136 0x4bc230400f8022 0x185c2b4401188ba 0x26ec07b848d0043))) (q (q (w 0x2e3401681bd035a 0x1f2c1178a77093e 0x204416b800f02ca 0xb6004815304fe) (w 0x1a5c56580a313f1 0xa8414c80110132 0x3c004855705f2 0x2b6c0b287ca8023)) (q (w 0x225454e80970022 0x225c5ec82d7005a 0x228444e87ed1022 0x3c334827f178a) (w 0x34c0cb81530152 0x574365800b0012 0x2eb462840118012 0x1bf4007889d005b)))) (q (q (q (w 0x574008827f0016 0x1d4a008c1310012 0x6f407b83750042 0x127c0078669037e) (w 0x2c0f340218012 0x72c3b780868067 0x28fc225807c806b 0x2b416f800f0c7a)) (q (w 0x65c0cc804d1446 0x1ae42e7888f02a6 0x15d446088bb1156 0x44019800f10b2) (w 0xe413c40378012 0x2bfc3cd878b01be 0x1a5434d84e11b3e 0x1ae42c08a5b0d3a))) (q (q (w 0xc9416f88bb1156 0x1b2c00785cf012e 0x14bc04540398016 0xe4308860f006a) (w 0x7ec04b8083002e 0x55414b80cd05be 0x84011804d1446 0x127c0a98197028e)) (q (w 0x19a42ab888f02ba 0x3c2e786cb171a 0x22ac00480330d72 0xdc45c88c11176) (w 0x8a00bc15b0022 0x5c004815d013a 0x4445d88ab116e 0x29a00bc00b001e))))) (q (q (q (q (w 0x56c00b40218016 0x72008c0110096 0x2c4008800904fe 0x4200bc01108ea) (w 0x4600785cf0026 0x3c44e815d0059 0x9fc00480170dfa 0x4401040098016)) (q (w 0x2c1c540098012 0x460048084801f 0x112009c0d30076 0x5e0058179037a) (w 0x4c0b683f70109 0xd9c07c40138012 0xa411683a70272 0x1dc2ff800d084e))) (q (q (w 0x41402984a70f8e 0x8240928814803b 0x2a0c5ac87ca8043 0x2c00e8159114a) (w 0x76c6b882088053 0xb6004851b036e 0x2a4092814b0035 0x87a00dc0091022)) (q (w 0x4740948cf30536 0xb400d841b0c1a 0x99c01488951906 0x1afc2ba80a902ba) (w 0x44001816d0026 0x9fc450800f0b7a 0x82444a401b8012 0x145c4088b170056)))) (q (q (q (w 0x4f42ae88a50a36 0x2a426e8d930ac6 0x242de8003017a 0xc413288a48053) (w 0x284c508402d894a 0x320c10483e50a56 0xb444a8265017e 0x12940cd81531022)) (q (w 0x1fb45d6802904ce 0x2a413f80bd0036 0x5b400986fd0aea 0x4400785bd0006) (w 0x162a001c0090016 0x32c090400f8012 0x15c0d987a706ca 0x104079808d08a2))) (q (q (w 0x14cc3e540138012 0x56445282671022 0x4009815d0292 0x146c01588108027) (w 0x137409e855d114a 0x2c22c80bd113a 0x340838e1c8037 0x99c0ca819b0053)) (q (w 0x1dc00987ed0036 0x9fc44f89cb0386 0x34c22c800306fe 0x3c00080110076) (w 0x20645ee813a8027 0x42c0d08149026a 0x1bc0d680c10212 0x15403580610032)))))) (q (q (q (q (q (w 0x3440dc86510082 0x6600586df0002 0x1f2c45280710081 0x6e28d8cf91ae2) (w 0x229401f88d30f95 0x6c40880190236 0x22543f6815d04ce 0xc13f889d113e)) (q (w 0x4008803b01a6 0x6e0058013001e 0x6e432881d10d05 0x1f2c452840b0c16) (w 0x307423d85630ce2 0x2c44e82a509ba 0x4fc263864e805b 0x994452873d0372))) (q (q (w 0x99c252819b002e 0x225405e80d7005a 0x9fc44e889f17c2 0x4c00d812d054a) (w 0xbdc008803b01a6 0x3c00084590006 0x131c00b40038016 0x1cf409f80270e5a)) (q (w 0x1b7c01d81b90ca2 0x3e0cd84a501a2 0x70c03b861b0051 0x460cd84a501a2) (w 0x7640d6819f003d 0x22403c817b0302 0xc0ad88c28027 0x137c3f7401b8012)))) (q (q (q (w 0x22bc015801d1026 0x5b4001804f0006 0x540b0815b0012 0x7600184690036) (w 0x61c14b86b302f1 0x3444d7813d04ca 0x2c45b8669079e 0x5b400188b3009e)) (q (w 0x2400d8015003a 0x146c647401d82b6 0xc020801900e2 0x3a453a401986fe) (w 0x15d4641812512e2 0x540b080191172 0xc0ea88b7117e 0x2a4005800906fe))) (q (q (w 0xc0b0804f111e 0x8200cc01b002a 0x15d40038c83081a 0x143c06e40078012) (w 0xa4c39a8a730216 0x6fc0d680c7052e 0x7640d181810026 0x194409581c50442)) (q (w 0x22e401781b90dbe 0x34403880d7000e 0x22dc00a81610076 0x1fbc26e837f03aa) (w 0xc45f87cd03a2 0x643f78c1d0016 0x584054888f009e 0x56c001801b002a))))) (q (q (q (q (w 0xca41db8c00800f 0x32c2009c6b90bae 0x22ec306801301da 0x54459888f116e) (w 0x92009c00b0006 0x77c00987ef09ba 0x1834679866f0402 0x22cc45b88bb009e)) (q (w 0x1c2eb841b0006 0x544a2816d003a 0x56c004800b0036 0x5f4032832e800f) (w 0x14fc29b8565001a 0x22bc251811f020a 0x11a40ad8003116a 0x540b0803b000e))) (q (q (w 0x240b680030036 0x8242958970801b 0x105407480bf1172 0x35c3e68813001e) (w 0x5940ae81530046 0x223c45b804f01a2 0x58405488b5117e 0x24001801b002a)) (q (w 0x5b4006815b0016 0x142006c009000e 0x9946c8829702e6 0x34400888b90c1a) (w 0x128c35c8669079e 0x22bc0058003116e 0xc45a88b3009e 0x54006800702da)))) (q (q (w 0x3e0ad80090036 0x344252833b002d 0x22d445988b7009e 0x54003816d0006) (w 0x3c2eb837f0036 0x56c0058009001a 0xc22c80008007 0x50036)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h28 h44 h60 h64 h76 h80 h81 h91 h122 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2723982 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3955,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1133 21),(R u101 Z1996 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z298 u69 69),Z4042,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u60 (R u28 Z1403 28) 60),(R (R Z2195 u44 44) u171 171),Z2907⟩,⟨⟨(R u76 Z593 76),Z4113,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u80 Z1642 80),Z2374,(R (R Z3180 u64 64) u190 190)⟩,⟨Z923,Z1819,(R Z2562 u178 178),Z3524⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3973,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1194,Z2031,Z2778⟩,⟨⟨(R u65 Z437 65),(R Z4059 u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1514,(R u76 Z2258 76),(R u121 Z2935 121)⟩,⟨⟨Z657,Z4131,Z657,Z657⟩,Z1723,Z2392,(R (R Z3234 u64 64) u191 191)⟩,⟨Z969,Z1867,(R Z2615 u179 179),Z3670⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3999,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1222,Z2064,Z2813⟩,⟨⟨Z491,Z4077,Z491,Z491⟩,Z1543,(R u101 Z2322 101),(R u57 Z2952 57)⟩,⟨⟨(R u80 Z751 80),Z4149,(R u80 Z751 80),(R u80 Z751 80)⟩,Z1755,Z2417,Z3300⟩,⟨Z1038,(R u37 Z1906 37),Z2651,Z3896⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4025,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1305,(R (R Z2141 u44 44) u170 170),Z2852⟩,⟨⟨Z525,Z4094,Z525,Z525⟩,Z1573,Z2347,(R u121 Z3037 121)⟩,⟨(R u80 Z819 80),Z1791,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3390⟩,⟨(R u21 Z1080 21),(R u101 Z1941 101),Z2677,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3960,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1157 85),Z2009,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z335,Z4046,Z335,Z335⟩,(R u28 (R Z1415 u12 12) 28),Z2214,Z2911⟩,⟨⟨(R u76 Z600 76),Z4117,(R u76 Z600 76),(R u76 Z600 76)⟩,(R u80 Z1652 80),Z2379,Z3199⟩,⟨Z927,(R (R Z1844 u44 44) u164 164),(R Z2567 u178 178),Z3604⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3977,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1199,Z2044,Z2793⟩,⟨⟨(R u65 Z449 65),(R Z4064 u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1520,(R u76 Z2267 76),(R u121 Z2939 121)⟩,⟨⟨(R Z668 u69 69),Z4135,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1728,Z2399,Z3257⟩,⟨(R (R Z984 u81 81) u91 91),(R u37 (R Z1888 u5 5) 37),Z2626,Z3752⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1226,(R u57 Z2076 57),Z2824⟩,⟨⟨(R u76 Z497 76),Z4081,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1547,Z2332,(R u57 Z2956 57)⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4154,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,Z1760,Z2425,Z3310⟩,⟨(R u21 Z1049 21),(R u37 Z1911 37),(R u60 Z2655 60),Z3901⟩⟩,⟨⟨⟨Z179,Z4029,Z179,Z179⟩,(R (R Z1336 u92 92) u122 122),Z2161,Z2859⟩,⟨⟨Z531,Z4100,Z531,Z531⟩,Z1588,Z2356,(R u57 Z3111 57)⟩,⟨(R u80 Z827 80),Z1799,(R u80 Z2471 80),Z3425⟩,⟨(R u85 Z1103 85),(R u37 Z1960 37),Z2685,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3965 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1167 85),Z2019,Z2766⟩,⟨⟨(R Z352 u69 69),(R Z4051 u91 91),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1475 85),Z2220,(R u57 Z2919 57)⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4122,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,(R u37 (R u1 Z1672 1) 37),Z2383,(R Z3206 u122 122)⟩,⟨(R Z932 u81 81),Z1851,Z2586,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3983,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1213,Z2049,Z2797⟩,⟨⟨Z469,Z4068,Z469,Z469⟩,Z1532,(R Z2299 u173 173),(R u121 Z2943 121)⟩,⟨⟨(R u80 Z698 80),Z4140,(R u80 Z698 80),(R u80 Z698 80)⟩,Z1735,Z2406,Z3261⟩,⟨Z1016,(R u101 Z1892 101),Z2643,Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4017,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1232,(R u121 Z2100 121),Z2837⟩,⟨⟨(R u76 Z501 76),Z4085,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1559,Z2339,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4160,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,Z1770,Z2430,Z3317⟩,⟨(R u85 Z1064 85),(R u101 Z1933 101),Z2659,Z3905⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4034 u91 91),(R u76 Z184 76),(R u76 Z184 76)⟩,(R (R Z1340 u92 92) u122 122),(R Z2168 u122 122),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u76 Z542 76),Z4104,(R u76 Z542 76),(R u76 Z542 76)⟩,(R Z1600 u91 91),Z2365,(R u121 Z3132 121)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1809,Z2482,Z3491⟩,⟨(R u85 Z1108 85),(R u37 Z1971 37),(R Z2694 u124 124),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3969,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1171 85),Z2026,Z2770⟩,⟨⟨Z402,(R Z4055 u91 91),Z402,Z402⟩,Z1503,Z2251,(R u57 Z2925 57)⟩,⟨⟨Z645,Z4126,Z645,Z645⟩,(R u101 (R u65 Z1698 65) 101),Z2388,Z3211⟩,⟨Z954,Z1859,(R Z2592 u122 122),Z3663⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3990,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1217,Z2056,Z2804⟩,⟨⟨(R Z480 u12 12),Z4072,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1538,(R u101 Z2313 101),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R u80 Z713 80),Z4144,(R u80 Z713 80),(R u80 Z713 80)⟩,Z1751,Z2413,Z3293⟩,⟨Z1028,(R u101 Z1898 101),Z2647,Z3825⟩⟩,⟨⟨⟨Z160,Z4021,Z160,Z160⟩,(R u121 Z1268 121),Z2117,Z2841⟩,⟨⟨Z505,Z4089,Z505,Z505⟩,Z1566,Z2343,(R u57 Z3013 57)⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4167,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,Z1782,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3322⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1937 101),(R u60 Z2665 60),Z3909⟩⟩,⟨⟨⟨Z190,Z4038,Z190,Z190⟩,(R Z1367 u155 155),(R (R Z2191 u44 44) u171 171),Z2894⟩,⟨⟨Z551,Z4108,Z551,Z551⟩,(R u28 Z1617 28),Z2369,(R u121 Z3144 121)⟩,⟨Z904,Z1813,(R u121 Z2516 121),Z3501⟩,⟨(R u85 Z1112 85),(R u101 Z1985 101),Z2700,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3956,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1142 21),(R u101 Z1998 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z323 u5 5),Z4043,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u60 (R u28 Z1407 28) 60),Z2203,Z2908⟩,⟨⟨(R u76 Z595 76),Z4114,(R u76 Z595 76),(R u76 Z595 76)⟩,(R u80 Z1646 80),Z2375,(R (R Z3181 u64 64) u190 190)⟩,⟨Z924,(R (R Z1839 u44 44) u164 164),(R Z2563 u178 178),Z3525⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3974,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1196,Z2034,Z2790⟩,⟨⟨(R u65 Z440 65),(R Z4060 u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1515,Z2260,(R u121 Z2936 121)⟩,⟨⟨Z660,Z4132,Z660,Z660⟩,Z1724,Z2394,(R (R Z3235 u64 64) u191 191)⟩,⟨Z972,Z1868,(R Z2616 u179 179),Z3689⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4001,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1223,(R u57 Z2067 57),Z2814⟩,⟨⟨Z492,Z4078,Z492,Z492⟩,Z1544,Z2325,(R u57 Z2953 57)⟩,⟨⟨(R u80 Z756 80),Z4150,(R u80 Z756 80),(R u80 Z756 80)⟩,Z1756,Z2420,Z3304⟩,⟨(R Z1039 u92 92),(R u37 Z1907 37),(R u60 Z2652 60),Z3897⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4026,(R u76 Z176 76),(R u76 Z176 76)⟩,(R Z1313 u154 154),(R (R Z2143 u44 44) u170 170),Z2853⟩,⟨⟨Z528,Z4095,Z528,Z528⟩,Z1582,Z2348,(R u121 Z3039 121)⟩,⟨(R u80 (R u76 Z820 76) 80),Z1796,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3412⟩,⟨(R u21 Z1081 21),Z1957,Z2679,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3961,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1158 85),Z2011,Z2753⟩,⟨⟨Z343,Z4048,Z343,Z343⟩,(R u21 Z1449 21),Z2217,(R u57 Z2915 57)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4118,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,(R Z1654 u92 92),Z2380,Z3200⟩,⟨Z928,Z1845,Z2577,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3979,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1200,Z2045,Z2794⟩,⟨⟨Z455,Z4065,Z455,Z455⟩,Z1521,(R Z2270 u124 124),(R u121 Z2940 121)⟩,⟨⟨(R Z669 u69 69),Z4136,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1729,Z2400,Z3258⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1889 101),Z2627,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4009,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1227,(R u57 Z2080 57),Z2826⟩,⟨⟨(R u76 Z498 76),Z4082,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1550,Z2333,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u80 Z805 80),Z4155,(R u80 Z805 80),(R u80 Z805 80)⟩,Z1761,Z2426,(R Z3311 u124 124)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1913 37),(R u60 Z2656 60),(R Z3902 u91 91)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4030,(R u76 Z181 76),(R u76 Z181 76)⟩,(R (R Z1337 u92 92) u122 122),(R Z2164 u122 122),Z2862⟩,⟨⟨Z532,Z4101,Z532,Z532⟩,Z1589,Z2358,(R u57 Z3112 57)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1800,(R u80 Z2476 80),Z3430⟩,⟨(R u85 Z1104 85),(R u37 Z1961 37),Z2686,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3966,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1168 85),Z2022,Z2767⟩,⟨⟨Z363,(R Z4052 u91 91),Z363,Z363⟩,(R u85 Z1481 85),Z2221,(R u57 Z2921 57)⟩,⟨⟨Z621,Z4123,Z621,Z621⟩,(R u37 (R u1 Z1677 1) 37),Z2385,(R Z3207 u122 122)⟩,⟨(R Z934 u81 81),Z1856,(R Z2588 u122 122),Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3985 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1214,Z2050,Z2799⟩,⟨⟨Z477,Z4069,Z477,Z477⟩,Z1533,(R u101 Z2304 101),(R u121 Z2944 121)⟩,⟨⟨(R u80 Z700 80),Z4141,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1737,Z2408,Z3262⟩,⟨Z1018,(R u101 Z1894 101),Z2644,Z3816⟩⟩,⟨⟨⟨Z139,(R Z4018 u91 91),Z139,Z139⟩,Z1235,(R u121 Z2102 121),Z2838⟩,⟨⟨Z502,Z4086,Z502,Z502⟩,Z1560,Z2340,(R u57 Z3010 57)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4161,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,Z1771,Z2432,Z3318⟩,⟨(R u85 Z1066 85),(R u101 Z1934 101),(R u60 Z2661 60),Z3906⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4035,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u28 Z1346 28),(R Z2169 u122 122),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u76 Z543 76),Z4105,(R u76 Z543 76),(R u76 Z543 76)⟩,(R Z1601 u91 91),Z2366,(R u121 Z3137 121)⟩,⟨Z883,Z1810,Z2488,Z3495⟩,⟨(R u85 Z1109 85),(R u37 Z1972 37),(R Z2695 u124 124),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3970,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1180,Z2028,Z2771⟩,⟨⟨(R u1 Z408 1),(R Z4056 u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1504,(R u76 Z2253 76),(R u57 Z2926 57)⟩,⟨⟨Z647,Z4127,Z647,Z647⟩,(R u101 (R u65 Z1703 65) 101),Z2389,Z3226⟩,⟨Z956,Z1861,(R Z2593 u122 122),Z3665⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3993,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1218,Z2059,Z2806⟩,⟨⟨(R u76 Z486 76),Z4073,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1539,(R u101 Z2316 101),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z724,Z4146,Z724,Z724⟩,Z1752,Z2414,Z3294⟩,⟨Z1031,(R u101 Z1901 101),Z2648,Z3854⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4022,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u121 Z1271 121),Z2135,Z2842⟩,⟨⟨Z510,Z4090,Z510,Z510⟩,Z1569,Z2344,(R u57 Z3014 57)⟩,⟨(R u80 (R u76 Z815 76) 80),Z1785,(R (R (R Z2457 u16 16) u44 44) u176 176),Z3327⟩,⟨Z1076,(R u101 Z1938 101),(R u60 Z2667 60),Z3910⟩⟩,⟨⟨⟨Z262,Z4039,Z262,Z262⟩,(R u60 (R u28 Z1398 28) 60),(R (R Z2192 u44 44) u171 171),Z2895⟩,⟨⟨Z556,Z4109,Z556,Z556⟩,(R (R (R Z1630 u16 16) u64 64) u160 160),Z2371,(R u121 Z3150 121)⟩,⟨Z920,Z1814,(R Z2537 u81 81),Z3506⟩,⟨Z1129,(R u101 Z1986 101),(R u37 (R u21 Z2710 21) 37),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3957,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1144 21),(R u101 Z1999 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z333,Z4044,Z333,Z333⟩,(R u60 (R u28 Z1409 28) 60),Z2207,Z2909⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4115,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,Z1647,Z2377,(R (R Z3182 u64 64) u190 190)⟩,⟨Z925,(R (R Z1842 u44 44) u164 164),(R Z2565 u178 178),Z3587⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3975,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1197,Z2042,Z2791⟩,⟨⟨(R u65 Z443 65),(R Z4061 u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1516,(R u76 Z2262 76),(R u121 Z2937 121)⟩,⟨⟨(R Z665 u69 69),Z4133,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1726,Z2395,(R (R Z3236 u64 64) u191 191)⟩,⟨Z981,Z1869,(R Z2618 u179 179),Z3690⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4003,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1224,(R u57 Z2070 57),Z2815⟩,⟨⟨Z495,Z4079,Z495,Z495⟩,Z1545,Z2329,(R u57 Z2954 57)⟩,⟨⟨Z770,Z4152,Z770,Z770⟩,Z1757,Z2421,Z3305⟩,⟨(R Z1040 u92 92),(R u37 Z1908 37),Z2653,Z3898⟩⟩,⟨⟨⟨Z177,Z4027,Z177,Z177⟩,Z1319,Z2154,Z2855⟩,⟨⟨Z529,Z4096,Z529,Z529⟩,Z1583,Z2349,Z3105⟩,⟨(R u80 (R u76 Z821 76) 80),Z1797,(R u80 Z2465 80),Z3415⟩,⟨(R u21 Z1083 21),Z1958,Z2680,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3963,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1159 85),Z2016,Z2764⟩,⟨⟨Z345,Z4049,Z345,Z345⟩,(R u21 Z1452 21),Z2218,(R u57 Z2916 57)⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z4119,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,Z1659,Z2381,Z3204⟩,⟨Z929,Z1846,Z2580,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3980,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1201,Z2047,Z2795⟩,⟨⟨Z459,Z4066,Z459,Z459⟩,Z1527,Z2276,(R u121 Z2941 121)⟩,⟨⟨Z671,Z4137,Z671,Z671⟩,Z1732,Z2401,Z3259⟩,⟨Z989,(R u101 Z1890 101),Z2641,Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4013,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1228,(R u121 Z2093 121),Z2829⟩,⟨⟨(R u76 Z499 76),Z4083,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1553,Z2335,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u80 Z806 80),Z4158,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1763,Z2427,(R Z3315 u124 124)⟩,⟨(R u85 Z1060 85),(R Z1931 u166 166),Z2657,Z3903⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4032,(R u76 Z182 76),(R u76 Z182 76)⟩,(R (R Z1338 u92 92) u122 122),(R Z2166 u122 122),Z2869⟩,⟨⟨(R Z533 u12 12),Z4102,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1595,Z2361,(R u57 Z3117 57)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1801,(R u80 Z2477 80),Z3449⟩,⟨(R u85 Z1106 85),(R u37 Z1969 37),Z2689,(R Z3945 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3967,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1169 85),Z2024,Z2768⟩,⟨⟨(R (R Z374 u16 16) u136 136),(R Z4053 u91 91),(R (R Z374 u16 16) u136 136),(R (R Z374 u16 16) u136 136)⟩,Z1496,Z2222,(R u57 Z2923 57)⟩,⟨⟨Z622,Z4124,Z622,Z622⟩,(R u37 (R u1 Z1678 1) 37),Z2386,(R Z3209 u122 122)⟩,⟨Z936,Z1857,(R Z2589 u122 122),Z3651⟩⟩,⟨⟨⟨Z87,Z3987,Z87,Z87⟩,Z1215,Z2051,Z2802⟩,⟨⟨Z478,Z4070,Z478,Z478⟩,Z1536,(R u101 Z2310 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z707,Z4142,Z707,Z707⟩,Z1749,Z2409,Z3263⟩,⟨Z1019,(R u101 Z1895 101),Z2645,Z3820⟩⟩,⟨⟨⟨Z141,Z4019,Z141,Z141⟩,(R u57 Z1239 57),(R u121 Z2106 121),Z2839⟩,⟨⟨Z503,Z4087,Z503,Z503⟩,Z1562,Z2341,(R u57 Z3011 57)⟩,⟨⟨(R u80 Z811 80),Z4163,(R u80 Z811 80),(R u80 Z811 80)⟩,Z1773,Z2434,Z3319⟩,⟨(R u85 Z1068 85),(R u101 Z1935 101),(R u60 Z2662 60),Z3907⟩⟩,⟨⟨⟨Z186,Z4036,Z186,Z186⟩,Z1353,Z2170,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u76 Z545 76),Z4106,(R u76 Z545 76),(R u76 Z545 76)⟩,(R Z1605 u91 91),Z2367,(R u121 Z3138 121)⟩,⟨Z896,Z1811,(R u57 Z2490 57),Z3496⟩,⟨(R u85 Z1110 85),(R u37 Z1974 37),(R Z2697 u124 124),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3971,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1182,Z2029,Z2776⟩,⟨⟨(R u1 Z420 1),(R Z4057 u91 91),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1510,Z2254,(R u57 Z2927 57)⟩,⟨⟨Z648,Z4128,Z648,Z648⟩,(R u101 (R u65 Z1704 65) 101),Z2390,(R (R Z3232 u64 64) u191 191)⟩,⟨Z957,Z1865,Z2594,Z3666⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3995,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1219,Z2060,Z2811⟩,⟨⟨(R u76 Z488 76),Z4074,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1541,(R u101 Z2317 101),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z741,Z4147,Z741,Z741⟩,Z1753,Z2415,Z3298⟩,⟨(R Z1036 u92 92),(R u101 (R Z1904 u69 69) 101),(R u60 Z2649 60),Z3866⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4023,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u121 Z1280 121),(R (R Z2138 u44 44) u170 170),Z2849⟩,⟨⟨Z512,Z4092,Z512,Z512⟩,Z1571,Z2345,(R u57 Z3015 57)⟩,⟨(R u80 (R u76 Z816 76) 80),Z1787,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3328⟩,⟨(R u21 Z1077 21),(R u101 Z1939 101),Z2674,Z3913⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4040,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u28 Z1399 28),(R (R Z2193 u44 44) u171 171),Z2905⟩,⟨⟨(R Z564 u91 91),Z4110,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u80 Z1635 80),Z2372,Z3158⟩,⟨Z921,Z1817,Z2541,Z3517⟩,⟨(R u21 Z1130 21),(R u101 Z1987 101),(R u37 (R u21 Z2716 21) 37),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3959,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1156 85),(R u101 Z2000 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z334,Z4045,Z334,Z334⟩,(R u60 (R u28 Z1412 28) 60),Z2211,Z2910⟩,⟨⟨(R u80 (R u76 Z598 76) 80),Z4116,(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,(R u80 Z1648 80),Z2378,(R (R Z3184 u64 64) u190 190)⟩,⟨Z926,(R (R Z1843 u44 44) u164 164),(R Z2566 u178 178),Z3598⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3976,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1198,Z2043,Z2792⟩,⟨⟨(R u65 Z446 65),(R Z4063 u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1519,(R u76 Z2264 76),(R u121 Z2938 121)⟩,⟨⟨(R Z666 u69 69),Z4134,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1727,Z2398,Z3245⟩,⟨(R (R Z983 u81 81) u91 91),Z1870,(R Z2619 u179 179),Z3746⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4005,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1225,(R u57 Z2074 57),Z2823⟩,⟨⟨(R u76 Z496 76),Z4080,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1546,Z2330,(R u57 Z2955 57)⟩,⟨⟨Z776,Z4153,Z776,Z776⟩,Z1758,Z2424,Z3306⟩,⟨(R Z1041 u92 92),(R u37 Z1910 37),Z2654,Z3900⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4028,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1331,Z2156,Z2856⟩,⟨⟨Z530,Z4099,Z530,Z530⟩,Z1587,Z2353,(R u57 Z3106 57)⟩,⟨(R u80 (R u76 Z822 76) 80),Z1798,(R u80 Z2468 80),Z3424⟩,⟨(R u21 Z1085 21),(R u37 Z1959 37),Z2683,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3964,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1166 85),Z2017,Z2765⟩,⟨⟨(R Z350 u69 69),(R Z4050 u91 91),(R Z350 u69 69),(R Z350 u69 69)⟩,(R Z1470 u157 157),Z2219,(R u57 Z2917 57)⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z4120,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,(R u37 (R u1 Z1666 1) 37),Z2382,(R Z3205 u122 122)⟩,⟨(R Z930 u81 81),Z1847,Z2583,Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3981,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1202,Z2048,Z2796⟩,⟨⟨Z466,Z4067,Z466,Z466⟩,Z1530,(R u37 Z2278 37),(R u121 Z2942 121)⟩,⟨⟨Z690,Z4139,Z690,Z690⟩,Z1734,Z2402,Z3260⟩,⟨(R Z1012 u148 148),(R u101 Z1891 101),Z2642,Z3774⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4015,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1231,(R u121 Z2096 121),Z2830⟩,⟨⟨(R u76 Z500 76),Z4084,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1557,Z2336,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4159,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,Z1765,Z2428,(R Z3316 u124 124)⟩,⟨(R u85 Z1062 85),(R u101 Z1932 101),(R u60 Z2658 60),Z3904⟩⟩,⟨⟨⟨Z183,Z4033,Z183,Z183⟩,(R Z1339 u122 122),(R Z2167 u122 122),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u76 Z539 76),Z4103,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1599,Z2362,(R u57 Z3118 57)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1808,(R u80 Z2481 80),Z3488⟩,⟨(R u85 Z1107 85),(R u37 Z1970 37),Z2692,Z3946⟩⟩⟩,⟨⟨⟨⟨Z35,Z3968,Z35,Z35⟩,(R u85 Z1170 85),Z2025,Z2769⟩,⟨⟨(R u80 Z399 80),(R Z4054 u91 91),(R u80 Z399 80),(R u80 Z399 80)⟩,Z1500,Z2250,(R u57 Z2924 57)⟩,⟨⟨(R Z643 u5 5),Z4125,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u101 (R u65 Z1692 65) 101),Z2387,(R Z3210 u122 122)⟩,⟨Z945,Z1858,(R Z2591 u122 122),Z3661⟩⟩,⟨⟨⟨Z88,Z3989,Z88,Z88⟩,Z1216,Z2054,Z2803⟩,⟨⟨Z479,Z4071,Z479,Z479⟩,Z1537,(R u101 Z2311 101),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R u80 Z709 80),Z4143,(R u80 Z709 80),(R u80 Z709 80)⟩,Z1750,Z2411,Z3292⟩,⟨Z1022,(R u101 Z1896 101),Z2646,Z3823⟩⟩,⟨⟨⟨Z154,Z4020,Z154,Z154⟩,(R u57 Z1248 57),(R u121 Z2109 121),Z2840⟩,⟨⟨Z504,Z4088,Z504,Z504⟩,Z1563,Z2342,(R u57 Z3012 57)⟩,⟨⟨(R u80 Z813 80),Z4164,(R u80 Z813 80),(R u80 Z813 80)⟩,Z1774,Z2435,Z3321⟩,⟨(R u85 Z1073 85),(R u101 Z1936 101),(R u60 Z2664 60),Z3908⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4037,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1358,Z2181,Z2889⟩,⟨⟨(R u76 Z547 76),Z4107,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1606,Z2368,(R u121 Z3143 121)⟩,⟨Z898,Z1812,Z2511,Z3500⟩,⟨(R u85 Z1111 85),(R Z1983 u167 167),(R Z2698 u124 124),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3972,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1191,Z2030,Z2777⟩,⟨⟨(R u65 Z434 65),(R Z4058 u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1513,(R u76 Z2256 76),(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z651,Z4129,Z651,Z651⟩,Z1712,Z2391,(R (R Z3233 u64 64) u191 191)⟩,⟨Z968,Z1866,Z2613,Z3668⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3997,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1221,Z2061,Z2812⟩,⟨⟨(R u76 Z489 76),Z4075,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1542,(R u101 Z2320 101),(R u57 Z2951 57)⟩,⟨⟨(R (R Z748 u16 16) u143 143),Z4148,(R (R Z748 u16 16) u143 143),(R (R Z748 u16 16) u143 143)⟩,Z1754,Z2416,Z3299⟩,⟨(R Z1037 u92 92),Z1905,Z2650,Z3868⟩⟩,⟨⟨⟨Z174,Z4024,Z174,Z174⟩,Z1288,(R (R Z2140 u44 44) u170 170),Z2850⟩,⟨⟨Z524,Z4093,Z524,Z524⟩,Z1572,Z2346,(R u121 Z3036 121)⟩,⟨(R u80 Z817 80),Z1788,(R (R (R Z2459 u16 16) u64 64) u176 176),Z3352⟩,⟨(R u21 Z1078 21),(R u101 Z1940 101),Z2676,Z3914⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4041,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u60 (R u28 Z1401 28) 60),(R (R Z2194 u44 44) u171 171),Z2906⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4112,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,(R u80 Z1640 80),Z2373,(R (R Z3179 u64 64) u190 190)⟩,⟨Z922,Z1818,Z2560,Z3521⟩,⟨(R u21 Z1131 21),(R u101 Z1995 101),(R u37 (R u21 Z2719 21) 37),Z3954⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
