import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2743821 : Store4 := (node (node (node (node (node (lf 57349) (lf 106114751733905) (lf 14698569883) (lf 141304359002353)) (node (lf 936828446616682632) (lf 106115288703145) (lf 9003074083391570215076) (lf 98965710602256)) (node (lf 35736342749213) (lf 69823216672815) (lf 9298240007368015970476) (lf 123156577386536)) (node (lf 8560118005452542083208) (lf 6241787981) (lf 958517) (lf 876628))) (node (node (lf 4630585349) (lf 12282388627) (lf 139103053652125) (lf 3260675)) (node (lf 29139004465157) (lf 9224227824150620029082) (lf 9076870067985174806694) (lf 105563585773596)) (node (lf 29139809902597) (lf 7084410014100092207262) (lf 140203773452463) (lf 12214403126)) (node (lf 11879686309) (lf 14027448519) (lf 7986798647) (lf 131956428636256))) (node (node (lf 4765048839) (lf 9002857885867424645268) (lf 123710025097375) (lf 3162411)) (node (lf 1507476) (lf 95509714816837451367415836) (lf 132506789404901) (lf 105563719991326)) (node (lf 8412526040113556504708) (lf 1153027620231151792) (lf 8892402629997261095088) (lf 125357211287616)) (node (lf 7449600047) (lf 132506252353741) (lf 17114816731) (lf 138554572243056))) (node (node (lf 756683911430455428) (lf 35737953558581) (lf 140752589668560) (lf 3318163)) (node (lf 51129505521685) (lf 139100905906333) (lf 68727060930637) (lf 1335368)) (node (lf 127005875364007) (lf 127008023109831) (lf 2007251) (lf 16913031292)) (node (lf 62126769446957) (lf 135254830145746) (lf 9335178535360133824700) (lf 62126769446957)))) (node (node (node (lf 1204357) (lf 8855234388183685070992) (lf 68725718605909) (lf 141304358904001)) (node (lf 1204243) (lf 864792845495992488) (lf 61029808365639) (lf 9664364560)) (node (lf 53330676293649) (lf 140200686117051) (lf 62129856897071) (lf 105565196386356)) (node (lf 10994736881380318609442) (lf 7315628109) (lf 7852564565) (lf 17046683732))) (node (node (lf 10000343173) (lf 2213861519564692815892) (lf 69825498701903) (lf 3178773)) (node (lf 10537312403) (lf 68723839311931) (lf 7584161895) (lf 117658213859356)) (node (lf 55528894275589) (lf 35738356260897) (lf 9372022478413690945710) (lf 125356540198966)) (node (lf 12684992677) (lf 14966972615) (lf 16577781975) (lf 131956697071716))) (node (node (lf 11208351879) (lf 4353710855362368126998) (lf 140202699612319) (lf 3309867)) (node (lf 1269787) (lf 103916399665309) (lf 131957033582820) (lf 123155906297886)) (node (lf 30239321546759) (lf 811075) (lf 1007733) (lf 138551351017536)) (node (lf 16040468655) (lf 1728595) (lf 2072701) (lf 16040468655))) (node (node (lf 112710479126669) (lf 4362543159) (lf 106993846205060452603936802) (lf 3178861)) (node (lf 990895282651873428) (lf 1564735) (lf 110016382146554406048989228) (lf 15033720928)) (node (lf 8486322024707295297670) (lf 963883583311200390) (lf 2023635) (lf 15033172040)) (node (lf 62126769446929) (lf 712789) (lf 572024230805094494) (lf 62126769446929)))) (node (node (node (lf 1335431) (lf 3959857203) (lf 68725718556701) (lf 141304224555201)) (node (lf 12013707411) (lf 4501284810151336230938) (lf 4353927054535982366758) (lf 126453501706256)) (node (lf 811043) (lf 140200686117039) (lf 69826438291503) (lf 117659824472116)) (node (lf 1532067) (lf 14832738501) (lf 16980549813) (lf 15772336214))) (node (node (lf 13221601413) (lf 4279914871868140847124) (lf 105784551419033653416149022) (lf 3195163)) (node (lf 12147925125) (lf 35738221977629) (lf 7584161893) (lf 10469859356)) (node (lf 99517145063557) (lf 292768064398032928) (lf 508967238281003088) (lf 131953610063926)) (node (lf 1433647) (lf 14966972559) (lf 8523849851) (lf 131956831289446))) (node (node (lf 40134925950983) (lf 135802505322663) (lf 140202699514015) (lf 3342663)) (node (lf 102815008792731) (lf 106115557138589) (lf 876643) (lf 131951999451166)) (node (lf 56628540137479) (lf 1859779) (lf 1007715) (lf 688195)) (node (lf 12819226767) (lf 981902380672499858) (lf 563017030879117372) (lf 12819226767))) (node (node (lf 96216999387271) (lf 3825639465) (lf 4280131071041755430948) (lf 3285391)) (node (lf 18144022454295) (lf 35738356211743) (lf 132507057823917) (lf 16107462768)) (node (lf 3837174995301750325284) (lf 1695949) (lf 2056371) (lf 1925192)) (node (lf 106114751783057) (lf 696393) (lf 572022031244836926) (lf 106114751783057)))) (node (node (node (lf 873787397950718084) (lf 12282405043) (lf 139103053766813) (lf 3187075)) (node (lf 945853788618653843) (lf 12819325083) (lf 9076870068535266394278) (lf 86871887822876)) (node (lf 1859747) (lf 105015642808479) (lf 132507192058031) (lf 131953475846196)) (node (lf 7315267629) (lf 14832738445) (lf 974951) (lf 125359358771296))) (node (node (lf 1105927) (lf 9002857885867424759972) (lf 123710025162959) (lf 3309861)) (node (lf 10256777031044682629126) (lf 68723839311901) (lf 7584161865) (lf 139648446742556)) (node (lf 125905692565637) (lf 141300197728441) (lf 141303419363565) (lf 12885491776)) (node (lf 4228243495) (lf 62127843418185) (lf 8523833403) (lf 16912449643))) (node (node (lf 11342520455) (lf 1107986675685277862) (lf 1153045214564942032) (lf 3293515)) (node (lf 981886983818403986) (lf 139101174472861) (lf 2056427) (lf 12080930868)) (node (lf 127005338443943) (lf 125907840311429) (lf 4501537042519412064306) (lf 15436636262)) (node (lf 35737416622121) (lf 1761367) (lf 9445872513900345131228) (lf 35737416622121))) (node (node (lf 927837190414786694) (lf 12416639157) (lf 9003074085041039229124) (lf 3219847)) (node (lf 104464276209806) (lf 34638576148511) (lf 139104127590605) (lf 105564391079976)) (node (lf 101716168319113) (lf 1794255) (lf 9224480056518695862450) (lf 14362001492)) (node (lf 132503030833321) (lf 6376087579) (lf 9445881521099733975230) (lf 132503030833321))))) (node (node (node (node (lf 155655) (lf 132504104607913) (lf 9224371956933029675162) (lf 141304359002337)) (node (lf 936845489248256140) (lf 12953526453) (lf 9003074085041038983332) (lf 100065222246416)) (node (lf 35736342749201) (lf 69823216672799) (lf 1957999) (lf 126455112319016)) (node (lf 8560118009301034123400) (lf 7315529805) (lf 8389566565) (lf 1925204))) (node (node (lf 2483200005) (lf 12550824083) (lf 1008927827197264028) (lf 3293443)) (node (lf 46732801187861) (lf 1548349) (lf 1908841) (lf 13087506460)) (node (lf 55528894308389) (lf 9371810785588751483038) (lf 131407143362735) (lf 12214501430)) (node (lf 12685025453) (lf 14966989007) (lf 17114783975) (lf 138553498501216))) (node (node (lf 9597689991) (lf 1499191) (lf 140202833862815) (lf 3195179)) (node (lf 12349243528) (lf 106115557187765) (lf 128108608659625) (lf 13087522846)) (node (lf 1368103) (lf 1153027620231119024) (lf 9445818464107209818288) (lf 126456722931776)) (node (lf 4058562945784431820814) (lf 123709085556881) (lf 17114816699) (lf 139654083887216))) (node (node (lf 86321394720901) (lf 31339772813353) (lf 140752589652176) (lf 3162467)) (node (lf 103914386186389) (lf 9298023808194401697964) (lf 68727060930605) (lf 688163)) (node (lf 127005875298439) (lf 118211393151111) (lf 2007219) (lf 17047249022)) (node (lf 35737416572945) (lf 135254360342726) (lf 9445872510601273245884) (lf 35737416572945)))) (node (node (node (lf 1335429) (lf 8855301943827497320592) (lf 68725718605853) (lf 141304358772929)) (node (lf 1543675923) (lf 1531963) (lf 4353927054535982596166) (lf 117657408552976)) (node (lf 10625756950164884652048) (lf 106115691372719) (lf 69826572574799) (lf 13087703092)) (node (lf 1433773) (lf 14027432133) (lf 7852564533) (lf 123159664394326))) (node (node (lf 11074084997) (lf 4279914871868140961828) (lf 69825364451359) (lf 3211543)) (node (lf 12147925139) (lf 33539064504349) (lf 62129454243881) (lf 123155772080156)) (node (lf 88255274378863047984037892) (lf 35738221944865) (lf 1974385) (lf 126456051843126)) (node (lf 15906218149) (lf 16040714439) (lf 16577781943) (lf 138553766936676))) (node (node (lf 13355835527) (lf 4353683833214512447510) (lf 140202699579599) (lf 3326251)) (node (lf 32437673631771) (lf 139100906021045) (lf 128108541542568) (lf 125354929586206)) (node (lf 56628540153895) (lf 1614019) (lf 958515) (lf 139650862661696)) (node (lf 12819226791) (lf 5704933395) (lf 563017031416119388) (lf 12819226791))) (node (node (lf 112711552868493) (lf 3825655849) (lf 15504023779) (lf 3309933)) (node (lf 990895282651873420) (lf 35738356244535) (lf 110016824868412175078228012) (lf 15302156388)) (node (lf 1384489) (lf 1035941177349128326) (lf 2023603) (lf 15301640264)) (node (lf 91882494582086001678942224) (lf 794711) (lf 572024230805094462) (lf 91882494582086001678942224)))) (node (node (node (lf 1597575) (lf 3557187603) (lf 105180088500219139439820828) (lf 141303419248833)) (node (lf 14161191059) (lf 12819341499) (lf 131407277777063) (lf 131951059927056)) (node (lf 1351843) (lf 140200686117023) (lf 110620845065368920025317422) (lf 125356405981236)) (node (lf 1053944579064430754) (lf 15906480325) (lf 16443547829) (lf 131955757547606))) (node (node (lf 11074183301) (lf 103916265447589) (lf 123710025195735) (lf 3293473)) (node (lf 810733704834072708) (lf 68723839311925) (lf 62129454227529) (lf 15771861020)) (node (lf 125906229469349) (lf 292766964886405152) (lf 508967238281003056) (lf 138550679928886)) (node (lf 3288719399) (lf 16040714383) (lf 8389615707) (lf 138553901154406))) (node (node (lf 40134925950981) (lf 855785096552530086) (lf 9371954918371161129118) (lf 3162443)) (node (lf 120407194837147) (lf 139101174472885) (lf 1007723) (lf 138549069316126)) (node (lf 88858040197222780681601030) (lf 55531042054213) (lf 1007667) (lf 1597524)) (node (lf 16040583343) (lf 6241820693) (lf 563013732344234044) (lf 16040583343))) (node (node (lf 113810124972175) (lf 4362543145) (lf 4280113054993776934948) (lf 3342703)) (node (lf 34636831121435) (lf 69823350956087) (lf 139104396091597) (lf 17046986878)) (node (lf 3837174991453258285064) (lf 1679555) (lf 1859795) (lf 16107044936)) (node (lf 132504104607919) (lf 794697) (lf 140204578824383) (lf 132504104607919)))) (node (node (node (lf 1089541) (lf 12550840499) (lf 139103322218701) (lf 3195139)) (node (lf 1220629) (lf 16845889723) (lf 8781695141208057757862) (lf 10940022812)) (node (lf 1351717) (lf 140200551833775) (lf 140203907735759) (lf 139650057355316)) (node (lf 4094009381) (lf 15906480269) (lf 974903) (lf 126458870415456))) (node (node (lf 1543577607) (lf 9002857885867424759956) (lf 140202833862871) (lf 3211559)) (node (lf 12416360585) (lf 33538661785629) (lf 7584161833) (lf 10940039198)) (node (lf 125906229436549) (lf 869299194305118384) (lf 132507192107217) (lf 12885590080)) (node (lf 3154436111) (lf 62127843385361) (lf 17114833147) (lf 16913358972))) (node (node (lf 9731907717) (lf 1107989974287311014) (lf 123709958095056) (lf 3342667)) (node (lf 981886983952621714) (lf 103915996946589) (lf 1941613) (lf 12215148598)) (node (lf 100616656707719) (lf 112163408068740) (lf 2023669) (lf 1925315)) (node (lf 62125695688745) (lf 52232641372183) (lf 9445872513900345131196) (lf 62125695688745))) (node (node (lf 927837191354310790) (lf 106115288719529) (lf 9003074085041039229092) (lf 85771570872336)) (node (lf 122056462254222) (lf 69823216705591) (lf 139104127590573) (lf 13087604776)) (node (lf 6789194545579406164104) (lf 1794243) (lf 1024117) (lf 15033172052)) (node (lf 106114751766673) (lf 14832853203) (lf 9445881521099197104318) (lf 106114751766673))))) (node (node (node (node (lf 9518817198302440767492) (lf 132503030800529) (lf 1810525) (lf 141304359002305)) (node (lf 936845489248256136) (lf 12416622761) (lf 1892455) (lf 13087408144)) (node (lf 35736342732817) (lf 69823216607263) (lf 69826572574823) (lf 131952670539816)) (node (lf 8560118009301034107016) (lf 6241755205) (lf 8389566549) (lf 16107044948))) (node (node (lf 4630814725) (lf 6863008549520194945170) (lf 1135028616763637916) (lf 3326211)) (node (lf 46732801122309) (lf 35738222026805) (lf 7047274597) (lf 10469572636)) (node (lf 55528088969221) (lf 9371806279240076607646) (lf 8855513644349823500462) (lf 117659958689846)) (node (lf 11879686285) (lf 16040730831) (lf 17114783959) (lf 139653010145376))) (node (node (lf 11208302727) (lf 2287648496959042666518) (lf 140202699612375) (lf 3244331)) (node (lf 1507464) (lf 106115557187741) (lf 132506789404841) (lf 10603790366)) (node (lf 30239724216359) (lf 1153027620096901296) (lf 9445818464106941382832) (lf 12885778496)) (node (lf 11879702695) (lf 132506252353681) (lf 16846119099) (lf 139654889193596))) (node (node (lf 95117487743109) (lf 3825655861) (lf 1859683) (lf 3228003)) (node (lf 121506572181645) (lf 9298023808194401632412) (lf 62129722466349) (lf 1335380)) (node (lf 6715398561535624495238) (lf 127007486173319) (lf 2056439) (lf 688200)) (node (lf 62126769446953) (lf 135254830145734) (lf 2089087) (lf 62126769446953)))) (node (node (node (lf 1597573) (lf 1466419) (lf 68725987057741) (lf 141304224686305)) (node (lf 1812111379) (lf 4228358203) (lf 4353927054535982596134) (lf 123154966773776)) (node (lf 303139) (lf 106115691372703) (lf 69826572574767) (lf 12080185396)) (node (lf 1532077) (lf 14832771277) (lf 7852433461) (lf 125358687682646))) (node (node (lf 13221568645) (lf 4279914871868140961812) (lf 69825364418591) (lf 3227927)) (node (lf 10537312389) (lf 68723570860085) (lf 7047274569) (lf 125354795368476)) (node (lf 99517413531813) (lf 292768064666533936) (lf 62129856946257) (lf 12214689846)) (node (lf 15906349229) (lf 13893165199) (lf 16577650871) (lf 139653278580836))) (node (node (lf 13356032135) (lf 4353710855362368028694) (lf 122609976598687) (lf 3244337)) (node (lf 10404368998033204142098) (lf 139100906021021) (lf 893035) (lf 126454441230366)) (node (lf 56627600613383) (lf 1630403) (lf 1007735) (lf 589891)) (node (lf 11745419407) (lf 14698602707) (lf 563017031416119356) (lf 11745419407))) (node (node (lf 112710479093893) (lf 35737953542185) (lf 1876069) (lf 3342701)) (node (lf 990895282651824268) (lf 69823350956091) (lf 139104396091621) (lf 15436374118)) (node (lf 26940786663461) (lf 3837283095438648967176) (lf 2056419) (lf 15435874376)) (node (lf 106114751783081) (lf 712777) (lf 572024230804963390) (lf 106114751783081)))) (node (node (node (lf 1335443) (lf 3959873587) (lf 139103322218715) (lf 1157564759124345024)) (node (lf 12013756563) (lf 12685107355) (lf 131407143297191) (lf 138548129792016)) (node (lf 1368227) (lf 105015911309471) (lf 140203907735783) (lf 12080472116)) (node (lf 3288703013) (lf 13758931085) (lf 2023543) (lf 138552827412566))) (node (node (lf 13221666949) (lf 101716973625493) (lf 140202833862875) (lf 3178789)) (node (lf 30238650327059) (lf 35738221912093) (lf 7047258185) (lf 131951865233436)) (node (lf 125905424130181) (lf 141300197744829) (lf 508967238012370992) (lf 139650191573046)) (node (lf 4228259887) (lf 8781650092566125265038) (lf 8389615675) (lf 139653412798566))) (node (node (lf 40134926016521) (lf 9076653869361651925158) (lf 1843297) (lf 3195211)) (node (lf 102814874558611) (lf 106115557073053) (lf 1941739) (lf 139648580960286)) (node (lf 88859811084653856798556166) (lf 55531042086981) (lf 811059) (lf 14362894422)) (node (lf 16040452239) (lf 51132995510293) (lf 139105067180221) (lf 16040452239))) (node (node (lf 113810124955783) (lf 106115288719541) (lf 130307497681061) (lf 3252619)) (node (lf 52229017165851) (lf 69823350956079) (lf 139104396091565) (lf 98967321215016)) (node (lf 3837174995301750325256) (lf 1794253) (lf 1859763) (lf 16912449608)) (node (lf 132503030849681) (lf 6376104027) (lf 9445881521099734106334) (lf 132503030849681)))) (node (node (node (lf 1409359877) (lf 12148170899) (lf 123709890863261) (lf 3227907)) (node (lf 29139004465171) (lf 12550824091) (lf 9076843046387410583718) (lf 92369446043676)) (node (lf 29140078370853) (lf 140200551833759) (lf 140203907735727) (lf 105565330604086)) (node (lf 7315234853) (lf 6376005711) (lf 8523800679) (lf 15033262176))) (node (node (lf 2617434119) (lf 9002839869819446395028) (lf 123710025162911) (lf 3227943)) (node (lf 12349243528) (lf 68723570810925) (lf 62129453998121) (lf 98966650126366)) (node (lf 6641602578041397330052) (lf 9445602264933595545776) (lf 9445818464107210014928) (lf 117660629778496)) (node (lf 7449468967) (lf 132506252353743) (lf 16980599003) (lf 17046683755))) (node (node (lf 11342520453) (lf 1107989974220161190) (lf 140752589668572) (lf 3178845)) (node (lf 18143888236565) (lf 139100905971885) (lf 68727060930661) (lf 1597603)) (node (lf 127005875314855) (lf 1630279) (lf 2056437) (lf 16107044931)) (node (lf 62126769446959) (lf 1108007568553951430) (lf 9445872513900345000124) (lf 62126769446959))) (node (node (lf 1187857) (lf 12953526455) (lf 8707908163813707907236) (lf 86871082516496)) (node (lf 122058542669978) (lf 69823216705567) (lf 130307497500845) (lf 11274879016)) (node (lf 8560118009301034123428) (lf 1053962173398220994) (lf 958565) (lf 15301640276)) (node (lf 132504104607917) (lf 14967070931) (lf 9445881518900173848766) (lf 132504104607917))))) (node (node (node (node (lf 1106053) (lf 8855301943827497320616) (lf 68725987057755) (lf 141304358904033)) (node (lf 936845489248239752) (lf 12953526441) (lf 61029942616103) (lf 9664266256)) (node (lf 53330676293661) (lf 106115691405495) (lf 62129856897103) (lf 100067638165556)) (node (lf 483373) (lf 7315497029) (lf 8389566517) (lf 16912449620))) (node (node (lf 9463472261) (lf 1482805) (lf 1826911) (lf 3350935)) (node (lf 10182981046450943836164) (lf 35738222026781) (lf 57731273498665) (lf 10469670940)) (node (lf 55528894341157) (lf 1581121) (lf 9372026984762365821102) (lf 123157516910646)) (node (lf 15906250925) (lf 14027448463) (lf 17114783927) (lf 126459138850916))) (node (node (lf 13355786375) (lf 4353710855362368127014) (lf 122610245099679) (lf 3260715)) (node (lf 12349243528) (lf 139101174472891) (lf 132506789388457) (lf 10603888670)) (node (lf 56628003282983) (lf 581699) (lf 9445818463007429755056) (lf 131954281152576)) (node (lf 12819243183) (lf 1080978823360118928) (lf 9372081034554964132026) (lf 12819243183))) (node (node (lf 95118293082253) (lf 35737953558569) (lf 6913040483) (lf 3342691)) (node (lf 990878240020267148) (lf 9298010295745849426076) (lf 68726792429613) (lf 14362632278)) (node (lf 8486285992611741450374) (lf 127008023044231) (lf 2023651) (lf 14362001480)) (node (lf 62125695639569) (lf 1108007568553951430) (lf 69827243663423) (lf 62125695639569)))) (node (node (node (lf 1204359) (lf 3691421747) (lf 68725718556749) (lf 141304224686273)) (node (lf 10403094675) (lf 4094124083) (lf 4353900032388126785574) (lf 125353990062096)) (node (lf 319523) (lf 140200686117047) (lf 69826438291535) (lf 12080283700)) (node (lf 1532079) (lf 15906513101) (lf 16980549861) (lf 126458199326806))) (node (node (lf 10000375941) (lf 4279896855820162596884) (lf 69825364353055) (lf 3277079)) (node (lf 12147990677) (lf 35738221977645) (lf 7047274537) (lf 126454307012636)) (node (lf 125905692598437) (lf 292768064666533920) (lf 62129856946225) (lf 15772074038)) (node (lf 8707709976289488437388) (lf 16040845519) (lf 2056315) (lf 15435915366))) (node (node (lf 1122313) (lf 105015777091751) (lf 140202699579551) (lf 3277117)) (node (lf 87421711769747) (lf 106115557138605) (lf 909419) (lf 10604077086)) (node (lf 56628540203047) (lf 1728707) (lf 974899) (lf 1597512)) (node (lf 16040452263) (lf 14430134419) (lf 563017031415988284) (lf 16040452263))) (node (node (lf 918828892453707908) (lf 4362543157) (lf 4280131071041755430980) (lf 3211631)) (node (lf 1302559) (lf 35738356211759) (lf 132507057823949) (lf 1925283)) (node (lf 31338833174565) (lf 12175328519692063703106) (lf 2056403) (lf 876616)) (node (lf 132503030849705) (lf 794709) (lf 572024230268092478) (lf 132503030849705)))) (node (node (node (lf 1597587) (lf 3691405331) (lf 123709890977949) (lf 3162371)) (node (lf 14161240211) (lf 16845873339) (lf 9076870068535266394310) (lf 139647641436176)) (node (lf 1466531) (lf 140200551866551) (lf 132507192058063) (lf 15772057652)) (node (lf 4094042157) (lf 15906611405) (lf 1040503) (lf 139652339056726))) (node (node (lf 13221798021) (lf 6936804533563976614036) (lf 123710025195679) (lf 3195173)) (node (lf 30238650327047) (lf 68723839311917) (lf 7047258153) (lf 138548935098396)) (node (lf 125906229502117) (lf 141300197744825) (lf 508966138500743216) (lf 13087801408)) (node (lf 7449485359) (lf 1712209) (lf 8523833435) (lf 16107044971))) (node (node (lf 9731907719) (lf 1107989974287311026) (lf 123710025212113) (lf 3244363)) (node (lf 981886983952629915) (lf 139101174472877) (lf 1958123) (lf 11275624488)) (node (lf 96218610196615) (lf 55531042021381) (lf 679987) (lf 15033983072)) (node (lf 1450033) (lf 4280059003001081724948) (lf 141304224653501) (lf 1450033))) (node (node (lf 783713206245908614) (lf 101717107974313) (lf 130307766132901) (lf 3187075)) (node (lf 52229017165847) (lf 69823350956063) (lf 132507057627309) (lf 100066832859176)) (node (lf 3837174995301750308872) (lf 1695939) (lf 1728691) (lf 17046683720)) (node (lf 106114751766697) (lf 6376087635) (lf 9445881521099734106302) (lf 106114751766697)))) (node (node (node (lf 2483101701) (lf 12550856883) (lf 139103322218653) (lf 3252619)) (node (lf 46732801122323) (lf 16845856923) (lf 9076870068535266164902) (lf 100066027552796)) (node (lf 55528357437477) (lf 140200551768223) (lf 140203773452495) (lf 13087719478)) (node (lf 7315365933) (lf 7449862223) (lf 8523800631) (lf 15772418144))) (node (node (lf 4764917767) (lf 9002857884217955877012) (lf 140202833862863) (lf 3309863)) (node (lf 1212552) (lf 68723570810909) (lf 7047028777) (lf 100066161770526)) (node (lf 8412490009117514285188) (lf 1153027620231151800) (lf 9445818464107210014896) (lf 123158187999296)) (node (lf 4228243471) (lf 123709085573265) (lf 16980598971) (lf 17047576702))) (node (node (lf 11342585993) (lf 1515577) (lf 1153045214564942032) (lf 3211615)) (node (lf 51129237069845) (lf 139100905971869) (lf 62129722662957) (lf 589859)) (node (lf 100617059360903) (lf 98531217821735768159698950) (lf 2007267) (lf 16107724912)) (node (lf 62125695672361) (lf 122060220809414) (lf 9445872513899808129212) (lf 62125695672361))) (node (node (lf 792713258540826760) (lf 12416639145) (lf 9003056068993060733092) (lf 10939924496)) (node (lf 122058542669966) (lf 34638307647519) (lf 8855504637150434525356) (lf 11274977320)) (node (lf 8560081976655523119240) (lf 1679437) (lf 958549) (lf 15435874388)) (node (lf 132503030833297) (lf 14967070875) (lf 9408965512754617893054) (lf 132503030833297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f1e08082f1065d 0x1f261f983ef0ec9 0xfae3bc83eb0ef5 0xfac1f783e90f15) (w 0x15c02d801887d7 0x94c2b5825a8f97 0x8dc2b1824084a7 0x96e10c8256846f)) (q (w 0xc0c3e6c5b10bd9 0xc440c947cf8b3e 0x15742ef43098612 0x112c1ee43118bc6) (w 0x157c24145df8b4a 0x514123447d88fa 0x191409581890602 0x187430c861f0c6a))) (q (q (w 0x120e2cf80050c2e 0x17d22f1c5050bd5 0x36a3e8c5690ade 0x1f4e07380ed052a) (w 0xdf23eac5530491 0x9223ebc441086e 0x16941f047d9841e 0x2ac05880188fb7)) (q (w 0x1f7e2d885ce8fbb 0xf7e1ef856907c9 0x1e143c384ed0ef9 0x1f8e2b285d88fc3) (w 0x117232ac6790ca9 0x12a429a47e58c16 0x169c18e82568fcf 0x1be413f871c8fd3)))) (q (q (q (w 0x9f414386f68df3 0x99411746f78df2 0x1fae2d682568df3 0xf823f6c5b10bd1) (w 0x16c42f547ef887a 0x1fce2dd85da8fe3 0x18c23fac2f30bd9 0x15fc1eb46318cf2)) (q (w 0x1fde2cb85ea87af 0x64a315c62b0171 0x83c37c47f983ee 0x6ec12346f98b02) (w 0x80c1a241bb837e 0x8c42a58228837f 0x8c627683108453 0x17b22a5c5910e1d))) (q (q (w 0x198432c47fb8b2e 0x1ff60c4836f0c92 0x192e0c486270c95 0x64a3ffc5a704ad) (w 0x19d431648018b7e 0x1a9c057870e8c5b 0x1a7413f869e9007 0x201e0d08192900b)) (q (w 0x1084404c4f30621 0x202e16f823a8843 0xf7a18bc3170325 0x16dc2f6480d887a) (w 0x15a42bb8258901f 0x204e2de84029023 0x96240ac41b08b1 0x19240c448178b4e))))) (q (q (q (q (w 0x110e22184608c93 0x122a40cc5050be1 0x2bc063481b8a0a 0x1aec3618018903b) (w 0x1b0e2d682588d77 0x207e08a81170db6 0x202e10c85911015 0x1d9a410c2d90689)) (q (w 0xbcc123482386c2 0x72c0e2833a904b 0x20962cf8824904f 0x19ba2e2c5c50af1) (w 0x144c414c36f0caa 0x20b608d81709057 0x17d2417c2f70661 0x19d430e48318b76))) (q (q (w 0x1402419c0050c8a 0x20d623c847f0356 0x64a2e3c5c70af1 0x8aa41bc2cb05ba) (w 0x15442384839841e 0x34c20c84029077 0x20f627c847a8833 0x98441fc20f048d)) (q (w 0x64a421c59f1083 0x1892166c2cd05c2 0x87404c42e18c4e 0xc540d481928c4b) (w 0x86412d823d0476 0x211610f85788c4f 0x210a423c5b10b95 0x16f42bc484385e6)))) (q (q (q (w 0x212e183833e9093 0x21363a083530e71 0x1cc2427c2a30681 0x14f2428c72909ba) (w 0xcc2429c545034e 0x170c0c9485583ca 0x215e27185cc8b87 0x1242cc52f0b99)) (q (w 0x173a30ec61f0c3a 0x71419e461f8b0a 0xf342e2433d8396 0x1c341a987128b8b) (w 0x1ca41a9872090b7 0x21761c385ca86a7 0x64a42fc2190471 0x20cc0c4486182b2))) (q (q (w 0x191632281889067 0x11ba431c555048d 0x195c1b748658aa2 0x219e16181928caf) (w 0xb6e16d82c90325 0x892434c1a90475 0x13ec23d4095812a 0x21ae2a985ec844b)) (q (w 0x185e30c86170009 0xdf22e1c4d90b85 0x20b423f461981a6 0x9342a78244905b) (w 0x93618186d0848b 0xf82436c4dd0b95 0x19c041486f884e 0x8b42a985ce90e3)))))) (q (q (q (q (q (w 0x21d60fd808290e7 0x8b23fac59f0fe9 0x23c07d48778146 0x21061788840811f) (w 0x15e243cc4050b95 0x173214fc29f053a 0x197a43dc4e3057a 0xb8a32ac36f0caa)) (q (w 0x73403c4295852a 0xb3e16788668cbf 0x3fc07e83ad0c31 0x11ea30cc34d0fae) (w 0x116a3ebc47f0726 0x104430f48678742 0xe3c29f487d857e 0x73403d487f8a8a))) (q (q (w 0x176c23b82389103 0xcfc27d830888ef 0x220e2dd82d30bb6 0x176c2b881a10471) (w 0x14142f44885834e 0x62c0c68322910f 0x222e21c83dc9113 0x22362d683cf07c5)) (q (w 0x124e2a184930a8d 0x16b4187843b0bf1 0xb4c3dd82ce911f 0xb1416a81929123) (w 0xb56233848c858b 0x224e2d884110b9d 0x4fc11c48958b0a 0x96209fc18d0436)))) (q (q (q (w 0xeac2934897809a 0x143c28887fc9133 0x227623584989137 0xb5244fc0450189) (w 0xc2c16248a18a0a 0x212a451c343068a 0x7f40f98193058a 0x1544245484b9146)) (q (w 0x13740b784709147 0x5be23388a10b06 0x1182450c3bd08c1 0x10e423048a5887a) (w 0x105c22e48a7877a 0xafc44948a98866 0x22ae26e85cc9127 0x1e543e2842d0da5))) (q (q (w 0x1140148060915b 0x22be06280c104b2 0x22c606280290181 0x31406080ab0f95) (w 0x22ce0e283428f97 0xc1c18581fd0325 0x1f7a45ac33f068a 0x22e620288b78af6)) (q (w 0x1f3245dc3070325 0x10b621688bd8b2e 0x9562d3830f04a9 0xf8245fc56107c1) (w 0x225c00c48c18ade 0xf961f083e50126 0x1f2a447c60b111d 0x230e10481670026))))) (q (q (q (q (w 0x96a462c3e90ea9 0x68446188c78b56 0x592461c16b10be 0x184c46188c9913e) (w 0x5ac413833b067e 0x57c167482784be 0x1a8c35988c38fba 0x1e42465c2d10d3e)) (q (w 0x1f740af82cf07d2 0x233612d85ad118a 0x104446688b70e69 0x1c8a465c8cb0546) (w 0x230e3a987831186 0x2244399815f0fb9 0x9ac46188cb0ec2 0x1d8630582d304be))) (q (q (w 0x96c2d388950f7d 0x1e0c359826b0e5e 0xd0c0e282cf1122 0xb44151825f0ec2) (w 0xdec2e342d1904e 0x1db22e3c34f06a2 0x302359c4bf095e 0x592168c2d104be)) (q (w 0x8ec05e8219008a 0x1d8627685da8e5f 0x209e0b581cb1191 0x136426a85db0f75) (w 0x217c1a281a10326 0x227c3ee44d99122 0x64c448c75b0f77 0x1cbc42f83450342)))) (q (q (q (w 0x1d6c3dd80c0912b 0x1dfa3adc895059e 0x206244ac7850a0a 0x1ecc45688198b2e) (w 0x1eea456c7c50f82 0xcd439788910b8e 0xc1c128875b0c22 0x72c4138219061e)) (q (w 0x94612f816b05a2 0x9ac391821904a9 0x1e4a168c25f0f12 0x1844309879502de) (w 0x68409b83450f1a 0xc2c0c982cf10be 0x5be3c8825f060e 0x201a0d0c6131159))) (q (q (w 0x90410d8335838e 0x5ba120c3450476 0x16ac3c7416f895e 0x16542d6879702de) (w 0x86412a825304b2 0x184426c416f84be 0x165618583070b92 0xc3417481a109b1)) (q (w 0x6862ca830b060e 0x6841f4842d0d8d 0x68618682e907b2 0x16ac0d083e905a1) (w 0x8640b7825504b2 0x5be12f825304be 0x8e20d0c4271179 0x118a12ac55f0aea))))))) (q (q (q (q (q (q (w 0xb8400242d1871e 0x10b621983de85c3 0x1c8226cc43b07bd 0x1656391857587e2) (w 0x16522e3c3bb0a6d 0x9440b7472f84d6 0xf8c462416f8e5e 0x1143ee834d0ea6)) (q (w 0x30410c80c504b2 0x97c0b7855b0ac2 0x58c12c416f8e5e 0x1cbe1f4879484a3) (w 0xc5a3adc2930645 0x63c17243178636 0x164c09d823c85cb 0x96c0e582588f77))) (q (q (w 0xfa439e47dd8432 0x1d6a403c5ad0e7b 0x8f23adc25b0fba 0x10ec3ed482790d2) (w 0x1cec40388ae8fb7 0x1cdc38e82190f96 0x97c0b5827304d6 0x1414299416f82de)) (q (w 0x1cf639e873a8e6f 0x1f2e0f281e30d25 0x1c72403c2970af1 0x94a434c27304d6) (w 0xc5c12d4891838a 0x1f74313875a915b 0x22b2313c2190476 0x170c2fb475b8b4e)))) (q (q (q (w 0x1a240f38784915b 0x207e121881e915f 0x230e37383e90dc9 0x9ac36d481f903e) (w 0x5be0b7825f103e 0x224618588910685 0x1172462c21f04ad 0x101445e88c9884e)) (q (w 0x5bc1f4870e9197 0xb1c0c948cd84e2 0xc3c12b48cf85ae 0xf8c023801891a3) (w 0x234e2d685770442 0x18403583c310e9 0x10e40c9837d1102 0xc1c18580450866))) (q (q (w 0x95c12c83e5061a 0x30406288b111a6 0x1c5c46687110b5a 0x9c413987090e16) (w 0xf960b7825f02d6 0xb9e0c5818f05cd 0x224a384c46b092d 0x140c25047118b0e)) (q (w 0x9c413587068e2f 0x1b621f2c16f07ca 0x5be0b783e504e2 0x17f42fc851d0b85) (w 0x1ecc15c86ae87cb 0x224e15c86a490eb 0x12ec3b948cd8eea 0x8643f448d3897e))))) (q (q (q (q (w 0x23562b684808fd3 0x13542ed48d78bb2 0xcfc11d82410ae2 0x15942fe424185a6) (w 0x12444045fb8bf6 0x197e024865e8bfb 0x1492294c4d70a51 0xd341b5452589ae)) (q (w 0xda61a6836886d7 0xd6a1e8c34f07a1 0x4540b2435b8696 0x5a608a816882cb) (w 0x149a0b3c11502cd 0x135427f452789ae 0x135626a850089ff 0x50209ec1130279))) (q (q (w 0xa7404a41418226 0xa7613c87e8812b 0x226219ac1130669 0x133427544d789ae) (w 0x13a626684e889d7 0x5520a9c10f02a5 0xd1c1af410f821e 0xd7e267851282ab)) (q (w 0x4aa234c4d108d1 0x163c41e412b821a 0x8962c782248a03 0x235a289c59d0bc5) (w 0xb7444247e98b1e 0x4fe0c8813e907b 0x220a0c8c4cf1135 0x43424148818b1e)))) (q (q (q (w 0x120e3118004821b 0x1230dc61b0009 0x19040c440058c42 0x188e32181888c43) (w 0xdba0c4c6470311 0x19641b746418ca6 0xdbe32d836e8c87 0x11a2323c66508d1)) (q (w 0x198c23446538cce 0x188633b862088d3 0x11a2320c6770c81 0x19e431b44698cee) (w 0x186e33c861a8c6f 0x18f2311c6790c45 0x19d4323463d8cea 0x1633880048c8f))) (q (q (w 0x18ca0c4c6710311 0x198424146338cc2 0x190e33086428907 0x621bbc3770031) (w 0xd2c00c434f869e 0xd361a680188697 0x621a8c3510031 0xdec00c437386e6)) (q (w 0x196637d801886f7 0x6232dc74f0031 0x1d8c00c46618ea6 0x19963af80188cc7) (w 0x62333c7550031 0x1d6400c46718e3e 0x19de3ab80188ceb 0x6233cc70b0031)))))) (q (q (q (q (q (w 0x1a8c00c46858d0a 0x5e00b837c8033 0xdf2351c6dd06f9 0x4c1be400d801a) (w 0xdf637786a28027 0xd4204ac1170129 0x44432943518232 0x11a608884688ca7)) (q (w 0x1962088c1110c8d 0x1b8432d46478dae 0x196e37286608cb3 0x1992330c6f30cc5) (w 0x1b9c33346638de2 0x199e36d86708ccb 0x19da338c6ed0ce9 0x1b6433c46758dd2))) (q (q (w 0x19e633f86848cef 0x20f200cc69b0031 0x1814440467f8b22 0xac415986b68c0b) (w 0x12fc25b876a8d0b 0x84c10888328d47 0x84e114822d0242 0x127236ec5831155)) (q (w 0x71c10546e78b56 0x994107822c8417 0x1bbe18b87fe8ddb 0x9bc379c2f7065d) (w 0x7a426e85c68df7 0xfa41f687648e17 0x1bee15886fa8e3f 0x20c42fc81d30641)))) (q (q (q (w 0xbc439a43218b76 0x7a4198474f85ee 0x1d5613487c68ea7 0x1d5e3bb84b50f59) (w 0x1d6636584b50d89 0x1d7e25884b90ed5 0x1d8e39484b50e41 0x20f63be84b50ec9)) (q (w 0x22063be84b10f09 0x220e2bd857d0f55 0x1c82442c3bd08b1 0x1dd244cc6c505e2) (w 0x171a3d5c7ab096a 0x162c11545c78972 0x7ec45d489b8246 0x22ae1a2833f03e2))) (q (q (w 0x7c445dc30b0685 0x1fa455c8ab119e 0x8e246bc1c703a2 0x64c09f821b0066) (w 0xd1419f867f038e 0x69c400413f8482 0x20ca120c3110bba 0x17e20a6c147029a)) (q (w 0x164409f48018b76 0x7c40c9413f85a6 0x15bc1f148d983f6 0x23760a582d491b7) (w 0x106246fc1e50665 0x10662de8447079a 0x16f610e83cf0131 0x217a470c5a51001))))) (q (q (q (q (w 0x16fc2ee48e384ea 0xb040c4864e91cb 0xb0621385ec8313 0x1772327c14b091d) (w 0x154c12348e7872e 0x34009866091d3 0x9d412b48eb8f7e 0x23be17e85ec91db)) (q (w 0x133426985cd0f71 0x23ce2d886dc91e3 0x173a47ac44d07bd 0x16942ff48f78b6a) (w 0x6d40db85ea91f3 0x6d40d988e911f7 0x23f6300883091d3 0x123a47fc4d108e1))) (q (q (w 0x6d412349018aaa 0x241615488f69207 0x241e01e803f091d 0x1512484c2e9048d) (w 0xb4c42f45458a2a 0x1fea485c2750b22 0x23fa486c2ed0b72 0x65c2e648ff899a)) (q (w 0xbb4197490f89ce 0x244e43285cc9223 0xd2a476c21911d9 0x18c40664915806e) (w 0x139c41d890e819b 0x20ee01181728c63 0x23b216ac59905a9 0x46c0bb48ed8b5a)))) (q (q (q (w 0x24560898914921f 0xf8248bc42707bd 0xd7448b49198aee 0x24762dc85ea9237) (w 0x13a248fc51b1061 0xd7a321c6430cd6 0x16cc2e7466b8ce6 0x244615489108ce7)) (q (w 0x1262490c2f50661 0x2372491c51902c2 0x4c33248dd8b36 0x1e463c88017001a) (w 0x17be2f8854d0bdd 0xf922f8c5bf0bc1 0x22b2492c6090612 0x18240fe81f30612))) (q (q (w 0x249e1ae83de915b 0x176a494c5bf0bb5 0x24ae0c9883709ea 0x1efe3df801711d5) (w 0x17ba475c59f0bd5 0x1684327492d8a06 0x7f40f981928c9f 0x45c0898238925f)) (q (w 0xf9c2b9849c9263 0x24d60e985249267 0xd3a470c8e11062 0x1a40764937879e) (w 0xbbc0a782469273 0xacc2e6493b8b42 0x3ec0e88078927b 0x394037493f81fa)))))))) (q (q (q (q (q (q (q (w 0x2140d2802f0732 0x109c3fd402f8102 0x69627685d881cb 0x314059800f00c1) (w 0x233c49788ba8733 0x1bf24a0c8b5058e 0x16ac128494387e2 0x244e2c1891284a3)) (q (w 0x22b62d185151159 0xf8c21c804706d5 0x13bc23e494587c2 0x250e4a186fe928f) (w 0x11ba38bc7170bdd 0x183c4a0446f89b6 0x252602d80c69283 0x20441f1494b815a))) (q (q (w 0x253e02b80c4929b 0x1c0e37e84ad0e05 0x11ea03cc07901fd 0x1c124a8c4f1026e) (w 0x11ac23d47058972 0x221e2ce888692a7 0x1fda4aac8d90675 0xa040df47f78b62)) (q (w 0x83c2cd8248837f 0x216642c85ea92af 0x17ea4acc20f0ab1 0xfc43a6495b8a3a) (w 0x18c05680ec92bb 0x25764ae875080c7 0x257e2d185150be9 0x1f4a433c43910cd)))) (q (q (q (w 0x40c417406d80da 0x146c21f85fa92c3 0x259621d846092c7 0x28c4b3c2b10459) (w 0x15fc134820f12d3 0x25b62d483e292d7 0x2fa4b7c4f90bc1 0x25c605680ed004e)) (q (w 0xf8a4b9c3bf08c1 0xcc21d4c3e10752 0x16c43fa497583c6 0x25e61b183de92ef) (w 0x11fa4bdc4ed08f5 0x24d42fc497d86b6 0x98411649358bea 0x1f524bfc20f0b0e))) (q (q (w 0x163c0d247d58b36 0x26062b288c0834b 0x2ca168c2d10621 0x260e06280bf0506) (w 0x16f24c2c5050fed 0x41419945bd8156 0x24a62768928930f 0x25e24c4c1c70a85)) (q (w 0x10cc409498b8872 0x263602780be9027 0xcb23b0c58f0ec1 0xadc42b498f85e6) (w 0x2646179824890af 0x13521ddc3bb0a69 0xf341f04993835a 0x265e16f8230932b))))) (q (q (q (q (w 0xf72265c16b0995 0x88412c499986d6 0x178426d85369337 0x7940808332933b) (w 0xd241a3881a933f 0x206e2d6825c868f 0x30a4d0c30f04a5 0xc424d1c02d006a)) (q (w 0x11c4a649a58526 0x3144d3c5ad008a 0x26ae0eb832c9353 0x1bea4d6c42708b5) (w 0x10fc48f46fb8202 0x169c18e825c923f 0x3400b865a935f 0x196a4d8c7830026))) (q (q (w 0x24da4d9c0ab0162 0x16a41ef83e106ce 0x7260e48526926f 0x26d6099821b0471) (w 0x125a3fcc1ed0ff1 0x16a41b449b78b46 0xdba4dcc4990936 0x21124ddc38907ea)) (q (w 0xdc09e48458b56 0x64c16685f0937b 0x10541e688128be3 0x36614c80d89027) (w 0x26fe25684b90f61 0x17640d682930325 0xb844dd49c18bba 0x173c11685cd0046)))) (q (q (q (w 0xa40bd49bb8456 0x36407d49c38066 0x271e0ce85d2938b 0x27260ea83b30a49) (w 0x271e15e89c70455 0xb8e0c5818f05c5 0xcba337c66f06bd 0x273615c89cb8202)) (q (w 0x1b7e37183f10dbd 0x176a371c1611139 0x89227fc41b09fe 0xbcc289489d826e) (w 0x27461c9835a939f 0x17fc4e9c56f07cd 0x275e257848c93ab 0xa042c982c31369))) (q (q (w 0x26d61d583688587 0x3021d1c3a308c5 0x16ac37149d98136 0xa1c02e80c68dc7) (w 0x277601b835a93b7 0x277e27983c10a8d 0x1182168c41b05a1 0xb6421049e1878a)) (q (w 0x27961e0846293c7 0x194a088c3490221 0xd2423446538692 0x11a630789e28693) (w 0x24a216ac4a505a9 0x16741a349298b1e 0x12ce259870a868f 0x23a2385c5ad1299)))))) (q (q (q (q (q (w 0x169447048e98b3e 0x22ae30888aa91c3 0x24aa4a6c26912ad 0x654318492b8b22) (w 0x255e13e80c08c63 0x126e24d8567093d 0x1bb224fc4a711b9 0x160c31846ed8b02)) (q (w 0x237620f89968c63 0x20ca381c6b30e05 0x6d4146808b120e 0x92c0b8822f0456) (w 0x52c2d0820f107e 0x65c11548338dbe 0x52c107883302e2 0x20cc00e822e9067))) (q (q (w 0x162c0b9895d041e 0x48c233814b094e 0x8ba0b9c49f099e 0x180c41844678252) (w 0x129e0a5824a893f 0x2772419c3930621 0x218c24649078722 0x265e0db81b510c7)) (q (w 0x278e2dd85a70af1 0xb7627a82dd0621 0x2ca27ac43b13c1 0x25224f3c00f000e) (w 0x2ac06049498162 0x165c2cd873493d3 0x1ea425a877293d7 0x14842ff47a98ebe)))) (q (q (q (w 0xe8e1d1845c93db 0xf9a4f7c41f0bc1 0x117a4f8c5a50876 0x14d24f9c3c1083a) (w 0x2e24fac1b3037a 0x27de1248247007a 0xf7a4fcc04d07bd 0x10f449b49fb808e)) (q (w 0x1ff24fec0150012 0x11cc238838709be 0x1f542f543878dbe 0xf0c1df800c89bf) (w 0x64636f81908fab 0x532109c6df0425 0x1b7c30b414d8dbe 0x1636f80048c2f))) (q (q (w 0xb8230dc6df0c35 0x1b7c30e42e18dbe 0x120e36f84828c3b 0x192a324c6df0c91) (w 0x1b7c322464b8dbe 0x188636f86208c8b 0x1ff2311c6df0c45 0x1b7c0c447fd8dbe)) (q (w 0x1b7e36f89ba8313 0x43a2a7c54f10d5 0x5ea31fc4830c7e 0x120c31c486b80be) (w 0x18f40a946398256 0x4c33a41538c8a 0x18f63cf8017001a 0xf3c3cfc5ad07c1))))) (q (q (q (q (w 0x20ce1c888329377 0x27fe0c1802b02f9 0x28062cb85990f69 0x1f72430c11510c1) (w 0x27ec05f4a0384f2 0x15a413e8256940b 0x19742094a078aee 0xdac1ef44138c82)) (q (w 0x8c31c4641926e 0x1fa31cc22b045a 0x1fe02d88d900ca 0x142c2f4839d0a61) (w 0x1604093822a8cbb 0xd7e0db835e824f 0x236620880a310e5 0x1eee05882790f75))) (q (q (w 0x116a504c3170bfd 0x25a21cbc397071e 0xfc43bc49698b1a 0x1dc2505c71f0ece) (w 0x344d8877187e2 0x28360918176801b 0x283e24c804d092d 0x91a3b8c7710f05)) (q (w 0x16643c1c20f0296 0x9943ec4a1184e2 0x178e2d885e28fb3 0x1ff20c8c42b0321) (w 0x26c3764a1389c6 0x285e0b78942942b 0x20ba212c42508b9 0x153c1234a198202)))) (q (q (q (w 0x287640883e09437 0x263a093c2af024d 0xf6c122498f84d2 0x66c0cf847087b7) (w 0x52c48088248337 0x186c31544718b3a 0x10242e5461b842e 0xae4196462b8b66)) (q (w 0x287e2138a1a9203 0x52c238891b1435 0x11c41ed8a1a9443 0xf6e0a582f30b3a) (w 0x1732284c5090ff9 0xbcc2f14a238b62 0x289645889368bc7 0xdaa2f1c59d0bc5))) (q (q (w 0x8441154a278096 0x10a428785e89453 0x188631086688853 0x11ca0a6c14d091d) (w 0x2472092c12506ae 0x14b43fb42ed85da 0x11ce10b855886af 0x123e32281490c39)) (q (w 0x172a296c1e50659 0x1732334c5b307ea 0x19122dac5b5055a 0x65c3fe4a2b8a1a) (w 0x28be0f0832c945b 0x188c31d4a31856e 0x28d6174832e9467 0x13842e583810a61))))))) (q (q (q (q (q (q (w 0x14c6519810e8703 0x144a2e5c65f01fd 0xcb2451c5051146 0x3dc1974a3383c6) (w 0x28e6081832e946f 0x221c246c5510919 0x5b41154a3b8a0a 0x18ba0b6c32d107e)) (q (w 0x1f624fbc9f7000a 0x163c23d4a3d8b36 0x2906052861c947f 0xe761cf839d0a69) (w 0x2002012c02502ed 0x102433948018c06 0x139c2e646738afe 0x237630688dc89cf))) (q (q (w 0x290e3d687a50f86 0x202a273c2b709cd 0x126a405c0af04f2 0x9e440b449b925a) (w 0x24b613e89a0902f 0x268616986110689 0x2342010c0210049 0x58c24e402584fa)) (q (w 0xc2c08a819291a3 0x1dc412b8259060e 0x7600e883a948b 0x268240bc219102d) (w 0xabc114483b8506 0x16e44774229823a 0x291e28685ee91df 0x48c107811d0219)))) (q (q (q (w 0x962d38024821b 0x1912091c5a704b9 0x1ab20edc1df03b6 0x1a920efc799083e) (w 0x28a2524c769083e 0xc3c2fc4a29855a 0x52c2484a4b8b4e 0x1c9c30687308923)) (q (w 0x293e2608478949b 0x293a528c1e50a6d 0x1dc41844a4f88d6 0x64e3b881928613) (w 0xb6a166c7710599 0x1dc441a42db8ee2 0xb3e3b882ce906b 0x1812162c7710589))) (q (q (w 0x1dc430c46058ee2 0xcd63b883348c33 0x22d218bc771062d 0x1dc446748b58ee2) (w 0x20de3b88836919f 0x1d6a313c7710c4d 0x1dc4377475b8ee2 0x4fe3b8813e8ddf)) (q (w 0x4a120c7710481 0x1dc400b40138ee2 0x24ae3b8892a802f 0x24ba492c7711249) (w 0x1dc4456492f8ee2 0x25063b88940915b 0x2552425c7711095 0x1dc445549558ee2))))) (q (q (q (q (w 0x27063b889c09157 0x17c23fcc7710ff1 0x1dc43ea45f18ee2 0x28263b88a088fab) (w 0x218203fc77100fd 0x3433b47718ee2 0x1644498813e8cef 0x5c333413f85a6)) (q (w 0x4c3384861801a 0x19da529c00d002e 0x191a33bc0170026 0x13fa323c00d002e) (w 0x1fe412082c30b7e 0x26840df81ed0cfe 0x1fe20dfc59105a6 0xb0e1a2833f060e))) (q (q (w 0xb1c46787f91175 0x271407f42c38586 0xacc2e9407580ea 0x18e40ca832c858f) (w 0xabc32444ff8456 0x44c11e47f9854a 0xc7c4f64117822e 0x140c2fd431f8b46)) (q (w 0xc6418a81928bf7 0x5c0098018862b 0x6a418848bb801a 0xc4600986468353) (w 0x64a323c01310c1 0x7741984307860e 0x18440df41dd85de 0x21861508192837f)))) (q (q (q (w 0x6fa183c30b060d 0x17aa0dfc5911262 0xd7c196430b8a1a 0x1834442435f8bd6) (w 0x212e309884a93db 0x2956309860d0e91 0x14ca52bc8fb0659 0x24bc1a04a598a1a)) (q (w 0x297626b849894b7 0x8644138a450c4d 0x298628c849894bf 0x1834531c3c508c5) (w 0xe461c8835a94cb 0x8da432c86510d9 0x2962436c0af05b6 0xd44e84a5991f6))) (q (q (w 0x8f4533c47f08f6 0x284a2b3c5670ad6 0x107400b4a1389c2 0x15441c34a69882e) (w 0x29ae0de85ea870f 0x127a536c41f08b9 0x295a537c51f0b46 0x27242ff4a5785ea)) (q (w 0x225c1a649c981fe 0x29c60e28168912f 0x102620784090ff9 0x1922207c62109d1) (w 0xc6412e46218c66 0x83c13089908c67 0x29ce17b88189323 0x902086c1210219)))))) (q (q (q (q (q (w 0x86c23b4241838e 0x24c433f81930b7e 0x7c616989a103e2 0x256223bc1cf04a5) (w 0xb5c41949598b1a 0x11ec01b89bd06b6 0x163c27684c108f2 0x142c1c349a188d6)) (q (w 0x23bc2f785ed0a1a 0x25ee2c7897a870f 0x46436b84b70dd6 0x1bf2375c4a30226) (w 0x297424e46fd91a6 0x5ac37586f0937b 0x4c32c46eb8976 0x233a378c017001a))) (q (q (w 0x24ba52ec53f0a32 0x145c3df492f9252 0x248c0c94a758a2a 0x254a491c56d0b7e) (w 0x120c3fc49538982 0x18ce0b086328ff3 0x6a627d81a90449 0x8aa112c5070a11)) (q (w 0x16ac319411d823a 0xffe1ff80da8a0f 0x25e04b840107a1 0xa8610f88450542) (w 0x1eea028c05102e9 0x180c48f44018432 0x13d630384f48a13 0x1fb2319c60d13bd)))) (q (q (q (w 0x15ec42347bb8b2e 0x8a61368228908b 0x119a423c59f1321 0x169c50444678b16) (w 0x247e2d489328b17 0x1242499c5ad1439 0x162409244918b42 0x16262c3887a824b)) (q (w 0x6fa214c59d0851 0x161c49e41bf8502 0xb1e2c382c68503 0x271a161c27b0585) (w 0x2c03f487b8b0e 0x23662c388d880ff 0x286a238c26708e1 0x10f4512493d8b3e))) (q (q (w 0x1d600780749323 0x284a2b3c55b0acd 0x167451d49c7899a 0x896267822493bf) (w 0x265a313c1170c4d 0x99c1ed4997829e 0x7c62c781f087b7 0x1e0a26fc59709bd)) (q (w 0x98c08647838b3e 0x1b7e2c386de821b 0x23620dfc2d3037d 0xde403a4a09857e) (w 0x265e2d0899680eb 0x1e0a0f8c61103e1 0x67c299478384c6 0x14f428c88369427))))) (q (q (q (q (w 0x4ec1ad83c11066 0x1304235895308f2 0x14f6276860d0b22 0x25023f9c8e70fe5) (w 0x16dc3fe483384fa 0x250602d80be91cf 0x1c4e38980a30d59 0x1bf209fc283027d)) (q (w 0x1b5a37ec8d30e0a 0xe2c1ad46d78dd6 0x20dc47281928dd7 0x12943b647058b22) (w 0x12b43d348e5896a 0x18e2472c8e50ed6 0x1db20c3c187054a 0x248250dc7730952))) (q (q (w 0x18043d2492183b2 0x106c4d84a1d8c1a 0x9041a24a25882a 0x6ac0a04241867e) (w 0x64a0a0c17d13fe 0x107c35341ab838e 0xaac15d864893ff 0xa8c195899c9477)) (q (w 0x2676108822c8657 0x257430b8629014d 0x14d42728a2a814f 0x195c0ed83b90a6e) (w 0xc040a2883e83b7 0x14de13e80c489cb 0x191a105c8890415 0x192c33546178782)))) (q (q (q (w 0x27405084828c53 0x163c4a946579476 0x27fc1d189b08cd7 0x222615182b105a2) (w 0xd0c1a281cb119d 0x129e10784a69457 0xa1c29f84ed0281 0x1d820a0c4c50ee2)) (q (w 0x10d44af47718ada 0x1e6425a876894ef 0x26fe4df8a1a94f3 0x29ba50dc3a5092d) (w 0xb74382443f887e 0x14f629e89a085bb 0x277a0fac1f50325 0x24c436c47058296))) (q (q (w 0xd0c0e888ce9263 0x80402f8085068a 0x21ac33c4085850e 0x2c0088113022a) (w 0xbac29841d1802a 0x19e64a6824b05de 0x1dda0eec26903b9 0x12e4390486b8972)) (q (w 0x12d439c494d8e62 0x12d435649a18e82 0x21ae43587c293bf 0x29be35284b90d69) (w 0x29ee3a184ad0e71 0x29f63da84ad0eed 0x272a53fc3ed0ed9 0xd1c3ae49cb8562))))))))) (q (q (q (q (q (q (q (q (w 0x61e1088186868f 0x272a540c1d7131d 0xbd419649cb85ee 0x29e04580a69507) (w 0x42608381090cf5 0x14921c3c80f070d 0xfc43b745258756 0xa043a2480f8f02)) (q (w 0x133c4eb4a858e2a 0xf3c4a244d189a2 0x1c2628b870893af 0x123a543c56107b9) (w 0x32c148448f828a 0x125c02681648197 0x72c4594a898932 0x238630188e09167))) (q (q (w 0x972545c41508b9 0x10cc5454a8d809a 0x292e21a8a4a951f 0xb4c09b8307067d) (w 0x17aa485c90b04ea 0x14f43814a91891a 0x14f630886d70dfa 0x2ca36bc891119d)) (q (w 0x16b41f146fd802e 0xf1c36b82d08e07 0x20cc30883a308c6 0x26c236bc27d1156) (w 0x1b5a419c79107d2 0x4fa36bc27d103e 0x9f440f82c31216 0x22c41cc48918c22)))) (q (q (q (w 0xb0c455889112ae 0x9f436b841f103e 0x15cc25042c38c22 0x127a1ccc5a907ba) (w 0x4c1b5449f8b4a 0x11841ef84a18742 0x1b5e20d84150c22 0x5c00680611305)) (q (w 0x1b5c21c881f8026 0x224620a841f0836 0x105420f841b103d 0x10e41b083de903f) (w 0x207e448881f1157 0x28343be890f0fd1 0x1543c288af097a 0x1c3c1e0838f0716))) (q (q (w 0x1d944d886ff0d12 0x10cc1d18463142e 0x1c4a37fc61108ba 0x226c1c7838b0fd2) (w 0x28c08d869d1176 0x83c2c686ed0456 0x1bc21c5c2a305b2 0xe2c168869d87e2)) (q (w 0x118c30883a3142e 0x1bfc308845d0866 0xe2e37f82c30aea 0x17b4285819d11cd) (w 0x171c2f7817711de 0x233c38c81b103ce 0xb441e0830300aa 0x1a042cf84bf06fe))))) (q (q (q (q (w 0x1bd438686770d7a 0xe2c38a87070e36 0x109c219843b087a 0x207c231845d0746) (w 0x184450b82c312ba 0x1b6433b83c303cf 0x117421983a308c6 0x16a438b45758c22)) (q (w 0x1e0c49e8a530286 0xd341a886bb0606 0xc4432387bf06fa 0xf0c3ea8013002e) (w 0x10ec21e85750716 0x11741d184270866 0x285c30882c308c6 0x4c1be864086a3))) (q (q (w 0x106c1df84570faa 0x10e434e438b882a 0x105420d861108c2 0xe941cc86d68aeb) (w 0x79c08a837d0742 0x105420d84570716 0xd461a8857506a2 0x1b9421c897303cd)) (q (w 0x79e1a88611144a 0x10cc37f83c31361 0x79c231845d0746 0x25ca0f3c61106a2) (w 0x52c52943518872 0x14f40b289b902e2 0x72400983110c8e 0x8e408d847506a2)))) (q (q (q (w 0xa6c10d81f10bb6 0x71c20a81930412 0xcfc16882410c0a 0x24c40eb867f125e) (w 0x20ec09f828305a6 0x285c0f382270b22 0x1ba09fc6110586 0x28ac46b83c31386)) (q (w 0x31c16b88cf010a 0xd141a181d11042 0x184403e820100be 0x10b400b406f850e) (w 0x5044f380b306d6 0x20840c7818b037e 0x18440f6834303a6 0x1bf2042c13f050e))) (q (q (w 0x2141e38463082a 0x7b4410806f037e 0x1be308813f050e 0xdb2042c55b0fc5) (w 0x506390872306a6 0x1c3c0e3c85b06d9 0x130c0a086ed0e1a 0xb0c2b684990946)) (q (w 0xd1415188b3037e 0x18440f6834303a6 0x1c320e4c3b7050e 0x163c0df854b038e) (w 0x126425181410dda 0x7242ec855f0b1e 0x2141f1894506ba 0x2cc06283cf009e)))))) (q (q (q (q (q (w 0x106c23183b7071e 0x6fc161809b00de 0xd1415188211166 0x18440f6834303a6) (w 0xa1c060813f050e 0x270c4ed406f827e 0x18440f688b300de 0xb42037c13f050e)) (q (w 0x1844005800d119e 0x1b9405186ec810b 0x233c36d86d90d36 0xb0c16882a305b2) (w 0x196a0a0c1bf0c22 0x1bc400981bf87e2 0x2140a081c7802e 0x4fc3088a8f00de))) (q (q (w 0x2162ad8a8680df 0x10e423083a107bd 0x236a037c61100de 0x15242e9413f8aca) (w 0xff422941418ba2 0x26da0e4c3df07c6 0x18e20e8c51f06c2 0x20020f3c4e309ba)) (q (w 0x1faa0f6c5a50876 0x9f442541f1861a 0x47615e811c8413 0x15bc2d780e507c1) (w 0x101c1b740e58aca 0xb4e2bb83dc8483 0xd3c1ee42d78ad6 0x19b42754311869a)))) (q (q (q (w 0x200c11d433f8c96 0xd4e11382a30572 0xdae08a81190939 0xcb21bec41706f9) (w 0x13b4335438b8566 0xdf620e837c8747 0x10c21eec3890825 0x10ec24f44078caa)) (q (w 0x10b617984de8827 0x196a1d7c3af07bd 0x10c6008800b002a 0x24f2229c4af08e1) (w 0x52c17984531236 0x115e1f8865888a7 0x10c4008800b002a 0x11d627c84808863))) (q (q (w 0x12062dd86010ec1 0x83c04f80a513ed 0x40c32681ea893f 0xeb41d989d483d7) (w 0x290226fc0ff0b4a 0xeb407d44e3813e 0x1b92275c3df127e 0x182c4b2445788ae)) (q (w 0x46408987d689f3 0x14f617d891c8233 0x11722a4c3030f05 0x109c3e7454b871a) (w 0xbcc42c898e8abf 0x115a2bac57b0b62 0xf7a008c00b0022 0xf8a22bc431069a))))) (q (q (q (q (w 0x10c41a785c7869a 0x199c17986608ba3 0x17422e9c5ad0b4a 0x206433845db8b4a) (w 0x198421385d10b52 0xf8a22bc4570bb6 0xd3c1a684570ba6 0xfcc37844578862)) (q (w 0xc0c35d880d0c7a 0xd341f185ad0cce 0xdcc1bd8377069e 0x73c29345d38862) (w 0xc422edc49d092e 0x245c40c4311884e 0x10c41a685a90ce2 0x171a2e8c5d10ba6))) (q (q (w 0xd3c2e886610b4a 0xfb43c845c78862 0xdec1b983770b8e 0x1d21bbc6590862) (w 0x142c3dd40758882 0x2c4332437b873a 0x40c19943ed8156 0xf0c3df433383c6)) (q (w 0xd843844441877e 0x174e22389948ba3 0x1b72302c1e50715 0x87c0c946398aa6) (w 0xeac1d74647948a 0x16a41b0888a875f 0x39c14a80ec8c9b 0xa5615c898681cf)))) (q (q (q (w 0x265232ac27d1351 0x2441a646618866 0x98419740338066 0x1902048c2b905e6) (w 0x40c4ba4641887a 0x19c630385448cd7 0x1b61ba841d00d9 0x1ea33bc0ad017d)) (q (w 0xa4c19241d583aa 0x1a062858408864b 0x203234dc8b908bd 0x3dc203469d86ba) (w 0x1b5e1f8870c8d7b 0x123a237c46f0a7d 0x233c497453f842a 0x88c04c41f383e6))) (q (q (w 0x88e2d485d08133 0xf9a2e8c4ef149d 0xecc0ea46d98b5a 0xe843e885de83ab) (w 0xbcc47543b3874a 0x178429c85dc8bbf 0x7ce30781f28bbb 0x238236ec35d0915)) (q (w 0x85414846e58876 0x112c2d288fc8deb 0x1304111451b8a36 0x151c30485288447) (w 0x169449245298a82 0x1bfe1b3896c8dfb 0xf7a383c5ad1335 0x246c24846dd8dba))))))) (q (q (q (q (q (q (w 0x15ec51147058e0a 0x1c4e2e089348e13 0x17e44e081d31061 0xa640d547158b76) (w 0x141424688ea8357 0x149a14cc5a105e6 0x2b4036471783a6 0xe541ad406d8012)) (q (w 0x2bc35240318062 0x154c08e43958e1a 0x972386c58710ae 0x16ac0b086e303a6) (w 0x11ac4da86e683a7 0x8ea38cc3cf001e 0x93e10c8293049e 0x8cc23f89d108f5))) (q (q (w 0x164c23582a1118e 0x261e7856f0012 0x2412787190931 0x164c23585ab0126) (w 0x231c11a8a668013 0x15e414f829b0c4a 0x86423585ab0012 0xae435340098b26)) (q (w 0x299c11f42338e76 0x93e09b847b035a 0x86423581610326 0xa4e00480150b26) (w 0x17cc23d84f10e2d 0x9642bc8193046a 0x86404981d304ba 0xeac00480150b26)))) (q (q (q (w 0x11ac14984990dce 0x6b411f40938b56 0x8d62c9813708f6 0x64a149c72f0f0d) (w 0x24049823503a6 0x2610c846b002a 0x8fc0c983d1100d 0xda453384f106f2)) (q (w 0x164c003813b08f6 0x17741c88478802b 0x149c41b84ed1246 0x1b9c24c836503a6) (w 0x164c10c85ab02c6 0x1992049c46b113a 0x24c14fc65b07d2 0xfa43c440938012))) (q (q (w 0xda437342a18f2e 0x20dc0b086e30a46 0x1c09d8a67047e 0x164c10c846b0126) (w 0x135416581928127 0x299c1ac8235047e 0x4ec00a847f08f6 0x1b8c08a8163069a)) (q (w 0x11ac2d58499092e 0x5600485930432 0xc5c04b883710c1 0x24c4f185bb0a42) (w 0x164c10c846b113a 0x4ec1ad4093802a 0xdd426a883508f6 0x16ac2e1857907a2))))) (q (q (q (q (w 0x242c9821908d6 0x25e00a85150126 0x164c10c846b049d 0x14e429d8458822b) (w 0xfec1ba835b08f2 0xa6c2bc83d107fa 0x1b9c26b825d07d6 0x86423585ab02c6)) (q (w 0xa7c00a80090b26 0x45404b81930012 0xff41fd8458812f 0x14e429d8579001a) (w 0xfac26a82970a2e 0x11ec5338359047e 0x64c04b813b08fe 0x164c10c846b0b56))) (q (q (w 0x74c08a8093002a 0x254200ac8c30432 0xddc33140938b26 0x16ac1b388d0812f) (w 0xb2c28b84d483a7 0xd6411f847b001a 0x11ac1a58035122a 0xc442f440358b26)) (q (w 0x15e453a85af0b2e 0x171c1b9834f0cc6 0x171401a847f0276 0x58428181150326) (w 0x16ac24e849706d6 0x74c00485930432 0x135201ac46b002a 0x15e40b08a610baa)))) (q (q (q (w 0x342e283cd0326 0x11ec5338359047e 0x4541a6813b08fe 0x242c982190b56) (w 0xd41b0846b03a6 0x4644be4009802a 0x11ac004800b0226 0xfc43b940098b26)) (q (w 0x561e688488017 0x4ec006835908e9 0x4dc47140358b26 0x4562c98307059e) (w 0x46610c827904a1 0x130408c8401012d 0x1f7408a40098012 0x9d421885ab118e))) (q (q (w 0x209c3778626822b 0x16ac13c81198432 0x45608a84310b26 0x2608a80ab0011) (w 0x20aa08ac3f10e71 0x6dc297839f07ea 0x165c19687fb0bd6 0xa041c485c911e2)) (q (w 0x15ec15987df0b62 0x8d610f833482c3 0xe8a0f1c1e30529 0x93e2768a4f120e) (w 0x20a2128c5531049 0x22dc2e6835f0712 0xfd42d885970af6 0xe7c2bd85b10b9e)))))) (q (q (q (q (q (w 0x1f5212ec7f7117a 0x6642e642758cc2 0x24020ccc2b7065a 0x44c019429b85e6) (w 0x1fe0c6807e8067 0x16d2089c5c11495 0x167c29e429f8b0e 0xc4622583b2859f)) (q (w 0x139219ac5850c55 0x114426f426384c6 0xcfe266833e8697 0x1c3208ec5870239) (w 0x133c314435f84da 0xda608b8a5e86cb 0x13421b5c4af0921 0x167445143758b32))) (q (q (w 0x45e08b81188723 0x15d208cc26f02c1 0x12f40ed41618b2e 0xece4ae849e83b7) (w 0xe1a0f3c58703cd 0x12b43d9438791fe 0x12b439543d18eea 0x133454243eb8e42)) (q (w 0x12640e28a8887f7 0x170453b43fd8a82 0xc5c1f244518c0e 0x71424c43178b4e) (w 0x7162d1856d0b86 0x1f021dac3bd0769 0x25a1f2c7750972 0x67441c4475801a)))) (q (q (q (w 0x6762bd82bd0e12 0x199a172c18b05c9 0x125e1a6834f0e06 0xfd62d983f50b9d) (w 0x10ec30180850e29 0x16b40078998810b 0x12f61f8876c893f 0x240c0b844d18efe)) (q (w 0x137e1f8876889af 0xa3e147828d0491 0x4ec09986eb07f9 0x293c4a9846b0b52) (w 0x25d21fec5930982 0x152c45244e5820a 0x11c3204521887a 0x148e40688b1018a))) (q (q (w 0x149e1df843908b5 0x672297ca7f0f1d 0xacc51c419d84ca 0x9bc504453984de) (w 0x11741c684608a77 0x12ac0a582988a7b 0x150625587368533 0x34e06984170805)) (q (w 0x17e219ec2e70679 0xb82201c5c10892 0x195c37c42e18242 0x112613285811072) (w 0x11c22a2c6090a89 0x2ac44b454b924e 0x1dd22bac2190162 0x16ce3c3857987e2))))) (q (q (q (q (w 0x1f6a2dac2190d85 0xbc433545c3879e 0x7a60f482948b8b 0x7d214ac6d70e1d) (w 0x160c27341f583fe 0xdbc274833489cf 0x10e41ef44e98cda 0x44e30581128b8f)) (q (w 0xf9e1f384950bfd 0x20620d7c031035d 0x25022e6c3911236 0x158c2f045d5815a) (w 0x17763078a5a8ac7 0x17a62dc82fb0de9 0x5a22a5c4af0a95 0x40c3a94169808a))) (q (q (w 0x17433b410385e2 0x17ce4c889370512 0x289a312c3790e25 0x51426b4627875a) (w 0x18a615f86ec89af 0xe1442e462b8146 0x52c12888ea870b 0x1304049464185e6)) (q (w 0x17042fc409388d6 0x183440a46578b46 0x15a413c81168cb7 0x17c14445698ac2) (w 0x190a331c0bf0182 0x17ac1cf87fd0616 0x1bfc04b46438f9a 0x199e1f8873a8ccb)))) (q (q (q (w 0x189229fc2170a7d 0x10dc069466d888a 0x53c4cb81c281a7 0x53e18081bb0a22) (w 0x26520e1c8e90385 0x3e221bc5a5088a 0xc5a07cc0fd0762 0xcf432343178876)) (q (w 0xc1c2d688ed04a6 0xcf615f8708860f 0xec635483e90d4d 0x251233bc04504a5) (w 0xf3c38383c10926 0x125c37881fd035a 0x22c40628661060e 0x82432a88a7116a))) (q (q (w 0xfa43b385ad04fa 0xb0c30986e10eca 0x1da2104c2430ee6 0xc1e3b2820907de) (w 0x1ff2249c92b0529 0x32354c2fd060a 0x10d432b46c386b2 0x1b5e1e18462886b)) (q (w 0x116a370c2b70c95 0x29b213ac43d04ea 0x58c40846e3887a 0x320b1c66506ee) (w 0xd3a1bbc41d082e 0x199605f85d500ae 0x160e26e858310c9 0x924123803d0765)))))))) (q (q (q (q (q (q (q (w 0x50c48f43b3841e 0x14fc12246e79086 0x5b229fc95d0492 0xdb20b6c20f04ce) (w 0x115c419415582aa 0x106c0068013002e 0xacc2cf816c84cf 0xd321b6c2f30b0e)) (q (w 0x11d21a6c37714d2 0x29a420b84578026 0x5c22b4417883a 0x147c2258830802f) (w 0x115e28589c68897 0x50c29881b11379 0x3841164475890a 0x83c13080910fbe))) (q (q (w 0x502048c2b90b0e 0x161c489822d07aa 0x1b5a070c4dd0c72 0x109c40c4141883a) (w 0xf561e0865a84c3 0x147e28e89890bed 0xa522fbc58710e5 0x87414a40af815e)) (q (w 0x15762ae88d4843b 0x14d628688fb0a69 0xc42141c2830529 0xa52188c4f90c16) (w 0x8e414a412d825a 0x8f611e82948473 0xa5212dc25b0529 0x8fc14a423b8476)))) (q (q (q (w 0x8de11b8294847f 0xa52059c2270165 0x2c414a40ab8156 0x16462c882948163) (w 0xa522c9c5930529 0x4c414a4285850a 0x9de13b82948263 0xa5213cc2790529)) (q (w 0x86c14a42198432 0xb2616482948437 0xa52165c2cb0529 0x4dc14a41338266) (w 0x4ee09d8294826f 0x4f2144c2270511 0xb7c14a413d844e 0x18e642f829485bf))) (q (q (w 0x25216dc2db0529 0xa7414a4095844e 0x196e33f8294853b 0xa5233fc8370529) (w 0x95414a46d78eb6 0xb9e11382e684ab 0xa52375c8ed0529 0x26cc14a45bd8b7a)) (q (w 0xb8e11382e28ddf 0xa52378c8dd0529 0x252414a46f593d2 0x1c0e11389e68dff) (w 0xa52386ca030529 0x290c14a44018802 0x1c4e40582948e1f 0xa5238bc8170529))))) (q (q (q (q (w 0x21b414a436986d2 0x159e2b382948e33 0xa5216ec2dd0529 0x207414a435386a6) (w 0x39e11380e68e37 0xa521fdc22707f5 0xd414a4117822e 0x260048294806b)) (q (w 0xa521fec3fd0529 0x15d414a45b58b6a 0xfb61f682948aeb 0xa522f9c2270be5) (w 0x89c33145698ad2 0x24e0498294844f 0x1aa214ac20f10ed 0x101a331c42f0856))) (q (q (w 0x16c42f587cd073e 0xbe417f8648880f 0x14241862f0172 0xa3447d8a2c800b) (w 0x1c2432e85330cd2 0x165c1c087ed0fee 0x160a146c5b10af6 0xcd420487fd06aa)) (q (w 0xb2411f42f989ba 0x153424642c98436 0xcd615486e085ff 0x14624780510905) (w 0x96a1aac2b90c3d 0x10c424b425b84f2 0x91c2aa864e891b 0x125e37780c0891f)))) (q (q (q (w 0x16942e084450be9 0x22f40c887f6888b 0x1c8c161873a8323 0xa4a2a6c7870ef6) (w 0x1ccc2d68a070fde 0xa4c3d187490da6 0x160e0378a0a8527 0x9f44aa818d0c8d)) (q (w 0x12fc0ba80550d1a 0x13c29b40558dd2 0x15418384bb02ea 0x233c2d686eb04e2) (w 0x1ba43c587270e02 0xcea02ac3e90b06 0x16b413d864703ee 0x1ba43c58727119e))) (q (q (w 0x1c844a683ba83ef 0x80c10087310d06 0x184436d88cf0682 0xfa402a81f70586) (w 0x153408a854d0526 0xc040da81b90382 0xba40d882f5060a 0x6d621e85f280ab)) (q (w 0x8f20dcc5690f3d 0x123a0fbc55b0ad6 0x1242100c14b0b42 0x9ee10082e90bf6) (w 0x3c607880f30491 0x3ce0a480b70495 0x1f920a4c3a11149 0x92e21d84f9071a)))))) (q (q (q (q (q (w 0xa4e05680a906e5 0x2322161c14b1085 0x28540604305880a 0x6f40e0883e860f) (w 0x1d9a0e0c2650b36 0x87411d43418972 0xfc10b80b88477 0x12bc1008825048a)) (q (w 0x19141b2862d0296 0x156c45f40b985e6 0xe86303896286e7 0x54a1ddc58112cd) (w 0xa944ce41538082 0x14cc0cf832c891f 0x10441aa419f83c2 0xd5617a8a4683c3))) (q (q (w 0x11ca0cac1951071 0x27d417f43cb8796 0x1046282859d0a6a 0x11ce215842f06dd) (w 0xf641f803d0fb1 0x2022133c41504cd 0xa1c4a145338836 0x204c04a8014850f)) (q (w 0x25609d835a802b 0x1464ae80510c91 0x83c001808b0cf1 0x13fa001c2650b36) (w 0x9a44ae820f0b02 0x167c535883e8117 0xbfc28945358602 0xacc07045138a0a)))) (q (q (q (w 0x138c020848a8a6f 0x17dc322855105fe 0x10615989050b9e 0x251a245c2f30231) (w 0x1a22271c00d0d86 0x1f3c3c441e983d2 0x1e1c2a6c7230d8e 0x1a241f4868a8ab7)) (q (w 0xdc41bc84228ad3 0x6160c2894286e3 0x3021bcc4df0ef5 0x6fa211c2830162) (w 0x1bd432c82830dea 0x195c31244df8506 0x137a2b5c5a50dfa 0x9ac10044238846))) (q (q (w 0x4cc4a144df895a 0x1a7c3e786b88267 0xfc42a645f38d32 0x1ddc3e787208a9b) (w 0x10f421d854d0d8a 0x31432a89fb084e 0xde4141806f0b66 0xa0e3e48a0b0846)) (q (w 0x8f20dfc1bf0cb1 0x1a9210ec0ab043a 0x2ac11d442393be 0x16602c89428477) (w 0x1fc04383a700f5 0x1fe02d818b03f6 0x250a1d3c41d13c9 0x6cc31f41818302))))) (q (q (q (q (w 0xacc134832e8367 0x17d613c86d68a9b 0x17ee22684470c79 0x177c308c39f06c9) (w 0x153e2a9854f0c3f 0xcfa312c0550615 0x8c053433f8706 0x414080867c814f)) (q (w 0x19d408380188707 0x18b605780c0820f 0x2ac00c81010d75 0xe0c1d840198162) (w 0x227c06285b500ae 0x6613c80c10032 0x15c1d881050ad1 0x6403a84310a46))) (q (q (w 0x6613c80c504f2 0x1bbc24683e907d9 0x30412180b10156 0x30200cc2790032) (w 0x6600c80af04f2 0x42434681050d55 0xac0fb870d0e32 0x9e405880bd00b6)) (q (w 0xde203ac0190862 0x253c08340bd8032 0x9e405780ab0212 0x9e406080750032) (w 0xd5c4224019817a 0x117c34d84050652 0x18342994075876e 0x41e2dd87f2817b)))) (q (q (q (w 0x98a084c43d0bf5 0x134c1fd41f78b3e 0xca62d2866c84c7 0x112a1abc5871451) (w 0xdf41a643838b46 0x93e2c7824e869b 0x15d21bec3cf093d 0x181c18b43b184f2)) (q (w 0xa562c68294862f 0x24da136c26d0c09 0x9bc1dd43ed8862 0xf62cd803c8777) (w 0x6e21fdc4cd081d 0x1c03f41b98506 0xd4e159835280ff 0x212207c26911d1))) (q (q (w 0x9a408140858b4a 0x112e28684568207 0xf9a184c3090ad5 0x9a42e243e78b46) (w 0x12362d88a5688af 0x53a13ac5ad04e9 0x2574002414f8b3a 0x7e60fc8942800b)) (q (w 0x250a096c12d1285 0x131c4a142038406 0x130e2618942893f 0x250a262c4c51285) (w 0x7bc4a14205840a 0x17e02f894283df 0x250a02ec05d1285 0x9fc4a141318262))))))) (q (q (q (q (q (q (w 0x9de13b894284ff 0x250a0abc1571285 0x5744a1415982b2 0x4be097894282bb) (w 0x250a09ac1351285 0x56c4a1417982f2 0xa16142894282b7 0x250a0bec17d1285)) (q (w 0x60c4a1417b82f6 0x5fe0bf89428307 0x59a0b2c16b02c9 0x5ac09e416782d6) (w 0x81e0b58206827b 0xa22030c16b00c1 0x1334321416b82d6 0x8540de854e8513))) (q (q (w 0x177c2738249048a 0x6fa0dec5b105e6 0x131e13f805d0e0e 0x13362d6827f04b1) (w 0x26bc18e834b0b95 0x134e0ad81be8697 0x24b4012857107cd 0x24640914533940e)) (q (w 0xf7a2a7c31d0b56 0x12562d585ff092a 0x16ac18e854f1182 0x7e40f781928a9f) (w 0x15ae159897e8ad3 0x15d6179859f0491 0x161e3bc843d0d8d 0x80c309849f0a8d)))) (q (q (q (w 0x20a2a3c3c109de 0x1e5a021c0870086 0x6fa043c7950e12 0x6fa2c6c0c50cee) (w 0x1716062859d80b2 0x8b4011c0230255 0x188c156821106ae 0x2a40df412b8c6e)) (q (w 0x1c1c45881628b97 0x9c4391852b02ba 0x58e1f8825f04ca 0x1b722efc86f0f9d) (w 0x20642f584270aa2 0x14142cb83030bd7 0x1a941f886a68bf7 0x188e1578a2e8c0b))) (q (q (w 0x172a317c05f0189 0x172e06280c1134e 0x116a31bc6670e71 0x35404c463d9436) (w 0x3564c681748133 0x13321a5c44f0695 0x27e40b3444f82ba 0x190e15888d88c7f)) (q (w 0x140c2aa890911f1 0x52c2d084910c9e 0x191e26e833c8923 0x19261ef862701fd) (w 0x13340c1821f0ad1 0x9fc062464f84fe 0x199e05a87f88caf 0x4c60588131046d))))) (q (q (q (q (w 0x59a263c15d098d 0x88438382570396 0x61453881808397 0x96411a81828cd3) (w 0x19403f418384a6 0xd5c170836e80cb 0x42a03fc9c709c2 0x42e15c82a90c42)) (q (w 0x1fc20c1c1830301 0x1be211ac2f50a22 0x160028121003a 0x176433f838d0a3d) (w 0x16442dd84f3020e 0x64c0968184820f 0x20e2022c157008a 0x8c2170c58104ca))) (q (q (w 0x13042768a5d049e 0x56453042f583e6 0x52c4314357898a 0x71e00681c686df) (w 0x27721c6c41b082a 0x15a423c897b0c66 0x8c40d282970ada 0x127c2c784ed0862)) (q (w 0x8c621c8884834b 0x11ba0dcc3b10371 0x14641ab81ef08ca 0x73403b4297898a) (w 0x27844bc880d0732 0x1de21c8361076a 0x26921dac5830e75 0x11640068321071e)))) (q (q (q (w 0xfb43f7879f151e 0x1c542b081ed00de 0x10c42d28383071a 0x249c100400d8876) (w 0x1dc44bd43218606 0x6a401b813c8707 0x13b400483fc806f 0x19c442981c4827b)) (q (w 0x92c00b41a98a2a 0xc4c03241c58652 0x5c1e384350612 0xc4427c824b07da) (w 0x157200bc43b0862 0x19627e813906b2 0xd0a09cc2870689 0x10dc0e34309850e))) (q (q (w 0x27c2125c24b0622 0xd7428183138fa2 0x5bc21d827b06de 0x116022817c8653) (w 0x151443f83bd038d 0x145422884c50406 0x10ec28a83128687 0xf0427b85428627)) (q (w 0xc4e1898361038e 0x1940df8a8d13e1 0xc5c27b85290996 0xdf42b785710022) (w 0x169c21d888f12b6 0xc3c1d081c70782 0x152436940118226 0x1963e287b30e66)))))) (q (q (q (q (q (w 0x71a089c8a7038d 0xd6645388a9074e 0x163c27d812f08f5 0xe3e02e81be86fb) (w 0x1f241bc43a780b2 0x105611083a6877b 0x134a055c0ab022d 0x2ac08b87170162)) (q (w 0x16d220dc2850b4e 0x6120adc27702b6 0x6fc02e81310346 0x1c6426480d70b7a) (w 0x106c0c6812d0b26 0xa742fa870d02b6 0x35e2d282850862 0x17e102805f0309))) (q (q (w 0x612096c2630f71 0xb240f78045071e 0x87424f80af0e32 0x11609982850b26) (w 0x210417881510115 0xebc209408b8b32 0x195c39941518dca 0x8160a885c3074e)) (q (w 0x104c20f83a508bd 0x9de21d86030dca 0x814042896b1491 0xeac39c843108aa) (w 0x1d9c3ba86e50826 0x1384112408587d2 0x2414163887b0082 0x83c2b5893b07a6)))) (q (q (q (w 0x170c1d386570e42 0x166404282b30ce6 0x1db43b9876704de 0xfc43a687390ede) (w 0x15fc1de83e9137e 0x2160a885b28083 0x2bc502838f018d 0x25e432c40c7850a)) (q (w 0x1d5436285231162 0x31c06b86a50e42 0x10c42e18437050a 0x1043b3843b0e72) (w 0x8161f883bd07d2 0x170c04280c71125 0x1d9c102843b0e72 0xef41f4804107e2))) (q (q (w 0x1bb404d80be8083 0x170c1d386570e46 0x1e1c13b86a6840b 0x89610282b30562) (w 0x20342918363092d 0x1a9c39187550d8e 0x10dc14280c701ae 0x89421d84310b86)) (q (w 0x35e1de80410e76 0x170c04280c70465 0xef411280d70876 0x10650580410e76) (w 0x71a042c3d5038d 0x181c21b88a10a7a 0xef402080d78876 0xe8420181c68083))))) (q (q (q (q (w 0xe3438a42258c0e 0x1060208a0a84ef 0x282c020824b0779 0x92e1f783788083) (w 0x10ec2d281b909b1 0x7bc0c241b98862 0x604026866883df 0x12741b381d4809b)) (q (w 0x60a0eac5fd0932 0x74c0ae827f098e 0x11fa14ec4c308d6 0x1f6c21b85610d86) (w 0x36301800c858f 0x130c09a81d1058d 0x1daa163c04108d6 0xacc16387a901c2))) (q (q (w 0xfb400687730eea 0x9bc21d804107e2 0x3865058115077a 0x57421d827f1265) (w 0xf040e342c78082 0x257c2b681a903a2 0x6a622886070876 0x131412584311416)) (q (w 0x5a070c04101c2 0x282c0e8c60b0686 0x38602080e10496 0x8da164c219089d) (w 0x11fc53383931326 0x130c099859308f6 0x11140e3434388d6 0x41e28d8601020e)))) (q (q (q (w 0x299c0c9821b0479 0x24c099859306ae 0xd8e262843108d6 0x9da11cc21b0471) (w 0x9da1d0c43b0c06 0x168c3018591087e 0x92c2bc82778876 0xe96218804101c2)) (q (w 0x31e21d85c3018d 0xeae1f881b90e41 0xf9a1e9c24b01c2 0x97c0a1824705d2) (w 0x5fc10685710aee 0xd6c016823f046e 0xe4c26a81a7035a 0x164c23d847f14ce))) (q (q (w 0x10423584c30266 0x2734362402d8b36 0x264430282691132 0xfc414280c70e72) (w 0x10c41d283d30486 0x282c12580e10082 0x1dea063c0e10506 0x5fe06380e18f92)) (q (w 0x74439d82b30409 0x69e0bf80c70082 0x1e1a0d6c2c71415 0x5fc020800d034e) (w 0x5fa0d3ca0b018e 0x1bfc1f641ad835a 0x1df42598689050a 0x9dc3b28787005a)))))))))) (q (q (q (q (q (q (w 0x69c02084310876 0x6b4391817f0f0a 0x1cea016ca0b018e 0x69c063802d0506) (w 0x10c40d480e0805b 0x10401684c5018e 0x11dc2c5402d9416 0xb5a020c18b0636)) (q (w 0x1043ff88f90a4a 0xd744e985f88083 0x1242063c27b05d2 0xf841ef856f06ba) (w 0x73c0b3417f8b4a 0x48e54685ff0246 0x62e188860b0389 0x1dd20b3c1cd02cd))) (q (q (w 0x15dc09141a782a2 0x1c843cf84d90ade 0x10ec2d2826d05d2 0xfc401681a70c6e) (w 0x62e125818b0496 0x12ec0c5817f09a1 0x92c21d802d04e2 0x62e50583f10ee6)) (q (w 0x5b20d3c30f0a65 0xbc40a28a3d0cce 0x83c13880f31082 0x1a144cf41a98b36) (w 0x1d240e3806d0d6e 0x10ec45581a7086e 0x182c00b41ad81de 0x6b613881ac802f)))) (q (q (q (w 0x1d240d681a90e65 0x6c4ae857f0f72 0x1a7c4a58682835b 0x125440d41c582d6) (w 0x1e7c2b78577039f 0x9b419982e9038a 0xacc21d82711412 0x1a820e2c02d035a)) (q (w 0x10dc0e38a0900da 0x3bc13881c51156 0x18da0d6c02d035a 0x15fc0d6812d0352) (w 0x4b600d895d005a 0x1b4c4c8854f02d5 0x264435f41ad8876 0x282434c41c582d6))) (q (q (w 0x73c18e806d03a3 0x10dc2b78577038e 0x81621d88ab0f3e 0xbac17780511131) (w 0xd7c376816d013e 0x1b0436781e50566 0x5ac0e289910b36 0x5c09681ad040a)) (q (w 0x10c400683ed0036 0x10ec0c582710afe 0x4b601684bb0496 0x71c0368a090d69) (w 0x22ac102843701de 0x5b621d83ed0f82 0x6c4c881a90da1 0xfb43a3873102d6))))) (q (q (q (q (w 0x9c42bf801702da 0x343db875d0876 0x92c218802d025a 0x2722006ca0b0316) (w 0x92a096c52d05d2 0x71a0b6c00d0756 0x62e2b785c10c9a 0xdda0a8c27702a1)) (q (w 0xa8c4b883df06c2 0x6b60b782f10a5a 0x12ec0e2c17f0ed9 0x18da102c43b02de) (w 0x25c1f88205035a 0xa0c21d80af140a 0x92c016816d0b86 0x10ec0bf41ad801a))) (q (q (w 0x23343aa420582de 0x1d0a12fc6370c0a 0xfc412f427b82fe 0xa0c2188151035a) (w 0x6b60b6824b001a 0x5b421d83f10389 0xb4125816f0976 0x1f4c18f82da838b)) (q (w 0xac0138417047e 0x15bc2b0857706c2 0x1f6c21b83df017e 0x10ec0578a05012e) (w 0x10c40e280278b86 0x4b2015c24b001a 0x1f6c43a86cd0ade 0x10ec0b785a502fe)))) (q (q (q (w 0x5bc25d843b04f6 0x78c4a08686812f 0x2c40b783f10c0a 0x16cc015809707da) (w 0x5b40d6843102a2 0x92c21d802d0506 0xc7c03c412d801a 0xd842b783cd01b2)) (q (w 0x20343f7894109d6 0x1c058812d0d82 0x1694016809707da 0x5b42e182830876) (w 0x10c41258151035a 0x299a003c02b001a 0x15bc091402b84aa 0x10ec2d287db09b2))) (q (q (w 0x340dc824a812f 0x1ec425782048247 0x4b42188026825b 0x1c12581230e62) (w 0x1a4a0a8c02d001a 0x54435a81e31282 0x1f0421d83ed0162 0x34096843104ee)) (q (w 0x5bc00381230e62 0x1c3a3802d0496 0x1e505800d0506 0x69c020400d81c2) (w 0x942b8827d061e 0x104c1d783a0804b 0x73c04b40418b4a 0x1043c3826d05d2)))))) (q (q (q (q (q (w 0x1cec2b785610aee 0x10c40dc80250f3e 0x1c391843b0f0a 0x1122006c00d005a) (w 0x166c135820f09ae 0x52c05a8004804b 0x9ac0798a11094e 0x1b1a002c20f0b36)) (q (w 0x5ac00d89910352 0x1dfc00b83ed0e76 0x1d443c0843102fe 0x16041de843b0486) (w 0x9ac00387850976 0x1dfa00bc00d005a 0x9dc28182e906de 0x10c43c3841303da))) (q (q (w 0x166c00387850976 0xef4016800d04d6 0x7a43534041802e 0xfb401380b11282) (w 0x1e14218817f0efe 0x12ec141873b0876 0x9ac0208017077a 0xb40038785001a)) (q (w 0x5e458858c801b 0x1de2013c04902cd 0x1e003800d0e3e 0x42006c2830e39) (w 0x83c08e401183fa 0x142454580848083 0x12621d85a50c0e 0x257c21d853d0315)))) (q (q (q (w 0x1a042c43b0c0e 0x25e505824b01ae 0x19fa06bc2ad11ed 0x169424081070a3a) (w 0x14542288312820f 0x47621d86fd0c0e 0x1c1de80491415 0x282c27a80068093)) (q (w 0xef415983330d12 0xb413980490f0e 0x6e41de4049812e 0x110a024ca0b0092) (w 0x1b1c18e82250782 0xef430380970092 0xca2024c5a7000e 0xb42d2843b018e))) (q (q (w 0x282c2cd80070c0e 0xef40168273018f 0x12604b80490e46 0x1243bf80850779) (w 0x1265058007012e 0xb402484bf0ec9 0x9c41414049812e 0x18240088316810b)) (q (w 0xef425780c68023 0x25c024873b010a 0x445054085805a 0x10c43bf80850e46) (w 0x12439d8007005a 0x282a008c3bd012e 0xef400888ad023a 0x1c04b80490e76))))) (q (q (q (q (w 0x99438e40078862 0x2a404c401184de 0x1c1c1d3402d879e 0x126262815d0c9e) (w 0x17ba042c0cf074d 0x3f204bc3010382 0x16a414e4085810a 0x12b435f87590d9a)) (q (w 0xb4c40d40998d8a 0xc6407f81cd0c4e 0x34407c40c78b5a 0x106423485dd038e) (w 0x122067c43105b2 0x15c42b140498862 0x3e60db836481a3 0x13c409781af08f9))) (q (q (w 0x23140c9411d83f2 0x1732091c431062a 0xf0c0e3412d85e6 0x27b40e3412f877e) (w 0x546306843d13e6 0xf34330856501a5 0xb3428380c681a7 0x15dc1a586150bc2)) (q (w 0x10c43cf856f0ac2 0x59e2868680818f 0x25c20b6c61306b1 0x26441f6845d0672) (w 0x70a0bfc431087a 0x62e18081bb13ea 0x69e15682bd0c89 0x1b642bb80271035)))) (q (w 0x19840e340278c4e 0x64e2188192835b 0xb120d7c4310599 0x10c433f41b78862) (w 0x6ee218834e8373 0xe1c4310925 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2150187977402165231815292388286483),(2,2150192940648261366820086462357535),(3,255),(4,127008962437172),(5,16107044949),(6,100059853537332),(8,105565330546741),(9,119860593524871),(10,5132058769976014962597928430387253),(11,104465954168978),(12,100609676443681),(14,3837174991453258162181),(16,3837233546495422439429),(17,10773348923201055662101),(18,2150192929464553828238399742648326),(19,69521425950588290357911593),(21,604184865318258786297902702644),(22,118210050629779),(23,8154397711225463095432),(24,1613965),(25,896314743211597958),(26,76473007717344430653481012),(27,42540427889220429376047691204699529257),(30,279253966913970183),(32,4611938250246647554089),(33,936845489248239751),(34,8892362056913650090024),(36,8892371093251775979560),(38,574473698805677192465142054952),(40,1182081065117144116862471870495795931863203844),(42,572025328839942191),(44,9195020328),(46,9195003944),(47,8892375579807630630952),(48,648593671881523241),(49,990895282651799685),(50,628949710769930917195077296169),(54,1013422626704695429),(55,139103322169537),(58,5192853998652575074272923622055969),(59,77380144857963515193516239),(60,67102983902949884914958470),(63,11419241682132122102757107653146825179132216885254),(66,8191210140077952933928),(67,9372081014205542219836),(69,2089335796831237555475235190595602),(71,999886538451083406),(72,4686035980413466746909),(73,1085494519158644788),(74,1031436478075674676),(75,572008833413980207),(76,7932811578164216397854),(83,3099219652964123844614),(85,74357940782199960312635444),(87,10537312308),(88,10000310324),(89,702643465285042229),(92,95042914215101600206511034206780497792681252734967838),(94,1139543211977056444),(99,349850154821796666254626183093316803076240),(101,36874525164759746403885085),(102,14499546182396724600850),(103,76473450389648858812768413),(104,1139540462862303411),(105,1013430327111311517),(106,5460704650968820949030),(107,563013731270221877),(108,981889732597473426),(112,1835092),(114,138003138732094),(115,623988277804234892915739033653),(120,35665377961693285634531355),(121,35665377961693286171402247),(124,33854018585804027250221100),(129,508942495712010257),(131,77078356138427325628039220),(132,1004420928095117408),(133,20771337607261432429258640997132517392),(134,21103644531929143198848045331077283846),(135,10847144907794660253702),(136,218259904036963),(137,9445818456959176335564),(138,12885598272),(139,74357940782199960312643636),(140,38388006918186353922916405),(142,8892375604548253098024),(145,9076626847213527859359),(146,3837377684775725506565),(147,3726535067654991265837),(149,65300860881368578053231572153597788200),(150,64984448786244979776823351),(151,123709689569425),(152,846777893941313576),(153,125905154768936),(154,125905155432488),(155,125905692565556),(156,1153027620096835624),(157,125905155432500),(158,76473450493252543580921908),(159,16846086342),(160,1153045213423575185),(164,9445746393866841940127),(166,1315888263718934519309604655732203339942871044),(167,38387232159433359519793199),(168,626470505961059945455249776797),(169,262464748901864310168371920935),(170,54168150451399864465723891528436350982),(171,96218475716648),(172,127005338427432),(173,968374534258720808),(174,127005875298344),(176,4686036006802416959543),(177,8523364098101003886645),(178,819750800901324841),(179,21104030014093996422269803700605632556),(180,1035927981531652233),(181,864792845494951977),(182,1085491219684401309),(183,15099961385),(185,3800484173536549052457),(188,101715899654184),(189,6789194543930004275240),(190,8560118009300832780328),(191,69823768108488132612317341),(192,8560118003803140194344),(193,74357498024312843367677992),(194,8560118009300698333224),(195,19275834343269377731354562526569447430),(196,307041168527758110209454997532),(197,21103888037226468555276393378902065199),(200,2576175535806227546357594954498079),(201,12483674284),(202,35061062630344910472355885),(204,37783433390964441904250925),(205,4280113054993776877613),(206,572025875844210733),(207,34156213156219589822447661),(208,122604070346814),(210,77380587593330983593279528),(211,14610384314609596538926),(212,2353021977261596617894242703106052),(213,860284847150874779),(214,1108009217821360332),(215,139100905914525),(217,252559717098202302111119622148),(218,4685793756448061462810345556123701),(219,106115557081245),(220,139100905914420),(221,116008275722372),(222,21104030026473698899040575318445711382),(223,9798992004),(224,61026586763311),(225,77380587633869974691758132),(227,14631420108),(228,76775866352537745550262430),(229,609136020495963651069638131753),(232,47758325821925536205021214),(233,8560329705974398378119),(234,609136625549358437523426361487),(237,65799361937179488204363274760380432425),(238,508942495712141344),(239,9335079443514820132892),(240,563017029335392285),(243,170159961016855766687563384671111456374790),(245,8032111521261713969911411337601055),(247,72846340749790158718566440),(248,7932969247590541836447),(249,9335137994714264248482),(250,1085469776657268881),(251,571987392802971689),(256,31435871654545605244936233),(257,132504104607784),(259,8855301943827497320489),(260,1013416031312281672),(261,76775644847480476873769104),(265,157908631861047200754963323571792169304070),(268,12282388532),(269,12550823988),(270,1098979475155214388),(273,1085494519158989007),(275,864791193946562613),(276,292763115857453076),(280,9445818456959310553295),(281,864776898751397949),(282,4686036009553746206767),(283,846777896022474804),(284,9002857887516893413428),(285,1098981675520647220),(286,9002839868169239298100),(287,9002857882567748780084),(288,1010196854899879905402200621122),(290,279253966913847318),(293,1835093),(294,8855148793948214386743),(295,1139543212379906269),(296,4686026973214279131174),(297,104465954168998),(298,1022420481855488052),(301,135252682399796),(302,21104030011616605038728964089338888248),(304,1004372543476129854),(305,105561505751093),(307,9335065932723051700289),(314,68010194889089859150028933),(316,12416639028),(319,12416639016),(320,563017030878896181),(321,1581108),(322,12415565864),(323,12953526312),(324,1416267481563275568673602786969479069483614252),(326,314474553079809162984198832194),(327,4353706353412075347990),(329,923326994590113926),(330,3136216739298283003933),(331,42540285934636727102365054825505783848),(332,4685981958109330333737),(333,38388006751547669480865821),(334,9076838541687533264936),(335,68726724976693),(336,17047404670),(352,1004372544080232510),(353,4685936901221664596009),(356,1040449723703918632),(357,139100906020916),(359,69826370822199),(360,1153060607928934588),(362,60480052568102),(366,77380587593326032367927348),(367,139100905775156),(368,32989040255012),(369,1135012671898640437),(370,1135012671898640540),(371,1135011021691519029),(374,572022031244599355),(378,77380587593332083373121698),(380,170159960956102633712153737105174216163372),(383,554003234286264358),(386,140752588628061),(387,101159096737845),(388,1153027620231053352),(389,4686022498755535159343),(400,4503227284614795707067855928631327),(402,9371806280889344049310),(405,42041906573280111658965842854001745953),(409,2398346976348961234961),(410,15089999660526313381934),(414,572025879400980509),(415,37480722248666069948809260),(416,117655328333910),(417,76171182113334438943686696),(419,1080933736537448515),(420,213861857525859),(422,8302030241950000717958),(424,1153045214095073425),(425,73751264200020963558432829),(426,572019281391788079),(427,9076883578784056729640),(433,74357830277400642600730664),(434,33854018585804027250196524),(436,76775866442592694123528244),(437,495452588557656105),(438,4686035980413466746921),(440,123160135065756),(441,16443490519),(442,58830784634918),(444,1835104),(445,4686036006805034360880),(446,9335097462319832473640),(448,37783433390990833404936269),(449,77380587593332633128894628),(450,563017031415865413),(451,172883050861813886856789872507386627129375),(453,4611978786491785977904),(454,139103322218702),(455,80273543839784),(456,4685981958661636407358),(458,81918448533532),(459,130307229204685),(460,8781690632659889864870),(462,508963938873499696),(465,1139543212379906212),(467,9799016488),(468,135254360342735),(472,9076694401207132921908),(473,2393537284609615510740887507550229),(474,139103321096256),(477,292763116192899092),(478,224),(485,36876591452319023832162323),(488,138553901154409),(490,1139543211977195725),(491,414377900465750036),(493,38387232159450402621153321),(494,2211045119104011747347490360803356),(495,14899929286),(498,138554572243049),(501,126456051867702),(502,127008492937348),(506,563013731471810620),(509,33853944789819433645621292),(510,596759038729724023150615117876),(511,1004404982089474194),(512,125906363392052),(515,172884213976857684286674505240431135539230),(516,2535563671855448907461402672087084),(519,571992890495344687),(520,4685981958661636489263),(522,100617327550504),(523,1080987620459790493),(524,1139531116677685405),(528,9445872508949925167261),(529,125354795409436),(530,77380550627781393375658140),(532,572024229798355023),(534,4685968426419123314710),(536,163),(544,9371959419221404950654),(549,314474553079813667132507963450),(553,64984448741187539872178217),(555,292764215100563473),(563,3726494533608875917317),(568,38387232159441056772317225),(569,123315119551120690450546719),(570,2832529517943985306995213925517512490407485446),(577,1823994134176776196),(581,38388006918186353922859061),(582,38388006990243397869436975),(583,4279937391515746607124),(589,70126220825214540153864254),(591,132506789388328),(592,1035947775090065607),(606,15435874389),(609,128108608659496),(610,132506789404712),(611,8523364136588206456872),(614,968374537145335848),(616,1884262),(623,3800358080444033851433),(625,72846340952475784269037701),(626,2398355983548215959569),(627,563017030409134125),(628,67793163363561775000773786327532978220),(629,8191322730068435927174),(639,1293579345428993992966951144645970544585490438),(640,9335097462319832735908),(643,1040432131183337631),(649,4685981958661636341798),(656,1153045214095057055),(657,8302003220351229903007),(659,1013430876867518609),(662,4169256928723025199145),(663,15436791910),(664,262474118076930293647676858374),(666,4686022464666782310447),(667,309519165813126859626524377141),(668,4611978786491584471057),(669,562996687028002845),(670,140752589668557),(671,2393586795259642097729233456644100),(672,4685981960860659482665),(675,8892362091551488745512),(676,4685936895723972141087),(677,67103315660577396190797865),(678,4611978786491718869024),(685,9372080996616711684180),(687,1004372544281042975),(691,9113736533432499208244),(692,1085469776657268776),(693,562985691240636436),(698,4685765759488022167574),(705,16980385985),(707,1013432517476909086),(708,563017031214342189),(712,16980549684),(713,16443547700),(714,1490998),(718,80273543823400),(729,2064508),(730,968375087236694068),(738,101164868730920),(739,123709488226502),(741,968375087236620420),(742,7932671970977170382910),(744,9003096602489420095684),(745,135254628819103),(746,10537279621),(749,628947897750361596845895565510),(751,74356870952077138476851231),(753,4686036006804967137335),(756,571990141984759834),(757,532352604641426851316387078206),(759,69826371108926),(760,626471413061253001856599474333),(761,76773504872026294291513372),(763,4612100382582213353492),(765,64984448786244979776741407),(766,113260906135695),(770,1277980),(776,33854018585813373099032620),(779,72846082648514208632062006),(780,8301953676907440758941),(781,212945636062480596847296561156),(782,1787965337157812228),(783,21103969164386584899639153138088656940),(785,4169256928722756739117),(786,38387970114798789575049263),(787,15436669071),(788,562980193548083220),(789,562996686356914205),(790,12349317172),(791,12349218856),(792,563007134804353069),(793,9335137996365679403184),(795,1572928),(796,9002857885867558862900),(798,4990047236500344365236705281302726),(799,8486502191232848289833),(800,38387453520367191903887401),(801,4612068860133600829469),(802,1783483730447679532),(803,4686036006804832821277),(804,1035949974515859615),(805,1842030525603495980),(809,224307217989731),(810,118210453495943),(811,12282036264),(813,9445872477611964604468),(814,38387896309805347112812623),(815,113260906021007),(816,135255031505111),(817,314468810017930061362114166815),(818,7785255668566660890769),(820,574473698252265853157117050920),(821,2398355983548215975953),(823,14462751817976295047214),(825,68725584339004),(834,1134992872366907445),(846,123709487833159),(849,15301681193),(857,15435898921),(862,17614218290707897344691027106951602199),(865,1031444175261311109),(879,1393962650317419330517230361919151664936402950),(881,9445872500154502996125),(883,4706091023448653364388929567383605),(886,32989040254996),(888,9335137994716411568180),(889,4685765761687112384543),(890,12349235252),(891,101709120978984),(893,571992890360979485),(897,85771907293237),(898,532352604456945896481807065129),(899,968375087236694163),(900,69827377856572),(901,968382783885336742),(902,135252212572212),(903,628950010307908959221265989684),(904,572025877857476637),(905,139100503121972),(909,101165606961204),(911,87),(926,14362869824),(935,1144014365272825887),(938,292766964819157021),(939,139653278580841),(943,15301746793),(944,9445872513900143747260),(945,125356540239926),(975,122060220809399),(980,16107995241),(981,138553766936681),(989,69827377872990),(995,2398346976349900759069),(996,97),(997,1080943079768596521),(999,572025878461472799),(1007,572025879938170940),(1008,1067421288924741716),(1011,508967237945262128),(1015,1108009217821393055),(1016,572025880072536126),(1018,572024229194113079),(1019,69827377872958),(1021,69827176415294),(1026,833251696594714652),(1030,123709488152735),(1031,107),(1037,968378385771675814),(1041,1040445326731427912),(1042,4685765759488022167590),(1046,40546159957512830844208945597956562982),(1047,4685765759487552258079),(1052,4279914871868275204132),(1054,15301681236),(1055,4353710855362368151590),(1056,4353724365611360108575),(1057,571992890495377446),(1058,69827377856604),(1059,571992890495377430),(1062,1026926273861558336),(1063,1153027620231053373),(1064,8855464076159572877366),(1066,4169256928722756640800),(1075,1013430876867518663),(1076,105565330546729),(1077,139654083887209),(1080,7674638263315883761806),(1082,9298194926832661831741),(1084,995364245313847404),(1086,563017029335293981),(1088,131956697014356),(1089,16913301621),(1091,572024230469492830),(1092,633901772974221990115567706165),(1094,118210789040275),(1098,1080990362929848404),(1099,609126650177158998776142250116),(1103,12349399175),(1106,1153045214095081631),(1107,1153054010859249871),(1109,127008694264015),(1112,1507461),(1115,69827377725500),(1118,69827377741886),(1125,9445746345482826522686),(1129,16106987561),(1135,4169256927623245013024),(1138,15436906601),(1143,572022030170808351),(1145,572025879736918076),(1146,118211393142943),(1158,69825297129531),(1160,4686035980413735206944),(1164,135254830145715),(1165,14429184071),(1168,4685765759487485222944),(1172,9445872508951535780027),(1180,8117490733720443977873),(1181,3800322043949963690031),(1184,9933299845),(1190,131953610006582),(1193,9003096605238333579428),(1196,36876591371247083512586293),(1198,67),(1200,4685765759487552249873),(1204,3136239257296285614109),(1205,382841706145816605),(1207,76473782561666368001384636),(1208,120958896808069),(1211,572025878461554743),(1212,122060220784775),(1213,9335137996365948010660),(1216,16846143703),(1218,572025879736934462),(1221,123709488226439),(1223,571992890830938160),(1224,8523409190179820552351),(1232,125357211328576),(1233,13221953669),(1237,797172872333721656),(1238,123709823778911),(1245,122060220588179),(1247,16108011625),(1250,67103426629303007033049230),(1253,4685765759487887794205),(1254,4611978786491785797661),(1255,4686022496006085025847),(1259,9076834035888882344073),(1260,1507349),(1266,1153054010859290829),(1269,17047142519),(1271,76473782561670216627486877),(1275,160627567726430197933219007417690433306628),(1277,122060220211335),(1278,1040455223410417811),(1279,1139534415614607388),(1280,17047535735),(1282,122060220301447),(1284,562996686424023069),(1285,214),(1287,9076870068535266394247),(1288,463904850171043881),(1289,4169459613796068098093),(1292,4685765759487552249885),(1294,1157564208629399648),(1295,67402300447969143364706342),(1296,35725578544924562989415428529248985129),(1304,4612194960923569881133),(1305,2398355985748245946385),(1306,860223266982658080),(1307,28714386571833191145136151),(1309,14905446626656480772125),(1310,34088551882774),(1311,9335115478367811158180),(1314,9076667380160534036652),(1316,1139532208202645532),(1318,9482765964655509372982),(1319,9003096605238333579460),(1320,4169450606598088564777),(1322,1157557610485874752),(1324,38387896309805347112812591),(1329,1153054010859290769),(1330,1139543211977179281),(1331,9003056068993060470933),(1335,131951865176092),(1337,4685981958111276572703),(1340,125359358812256),(1341,126456722956352),(1342,139653412798569),(1344,797206957395509303),(1345,4685765761687112515631),(1351,1153060607929049303),(1352,38387748699819012279222310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743821,get4 s2743821 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743821 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26420e2c4310be1 0x10c416e41cd8862 0x78e21881f2839f 0x225a0d5c4310355) (w 0x10c429141e98862 0x7ce21881f483db 0x19920fac4310761 0x10c414941f98862)) (q (w 0x6d621881b483fb 0x15a2022c4310089 0x10c417a42058862 0x41e2188106844b) (w 0x90e20f860d0349 0x5ea013c02701fd 0x82c1b380c30066 0x27140134033874e))) (q (q (w 0x189c4dd85ad0cc2 0x174c212402787be 0x30e037843d0a42 0x83c04e80a113ed) (w 0x268c09a847e8143 0x26ec0df85610ae6 0x16b421c89790752 0x9fc024413584fe)) (q (w 0x1de28b80768093 0x31406080a9074d 0x2dc05a861c82f7 0xd8421c863c816f) (w 0xba4324420b8b52 0x1282135c43d04bf 0x9b640688a50a42 0x5a60be81690309)))) (q (q (q (w 0x16e02b805b0375 0x57412c84150305 0x5f613f85ab098a 0x1ea042c085017d) (w 0x68c03388710086 0x19e07680e705c6 0xde203dc48d0425 0x7040c540e787e6)) (q (w 0x60e2cd8265041e 0x284a0c5c03d0a61 0x3d41484197832e 0xab410888ef05fa) (w 0x1e1a07ac5b10b2e 0xee435e41a3876a 0x77404b839d0b6e 0x165c20786250306))) (q (q (w 0x2341fc80cc812f 0x1bb419780f101ba 0xa942f4890d0c76 0xf404b8531021e) (w 0x209417985750c46 0x1e6a046c597041e 0x10640a840978f92 0x1c3e487a4819b)) (q (w 0x3c6003873481bb 0x692087c0070f69 0x71a0a8c60d049e 0x1c3e241838866) (w 0xa7c1ee80d68377 0x1c36a40d78b02 0x776003874a8383 0x19a108c0070f49))))) (q (q (q (q (w 0x127c1c1406780d2 0xfd421780d684ef 0x35e2c082ad11de 0x9ee1378581091d) (w 0xeca112c60f0449 0xbcc42387f5146e 0x263a149c26f0b2e 0xabc1378581032a)) (q (w 0xa9628784e8832b 0x20e401e8293014d 0xbcc42380910ad6 0xacc2d8826f0b02) (w 0x16b41108a448123 0x293c1c680368527 0x13041d184ed0b1e 0xde306822308d6))) (q (q (w 0x8e17080230dd9 0x1e92156c1a30ef5 0xabe0dd80070b06 0x62e179818b1085) (w 0x28fa15ec0070f59 0x1da2162c4c308d6 0x1f0a163c7390b06 0x109c24d42cd800e)) (q (w 0xbcc42186e70286 0x51c02a8a9085a7 0x15625785990a22 0x1dca0a3c2af03b9) (w 0x90e352876b0486 0x1ae2157c0070eed 0x1c3c442d7800e 0x906206824085b3)))) (q (q (q (w 0x1da439c82090e41 0xd1c33188868413 0x12a44c283810b12 0x16c42c0852b0a0a) (w 0xb7641181c685b7 0x165c2c082b300f5 0x8c405e81c680f7 0x1834547841f035e)) (q (w 0x1d9c25a878c835f 0x23943d4804905c3 0xa740be879285c7 0xbdc29c417d8b56) (w 0x151c53d81ed0d9a 0x18bc3308691038e 0x1e3c3d881350b5a 0xb8c0be879b021e))) (q (q (w 0x692175c27f0946 0x1ec409a860d071a 0x5f429787b30f36 0x4d617584a305c6) (w 0x26fc2d5829d0ecd 0x4d429584b90ebe 0x5b424589a0826b 0x1ea44ae862b0846)) (q (w 0x69600387570ec6 0xe3414ec9e5038d 0xbae54782e380ee 0x20f40d287ab0c1a) (w 0x29e417081350f52 0xb864ae848a834b 0x2620d2c1a511c9 0x46434f874f036a)))))) (q (q (q (q (q (w 0x1c4ae83270a76 0xc2419281388133 0xbbe0e682030c26 0x1c8c04c86f70e3a) (w 0x2fa04cc00701e2 0xbba17ac9fd074e 0x10bc33742ef850e 0x4ae3e787f10256)) (q (w 0x6d436085350606 0x1d1450486a1033a 0x16042d882e10e76 0xd5c177826513d6) (w 0x13fa17ec0070b52 0x1e22180c74f007a 0xbf4184c2af07e2 0x11ac23683570132))) (q (q (w 0x5ea04cc5a9000e 0x122c3a3830f850e 0x9943c28a0914de 0x257404c82cd0e62) (w 0xf4298883e8133 0xcec0c982e90516 0x282435581b7023a 0x1cfc143820301c2)) (q (w 0xd5c132848b0a6a 0x1e8439385b1033a 0x257404c82110f3a 0x16a40d2846b0946) (w 0x4d4505800713d6 0x17bc1e089ac8133 0x19841a68503038e 0x25a40a186b70932)))) (q (q (q (w 0x83c16983671086 0x6ec399878705e6 0xbbc0a880110e92 0x1c235822306ae) (w 0x140c16740e18b52 0xf40a184750932 0x47617981951086 0x1f04132806f0e8e)) (q (w 0x3843db82cd0e62 0x3862d4800708d6 0x20e4151824f0bc1 0xe8c0c9811b0b7e) (w 0x9942c784ed06fa 0x1e8439387a306ae 0x282c2d4809901c2 0x4d4251858108d6))) (q (q (w 0xd0404cc4d1034a 0x2fc0bc817a82a3 0x71c1b3850103fa 0x54524820b0bb6) (w 0x29bc17087750b1e 0x16a423584a312d6 0x1d944a6800710d6 0x5625c852b0ed2)) (q (w 0xa1c388817b14dd 0x54163873907ca 0x544003886b0eca 0x12e429581350ebe) (w 0x26429589bf0132 0x20145048722802b 0x1d3c35f81cd036a 0x1c4ae848b0232))))) (q (q (q (q (w 0x26613783270092 0xeea09ac0490b29 0x83c4ae89cb0142 0x28613782f3007a) (w 0x2f431982a31501 0xd8433081c70b66 0x16a404c813505a6 0x6cc1964135898a)) (q (w 0x1b543a78841007a 0x26c001812905ea 0x1604159856b1072 0x49c00389eb12ba) (w 0xbaa001c26f041e 0x3c400181bb143a 0x12409a880f057a 0xbbc17381388007))) (q (q (w 0x1c0b682030c26 0x177c36041278092 0x49c31b41298fde 0x1bc38e41358b92) (w 0x49c3a441398e66 0xa8c14a86a082a3 0x71c14b80bd035e 0x1bc5478741109a)) (q (w 0x4e413281a302a2 0x16a42c08a5500ee 0x5400181350092 0x9fc0e686d08007) (w 0x122c08c873105ee 0x2c3c2404992ba 0x19542638656826b 0x282c001813482a3)))) (q (q (q (w 0x732001c37909a2 0xbdc42886cb04fe 0x122c08c828111e6 0x14ac4ae85b10566) (w 0x1c2c01982528233 0x734383862f099a 0xce003827f02ba 0xc29583270b2a)) (q (w 0x1a9209aca0b09a2 0x9bc407895d011a 0x57600a85970142 0x203c4ae808d0d89) (w 0x62a0bcc01504de 0x26c213827b06aa 0xc9c2ea822707da 0x234343418b84de))) (q (q (w 0x6d40bc81030316 0xcc09a819502ba 0x9bc268880f0232 0x14ac00a895d064e) (w 0xca046ca0b0006 0xbe4391403382a2 0x214432e829f14b2 0xcc4ae880f0e52)) (q (w 0x165c2d885890a56 0x1d0432386a08233 0x102c1488288826b 0x173c06f84e10606) (w 0xafc314833d0d96 0x16c42c4895d0c8e 0x37e10785970b02 0x28f40a8c01b016d))))))) (q (q (q (q (q (q (w 0x23cc18183ed034e 0x17cc3568699084e 0xa1c0e680df0d62 0xcc003895d026a) (w 0x37e2d885350a56 0x46406f830f0c6d 0x1dd41f881a281bf 0x5406f863700de)) (q (w 0x560018a0b011a 0x5413281630e41 0x282c001852b0066 0x191c0bd86ae802b) (w 0x1d0c03787b3050e 0xc04680150f4e 0x1c18440039416 0x1c0018308802b))) (q (q (w 0x264024400386f2 0x1d1c17e871c8093 0x4aa046c46b08da 0x6742d885810a6a) (w 0x1b4413283030b2e 0x49c0e687b70e62 0x1724024808d050e 0x11b4261817d01c2)) (q (w 0x1b52024ca0b0006 0x26c04f82f50602 0x1e243a582b30ad6 0x83c13285c9024e) (w 0x12407880e1059a 0x1c26884c302fa 0x11b44ae85811416 0xcc2ca40498006)))) (q (q (q (w 0x1c137880f023a 0x23623585a90986 0x44431a81a70045 0x1cec1e489590692) (w 0x14d40ce87450252 0x8e2cb82650b62 0x1b1c0f383030079 0xafc314833d013a)) (q (w 0x994107895d0e22 0x27618786048133 0x8c14381cd0132 0x14ac01985950b52) (w 0x282c04686368047 0x26600180490a56 0xaec01e8475107d 0x1b4c14a83030556))) (q (q (w 0xa1c18781cd0d6e 0x203c0d1809900de 0x2342ca82650046 0x130c2d4803308d6) (w 0x124295800308da 0x13442cb8a0b000e 0x11d405a81868047 0x2104311803d147a)) (q (w 0xb5c0da86d50e9e 0x25742c0832712d6 0x1c4f585a9101e 0x14ac01980f104ca) (w 0x282418782d6811b 0x994046814703ba 0xcc23580f10f12 0x1c011810f0986))))) (q (q (q (q (w 0x11b4024852b1416 0x1c7c001c3790006 0x8ac053822c8047 0x1f2401140338b02) (w 0x122c3a14023890a 0x192a024c95d0e56 0x1bcc23980f50332 0x16c44ae858105ee)) (q (w 0xbdc45e82b304de 0x160415985cf0712 0x2222046c5b10502 0xcc3c2860d151e) (w 0x229c547829c8067 0xcc1f887730c1a 0x4b430285b3083e 0x83c3e4800306f2))) (q (q (w 0xf442383d90142 0x1c500801105e6 0x185a019c0231416 0x293454784630462) (w 0x104204cc7270e62 0x109c0a9845b076e 0xe44289862305da 0x107c04c850514e6)) (q (w 0xc4e582f70d3e 0x8c0038a01101e 0x266505872707b2 0x2934053ca8f04d9) (w 0x10f432482e90b9a 0x1ccc39380990d7e 0xc01180110066 0x18dc50583d90f92)))) (q (q (q (w 0x2661f882ae8067 0x101a019c0330029 0x2341c486bf04d6 0x1c8c39388b70ce6) (w 0x24415982350502 0x8c0038a0112ba 0x16c450583d90006 0xcc13187c90c6e)) (q (w 0x18c405b81ea8123 0x9242a6838b0a6e 0xacc4ae82f10116 0x29404f820f1276) (w 0x8c0038a010ad6 0x10f417480848117 0x26c04581c10766 0x8444b5856b05ae))) (q (q (w 0x2443c480f103ba 0xf643e480030066 0x8c50580071402 0x90c3b440118022) (w 0x12a425684a50eea 0x282c1ec87c90006 0x29a019c6fb0022 0x26fc3b486c50c1a)) (q (w 0xc25680330eea 0x282c1ec80230f92 0x440118a7b0022 0xbcc24387f08067) (w 0x1c50088430092 0xfac01980110046 0x8c53d80110046 0x8c0088a7d0022)))))) (q (q (q (q (q (w 0x1bc35b4011800e 0x80c1a240338d56 0xc9c3d187c114aa 0x119c3cc4049850e) (w 0x28ec307848304ee 0x124037879d0f42 0x28c151822f0236 0xf405a82ad052a)) (q (w 0x257418185fb0492 0xc107814f064e 0x2804132858107b2 0xc3c0198023000e) (w 0x23c1d340499416 0x30421e80c50c4e 0x8c3d186d3101a 0xb1a042c2871416))) (q (q (w 0x124156808507e2 0xafc04e4049864e 0x10bc26780b50dbe 0x1f3c3fb8249007a) (w 0x994107895d0606 0x8c0038a010b62 0xa404780b2807b 0x30421e80c50c4e)) (q (w 0x8c34c86ab101a 0x21618782871416 0xa1c04289d90c51 0x126024803d807a) (w 0xc9c01182c707a1 0xf640018049095a 0xb5a001c03d1416 0x51c18787891412)))) (q (q (q (w 0x1c13287c90006 0x1c8a001c011064e 0xc3c2d8869f10fa 0x1cd43e487270272) (w 0x1c00883270006 0x275c1d340039416 0x282c00185ad0046 0xe1de80030cae)) (q (w 0x1a7c35082c30d5d 0x76454140118006 0xc8a011c00304e2 0x96412b85bf02be) (w 0x84a01ec0d10bc2 0x9c44ae85810046 0x302024c0030452 0x71a042c00302d6))) (q (q (w 0x712045c5271272 0x6340c7839b0ac2 0x11c1ff801307c6 0x184007898b140a) (w 0x25c407680e90116 0xa8c15985b3083e 0x3e05f86610006 0x22e36283f10d8d)) (q (w 0x23e3438a650ee5 0xfc43448a650f09 0x14b42d9841f011e 0x8c17b8333011a) (w 0x9c4407800f0116 0xef404285ad0006 0x25c420f85b2801f 0x1852011c2a30566))))) (q (q (q (q (w 0x117422d81c70782 0x10f4406800710ce 0x1a541748a32811b 0x101420e87df0c32) (w 0xc1388581011a 0x23e40685ad0cc2 0x1b8c4b885d7018d 0x8c047841f019a)) (q (w 0x11c4dd81bf03f2 0x3c406843d0fde 0xef404280bf0b5a 0x115c34a400f802a) (w 0x8e00187330da6 0x25740d489610d05 0x22c00182710b02 0x18343e581770242))) (q (q (w 0x10cc009802305a2 0x314027805713f6 0x124151898b02d6 0xe44ae880f00f6) (w 0xc1388229037e 0x3c04d80a9015a 0x87c40d4023877a 0x17f40ff81ab01b6)) (q (w 0x20402180eb0c2a 0x1a5409780690282 0x9c436982f70cd6 0x4c20e80070006) (w 0x13e4c585ad0cc2 0x258434383f10d11 0x4c168860d0f96 0xa8c4c585ad0cc2)))) (q (q (q (w 0xe404d880f0092 0x9c405480ad037e 0x81a042c08b0006 0x3ac03880db031a) (w 0x4bc03480810086 0x13c168860d010a 0x198405d8013083a 0xa8c01185ad0b96)) (q (w 0x8a4407807b0092 0x26c001827112ba 0x6fc1de898b0072 0xc2400780a9015a) (w 0x27bc0464023800e 0x3ec20e839701c6 0x12c4c083730026 0x8c406843d01a6))) (q (q (w 0x2a405681bf1316 0x1812007c3bd001e 0x54045800f0df6 0x1ccc32187228027) (w 0x5ac0e680110142 0xef4009800f07b2 0x5600182710b2e 0x23420287df0b65)) (q (w 0x1a1400a85ad0cc2 0x16041de8013001e 0x42aa814c802b 0x8a41dd872b0112) (w 0x2840df804904f6 0x44023809b0562 0x73406280c11162 0xd74007895d02d6)))))))) (q (q (q (q (q (q (q (w 0x203c1de8013101a 0x461ec80030b2e 0x364455850700f1 0x281402d84eb004e) (w 0x19844dd8003017e 0x10f43cf85770b5a 0x206c1d6865e8047 0x26ec27580d901fe)) (q (w 0xbc039838c804f 0xa40138275025e 0x15dc01187030166 0x16b44dd879f0cc2) (w 0x203400780150022 0x461de8013087a 0xc0b5830701e1 0xe342fb81ba802b))) (q (q (w 0x1104017840500e6 0x2cc013802904ea 0x19842bb809b0e06 0x16b44dd879f0046) (w 0x4416b82b1002a 0x3c009880d087a 0xef4003800304e2 0xa008c115001f)) (q (w 0x1cea009c0bf00c2 0x32a007c00f0022 0x2d408685b90556 0xc0c0798249004a) (w 0x9c42cb895d041e 0x1f243b440118006 0x8e00184bf002b 0x1c8401b836d0ee9)))) (q (q (q (w 0x234c35986a3055e 0x3c00184bf0046 0x7f403380128047 0x1bec352806d083a) (w 0x198401b81c70782 0x16b436287c90ed2 0x234c11184bf055e 0x128c351846b03a6)) (q (w 0x8c00780030d66 0x158436185d08027 0x1da421e87ef07da 0x4c2e981c70f92) (w 0x234c35986a30446 0x16b4001800f097e 0x3c25f87390046 0x1524364400f8006))) (q (q (w 0xc108879b0e4e 0x141438280028027 0x1dfc50486ae8047 0x9600182710f66) (w 0x19403787c90025 0x9e0018007001e 0x1ecc3d1826b1421 0xa52014c0030f92)) (q (w 0x1dec01981e3109e 0xba406787c90f32 0x183c0378a1102e6 0x3c00182710052) (w 0x3c014806f012e 0x7443634027804e 0x5b40128a110606 0x9c400787c90026))))) (q (q (q (q (w 0x4e01385c90006 0x71c422837f07f5 0x192c22684470482 0xdd417482fb0c92) (w 0x52c50881730852 0x7dc138804112ba 0xa92014c5b10006 0x4243dd877b06fe)) (q (w 0x19243258427087a 0x5cc1ba82e905f6 0x1044ae814b1422 0xbe00181f704e2) (w 0xbc3cd816d0049 0x1724295800f0f92 0x372009c0270026 0xba4012c649087a))) (q (q (w 0x1ed40028a110382 0x9c02080130f7a 0xc138800707b2 0x2844011824c8027) (w 0x1f243d040278006 0x3c01187c100de 0x1ecc03780e68067 0x4c00780330eda)) (q (w 0xa7c204877e8067 0x10ac05a807f108a 0x1f3c0798a3d085e 0x1b343d787b10606) (w 0x4c107895d004e 0x1c4f5804103ee 0x4e019800304e2 0x13440118029005d)))) (q (q (q (w 0x51a009c0330026 0x9c4002804107e6 0x1ef4007832707b2 0x1600180070eee) (w 0xba400280250381 0x1c00987b51422 0x4e407340058006 0x14390800f064e)) (q (w 0x1c9c0b6869e8027 0x3c39187c91412 0x1cc4011c00304e2 0x1cd435f801305b6) (w 0x14395872d000e 0x10f412f8984804b 0x1f2401187270e62 0x1cac00387350026))) (q (q (w 0x23d2002c025000a 0x1bc2d9401386c2 0x30a011c00f06f2 0x105c0bf40258c26) (w 0x8e3e48022804f 0x1e14008816d0c09 0x3c00387890f02 0x18140b687728053)) (q (w 0x22c0148a0907e2 0xde4007800304e2 0x76a014c7c90046 0x35c51e83ed02a2) (w 0xc0c213842f0856 0x1d94363855b0022 0xc4ae87890f02 0x1f2401185c9000a)))))) (q (q (q (q (q (w 0x46014800713d6 0xe64330806d05b9 0x109c0a1850307da 0xc0c3e7883f0fe2) (w 0x22c30283f1055e 0xde400285a907b2 0x8c0088a090f92 0xc138800713d6)) (q (w 0x1e140b680248023 0x4c0e340258ef6 0x1ad2014c5a90ba6 0xa429e8613004e) (w 0x28241de843d0026 0x16a40018271004a 0x4401187c9000a 0x17a43224025801e))) (q (q (w 0xafc07e81110192 0x156435383370c8e 0xa41e480270a42 0x16c40e687ef0026) (w 0x1e043bd858703ee 0xf6400185810f12 0x83c2d48485000e 0xa6295800f01de)) (q (w 0xef400980270c09 0x9429580291412 0x1f2401180410022 0x9c400389eb001e) (w 0xfb2002c0050006 0x142ca40118306 0x7c41108016800b 0x1ac0414017861a)))) (q (q (q (w 0xd840fd85fd038e 0x22340e582930e0e 0x195403081bf025e 0xef433088b1018a) (w 0x16b4007827d0006 0x1413e8017000a 0x5b400a4005801e 0x8943ba862b0d4a)) (q (w 0x3c46986b30d46 0xc00284bf0eca 0x541f78208802b 0x1425f84bb0eca) (w 0xe001800f064e 0x282a002c057037d 0x109c2a540038006 0x564df812c801f))) (q (q (w 0x5e00182cb1251 0x2484488861f12ed 0xa643b640238b62 0xc1424025855e) (w 0x6fc02e8668804f 0x6e411c81928053 0x6140c0865b02ae 0x6e2017c00300b2)) (q (w 0x174098818102b2 0x87401781bf0052 0x3c45e402f8006 0x12bc510400f85e6) (w 0x179c123403385e6 0x6e201bc55305fe 0xa412a805903de 0x87424f83a312f6))))) (q (q (q (q (w 0xe600181330b26 0xc2c9802b046d 0x106001862c8057 0x12bc1ed800f0ef1) (w 0xb6437880450b66 0x10e00182830e76 0x16411989ab0309 0xe410e80290b66)) (q (w 0x164c099849f050a 0xb641798269090a 0x1dec02182830e76 0x282a021c0030f92) (w 0xb6413480430066 0xc2d082830e76 0x41402f86888087 0x16cc3538233065e))) (q (q (w 0x4cc1428039008a 0x11e00182830e76 0x64c28c813d1415 0x24c2d9860d002e) (w 0xc441640498006 0x3e41b280ed028a 0xe7c15182a9056e 0x12fc3fb825d117a)) (q (w 0x1e044ae85930eca 0x1cec16c82f304d2 0x1dfc260846b0506 0xc600180af0f0a) (w 0x136c4a98095149d 0xc4202841d108a 0xb643e4877b0b26 0xc600187850efe)))) (q (q (q (w 0x124018823304b9 0xbcc3bf84c1008e 0x1cec16c82690086 0x1e043c2877b0506) (w 0xc600187c912ba 0xe600182850071 0x8fa021c0030479 0xc11b40478006)) (q (w 0x13e00180b08097 0x164a02bc0030b21 0xc10c405b8006 0x17e001821a80bb) (w 0x4ea030c003026d 0xc16f40658006 0x1ae001863880cf 0x70a036c0030371))) (q (q (w 0xc0c4406f8006 0x1ce00186f480e3 0x1c3a03cc0030801 0xc141407b8006) (w 0x206001871280ff 0x159a042c00306d1 0xc0e740898006 0x23e0018394811b)) (q (w 0xd2048c003022d 0xc00440358006 0x24e00183fc8013 0x7d204ac0030b69) (w 0xc13c40978006 0x27600180ae8137 0x8ea04fc0030265 0xc00c40a18006))))))) (q (q (q (q (q (q (w 0x28e001870c8033 0x112052c0030439 0xc09840458006 0x2a6001871a814f) (w 0x56a055c0030155 0xc1a140ad8006 0x2c60018106815f 0xd8a006c0030019)) (q (w 0xc16440b38006 0xe001825a816b 0xc42d980390015 0x1d841ae813e8177) (w 0x282c43484528183 0xc82061c0bb00fe 0x9b43608303143e 0x1cfc52a84af151e))) (q (q (w 0x1fc50588690186 0x16cc2d084850f92 0x1d1a061c0bb0296 0x1e4c2c1816f08a6) (w 0x1f2405d80c30f42 0x2ee01883e90b66 0x1d5426f82a30181 0xabc13681c105e2)) (q (w 0x1d2c03d82d7151e 0x11b450580b10f4a 0xe43e48a1d090a 0xb3405d807f0b66) (w 0x15cc1f140398176 0x164026808914ce 0x9c02d80a50052 0x17c0218a0b013e)))) (q (q (q (w 0xa402c8185040a 0x121402d8027014a 0x12014c49f013e 0x1604e80bf0baa) (w 0x10e0b784530131 0x136257855f0641 0x10f41ae825f09bd 0x1ce402686c1101a)) (q (w 0x1fc242804303ba 0x741eb404382de 0x19140c8861d070a 0x85401f80b90812) (w 0x9140cc83cb0aae 0x14442878489104a 0x16c4179864108e2 0xdd41f482a10e7a))) (q (q (w 0x16142d08007095e 0x257403f816f0296 0xe401483bd0086 0x2c018401d8062) (w 0x124268400b803a 0x5a40eb829a803b 0x2cc17286af0f6a 0x9c02280890056)) (q (w 0x1fc2e4809f093e 0xaa415b86108053 0xe612e88bd0fee 0x7640a2809d01a9) (w 0x1acc12e803910ea 0xbcc13485c90f5e 0xe40d88164807f 0x140c2678499141e))))) (q (q (q (q (w 0x6b2021c95d0fee 0xf142d4808300d2 0xfb403284e2808b 0x88c260843d0ba6) (w 0x16a402140498b52 0xbcc01f846b0982 0x1c134802912ba 0xfe00583bd003a)) (q (w 0x1140f9802d0009 0x273422b82d70d2e 0x1240e081d505e2 0x11ac26082230b52) (w 0x9a4014803f021e 0xef4003800b003a 0x24c27781ac800b 0x1b0418187f70a06))) (q (q (w 0x1d0c11185a90092 0x2c00e800503ba 0x11a002c3bd00fe 0x51415181710236) (w 0xbcc01c825d03b2 0x160028a0a803b 0x130c01785d70055 0x16c04f8027058a)) (q (w 0x18c49c80108053 0x25c41f64011813a 0x149c008402b887a 0x1b4433586930023) (w 0x1d1c20f80670056 0x16bc4b7402b80fe 0x109c21987fb038e 0x14fa016c38d00b6)))) (q (q (q (w 0xfb400d802f816e 0xa9c0ec8645005a 0x1f1c50c82a3056a 0xfb201fc2f304d2) (w 0x1b4421e8661006a 0x16a423587b7007e 0x9a4179802b0d6a 0xa4455807f0e8e)) (q (w 0xfa43c982cd12ba 0xc400389eb077a 0xfe002800b0f62 0x72021c027015d) (w 0x13c02188d31232 0x16cc4bb842707da 0x9a43c985a9007e 0x1fc3a383e9059a))) (q (q (w 0x2c00287b70f62 0x164ae805b0062 0xdc2f6891b0401 0x160c360400b8296) (w 0x194023401d8da6 0x1600285948063 0x167c48680f7051d 0x14ac00a877e806f)) (q (w 0x68c0148015800a 0x1ce201fc5b3077a 0xef42c183f1025a 0x1429585b3137e) (w 0xa401f84bd007e 0x14142f540298b66 0x7634e801c807f 0x1abc151809d0095)))))) (q (q (q (q (q (w 0x542f181e102c2 0x9c2d8809f000a 0x20340a481ec802b 0x1d0c01f83030d82) (w 0x1fc0138615002a 0x17241de859f0bca 0xa4002852b137e 0x14ac01485c90086)) (q (w 0x22543204015800a 0xfc401240298efe 0xef40b7852b0052 0x72012c015000a) (w 0x1414005836b0606 0x16cc2c180250e86 0x12ec1de816f0b3e 0xd2005c015000a))) (q (q (w 0x10f400983ed0ba6 0x1a1a00ec5a908d6 0x40c3528a490022 0xa8c00e86c51432) (w 0xef40b787c90a5a 0x5400281e505e6 0x19ac0088688804b 0x5bc30289ff00ce)) (q (w 0xbcc0b78a1907e2 0x3dc2f7402983ca 0xef201ac2f3085a 0x9400a80050052) (w 0x22a012c00b0b66 0x941de800b003a 0x944185400b8b66 0x76179859f028a)))) (q (q (q (w 0xab2012c2c70ee9 0x1f24005802507e2 0x23c01883ec8017 0xa8c213876d00b6) (w 0x14c0108154804b 0x85c01280510002 0x112c1fb8559041a 0x1d4328865314a2)) (q (w 0xcc415c82a9066a 0x1434213852d1462 0x185445e837b099e 0x11b425d857b0fee) (w 0x167c2f2852b12ba 0x17241de816f07b2 0x273c0f282f3064e 0x1400585b1002a))) (q (q (w 0x117422588788003 0x1fc44bb84270856 0x1617985b10b3e 0x2e000807f0e71) (w 0xfc4000807f0e75 0xabc000ca0b0016 0x5615187548017 0x400583f105b1)) (q (w 0x2e02789408003 0x14b40cf805500e1 0x79417b8a19130a 0x141417685050976) (w 0x107c30a83508043 0x843958011082e 0x1a7c341852d0546 0x1cb44f58a1912c2))))) (q (q (q (q (w 0x794393816f064e 0x3439a82f70a56 0x2e00583ec801b 0x6fa000c0010b29) (w 0x27c02d8079014a 0x4056800104fe 0xdc40e440219416 0x1ac0308123007a)) (q (w 0x28c0df81e900da 0x1e404d80810156 0x16b4193805d00b6 0x1ba012c0b10002) (w 0x2ac05181e9027e 0x17402d80790136 0x183400b80010b5a 0x1f841938025002f))) (q (q (w 0x963c3878508da 0x1f9c2a08197067d 0x11b446f892105da 0x280425581e50032) (w 0x9cc00380010012 0x9416c85050042 0x1e00080090efe 0x26c00183531469)) (q (w 0x16b400c805d00b6 0x4010800704e6 0x5c2d940078496 0x262c0164025864e) (w 0xba40df806d07be 0xc05580a303d2 0x17402d80790136 0x1f0400085ad064e)))) (q (q (q (w 0x6ea012c007004a 0x1c19382cd002e 0xba40014007804a 0x16b400c82730662) (w 0x1c01081e50002 0x26c0f483de800f 0x42d6805d00f2 0x2ac17481a1004b)) (q (w 0x16b402d809b0006 0xb619380298002 0x27419782b905ad 0x26c001809105d2) (w 0x16b400c832700b6 0x84000802d04e6 0x1d22003ca0b000e 0x1fc3a380170052))) (q (q (w 0x9200bc3bd000e 0x2ac3a182e904c2 0x16c03f809b0006 0x42d680070012) (w 0x772000ca0b002e 0x6000800700fe 0xcc43bf81e50169 0x6429588810a26)) (q (w 0x9640a1800305d2 0x42d6805d0136 0x1dfc44a82d4800f 0x50c0038273016a) (w 0x174295809b04b2 0x1e000877d0b5a 0x43be83f10ed5 0x25c2e3838c8013))))))))) (q (q (q (q (q (w 0x26c0518085011a 0xef430680570bca 0x9c02040178b5a 0x314458859c8043) (w 0x44a012c02700e6 0x1084014c60d151e 0x19ea016c60d00ce 0x71c53180bd002a)) (q (w 0x19ac2688077071a 0x56016860d151e 0x54171826d0d99 0xb0200ac60d151e) (w 0x6c09283ed0aa2 0x191200dc4b70b2e 0xad415381d9005e 0x165c17987551432))) (q (q (w 0x1b4421e800a805f 0x1394349801b005e 0x1ec401586b50f0a 0xbcc1de8033002a) (w 0x9440785970012 0x2e50585b312ba 0xcbc15180bd0051 0x5c34f82f70202)) (q (w 0xa200ac3bd005a 0x5435f843d07aa 0x6fa00ac3bd002e 0x2ac04a804f113e) (w 0x16b404d8017810a 0xc9c2f280150e62 0x16cc505800b00ae 0x2814039838e8017)))) (q (q (q (w 0x56013809d0152 0x209400f803b0c35 0x51407b817502e2 0xe401181bd03b2) (w 0x2574179800f12ee 0x203c00585b109ce 0x262cb8009096e 0xe421384850c7d)) (q (w 0x28c12c82e9117a 0x16b404d89210006 0x242ca805d0032 0x94407800b12ba) (w 0x1fc31b40099416 0x92004c0090017 0xef4004800f82de 0x3439240098e3e))) (q (q (w 0x6614c8008801b 0x115c03380110d1d 0x11543c681df0d5a 0x15d2008c001077a) (w 0x66c1c3855501ee 0x14b401b8071023e 0x20bc01a801d099e 0x240f282f70afa)) (q (w 0x257400c84d10022 0x3400484bb0b66 0x241de84550bca 0x18bc33d400d8b2e) (w 0x9c00480210206 0x44010869e8023 0x29c2e2400d801a 0x15c37982a30142))))) (q (q (q (q (w 0x40442a8101004e 0x16cc00482f7001a 0xedc195400d8116 0x1344009826708b6) (w 0x15c296833101ca 0x240f2843d05e6 0xef450580250032 0x16cc00480250976)) (q (w 0x22da006c595001a 0x461de88bd060a 0x1e3426e88cb1089 0x29c1f688748033) (w 0x561518027002a 0x1b2c3d38013078d 0x294408584dd00fa 0x1d4230853d000a))) (q (q (w 0x109c00a81e50662 0x133c28682a9056e 0x1d7c3fb8011117a 0x14ac22a85e31106) (w 0xbcc2e4895d0012 0x172430a8001077a 0x179419380090a56 0x18541de82f30032)) (q (w 0x24295800d0b92 0x1600085e5064e 0xaa415b84090e45 0xa34384850d0a16) (w 0x203c4288763108a 0x344ae80090a56 0x5a002c0050002 0x26c02b85e50b5a)))) (q (q (q (w 0x3600283271416 0x143428582f90d59 0x1fdc15c82a9056e 0xba400387a90022) (w 0x14ac2d680030082 0xe000809b0012 0xa3415482b702cd 0x12c43bc8087108a)) (q (w 0x242f2878d09ba 0x342d9880f12ba 0x18542d980030002 0x1794002880f001a) (w 0x257419380090a56 0x400783bc8003 0xb64000c71f0016 0xfc400082ae8007))) (w 0x6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h60 h64 h75 h76 h80 h100 h106 h188
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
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
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743821 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1225,(R u101 Z2320 101),Z3292⟩,⟨(R Z401 u80 80),Z1431,Z2592,Z3901⟩,⟨Z780,Z1571,Z2803,Z4025⟩,⟨Z1039,(R u37 Z1907 37),(R u60 (R u57 Z2950 57) 60),(R Z4118 u106 106)⟩⟩,⟨⟨(R u1 Z39 1),(R u121 Z1277 121),Z2375,Z3323⟩,⟨Z476,Z1496,Z2646,Z3946⟩,⟨Z897,Z1600,Z2850,(R Z4053 u100 100)⟩,⟨(R u85 Z1103 85),(R u101 Z1985 101),(R u57 Z3014 57),Z4137⟩⟩,⟨⟨(R u1 Z104 1),Z1340,Z2417,Z3517⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u80 80) u108 108),Z1525,Z2674,Z3966⟩,⟨Z934,(R Z1656 u80 80),Z2908,Z4071⟩,⟨(R u21 Z1144 21),Z2051,(R u121 Z3143 121),Z4163⟩⟩,⟨⟨(R Z190 u100 100),Z1395,(R (R Z2486 u80 80) u108 108),Z3756⟩,⟨Z684,Z1546,Z2767,(R Z3994 u100 100)⟩,⟨Z980,Z1808,(R u121 Z2933 121),Z4100⟩,⟨Z1197,(R (R Z2219 u75 75) u108 108),Z3209,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1231,Z2335,Z3299⟩,⟨Z406,(R Z1442 u124 124),Z2606,(R Z3907 u106 106)⟩,⟨Z797,Z1583,Z2813,Z4035⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1913 37),(R u57 Z2954 57),(R Z4123 u106 106)⟩⟩,⟨⟨(R u65 Z63 65),(R Z1309 u154 154),Z2390,Z3412⟩,⟨(R u76 Z486 76),Z1504,(R u60 Z2652 60),Z3951⟩,⟨Z903,Z1609,Z2858,Z4057⟩,⟨(R u85 Z1107 85),(R u101 Z1995 101),(R u121 Z3039 121),Z4144⟩⟩,⟨⟨(R u65 Z126 65),(R Z1364 u155 155),Z2424,Z3524⟩,⟨Z618,Z1532,(R (R Z2694 u100 100) u124 124),Z3972⟩,⟨Z944,(R u37 (R u1 Z1678 1) 37),(R u57 Z2915 57),Z4077⟩,⟨(R u85 Z1159 85),Z2064,Z3158,(R u85 Z1159 85)⟩⟩,⟨⟨Z288,(R u60 Z1401 60),Z2511,Z3810⟩,⟨(R Z720 u80 80),Z1553,Z2776,Z4000⟩,⟨Z988,(R Z1813 u100 100),(R u121 Z2937 121),(R Z4105 u100 100)⟩,⟨Z1202,(R u60 (R u44 Z2226 44) 60),(R (R Z3232 u64 64) u191 191),Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1242 57),Z2348,Z3306⟩,⟨(R u65 Z440 65),(R Z1470 u157 157),(R Z2619 u179 179),Z3911⟩,⟨(R u21 (R u1 Z849 1) 21),Z1588,Z2824,Z4040⟩,⟨(R u85 Z1069 85),(R u101 Z1936 101),(R u121 Z2979 121),Z4128⟩⟩,⟨⟨(R u65 Z68 65),(R Z1314 u154 154),Z2404,Z3443⟩,⟨(R u76 Z499 76),Z1512,(R u60 Z2658 60),Z3955⟩,⟨Z923,(R (R Z1631 u64 64) u160 160),(R (R Z2880 u64 64) u184 184),Z4061⟩,⟨Z1129,(R u101 Z1999 101),(R u57 Z3106 57),Z4150⟩⟩,⟨⟨Z151,Z1385,Z2428,Z3651⟩,⟨Z647,Z1538,(R u37 (R u21 Z2719 21) 37),Z3977⟩,⟨Z956,(R u101 (R u65 Z1704 65) 101),(R u57 Z2923 57),(R Z4081 u106 106)⟩,⟨(R u85 Z1169 85),(R Z2112 u106 106),(R (R Z3182 u64 64) u190 190),(R u85 Z1169 85)⟩⟩,⟨⟨Z332,(R u60 Z1409 60),(R Z2563 u178 178),Z3823⟩,⟨Z725,Z1559,Z2792,Z4010⟩,⟨(R Z1011 u148 148),(R u101 Z1889 101),(R u121 Z2941 121),(R Z4109 u100 100)⟩,⟨Z1216,(R u60 (R u44 Z2237 44) 60),(R (R Z3236 u64 64) u191 191),Z1216⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1265 121),Z2365,Z3318⟩,⟨(R Z455 u75 75),(R u85 Z1487 85),Z2642,Z3940⟩,⟨(R u85 (R u65 Z875 65) 85),Z1596,Z2839,Z4046⟩,⟨(R u21 Z1080 21),(R u101 Z1940 101),(R u60 (R u57 Z3001 57) 60),Z4133⟩⟩,⟨⟨Z88,Z1336,Z2413,Z3495⟩,⟨(R Z534 u12 12),Z1516,(R u60 Z2664 60),Z3960⟩,⟨Z928,Z1645,Z2887,(R Z4067 u100 100)⟩,⟨(R u21 Z1140 21),Z2023,(R u57 Z3118 57),Z4158⟩⟩,⟨⟨(R u76 Z175 76),(R Z1391 u75 75),(R Z2482 u108 108),Z3668⟩,⟨(R Z669 u69 69),Z1542,(R u101 (R u85 Z2746 85) 101),Z3984⟩,⟨Z969,Z1757,(R (R u57 Z2929 57) u185 185),Z4090⟩,⟨Z1187,Z2170,Z3205,Z1187⟩⟩,⟨⟨(R Z349 u69 69),(R u76 Z1423 76),Z2588,Z3868⟩,⟨(R (R Z771 u75 75) u80 80),Z1565,Z2796,Z4019⟩,⟨Z1029,(R u101 Z1895 101),(R u121 Z2945 121),(R Z4114 u106 106)⟩,⟨Z1221,(R u37 Z2291 37),Z3260,Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1226,Z2325,Z3293⟩,⟨(R Z403 u80 80),(R u76 Z1432 76),Z2593,Z3902⟩,⟨Z785,Z1572,Z2806,Z4027⟩,⟨Z1040,(R u37 Z1908 37),(R u57 Z2951 57),(R Z4119 u106 106)⟩⟩,⟨⟨(R u1 Z43 1),(R u121 Z1280 121),(R Z2377 u106 106),Z3325⟩,⟨Z478,Z1500,Z2647,Z3948⟩,⟨Z898,Z1603,Z2851,(R Z4054 u106 106)⟩,⟨(R u85 Z1104 85),(R u101 Z1986 101),(R u121 Z3036 121),Z4139⟩⟩,⟨⟨(R u65 Z115 65),Z1341,Z2418,Z3519⟩,⟨(R (R u76 (R Z615 u75 75) 76) u108 108),Z1527,Z2677,Z3968⟩,⟨Z936,(R Z1657 u80 80),Z2909,Z4072⟩,⟨(R Z1154 u151 151),Z2052,(R u121 Z3144 121),Z4164⟩⟩,⟨⟨Z284,Z1396,(R (R Z2487 u80 80) u108 108),Z3765⟩,⟨Z703,Z1548,Z2768,(R Z3995 u106 106)⟩,⟨Z982,Z1809,(R u121 Z2934 121),Z4102⟩,⟨Z1199,(R (R Z2220 u75 75) u108 108),Z3210,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1232,Z2339,Z3300⟩,⟨(R u1 Z408 1),Z1447,(R Z2615 u179 179),Z3908⟩,⟨(R Z799 u12 12),Z1584,Z2814,Z4037⟩,⟨(R u85 Z1060 85),(R u101 Z1932 101),(R u57 Z2955 57),Z4124⟩⟩,⟨⟨(R u65 Z64 65),(R Z1310 u154 154),Z2398,Z3424⟩,⟨(R u76 Z488 76),Z1506,Z2654,Z3952⟩,⟨Z906,Z1620,Z2859,Z4058⟩,⟨(R u85 Z1109 85),(R u101 Z1996 101),(R u121 Z3040 121),Z4146⟩⟩,⟨⟨(R u65 Z127 65),(R Z1365 u155 155),Z2425,Z3525⟩,⟨Z621,Z1533,(R (R Z2697 u100 100) u124 124),Z3973⟩,⟨Z945,(R u101 (R u65 Z1692 65) 101),(R u57 Z2918 57),Z4078⟩,⟨(R u85 Z1166 85),(R u57 Z2074 57),(R (R Z3179 u64 64) u190 190),(R u85 Z1166 85)⟩⟩,⟨⟨Z289,(R u60 Z1403 60),(R u121 Z2516 121),Z3816⟩,⟨(R Z721 u80 80),Z1554,Z2778,Z4002⟩,⟨Z989,(R Z1814 u100 100),(R u121 Z2938 121),(R Z4106 u100 100)⟩,⟨Z1205,(R u60 (R u44 Z2229 44) 60),(R (R Z3233 u64 64) u191 191),Z1205⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1245 57),Z2351,Z3310⟩,⟨(R u65 Z441 65),(R u85 Z1475 85),Z2627,Z3914⟩,⟨(R u85 (R u65 Z862 65) 85),Z1589,Z2829,Z4042⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1937 101),(R u121 Z2981 121),Z4129⟩⟩,⟨⟨(R u65 Z69 65),Z1325,Z2409,Z3473⟩,⟨(R Z510 u106 106),Z1513,Z2659,Z3956⟩,⟨Z924,(R (R Z1632 u64 64) u160 160),(R (R Z2881 u64 64) u184 184),Z4063⟩,⟨(R u21 Z1130 21),(R u101 Z2000 101),(R u57 Z3111 57),Z4152⟩⟩,⟨⟨Z157,(R Z1388 u75 75),Z2432,Z3661⟩,⟨Z648,Z1539,(R u37 (R u21 Z2720 21) 37),Z3979⟩,⟨Z957,Z1726,(R u57 Z2925 57),(R Z4082 u106 106)⟩,⟨(R u85 Z1170 85),(R u44 Z2130 44),(R (R Z3184 u64 64) u190 190),(R u85 Z1170 85)⟩⟩,⟨⟨Z335,(R u60 Z1412 60),(R Z2565 u178 178),Z3825⟩,⟨Z727,Z1560,Z2793,Z4016⟩,⟨(R Z1013 u148 148),(R u101 Z1890 101),(R u121 Z2942 121),(R Z4110 u100 100)⟩,⟨Z1217,(R u60 (R u44 Z2240 44) 60),Z3252,Z1217⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1268 121),Z2369,Z3319⟩,⟨Z459,(R u85 Z1488 85),Z2643,Z3942⟩,⟨Z883,Z1597,Z2840,Z4049⟩,⟨(R u21 Z1081 21),(R u101 Z1941 101),(R u60 (R u57 Z3003 57) 60),Z4134⟩⟩,⟨⟨(R u1 Z90 1),Z1337,Z2414,Z3500⟩,⟨(R u76 Z605 76),Z1517,(R u60 Z2665 60),Z3962⟩,⟨Z929,(R Z1653 u80 80),Z2888,(R Z4068 u106 106)⟩,⟨(R u21 Z1141 21),Z2030,(R u121 Z3132 121),Z4159⟩⟩,⟨⟨(R u76 Z178 76),(R Z1392 u75 75),(R (R Z2483 u80 80) u108 108),Z3670⟩,⟨(R Z670 u69 69),Z1543,Z2753,Z3986⟩,⟨Z970,(R (R Z1760 u100 100) u106 106),(R u121 Z2930 121),Z4094⟩,⟨Z1189,Z2188,Z3206,Z1189⟩⟩,⟨⟨(R Z352 u69 69),Z1425,Z2589,Z3896⟩,⟨(R (R Z772 u75 75) u80 80),Z1566,Z2797,Z4021⟩,⟨Z1036,(R u101 Z1898 101),(R u60 (R u57 Z2947 57) 60),(R Z4115 u106 106)⟩,⟨Z1222,(R u101 Z2307 101),Z3261,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1227,Z2329,Z3294⟩,⟨(R Z404 u80 80),(R u76 Z1434 76),Z2594,Z3905⟩,⟨Z791,Z1573,Z2811,Z4030⟩,⟨Z1041,(R u37 Z1910 37),(R u57 Z2952 57),(R Z4120 u106 106)⟩⟩,⟨⟨(R u1 Z45 1),Z1282,(R Z2380 u106 106),Z3327⟩,⟨Z479,Z1501,(R u60 Z2649 60),(R Z3949 u100 100)⟩,⟨Z899,Z1605,Z2855,Z4055⟩,⟨(R u85 Z1105 85),(R u101 Z1987 101),(R u121 Z3037 121),Z4140⟩⟩,⟨⟨(R u65 Z117 65),(R Z1362 u155 155),Z2420,Z3521⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u80 80) u108 108),Z1529,Z2680,(R Z3969 u100 100)⟩,⟨Z941,(R Z1658 u80 80),Z2910,Z4073⟩,⟨(R u85 Z1156 85),Z2057,(R u121 Z3150 121),Z4167⟩⟩,⟨⟨Z285,(R u60 Z1398 60),Z2488,Z3769⟩,⟨Z715,Z1550,Z2769,(R Z3996 u106 106)⟩,⟨Z983,Z1810,(R u121 Z2935 121),(R (R Z4103 u100 100) u106 106)⟩,⟨Z1200,(R (R Z2221 u75 75) u108 108),Z3211,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1235,Z2343,Z3304⟩,⟨(R u1 Z411 1),(R u21 Z1449 21),(R Z2616 u179 179),Z3909⟩,⟨(R u21 (R u1 Z836 1) 21),Z1585,Z2815,(R Z4038 u100 100)⟩,⟨(R u85 Z1062 85),(R u101 Z1933 101),(R u57 Z2956 57),Z4125⟩⟩,⟨⟨(R u65 Z65 65),(R Z1311 u154 154),Z2401,Z3425⟩,⟨(R u76 Z496 76),Z1507,(R u60 Z2655 60),Z3953⟩,⟨Z920,(R (R Z1628 u64 64) u160 160),Z2862,Z4059⟩,⟨(R u85 Z1111 85),(R u101 Z1997 101),(R u121 Z3041 121),Z4147⟩⟩,⟨⟨(R u65 Z130 65),(R Z1366 u155 155),Z2426,Z3547⟩,⟨(R Z640 u5 5),Z1536,(R u37 (R u21 Z2710 21) 37),Z3974⟩,⟨Z946,(R u101 (R u65 Z1698 65) 101),(R u57 Z2919 57),(R Z4079 u100 100)⟩,⟨(R u85 Z1167 85),(R u121 Z2102 121),(R (R Z3180 u64 64) u190 190),(R u85 Z1167 85)⟩⟩,⟨⟨Z291,Z1405,Z2541,Z3817⟩,⟨(R Z723 u80 80),Z1557,Z2790,Z4004⟩,⟨Z990,(R Z1841 u164 164),(R u121 Z2939 121),(R Z4107 u100 100)⟩,⟨Z1213,(R u60 (R u44 Z2231 44) 60),(R (R Z3234 u64 64) u191 191),Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1248 57),Z2358,(R Z3312 u124 124)⟩,⟨(R u65 Z449 65),(R u85 Z1481 85),Z2639,Z3916⟩,⟨(R u85 (R u65 Z868 65) 85),Z1591,Z2837,Z4044⟩,⟨(R u21 Z1077 21),(R u101 Z1938 101),Z2999,Z4131⟩⟩,⟨⟨(R u65 Z70 65),Z1328,Z2411,Z3488⟩,⟨Z524,Z1514,(R u60 Z2661 60),Z3957⟩,⟨Z925,Z1636,(R (R Z2884 u64 64) u184 184),Z4064⟩,⟨(R u21 Z1131 21),Z2009,(R u57 Z3112 57),Z4153⟩⟩,⟨⟨Z160,Z1389,Z2435,Z3663⟩,⟨Z650,Z1540,(R u101 (R u85 Z2736 85) 101),Z3980⟩,⟨Z959,Z1729,(R u57 Z2927 57),Z4084⟩,⟨(R u85 Z1171 85),Z2135,Z3193,(R u85 Z1171 85)⟩⟩,⟨⟨Z344,Z1421,Z2574,Z3854⟩,⟨Z728,Z1562,Z2794,Z4017⟩,⟨(R Z1014 u148 148),(R u101 Z1891 101),(R u121 Z2943 121),(R Z4112 u100 100)⟩,⟨Z1218,(R u37 Z2278 37),Z3258,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1271 121),Z2370,Z3321⟩,⟨Z465,(R u85 Z1490 85),Z2644,Z3943⟩,⟨Z894,Z1598,Z2841,Z4050⟩,⟨(R u21 Z1083 21),(R u37 Z1960 37),(R u57 Z3010 57),Z4135⟩⟩,⟨⟨(R u1 Z102 1),Z1338,Z2415,Z3501⟩,⟨(R (R u76 (R Z612 u75 75) 76) u80 80),Z1518,Z2666,Z3964⟩,⟨Z930,Z1654,Z2906,Z4069⟩,⟨(R u21 Z1142 21),Z2045,(R u121 Z3137 121),Z4160⟩⟩,⟨⟨(R u76 Z181 76),(R Z1393 u75 75),(R (R Z2484 u80 80) u108 108),Z3742⟩,⟨Z672,Z1544,Z2764,Z3992⟩,⟨Z971,Z1765,(R u121 Z2931 121),Z4095⟩,⟨Z1191,(R Z2217 u108 108),Z3207,Z1191⟩⟩,⟨⟨Z353,(R u76 Z1426 76),Z2590,Z3897⟩,⟨(R (R Z773 u75 75) u80 80),Z1569,Z2798,(R Z4022 u100 100)⟩,⟨Z1037,(R u101 (R Z1904 u69 69) 101),(R u60 (R u57 Z2948 57) 60),(R Z4116 u106 106)⟩,⟨Z1223,(R u101 Z2313 101),Z3262,Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1230,Z2332,Z3298⟩,⟨(R Z405 u80 80),(R u76 Z1437 76),Z2601,(R Z3906 u100 100)⟩,⟨Z793,Z1580,Z2812,Z4034⟩,⟨(R u21 Z1046 21),(R u37 Z1911 37),(R u57 Z2953 57),(R Z4122 u106 106)⟩⟩,⟨⟨(R u65 Z62 65),Z1288,Z2382,Z3328⟩,⟨(R Z481 u12 12),Z1503,Z2651,(R Z3950 u106 106)⟩,⟨Z901,Z1606,Z2856,Z4056⟩,⟨(R u85 Z1106 85),(R u101 Z1988 101),(R u121 Z3038 121),Z4141⟩⟩,⟨⟨(R u65 Z118 65),(R Z1363 u155 155),Z2421,Z3522⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z1530,Z2686,(R Z3970 u106 106)⟩,⟨Z943,(R u37 (R u1 Z1672 1) 37),Z2911,Z4075⟩,⟨(R u85 Z1157 85),(R Z2060 u100 100),Z3155,(R u85 Z1157 85)⟩⟩,⟨⟨Z287,Z1399,(R u57 Z2490 57),Z3774⟩,⟨(R Z719 u80 80),Z1551,Z2771,Z3998⟩,⟨Z985,Z1811,(R u121 Z2936 121),(R Z4104 u100 100)⟩,⟨Z1201,(R Z2222 u75 75),Z3226,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1239 57),Z2346,Z3305⟩,⟨(R u65 Z437 65),(R u21 Z1452 21),(R Z2618 u179 179),Z3910⟩,⟨(R u21 (R u1 Z842 1) 21),Z1586,Z2823,(R Z4039 u106 106)⟩,⟨(R u85 Z1066 85),(R u101 Z1934 101),(R u121 Z2977 121),Z4126⟩⟩,⟨⟨(R u65 Z66 65),(R Z1312 u154 154),Z2402,Z3427⟩,⟨(R u76 Z497 76),Z1511,(R u60 Z2656 60),Z3954⟩,⟨Z922,(R (R Z1629 u64 64) u160 160),Z2863,Z4060⟩,⟨Z1128,(R u101 Z1998 101),Z3105,Z4148⟩⟩,⟨⟨Z141,Z1372,Z2427,Z3602⟩,⟨Z645,Z1537,(R u37 (R u21 Z2716 21) 37),Z3975⟩,⟨Z954,(R u101 (R u65 Z1703 65) 101),(R u57 Z2922 57),(R Z4080 u100 100)⟩,⟨(R u85 Z1168 85),(R u121 Z2106 121),(R (R Z3181 u64 64) u190 190),(R u85 Z1168 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u60 Z1407 60),(R Z2562 u178 178),Z3820⟩,⟨Z724,Z1558,Z2791,Z4008⟩,⟨Z991,(R u37 (R Z1888 u5 5) 37),(R u121 Z2940 121),(R Z4108 u100 100)⟩,⟨Z1215,(R u60 (R u44 Z2235 44) 60),(R (R Z3235 u64 64) u191 191),Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1251 57),Z2359,Z3317⟩,⟨(R u65 Z450 65),(R u85 Z1482 85),Z2641,Z3917⟩,⟨(R u85 (R u65 Z873 65) 85),Z1592,Z2838,Z4045⟩,⟨(R u21 Z1078 21),(R u101 Z1939 101),(R u60 (R u57 Z3000 57) 60),Z4132⟩⟩,⟨⟨(R u65 Z71 65),Z1335,Z2412,Z3489⟩,⟨Z529,Z1515,(R u60 Z2662 60),Z3959⟩,⟨Z927,Z1639,(R (R Z2885 u64 64) u184 184),Z4066⟩,⟨(R u21 Z1133 21),Z2011,(R u57 Z3117 57),Z4154⟩⟩,⟨⟨(R u76 Z172 76),(R Z1390 u75 75),Z2463,Z3665⟩,⟨(R Z668 u69 69),Z1541,(R u101 (R u85 Z2742 85) 101),Z3982⟩,⟨Z968,Z1732,(R u57 Z2928 57),Z4086⟩,⟨Z1182,(R Z2142 u170 170),Z3199,Z1182⟩⟩,⟨⟨(R Z347 u69 69),Z1422,Z2580,Z3866⟩,⟨Z731,Z1563,Z2795,Z4018⟩,⟨(R Z1015 u148 148),(R u101 Z1894 101),(R u121 Z2944 121),(R Z4113 u100 100)⟩,⟨Z1219,(R u37 Z2287 37),Z3259,Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1274 121),Z2371,Z3322⟩,⟨Z469,(R u85 Z1493 85),Z2645,Z3945⟩,⟨Z896,Z1599,Z2849,Z4052⟩,⟨(R u21 Z1085 21),(R u37 Z1972 37),(R u57 Z3012 57),Z4136⟩⟩,⟨⟨(R u1 Z103 1),Z1339,Z2416,Z3505⟩,⟨(R (R (R u76 (R Z613 u75 75) 76) u80 80) u108 108),Z1519,(R u60 Z2667 60),Z3965⟩,⟨Z932,(R Z1655 u80 80),Z2907,Z4070⟩,⟨(R u21 Z1143 21),Z2046,(R u121 Z3138 121),Z4161⟩⟩,⟨⟨(R u76 Z184 76),Z1394,(R Z2485 u80 80),Z3752⟩,⟨Z678,Z1545,Z2766,(R Z3993 u100 100)⟩,⟨Z979,Z1791,(R u121 Z2932 121),Z4096⟩,⟨Z1195,(R (R Z2218 u75 75) u108 108),Z3208,Z1195⟩⟩,⟨⟨(R Z400 u80 80),(R u76 Z1428 76),Z2591,Z3899⟩,⟨(R (R Z775 u75 75) u80 80),Z1570,Z2802,(R Z4023 u106 106)⟩,⟨Z1038,Z1905,(R u60 (R u57 Z2949 57) 60),(R Z4117 u106 106)⟩,⟨Z1224,(R u101 Z2317 101),Z3263,Z1224⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
